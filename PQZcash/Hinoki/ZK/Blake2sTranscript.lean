module

public import CompPoly.Data.Bytes.Delimited
public import Mathlib.Data.Nat.Size
public import PQZcash.Hinoki.ZK.Blake2s
public import PQZcash.Oracle.Random

@[expose] public section

/-!
# The Fiat–Shamir transcript over BLAKE2s

Hinoki's verifier takes its challenges from transcripts that hash with BLAKE2s
(`crates/hinoki/src/transcript/mod.rs` of zakura-core at `8fd5d966`, `Blake2sTranscript`). A
transcript hashes everything that has happened in it so far. The verifier absorbs each message
that it reads, and samples each challenge from the hash. The sample is then absorbed too. This
file models the transcript on the oracles of `Blake2s.lean`. It follows
`PQZcash/Hinoki/Transcript.lean`, which models the transcript of an older revision over BLAKE3
and which nothing under `PQZcash/Hinoki/ZK/` uses.

`Transcript` keeps the list of steps rather than their bytes, and `encode` gives the bytes. The
framing is that of the Rust: an absorbed message is the marker `0`, its length in 8 bytes and
the message (`absorb_slice`, `:39-41`); a sample is the marker `1`, the number of bytes in 8
bytes, and then the sampled bytes (`fill_sampling_bytes`, `:67-73`).

## Samples

A squeeze of the Rust is three kinds of call (`suite::expand`, `suite.rs:19-21`, `:47-87`): the
digest of the state, the root of a stream on that digest, and the blocks of the stream on the
root. `sample` makes these calls, each a query of the transcript oracle: `sampleQuery`,
`streamRootQuery` and `streamBlockQuery`. A sample of `n` bytes is the first `n` bytes of the
blocks `0, 1, …` of one stream, so a sample of 64 bytes has one digest, one root and two
blocks, and its marker, its length and its 64 bytes are absorbed once. Every call of `sample`
starts a new stream at block `0`.

## Binding

A challenge must depend on everything before it in its transcript. `sampleQuery_inj` says that it
does: the query that samples a challenge determines the context, every earlier message and sample,
and the number of bytes.

## Proofs of work

Before some challenges the prover must find a nonce. The check hashes it, reads the first bytes of
the hash as a little-endian integer, and asks for enough leading zero bits. There are two versions,
`checkWork` (`:85-94`, `:122-127`) and `checkCircuitWork`
(`proof/reductions/sumcheck.rs:46-72`). `leadingZeros_prob` is the chance that one hash passes.

## What is not restated

The bounds for a prover with a query budget (`work_prob_le`, `checkWork_prob_le`,
`chain_prob_le` of `PQZcash/Hinoki/Transcript.lean`) concern soundness and are not restated
over BLAKE2s. A context of 32 bytes that one transcript samples for another is a whole answer
here, so two states with one context are a collision of the oracle.
-/

namespace PQZcash.Hinoki.ZK

open CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal

/-- One step of a transcript. -/
inductive Transcript.Entry
  /-- A message that was absorbed. -/
  | absorbed (message : List UInt8)
  /-- Bytes that were sampled. -/
  | sampled (output : List UInt8)
  deriving DecidableEq

/-- A transcript: its context, and its steps so far in order. -/
structure Transcript where
  /-- The context that all of its hashes use. -/
  context : Context
  /-- The steps, first to last. -/
  history : List Transcript.Entry
  deriving DecidableEq

namespace Transcript

/-! ## Steps as bytes -/

/-- The byte that marks the kind of step. -/
def Entry.tag : Entry → UInt8
  | absorbed _ => 0
  | sampled _ => 1

/-- The message, or the sampled bytes. -/
def Entry.payload : Entry → List UInt8
  | absorbed message => message
  | sampled output => output

/-- The bytes that a step adds to the hash input: the tag, the length in 8 bytes, and the
payload. -/
def Entry.bytes (e : Entry) : List UInt8 := e.tag :: (encodeU64 e.payload.length ++ e.payload)

/-- The bytes of a list of steps. -/
def encode (history : List Entry) : List UInt8 := history.flatMap Entry.bytes

/-- What sampling `n` bytes adds to the hash input before the output exists: the tag and the
length. -/
def samplePrefix (n : ℕ) : List UInt8 := 1 :: encodeU64 n

/-- The query that samples `n` bytes. -/
def sampleQuery (t : Transcript) (n : ℕ) : Context × List UInt8 :=
  (t.context, encode t.history ++ samplePrefix n)

/-- The query for the digest of a transcript, which goes into a proof of work. -/
def digestQuery (t : Transcript) : Context × List UInt8 := (t.context, encode t.history)

/-! ## The operations -/

/-- An empty transcript (`with_domain`). -/
def new (context : Context) : Transcript := ⟨context, []⟩

/-- Absorb a message (`absorb_slice`). -/
def absorb (t : Transcript) (message : List UInt8) : Transcript :=
  { t with history := t.history ++ [.absorbed message] }

/-- The query for the root of the stream of a squeeze, on the digest of the state
(`Reader::new(&[], digest)`, `suite.rs:19-21`, `:55`). -/
def streamRootQuery (digest : Digest) : Context × List UInt8 := (.streamRoot, digest.toList)

/-- The query for block `i` of the stream with the root `root` (`Reader::fill`,
`suite.rs:73-79`). The number of the block is a `u32`. -/
def streamBlockQuery (root : Digest) (i : ℕ) : Context × List UInt8 :=
  (.streamBlock, root.toList ++ toListLE 4 i)

/-- The blocks `0, …, k - 1` of the stream with the root `root`. -/
def streamBlocks (root : Digest) (k : ℕ) : Blake2sComp (List Block) :=
  (List.range k).mapM' fun i => hashInContext (streamBlockQuery root i)

/-- The first `n` bytes of the stream of a squeeze on the input `q` (`suite::expand(state)` and
`Reader::fill`): the digest of the state, the root of the stream on the digest, and the blocks
`0, …` of the stream that hold `n` bytes. -/
def squeeze (q : Context × List UInt8) (n : ℕ) : Blake2sComp (List UInt8) := do
  let digest ← hashInContext q
  let root ← hashInContext (streamRootQuery digest)
  let blocks ← streamBlocks root ((n + 31) / 32)
  return (blocks.flatMap Vector.toList).take n

/-- Sample `n` bytes (`fill_sampling_bytes`, `transcript/mod.rs:67-73`): the marker and the
length are absorbed, the bytes are squeezed from the state, and the bytes are absorbed. -/
def sample (t : Transcript) (n : ℕ) : Blake2sComp (List UInt8 × Transcript) := do
  let output ← squeeze (t.sampleQuery n) n
  return (output, { t with history := t.history ++ [.sampled output] })

/-- The number of leading zero bits of the integer in the first `width` bytes of a hash, read
little-endian. -/
def leadingZeros (width : ℕ) (block : Block) : ℕ :=
  8 * width - (ofListLE (block.toList.take width)).size

/-- What `checkWork` hashes: the digest of the transcript, the number of bits in 4 bytes, and
the nonce in 8 bytes (`work_seed` and `valid_work`, `transcript/mod.rs:85-94`). -/
def workQuery (digest : Digest) (bits : ℕ) (nonce : UInt64) : Context × List UInt8 :=
  (.openingWork, digest.toList ++ toListLE 4 bits ++ encodeU64 nonce.toNat)

/-- What `checkCircuitWork` hashes: a 32-byte sample, and the nonce in 8 bytes. -/
def circuitWorkQuery (seed : List UInt8) (nonce : UInt64) : Context × List UInt8 :=
  (.circuitWork, seed ++ encodeU64 nonce.toNat)

/-- Check a proof of work of `bits` bits, and absorb its nonce if it is valid (`check_work` in
`transcript/mod.rs`). The fp64 reduction, the ring switch and the opening use this one. -/
def checkWork (t : Transcript) (bits : ℕ) (nonce : UInt64) : Blake2sComp (Option Transcript) := do
  let digest ← hashInContext t.digestQuery
  let answer ← hashInContext (workQuery digest bits nonce)
  return if bits ≤ leadingZeros 8 answer then some (t.absorb (encodeU64 nonce.toNat)) else none

/-- Check a proof of work of 10 bits, and absorb its nonce if it is valid (`check_work` in
`proof/reductions/sumcheck.rs`). The circuit proof uses this one. It hashes a sample of 32
bytes, which is block `0` of a stream, instead of a digest, and tests 4 bytes instead of 8. -/
def checkCircuitWork (t : Transcript) (nonce : UInt64) : Blake2sComp (Option Transcript) := do
  let (seed, t) ← t.sample 32
  let answer ← hashInContext (circuitWorkQuery seed nonce)
  return if 10 ≤ leadingZeros 4 answer then some (t.absorb (encodeU64 nonce.toNat)) else none

/-! ## What the operations do

`absorb` and `sample` each add one step and leave the earlier ones as they are. An accepted proof of
work adds its nonce, and the one of the circuit proof adds a sample before it. -/

/-- Absorbing adds the message as the last step. -/
theorem history_absorb (t : Transcript) (message : List UInt8) :
    (t.absorb message).history = t.history ++ [.absorbed message] := rfl

/-- The blocks of a stream are the answers to the queries of its blocks. -/
theorem runTables_streamBlocks (O : blake2s.Tables) (root : Digest) (k : ℕ) :
    (streamBlocks root k).runTables O =
      (List.range k).map fun j => O .transcript (streamBlockQuery root j) := by
  rw [streamBlocks, runTables_mapM']
  rfl

/-- The queries of the blocks of a stream. -/
theorem queries_streamBlocks (O : blake2s.Tables) (root : Digest) (k : ℕ) :
    (streamBlocks root k).queries O =
      (List.range k).map fun j => ⟨.transcript, streamBlockQuery root j⟩ := by
  rw [streamBlocks, queries_mapM', List.flatMap_eq_foldl]
  induction List.range k using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.foldl_append, ih, List.map_append]
    rfl

/-- **A squeeze is three kinds of call.** The queries of a squeeze of `n` bytes on the input
`q`: the digest `d` of the state, the root `r` of the stream on `d`, and the blocks
`0, …, ⌈n / 32⌉ - 1` of the stream on `r`. -/
theorem queries_squeeze (O : blake2s.Tables) (q : Context × List UInt8) (n : ℕ) :
    (squeeze q n).queries O =
      ⟨.transcript, q⟩ :: ⟨.transcript, streamRootQuery (O .transcript q)⟩ ::
        (List.range ((n + 31) / 32)).map fun j =>
          ⟨.transcript,
            streamBlockQuery (O .transcript (streamRootQuery (O .transcript q))) j⟩ := by
  simp only [squeeze, queries_bind, queries_pure, List.append_nil, queries_streamBlocks]
  rfl

/-- The bytes of a squeeze: the first `n` bytes of the answers to the queries of its blocks. -/
theorem runTables_squeeze (O : blake2s.Tables) (q : Context × List UInt8) (n : ℕ) :
    (squeeze q n).runTables O =
      (((List.range ((n + 31) / 32)).map fun j =>
        O .transcript (streamBlockQuery (O .transcript (streamRootQuery (O .transcript q)))
          j)).flatMap Vector.toList).take n := by
  simp only [squeeze, runTables_bind, runTables_pure, runTables_streamBlocks]
  rfl

/-- The bytes of `k` blocks are `32 * k` bytes. -/
theorem length_flatMap_toList (l : List Block) :
    (l.flatMap Vector.toList).length = 32 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.flatMap_cons, List.length_append, ih, Vector.length_toList, List.length_cons]
    omega

/-- A squeeze of `n` bytes gives `n` bytes. -/
theorem length_squeeze (O : blake2s.Tables) (q : Context × List UInt8) (n : ℕ) :
    ((squeeze q n).runTables O).length = n := by
  have hl : ∀ (f : ℕ → Block) (k : ℕ),
      (((List.range k).map f).flatMap Vector.toList).length = 32 * k := fun f k => by
    rw [length_flatMap_toList, List.length_map, List.length_range]
  have h : ((squeeze q n).runTables O).length = min n (32 * ((n + 31) / 32)) := by
    rw [runTables_squeeze, List.length_take]
    exact congrArg (min n) (hl _ _)
  rw [h]
  omega

/-- The queries of a sample are those of the squeeze on `sampleQuery`. -/
theorem queries_sample (O : blake2s.Tables) (t : Transcript) (n : ℕ) :
    (t.sample n).queries O = (squeeze (t.sampleQuery n) n).queries O := by
  simp only [sample, queries_bind, queries_pure, List.append_nil]

/-- The bytes of a sample are those of the squeeze on `sampleQuery`. -/
theorem runTables_sample (O : blake2s.Tables) (t : Transcript) (n : ℕ) :
    (t.sample n).runTables O =
      ((squeeze (t.sampleQuery n) n).runTables O,
        { t with
          history := t.history ++ [.sampled ((squeeze (t.sampleQuery n) n).runTables O)] }) := by
  simp only [sample, runTables_bind, runTables_pure]

/-- Sampling adds its output as the last step. -/
theorem history_sample (O : blake2s.Tables) (t : Transcript) (n : ℕ) :
    ((t.sample n).runTables O).2.history =
      t.history ++ [.sampled ((t.sample n).runTables O).1] := by
  rw [runTables_sample]

/-- A sample of `n` bytes has `n` bytes. -/
theorem length_sample (O : blake2s.Tables) (t : Transcript) (n : ℕ) :
    ((t.sample n).runTables O).1.length = n := by
  rw [runTables_sample]
  exact length_squeeze O _ n

/-- An accepted proof of work has a hash with `bits` leading zeros among the queries of the check,
and its nonce becomes the last step. -/
theorem of_checkWork {O : blake2s.Tables} {t t' : Transcript} {bits : ℕ} {nonce : UInt64}
    (h : (t.checkWork bits nonce).runTables O = some t') :
    let query := workQuery (O .transcript t.digestQuery) bits nonce
    t' = t.absorb (encodeU64 nonce.toNat) ∧
      ⟨.transcript, query⟩ ∈ (t.checkWork bits nonce).queries O ∧
      bits ≤ leadingZeros 8 (O .transcript query) := by
  have hrun : (t.checkWork bits nonce).runTables O =
      if bits ≤ leadingZeros 8 (O .transcript (workQuery (O .transcript t.digestQuery) bits nonce))
        then some (t.absorb (encodeU64 nonce.toNat)) else none := rfl
  rw [hrun] at h
  split at h
  · rename_i hbits
    exact ⟨(Option.some.inj h).symm, List.mem_cons_of_mem _ (List.mem_singleton_self _), hbits⟩
  · cases h

/-- An accepted proof of work of the circuit proof has a hash with 10 leading zeros among the
queries of the check, and its nonce becomes the last step, after the sample. -/
theorem of_checkCircuitWork {O : blake2s.Tables} {t t' : Transcript} {nonce : UInt64}
    (h : (t.checkCircuitWork nonce).runTables O = some t') :
    let sampled := (t.sample 32).runTables O
    let query := circuitWorkQuery sampled.1 nonce
    t' = sampled.2.absorb (encodeU64 nonce.toNat) ∧
      ⟨.transcript, query⟩ ∈ (t.checkCircuitWork nonce).queries O ∧
      10 ≤ leadingZeros 4 (O .transcript query) := by
  have hrun : (t.checkCircuitWork nonce).runTables O =
      if 10 ≤ leadingZeros 4
          (O .transcript (circuitWorkQuery ((t.sample 32).runTables O).1 nonce))
        then some (((t.sample 32).runTables O).2.absorb (encodeU64 nonce.toNat)) else none := by
    simp only [checkCircuitWork, runTables_bind, runTables_pure]
    rfl
  have hq : (t.checkCircuitWork nonce).queries O =
      (t.sample 32).queries O ++
        [⟨.transcript, circuitWorkQuery ((t.sample 32).runTables O).1 nonce⟩] := by
    simp only [checkCircuitWork, queries_bind, queries_pure, List.append_nil]
    rfl
  rw [hrun] at h
  split at h
  · rename_i hbits
    refine ⟨(Option.some.inj h).symm, ?_, hbits⟩
    rw [hq]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  · cases h

/-! ## Binding -/

/-- Every payload is short enough for its length to fit in 8 bytes, as it does for any Rust
slice. -/
def Valid (t : Transcript) : Prop := ∀ e ∈ t.history, e.payload.length < 2 ^ 64

instance (t : Transcript) : Decidable t.Valid :=
  inferInstanceAs (Decidable (∀ e ∈ t.history, e.payload.length < 2 ^ 64))

/-- An empty transcript is valid. -/
theorem valid_new (context : Context) : (new context).Valid := by simp [Valid, new]

/-- Absorbing a short enough message keeps a transcript valid. -/
theorem Valid.absorb {t : Transcript} (ht : t.Valid) {message : List UInt8}
    (hm : message.length < 2 ^ 64) : (t.absorb message).Valid := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact ht e he
  · cases List.mem_singleton.mp he; exact hm

/-- Sampling fewer than `2 ^ 64` bytes keeps a transcript valid. -/
theorem Valid.sample {t : Transcript} (ht : t.Valid) {n : ℕ} (hn : n < 2 ^ 64)
    (O : blake2s.Tables) : ((t.sample n).runTables O).2.Valid := by
  intro e he
  rw [history_sample] at he
  rcases List.mem_append.mp he with he | he
  · exact ht e he
  · cases List.mem_singleton.mp he
    simp only [Entry.payload]
    rw [length_sample]
    exact hn

/-- A step adds 9 bytes to its payload. -/
theorem Entry.length_bytes (e : Entry) : e.bytes.length = e.payload.length + 9 := by
  simp [bytes]; omega

/-- Sampling adds 9 bytes before the output. -/
theorem length_samplePrefix (n : ℕ) : (samplePrefix n).length = 9 := by simp [samplePrefix]

/-- The bytes of a step with anything after them determine the step and what comes after. The
length says where the payload ends. -/
theorem Entry.bytes_append_inj {a b : Entry} (ha : a.payload.length < 2 ^ 64)
    (hb : b.payload.length < 2 ^ 64) {s t : List UInt8} (h : a.bytes ++ s = b.bytes ++ t) :
    a = b ∧ s = t := by
  simp only [bytes, List.cons_append, List.append_assoc, List.cons.injEq] at h
  obtain ⟨htag, h⟩ := h
  obtain ⟨hlen, h⟩ := List.append_inj h (by simp)
  obtain ⟨hpayload, hst⟩ := List.append_inj h (toListLE_inj_of_lt (by exact ha) (by exact hb) hlen)
  refine ⟨?_, hst⟩
  cases a <;> cases b <;> simp_all [tag, payload]

/-- The encodings of two lists of steps, each with a tail, are equal only if the first steps and
the remainders are. The proofs below peel off one step at a time with this. -/
theorem encode_cons_append_inj {a b : Entry} {h h' : List Entry} {s t : List UInt8}
    (ha : a.payload.length < 2 ^ 64) (hb : b.payload.length < 2 ^ 64)
    (heq : encode (a :: h) ++ s = encode (b :: h') ++ t) :
    a = b ∧ encode h ++ s = encode h' ++ t := by
  simp only [encode, List.flatMap_cons, List.append_assoc] at heq
  exact Entry.bytes_append_inj ha hb heq

/-- **Binding of digests.** The query for the digest of a transcript determines the transcript. -/
theorem digestQuery_inj {t t' : Transcript} (ht : t.Valid) (ht' : t'.Valid)
    (h : t.digestQuery = t'.digestQuery) : t = t' := by
  obtain ⟨c, h₁⟩ := t
  obtain ⟨c', h₂⟩ := t'
  obtain ⟨rfl, henc⟩ := Prod.mk.inj h
  simp only [Valid, Transcript.mk.injEq, true_and] at ht ht' henc ⊢
  clear h
  induction h₁ generalizing h₂ with
  | nil =>
    cases h₂ with
    | nil => rfl
    | cons b h₂ => simp [encode, Entry.bytes] at henc
  | cons a h₁ ih =>
    cases h₂ with
    | nil => simp [encode, Entry.bytes] at henc
    | cons b h₂ =>
      rw [List.forall_mem_cons] at ht ht'
      obtain ⟨rfl, hrest⟩ :=
        encode_cons_append_inj (s := []) (t := []) ht.1 ht'.1 (by simpa using henc)
      rw [ih ht.2 _ ht'.2 (by simpa using hrest)]

/-- **Binding of challenges.** The query for a sample determines the transcript and the number of
bytes. -/
theorem sampleQuery_inj {t t' : Transcript} {n n' : ℕ} (ht : t.Valid) (ht' : t'.Valid)
    (hn : n < 2 ^ 64) (hn' : n' < 2 ^ 64) (h : t.sampleQuery n = t'.sampleQuery n') :
    t = t' ∧ n = n' := by
  obtain ⟨c, h₁⟩ := t
  obtain ⟨c', h₂⟩ := t'
  obtain ⟨rfl, henc⟩ := Prod.mk.inj h
  simp only [Valid, Transcript.mk.injEq, true_and] at ht ht' henc ⊢
  clear h
  -- A list of steps is at least 9 bytes longer than no steps.
  have hlong (b : Entry) (h : List Entry) (n n' : ℕ) :
      samplePrefix n ≠ encode (b :: h) ++ samplePrefix n' := fun heq => by
    have := congrArg List.length heq
    simp only [encode, List.flatMap_cons, List.length_append, Entry.length_bytes,
      length_samplePrefix] at this
    omega
  induction h₁ generalizing h₂ with
  | nil =>
    cases h₂ with
    | nil => exact ⟨rfl, toListLE_inj_of_lt (by exact hn) (by exact hn') (List.cons.inj henc).2⟩
    | cons b h₂ => exact absurd henc (hlong b h₂ n n')
  | cons a h₁ ih =>
    cases h₂ with
    | nil => exact absurd henc.symm (hlong a h₁ n' n)
    | cons b h₂ =>
      rw [List.forall_mem_cons] at ht ht'
      obtain ⟨rfl, hrest⟩ := encode_cons_append_inj ht.1 ht'.1 henc
      obtain ⟨rfl, hnn⟩ := ih ht.2 _ ht'.2 hrest
      exact ⟨rfl, hnn⟩

/-- A digest and a sample of at least one byte come from different queries. So the digest that goes
into a proof of work never gives away a challenge. -/
theorem digestQuery_ne_sampleQuery {t t' : Transcript} {n : ℕ} (ht : t.Valid) (ht' : t'.Valid)
    (hn : n < 2 ^ 64) (hn0 : n ≠ 0) : t.digestQuery ≠ t'.sampleQuery n := by
  obtain ⟨c, h₁⟩ := t
  obtain ⟨c', h₂⟩ := t'
  intro h
  obtain ⟨-, henc⟩ := Prod.mk.inj h
  simp only [Valid] at ht ht' henc
  clear h
  induction h₂ generalizing h₁ with
  | nil =>
    cases h₁ with
    | nil => simp [encode, samplePrefix] at henc
    | cons a h₁ =>
      have hlen := congrArg List.length henc
      simp only [encode, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.length_append,
        Entry.length_bytes, length_samplePrefix] at hlen
      have hpayload : a.payload = [] := List.length_eq_zero_iff.mp (by omega)
      have hrest : h₁.flatMap Entry.bytes = [] := List.length_eq_zero_iff.mp (by omega)
      simp only [encode, List.flatMap_cons, List.flatMap_nil, hrest, Entry.bytes, hpayload,
        List.append_nil, List.nil_append, samplePrefix, List.length_nil, List.cons.injEq] at henc
      exact hn0 (toListLE_inj_of_lt (by norm_num) (by exact hn) henc.2).symm
  | cons b h₂ ih =>
    cases h₁ with
    | nil => simp [encode, Entry.bytes] at henc
    | cons a h₁ =>
      rw [List.forall_mem_cons] at ht ht'
      obtain ⟨-, hrest⟩ := encode_cons_append_inj (s := []) ht.1 ht'.1 (by simpa using henc)
      exact ih _ ht.2 ht'.2 (by simpa using hrest)

/-- What `checkWork` hashes determines the digest, the number of bits and the nonce. So a
hash that was found for one of them is no use for another. -/
theorem workQuery_inj {digest digest' : Digest} {bits bits' : ℕ} {nonce nonce' : UInt64}
    (hbits : bits < 2 ^ 32) (hbits' : bits' < 2 ^ 32)
    (h : workQuery digest bits nonce = workQuery digest' bits' nonce') :
    digest = digest' ∧ bits = bits' ∧ nonce = nonce' := by
  obtain ⟨h, hnonce⟩ := List.append_inj' (Prod.mk.inj h).2 (by simp)
  obtain ⟨hdigest, hb⟩ := List.append_inj' h (by simp)
  exact ⟨Vector.toList_inj.mp hdigest, toListLE_inj_of_lt (by exact hbits) (by exact hbits') hb,
    UInt64.toNat_inj.mp
      (toListLE_inj_of_lt (by exact nonce.toNat_lt) (by exact nonce'.toNat_lt) hnonce)⟩

/-- What `checkCircuitWork` hashes determines the sample and the nonce. -/
theorem circuitWorkQuery_inj {seed seed' : List UInt8} {nonce nonce' : UInt64}
    (h : circuitWorkQuery seed nonce = circuitWorkQuery seed' nonce') :
    seed = seed' ∧ nonce = nonce' := by
  obtain ⟨hseed, hnonce⟩ := List.append_inj' (Prod.mk.inj h).2 (by simp)
  exact ⟨hseed, UInt64.toNat_inj.mp
    (toListLE_inj_of_lt (by exact nonce.toNat_lt) (by exact nonce'.toNat_lt) hnonce)⟩

/-- The query for the root of a stream determines the digest. -/
theorem streamRootQuery_inj {d d' : Digest} (h : streamRootQuery d = streamRootQuery d') :
    d = d' :=
  Vector.toList_inj.mp (Prod.mk.inj h).2

/-- The query for a block of a stream determines the root and the number of the block. -/
theorem streamBlockQuery_inj {r r' : Digest} {i i' : ℕ} (hi : i < 2 ^ 32) (hi' : i' < 2 ^ 32)
    (h : streamBlockQuery r i = streamBlockQuery r' i') : r = r' ∧ i = i' := by
  obtain ⟨hr, hidx⟩ := List.append_inj (Prod.mk.inj h).2 (by simp)
  exact ⟨Vector.toList_inj.mp hr, toListLE_inj_of_lt (by exact hi) (by exact hi') hidx⟩

/-! ## The cost of a proof of work -/

/-- A uniform hash passes a test for `bits` leading zeros with probability `2^-bits`. -/
theorem leadingZeros_prob {width bits : ℕ} (hw : width ≤ 32) (hb : bits ≤ 8 * width) :
    (uniform Block).toOuterMeasure {b | bits ≤ leadingZeros width b} = (2 ^ bits)⁻¹ := by
  -- Read the 32 bytes as an integer, and split off the part below `M`, which is what is tested.
  set M := 256 ^ width
  set K := 256 ^ (32 - width)
  set c := 2 ^ (8 * width - bits)
  have hKM : 256 ^ 32 = K * M := by rw [← pow_add, Nat.sub_add_cancel hw]
  let split : Block ≃ Fin K × Fin M :=
    (equivFin 32).trans ((finCongr hKM).trans finProdFinEquiv.symm)
  have hlow (b : Block) : (split b).2.val = ofListLE (b.toList.take width) := by
    have hval : (ofVecLE b) % M = ofListLE (b.toList.take width) := by
      have hlen : (b.toList.take width).length = width := by simp [hw]
      have hlt := ofListLE_lt (b.toList.take width)
      rw [hlen] at hlt
      rw [ofVecLE, ← List.take_append_drop width b.toList, ofListLE_append, hlen,
        Nat.add_mul_mod_self_left, List.take_append_drop, Nat.mod_eq_of_lt hlt]
    exact hval
  -- The test passes exactly when that part is below `c`.
  have hset : {b | bits ≤ leadingZeros width b} = split.symm '' (Set.univ ×ˢ {j | j.val < c}) := by
    ext b
    rw [Equiv.image_symm_eq_preimage]
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, hlow,
      leadingZeros, c]
    have hlt : ofListLE (b.toList.take width) < 2 ^ (8 * width) := by
      rw [← hlow, pow_mul]; exact (split b).2.isLt
    rw [← Nat.size_le]
    have := Nat.size_le.mpr hlt
    omega
  have hcM : c * 2 ^ bits = M := by
    rw [← pow_add, Nat.sub_add_cancel hb, pow_mul]; norm_num [M]
  have hcard : {j : Fin M | j.val < c}.ncard = c := by
    have hle : c ≤ M := hcM ▸ Nat.le_mul_of_pos_right c (by positivity)
    rw [← Fin.range_castLE hle, Set.ncard_range_of_injective (Fin.castLE_injective hle),
      Nat.card_fin]
  rw [uniform_apply_set, hset, Set.ncard_image_of_injective _ split.symm.injective, Set.ncard_prod,
    Set.ncard_univ, Nat.card_fin, hcard, card_vector_uint8, hKM, ← hcM, ← mul_assoc,
    Nat.cast_mul (K * c), Nat.cast_pow, Nat.cast_ofNat]
  have hKc : ((K * c : ℕ) : ℝ≥0∞) ≠ 0 := by simp [K, c]
  rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hKc) (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc,
    ENNReal.mul_inv_cancel hKc (ENNReal.natCast_ne_top _), one_mul]

end Transcript

end PQZcash.Hinoki.ZK
