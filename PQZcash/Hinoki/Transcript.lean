module

public import CompPoly.Data.Bytes.Delimited
public import Mathlib.Data.Nat.Size
public import PQZcash.Hinoki.Blake3
public import PQZcash.Oracle.Random

@[expose] public section

/-!
# The Fiat–Shamir transcript

Hinoki's verifier takes its challenges from BLAKE3 transcripts. This file models them as halo2's
`writeups/PIOP.md` specifies them and as the Rust has them
(`halo2_proofs/src/plonk/hinoki/transcript/mod.rs`). A transcript hashes everything that has
happened in it so far. The verifier absorbs each message that it reads, and samples each challenge
from the hash. The sample is then absorbed too.

`Transcript` keeps the list of steps rather than their bytes, and `encode` gives the bytes.

## Binding

A challenge must depend on everything before it in its transcript. `sampleQuery_inj` says that it
does: the query that samples a challenge determines the context, every earlier message and sample,
and the number of bytes. So a prover that changes an earlier step gets its challenge from another
query.

## Chaining

Hinoki chains four transcripts. Each later one absorbs a 32-byte context that the verifier samples
from an earlier one, with the other messages of its header. `collisionOfContexts` and
`chain_prob_le` say that the context fixes the state it was sampled from. Two different states of a
transcript give the same context only if the answers to their sample queries agree in their first
32 bytes, and an adversary with a budget of `q` queries finds two such states with probability at
most `C(q, 2) / 2^256`, where `C(q, 2) = q (q - 1) / 2`.

A challenge of a later transcript then depends on the earlier steps through both results:
`sampleQuery_inj` for the later transcript, and the link for each context on the way back. That
composition is not stated as one theorem here.

## Proofs of work

Before some challenges the prover must find a nonce. The check hashes it, reads the first bytes of
the hash as a little-endian integer, and asks for enough leading zero bits. There are two versions,
`checkWork` and `checkCircuitWork`. `leadingZeros_prob` is the chance that one hash passes, and
`checkWork_prob_le` and `checkCircuitWork_prob_le` bound the chance that a prover with a query
budget passes the check. How this improves the soundness of the challenges that follow is not proved
here.
-/

namespace PQZcash.Hinoki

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

/-- Absorb messages one after another. -/
def absorbAll (t : Transcript) (messages : List (List UInt8)) : Transcript :=
  { t with history := t.history ++ messages.map .absorbed }

/-- Sample `n` bytes (`fill_sampling_bytes`). -/
def sample (t : Transcript) (n : ℕ) (hn : n ≤ 64 := by decide) :
    Blake3Comp (Vector UInt8 n × Transcript) := do
  let block ← hashInContext (t.sampleQuery n)
  let output := Vector.ofFn fun i : Fin n => block[i.val]
  return (output, { t with history := t.history ++ [.sampled output.toList] })

/-- The number of leading zero bits of the integer in the first `width` bytes of a hash, read
little-endian. -/
def leadingZeros (width : ℕ) (block : Block) : ℕ :=
  8 * width - (ofListLE (block.toList.take width)).size

/-- What `checkWork` hashes: the 32-byte digest of the transcript, the number of bits in 4 bytes,
and the nonce in 8 bytes. -/
def workQuery (digest : Block) (bits : ℕ) (nonce : UInt64) : Context × List UInt8 :=
  (.openingWork, digest.toList.take 32 ++ toListLE 4 bits ++ encodeU64 nonce.toNat)

/-- What `checkCircuitWork` hashes: a 32-byte sample, and the nonce in 8 bytes. -/
def circuitWorkQuery (seed : Vector UInt8 32) (nonce : UInt64) : Context × List UInt8 :=
  (.circuitWork, seed.toList ++ encodeU64 nonce.toNat)

/-- Check a proof of work of `bits` bits, and absorb its nonce if it is valid (`check_work` in
`transcript/mod.rs`). The fp64 reduction, the ring switch and the opening use this one. -/
def checkWork (t : Transcript) (bits : ℕ) (nonce : UInt64) : Blake3Comp (Option Transcript) := do
  let digest ← hashInContext t.digestQuery
  let answer ← hashInContext (workQuery digest bits nonce)
  return if bits ≤ leadingZeros 8 answer then some (t.absorb (encodeU64 nonce.toNat)) else none

/-- Check a proof of work of 10 bits, and absorb its nonce if it is valid (`check_work` in
`proof/reductions/sumcheck.rs`). The circuit proof uses this one. It hashes a sample instead of a
digest, and tests 4 bytes instead of 8. -/
def checkCircuitWork (t : Transcript) (nonce : UInt64) : Blake3Comp (Option Transcript) := do
  let (seed, t) ← t.sample 32
  let answer ← hashInContext (circuitWorkQuery seed nonce)
  return if 10 ≤ leadingZeros 4 answer then some (t.absorb (encodeU64 nonce.toNat)) else none

/-! ## What the operations do

`absorb` and `sample` each add one step and leave the earlier ones as they are. An accepted proof of
work adds its nonce, and the one of the circuit proof adds a sample before it. -/

/-- Absorbing adds the message as the last step. -/
theorem history_absorb (t : Transcript) (message : List UInt8) :
    (t.absorb message).history = t.history ++ [.absorbed message] := rfl

/-- Absorbing messages one after another is absorbing each in turn. -/
theorem absorbAll_eq_foldl (t : Transcript) (messages : List (List UInt8)) :
    t.absorbAll messages = messages.foldl absorb t := by
  induction messages generalizing t with
  | nil => simp [absorbAll]
  | cons message messages ih =>
    rw [List.foldl_cons, ← ih]
    simp [absorbAll, absorb]

/-- Sampling makes one query. -/
theorem queries_sample (O : blake3.Tables) (t : Transcript) (n : ℕ) (hn : n ≤ 64) :
    (t.sample n hn).queries O = [⟨.transcript, t.sampleQuery n⟩] := rfl

/-- The proof of work of the circuit proof asks twice: for the sample of its seed, and for the
hash of the seed with the nonce. -/
theorem queries_checkCircuitWork (O : blake3.Tables) (t : Transcript) (nonce : UInt64) :
    (t.checkCircuitWork nonce).queries O
      = [⟨.transcript, t.sampleQuery 32⟩,
        ⟨.transcript, circuitWorkQuery ((t.sample 32).runTables O).1 nonce⟩] := rfl

/-- Sampling adds its output as the last step. -/
theorem history_sample (O : blake3.Tables) (t : Transcript) (n : ℕ) (hn : n ≤ 64) :
    ((t.sample n hn).runTables O).2.history =
      t.history ++ [.sampled ((t.sample n hn).runTables O).1.toList] := rfl

/-- An accepted proof of work has a hash with `bits` leading zeros among the queries of the check,
and its nonce becomes the last step. -/
theorem of_checkWork {O : blake3.Tables} {t t' : Transcript} {bits : ℕ} {nonce : UInt64}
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
theorem of_checkCircuitWork {O : blake3.Tables} {t t' : Transcript} {nonce : UInt64}
    (h : (t.checkCircuitWork nonce).runTables O = some t') :
    let sampled := (t.sample 32).runTables O
    let query := circuitWorkQuery sampled.1 nonce
    t' = sampled.2.absorb (encodeU64 nonce.toNat) ∧
      ⟨.transcript, query⟩ ∈ (t.checkCircuitWork nonce).queries O ∧
      10 ≤ leadingZeros 4 (O .transcript query) := by
  have hrun : (t.checkCircuitWork nonce).runTables O =
      if 10 ≤ leadingZeros 4
          (O .transcript (circuitWorkQuery ((t.sample 32).runTables O).1 nonce))
        then some (((t.sample 32).runTables O).2.absorb (encodeU64 nonce.toNat)) else none := rfl
  rw [hrun] at h
  split at h
  · rename_i hbits
    exact ⟨(Option.some.inj h).symm, List.mem_cons_of_mem _ (List.mem_singleton_self _), hbits⟩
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

/-- Sampling keeps a transcript valid. -/
theorem Valid.sample {t : Transcript} (ht : t.Valid) {n : ℕ} (hn : n ≤ 64) (O : blake3.Tables) :
    ((t.sample n hn).runTables O).2.Valid := by
  intro e he
  rw [history_sample] at he
  rcases List.mem_append.mp he with he | he
  · exact ht e he
  · cases List.mem_singleton.mp he
    simp only [Entry.payload, Vector.length_toList]
    omega

/-- A step adds 9 bytes to its payload. -/
theorem Entry.length_bytes (e : Entry) : e.bytes.length = e.payload.length + 9 := by
  simp [bytes]; omega

/-- Sampling adds 9 bytes before the output. -/
theorem length_samplePrefix (n : ℕ) : (samplePrefix n).length = 9 := by simp [samplePrefix]

/-- The bytes of a step are among the bytes of a list of steps that holds it. -/
theorem Entry.length_bytes_le_length_encode {e : Entry} {history : List Entry}
    (h : e ∈ history) : e.bytes.length ≤ (encode history).length := by
  induction history with
  | nil => cases h
  | cons a history ih =>
    rw [encode, List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have hle := ih h
      rw [encode] at hle
      omega

/-- A transcript whose steps take fewer than `2 ^ 64` bytes is valid: each of its payloads is
shorter than that. -/
theorem valid_of_length_encode_lt {t : Transcript} (h : (encode t.history).length < 2 ^ 64) :
    t.Valid := by
  intro e he
  have hle := Entry.length_bytes_le_length_encode he
  rw [Entry.length_bytes] at hle
  omega

/-- Absorbed messages take 9 bytes each for their frames, and their own bytes. -/
theorem length_encode_absorbed (messages : List (List UInt8)) :
    (encode (messages.map .absorbed)).length = (messages.map (·.length + 9)).sum := by
  induction messages with
  | nil => rfl
  | cons message messages ih =>
    rw [List.map_cons, encode, List.flatMap_cons, List.length_append, Entry.length_bytes,
      List.map_cons, List.sum_cons]
    rw [encode] at ih
    rw [ih]
    rfl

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

/-- What `checkWork` hashes determines the 32-byte digest, the number of bits and the nonce. So a
hash that was found for one of them is no use for another. -/
theorem workQuery_inj {digest digest' : Block} {bits bits' : ℕ} {nonce nonce' : UInt64}
    (hbits : bits < 2 ^ 32) (hbits' : bits' < 2 ^ 32)
    (h : workQuery digest bits nonce = workQuery digest' bits' nonce') :
    digest.toList.take 32 = digest'.toList.take 32 ∧ bits = bits' ∧ nonce = nonce' := by
  obtain ⟨h, hnonce⟩ := List.append_inj' (Prod.mk.inj h).2 (by simp)
  obtain ⟨hdigest, hb⟩ := List.append_inj' h (by simp)
  exact ⟨hdigest, toListLE_inj_of_lt (by exact hbits) (by exact hbits') hb,
    UInt64.toNat_inj.mp
      (toListLE_inj_of_lt (by exact nonce.toNat_lt) (by exact nonce'.toNat_lt) hnonce)⟩

/-- What `checkCircuitWork` hashes determines the sample and the nonce. -/
theorem circuitWorkQuery_inj {seed seed' : Vector UInt8 32} {nonce nonce' : UInt64}
    (h : circuitWorkQuery seed nonce = circuitWorkQuery seed' nonce') :
    seed = seed' ∧ nonce = nonce' := by
  obtain ⟨hseed, hnonce⟩ := List.append_inj (Prod.mk.inj h).2 (by simp)
  exact ⟨Vector.toList_inj.mp hseed, UInt64.toNat_inj.mp
    (toListLE_inj_of_lt (by exact nonce.toNat_lt) (by exact nonce'.toNat_lt) hnonce)⟩

/-! ## The cost of a proof of work -/

/-- A uniform hash passes a test for `bits` leading zeros with probability `2^-bits`. -/
theorem leadingZeros_prob {width bits : ℕ} (hw : width ≤ 64) (hb : bits ≤ 8 * width) :
    (uniform Block).toOuterMeasure {b | bits ≤ leadingZeros width b} = (2 ^ bits)⁻¹ := by
  -- Read the 64 bytes as an integer, and split off the part below `M`, which is what is tested.
  set M := 256 ^ width
  set K := 256 ^ (64 - width)
  set c := 2 ^ (8 * width - bits)
  have hKM : 256 ^ 64 = K * M := by rw [← pow_add, Nat.sub_add_cancel hw]
  let split : Block ≃ Fin K × Fin M :=
    (equivFin 64).trans ((finCongr hKM).trans finProdFinEquiv.symm)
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

/-- **The cost of a proof of work.** Suppose that whenever a run ends in `E`, it has asked for a
hash with `bits` leading zeros. Then it ends in `E` with probability at most `2^-bits` for each
query that it makes to the transcript oracle. -/
theorem work_prob_le {width bits : ℕ} (hw : width ≤ 64) (hb : bits ≤ 8 * width) {α : Type*}
    {A : Blake3Comp α} {q : Blake3Oracle → ℕ} (hq : A.QueryBound q) {E : Set α}
    (hE : ∀ O : blake3.Tables, A.runTables O ∈ E → ∃ x : Context × List UInt8,
      ⟨.transcript, x⟩ ∈ A.queries O ∧ bits ≤ leadingZeros width (O .transcript x)) :
    (A.runRandom []).toOuterMeasure {y | y.1 ∈ E} ≤ q .transcript * (2 ^ bits)⁻¹ := by
  let targets : (x : blake3.Query) → Set (blake3.range x.1)
    | ⟨.transcript, _⟩ => {block | bits ≤ leadingZeros width block}
    | _ => ∅
  let ε : Blake3Oracle → ℝ≥0∞
    | .transcript => (2 ^ bits)⁻¹
    | _ => 0
  have htargets (x : blake3.Query) :
      (uniform (blake3.range x.1)).toOuterMeasure (targets x) ≤ ε x.1 := by
    obtain ⟨i, x⟩ := x
    cases i
    case transcript => exact (leadingZeros_prob hw hb).le
    all_goals simp [targets]
  refine (event_prob_le_of_hit hq htargets fun O hO => ?_).trans_eq ?_
  · obtain ⟨x, hx, hbits⟩ := hE O hO
    exact ⟨_, hx, hbits⟩
  · rw [Finset.sum_eq_single .transcript (fun i _ hi => by cases i <;> simp_all [ε]) (by simp)]

/-- An adversary that outputs a transcript and a nonce passes `checkWork` with probability at most
`2^-bits` for each query. The budget `q` counts the two queries of the check as well as its own. -/
theorem checkWork_prob_le {bits : ℕ} (hb : bits ≤ 64) {A : Blake3Comp (Transcript × UInt64)}
    {q : Blake3Oracle → ℕ} (hq : (A >>= fun out => out.1.checkWork bits out.2).QueryBound q) :
    ((A >>= fun out => out.1.checkWork bits out.2).runRandom []).toOuterMeasure
      {y | y.1.isSome} ≤ q .transcript * (2 ^ bits)⁻¹ := by
  refine work_prob_le (width := 8) (by norm_num) hb hq (E := {r | r.isSome}) fun O hO => ?_
  rw [runTables_bind] at hO
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp hO
  obtain ⟨-, hmem, hbits⟩ := of_checkWork ht'
  exact ⟨_, by rw [queries_bind]; exact List.mem_append_right _ hmem, hbits⟩

/-- An adversary that outputs a transcript and a nonce passes `checkCircuitWork` with probability at
most `2^-10` for each query. The budget `q` counts the two queries of the check as well as its
own. -/
theorem checkCircuitWork_prob_le {A : Blake3Comp (Transcript × UInt64)} {q : Blake3Oracle → ℕ}
    (hq : (A >>= fun out => out.1.checkCircuitWork out.2).QueryBound q) :
    ((A >>= fun out => out.1.checkCircuitWork out.2).runRandom []).toOuterMeasure
      {y | y.1.isSome} ≤ q .transcript * (2 ^ 10)⁻¹ := by
  refine work_prob_le (width := 4) (by norm_num) (by norm_num) hq (E := {r | r.isSome})
    fun O hO => ?_
  rw [runTables_bind] at hO
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp hO
  obtain ⟨-, hmem, hbits⟩ := of_checkCircuitWork ht'
  exact ⟨_, by rw [queries_bind]; exact List.mem_append_right _ hmem, hbits⟩

/-! ## Chaining transcripts

A later transcript absorbs a 32-byte context that the verifier samples from an earlier one. The
context is the first 32 bytes of a 64-byte answer. So two different states of the earlier
transcript give the same context only if the answers to their sample queries agree in those bytes.
That is a `ProjCollision` under `half`. -/

/-- The 32-byte context that the verifier samples from a transcript in state `t`. -/
def contextOf (O : blake3.Tables) (t : Transcript) : Vector UInt8 32 :=
  ((t.sample 32).runTables O).1

/-- The first 32 bytes of a block. -/
def half (b : Block) : Vector UInt8 32 := Vector.ofFn fun i : Fin 32 => b[i.val]

/-- The last 32 bytes of a block. -/
def rest (b : Block) : Vector UInt8 32 := Vector.ofFn fun i : Fin 32 => b[i.val + 32]

/-- The first half of `c ++ d` is `c`. -/
theorem half_append (c d : Vector UInt8 32) : half (c ++ d) = c := by
  refine Vector.ext fun i hi => ?_
  simp only [half, Vector.getElem_ofFn]
  exact Vector.getElem_append_left hi

/-- A block is its two halves. -/
theorem half_append_rest (b : Block) : half b ++ rest b = b := by
  refine Vector.ext fun i hi => ?_
  by_cases h : i < 32
  · rw [Vector.getElem_append_left h]; simp [half]
  · rw [Vector.getElem_append_right hi (not_lt.mp h)]
    simp only [rest, Vector.getElem_ofFn]
    congr 1
    omega

/-- The context is the first half of the answer to the sample query. -/
theorem contextOf_eq_half (O : blake3.Tables) (t : Transcript) :
    contextOf O t = half (O .transcript (t.sampleQuery 32)) := rfl

/-- **Chaining is binding, collision derived.** Two different valid states of a transcript that
give the same context compute a collision of the transcript oracle under `half`, between the two
queries that sample the contexts. -/
def collisionOfContexts {O : blake3.Tables} {t t' : Transcript} (ht : t.Valid) (ht' : t'.Valid)
    (hne : t ≠ t') (h : contextOf O t = contextOf O t') :
    ProjCollision O .transcript half
      [⟨.transcript, t.sampleQuery 32⟩, ⟨.transcript, t'.sampleQuery 32⟩] where
  x := t.sampleQuery 32
  y := t'.sampleQuery 32
  ne hq := hne (sampleQuery_inj ht ht' (by norm_num) (by norm_num) hq).1
  eq := (contextOf_eq_half O t).symm.trans (h.trans (contextOf_eq_half O t'))
  mem_x := List.mem_cons_self
  mem_y := List.mem_cons_of_mem _ List.mem_cons_self

/-- Every fibre of `half` has exactly `2^256` blocks: the second half is free. -/
theorem ncard_half_fibre (c : Vector UInt8 32) : {b : Block | half b = c}.ncard = 2 ^ 256 := by
  have himg : {b : Block | half b = c} = Set.range fun d : Vector UInt8 32 => c ++ d := by
    ext b
    constructor
    · intro hb
      exact ⟨rest b, by simp only; rw [← hb, half_append_rest]⟩
    · rintro ⟨d, rfl⟩
      exact half_append c d
  rw [himg, Set.ncard_range_of_injective fun d d' h => (Vector.append_right_inj c).mp h,
    Nat.card_eq_fintype_card, CompPoly.Bytes.card_vector_uint8]
  norm_num

/-- The game for breaking a chain. The adversary outputs two states of a transcript, and the game
samples the context of each. The result is `true` if the states are valid and different and the
contexts are equal. -/
def chainGame (A : Blake3Comp (Transcript × Transcript)) : Blake3Comp Bool := do
  let (t, t') ← A
  let (context, _) ← t.sample 32
  let (context', _) ← t'.sample 32
  return decide (t.Valid ∧ t'.Valid ∧ t ≠ t' ∧ context = context')

/-- The game is won exactly when the two states are valid and different and give the same
context. -/
theorem runTables_chainGame (O : blake3.Tables) (A : Blake3Comp (Transcript × Transcript)) :
    (chainGame A).runTables O = true ↔
      (A.runTables O).1.Valid ∧ (A.runTables O).2.Valid ∧ (A.runTables O).1 ≠ (A.runTables O).2 ∧
        contextOf O (A.runTables O).1 = contextOf O (A.runTables O).2 := by
  simp [chainGame, contextOf]

/-- The game makes the adversary's queries, then the two that sample the contexts. -/
theorem queries_chainGame (O : blake3.Tables) (A : Blake3Comp (Transcript × Transcript)) :
    (chainGame A).queries O = A.queries O ++
      [⟨.transcript, (A.runTables O).1.sampleQuery 32⟩,
        ⟨.transcript, (A.runTables O).2.sampleQuery 32⟩] := by
  simp [chainGame, queries_sample]

/-- **The cost of breaking a chain.** An adversary outputs two different valid states of a
transcript that give the same 32-byte context with probability at most `C(q, 2) / 2^256`. The
budget `q` counts the two queries that sample the contexts as well as its own. -/
theorem chain_prob_le {A : Blake3Comp (Transcript × Transcript)} {q : Blake3Oracle → ℕ}
    (hq : (chainGame A).QueryBound q) :
    ((chainGame A).runRandom []).toOuterMeasure {y | y.1 = true} ≤
      (q .transcript).choose 2 / 2 ^ 256 := by
  have hcard : (Fintype.card (blake3.range .transcript) : ℝ≥0∞) = 2 ^ 256 * 2 ^ 256 := by
    change ((Fintype.card Block : ℕ) : ℝ≥0∞) = 2 ^ 256 * 2 ^ 256
    rw [card_vector_uint8]; norm_num
  refine (event_prob_le_of_projCollision hq .transcript half (m := 2 ^ 256)
    (fun c => (ncard_half_fibre c).le) (E := {true}) fun O hwin => ?_).trans_eq ?_
  · obtain ⟨hv, hv', hne, hctx⟩ := (runTables_chainGame O A).mp hwin
    refine ⟨(collisionOfContexts hv hv' hne hctx).mono ?_⟩
    rw [queries_chainGame]
    exact List.subset_append_right _ _
  · rw [hcard, Nat.cast_pow, Nat.cast_ofNat,
      ENNReal.mul_div_mul_right _ _ (by positivity) (by simp)]

end Transcript

end PQZcash.Hinoki
