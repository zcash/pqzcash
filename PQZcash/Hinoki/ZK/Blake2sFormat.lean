module

public import PQZcash.Hinoki.ZK.FiatShamirTry

@[expose] public section

/-!
# The Fiat–Shamir format of BLAKE2s

`FiatShamir.lean` and `FiatShamirTry.lean` state the compilation theorems for an abstract format
`FSFormat`. This file gives the format of the encodings of the BLAKE2s suite and proves every
hypothesis of the theorems that is about the format. So the theorems apply to the tree of
`Trees.lean` and `Blake2sMerkle.lean` and to the transcript of `Blake2sTranscript.lean`.

## The format

* Leaves: `saltedLeafBytes` under the leaf oracle, of the salted kind, with 32-byte salts. This
  is the input of `Merkle.OpenedRow.hash`.
* Tree: `merkleLevels h` over `2 ^ h` leaf digests, with the root `treeRoot`. It asks the node
  oracle at the inputs of `Merkle.Parent.hash`.
* Challenges: a `Transcript` in a context `ctx` absorbs the root, and then in each round absorbs
  the prover's message and samples 32 bytes, one block. The query of a round is
  `Transcript.sampleQuery` (`blake2sNext`), its answer is the sampled block, and the block goes
  into the history. A sample is one call here; `Transcript.sample` makes the three calls of
  the squeeze of the Rust.
* Proof: the root, the messages, and a `Merkle.Opening` with the opened columns, their salts and
  the digests `paths`.

`blake2sProver` is the prover of this format for a message function `msg` and committed columns.

## What is proved

* `blake2sNext_root_injective` and `blake2sNext_block_injective`: a query determines the root, and
  the block before it. Both follow from `Transcript.sampleQuery_inj`. With
  `merkleLevels_root_guess_le` they give the hypothesis `InputGuess` for every round.

## What is not proved

* `Merkle.Opening.verify` accepts the published opening only if `paths` gives the digests that
  the climb needs. `paths` is a parameter here, and no theorem of this file says that a given
  `paths` is correct. The statement about the cache covers the leaf hashes of
  `Merkle.Opening.verify` one column at a time, not its run as a whole.
* The format has one commitment, one context, and 32-byte samples in every round. Hinoki's
  transcripts also sample fewer bytes, check proofs of work, and use several contexts.
* A sample of this format is the labelled digest of the transcript: one query. The Rust hashes
  that digest to the root of a stream, and the root to the blocks of the sample
  (`suite::expand`). The layouts with searches have the three calls (`WorkChains.lean`,
  `WStep.coin 2`), and the endpoints for Recovery are stated over them.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

/-! ## The chain of a transcript -/

/-- The inputs of a chain are distinct, if `next` of two lists of different lengths differ. -/
theorem nodup_chainInputs {T B : Type*} {next : List B → T}
    (hlen : ∀ a b, next a = next b → a.length = b.length) :
    ∀ pre tail : List B, (chainInputs next pre tail).Nodup
  | _, [] => List.nodup_nil
  | pre, b :: tail => by
    rw [chainInputs, List.nodup_cons]
    refine ⟨fun hmem => ?_, nodup_chainInputs hlen _ tail⟩
    obtain ⟨i, -, hi⟩ := mem_chainInputs hmem
    have h := hlen _ _ hi
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_take] at h
    omega

/-- The steps that the rounds for the blocks `tail` add to a transcript, after the blocks `pre`:
each round absorbs the prover's message `msg` of the blocks before it and samples one block. -/
def roundEntries (msg : List Block → List UInt8) : List Block → List Block → List Transcript.Entry
  | _, [] => []
  | pre, b :: tail =>
    .absorbed (msg pre) :: .sampled b.toList :: roundEntries msg (pre ++ [b]) tail

/-- The steps of two runs of rounds, one after the other. -/
theorem roundEntries_append (msg : List Block → List UInt8) (pre t₁ t₂ : List Block) :
    roundEntries msg pre (t₁ ++ t₂) =
      roundEntries msg pre t₁ ++ roundEntries msg (pre ++ t₁) t₂ := by
  induction t₁ generalizing pre with
  | nil => simp [roundEntries]
  | cons b t ih => simp [roundEntries, ih, List.append_assoc]

/-- Each round adds two steps. -/
theorem length_roundEntries (msg : List Block → List UInt8) (pre tail : List Block) :
    (roundEntries msg pre tail).length = 2 * tail.length := by
  induction tail generalizing pre with
  | nil => rfl
  | cons b t ih =>
    rw [roundEntries, List.length_cons, List.length_cons, ih, List.length_cons]
    omega

/-- The transcript of the prover before it samples the block after `bs`: it has absorbed the root,
run one round for each block of `bs`, and absorbed its next message. -/
def blake2sTranscript (ctx : Context) (msg : List Block → List UInt8) (r : Digest)
    (bs : List Block) : Transcript :=
  ⟨ctx, .absorbed r.toList :: (roundEntries msg [] bs ++ [.absorbed (msg bs)])⟩

/-- The query that samples the block after `bs`: `sampleQuery` for 32 bytes, the first of the
calls of `Transcript.sample`. In this format its answer is the block. -/
def blake2sNext (ctx : Context) (msg : List Block → List UInt8) (r : Digest) (bs : List Block) :
    Context × List UInt8 :=
  (blake2sTranscript ctx msg r bs).sampleQuery 32

/-- The transcript is valid if every message is shorter than `2 ^ 64` bytes. -/
theorem blake2sTranscript_valid (ctx : Context) {msg : List Block → List UInt8}
    (hmsg : ∀ bs, (msg bs).length < 2 ^ 64) (r : Digest) (bs : List Block) :
    (blake2sTranscript ctx msg r bs).Valid := by
  have hround : ∀ pre tail : List Block, ∀ e ∈ roundEntries msg pre tail,
      e.payload.length < 2 ^ 64 := by
    intro pre tail
    induction tail generalizing pre with
    | nil => simp [roundEntries]
    | cons b t ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hmsg pre
      rcases List.mem_cons.mp he with rfl | he
      · simp [Transcript.Entry.payload]
      · exact ih _ e he
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · simp [Transcript.Entry.payload]
  rcases List.mem_append.mp he with he | he
  · exact hround _ _ e he
  · obtain rfl := List.mem_singleton.mp he
    exact hmsg bs

/-- **The first query determines the root.** By `Transcript.sampleQuery_inj`, through
`sampleQuery_root_injective`. -/
theorem blake2sNext_root_injective (ctx : Context) {msg : List Block → List UInt8}
    (hmsg : ∀ bs, (msg bs).length < 2 ^ 64) (bs : List Block) :
    Function.Injective fun r => blake2sNext ctx msg r bs :=
  sampleQuery_root_injective (fun r => blake2sTranscript ctx msg r bs) 32 0 (by norm_num)
    (fun r => blake2sTranscript_valid ctx hmsg r bs) fun _ => rfl

/-- **A later query determines the block before it.** The transcript holds all 32 bytes of each
sampled block, and `Transcript.sampleQuery_inj` gives the transcript back. -/
theorem blake2sNext_block_injective (ctx : Context) {msg : List Block → List UInt8}
    (hmsg : ∀ bs, (msg bs).length < 2 ^ 64) (r : Digest) (bs : List Block) :
    Function.Injective fun b => blake2sNext ctx msg r (bs ++ [b]) := by
  intro b b' hbb
  obtain ⟨ht, -⟩ := Transcript.sampleQuery_inj (blake2sTranscript_valid ctx hmsg r _)
    (blake2sTranscript_valid ctx hmsg r _) (by norm_num) (by norm_num) hbb
  have hh := congrArg Transcript.history ht
  simp only [blake2sTranscript, roundEntries_append, roundEntries, List.nil_append,
    List.cons.injEq, true_and, List.append_assoc, List.append_cancel_left_eq, List.cons_append,
    Transcript.Entry.sampled.injEq] at hh
  exact Vector.toList_inj.mp hh.1

/-- Two queries of one chain that are equal come after the same number of blocks. -/
theorem blake2sNext_length (ctx : Context) {msg : List Block → List UInt8}
    (hmsg : ∀ bs, (msg bs).length < 2 ^ 64) (r : Digest) (a b : List Block)
    (h : blake2sNext ctx msg r a = blake2sNext ctx msg r b) : a.length = b.length := by
  obtain ⟨ht, -⟩ := Transcript.sampleQuery_inj (blake2sTranscript_valid ctx hmsg r _)
    (blake2sTranscript_valid ctx hmsg r _) (by norm_num) (by norm_num) h
  have hh := congrArg (fun t => t.history.length) ht
  simp only [blake2sTranscript, List.length_cons, List.length_append, length_roundEntries,
    List.length_nil] at hh
  omega

/-! ## The format -/

/-- A view of a public-coin protocol with one salted Merkle commitment over `2 ^ h` columns:
the prover's messages, the verifier's blocks, and the opened columns. -/
structure Blake2sView (h : ℕ) where
  /-- The prover's messages, one before each block. -/
  msgs : List (List UInt8)
  /-- The verifier's coins: one 32-byte block for each round. -/
  coins : List Block
  /-- The opened positions. -/
  opened : Finset (Fin (2 ^ h))
  /-- The columns at the opened positions. -/
  rows : (j : Fin (2 ^ h)) → j ∈ opened → List F128

/-- A published proof: the root, the messages, and the opening of the commitment. -/
structure Blake2sProof where
  /-- The root of the Merkle tree. -/
  root : Digest
  /-- The prover's messages. -/
  msgs : List (List UInt8)
  /-- The opened columns with their salts, and the digests of the paths. -/
  opening : Merkle.Opening

/-- The queries that derive the blocks of a view, first round first. `hist` is the history of the
transcript so far. Each round absorbs a message, asks `sampleQuery` for 32 bytes, and records the
block. -/
def viewInputs (ctx : Context) :
    List Transcript.Entry → List (List UInt8) → List Block → List (Context × List UInt8)
  | hist, a :: ms, b :: bs =>
    (⟨ctx, hist ++ [.absorbed a]⟩ : Transcript).sampleQuery 32 ::
      viewInputs ctx (hist ++ [.absorbed a, .sampled b.toList]) ms bs
  | _, _, _ => []

/-- The opened columns of a proof, by increasing position, each with its salt. -/
def openedRows {h : ℕ} (I : Finset (Fin (2 ^ h))) (rows : (j : Fin (2 ^ h)) → j ∈ I → List F128)
    (salts : Fin (2 ^ h) → Option Digest) : List Merkle.OpenedRow :=
  (List.finRange (2 ^ h)).filterMap fun j =>
    if hj : j ∈ I then (salts j).map fun s => ⟨j, rows j hj, s⟩ else none

/-- **The format of BLAKE2s.** Leaves are `saltedLeafBytes` under the leaf oracle, of the salted
kind, as `Merkle.OpenedRow.hash` asks them. The tree is `merkleLevels` with the root `treeRoot`. The
challenges are 32-byte samples of a `Transcript` in the context `ctx` that absorbs the root first.
`paths` gives the digests of an opening, and may be any function of the tree and the positions. -/
def blake2sFormat (ctx : Context) (h : ℕ)
    (paths : List (List Digest) → Finset (Fin (2 ^ h)) → List Digest) :
    FSFormat blake2s .transcript .merkleLeaf Digest (List F128) (Blake2sView h)
      (List (List Digest)) Digest Blake2sProof (2 ^ h) where
  enc := saltedLeafBytes
  tree := merkleLevels h
  root := treeRoot
  inputs r v := viewInputs ctx [.absorbed r.toList] v.msgs v.coins
  coins v := v.coins
  opened v := v.opened
  openedRow v := v.rows
  publish tr v salts :=
    ⟨treeRoot tr, v.msgs, ⟨openedRows v.opened v.rows salts, paths tr v.opened⟩⟩

/-- The prover's messages for the blocks `tail`, after the blocks `pre`. -/
def msgsFrom (msg : List Block → List UInt8) : List Block → List Block → List (List UInt8)
  | _, [] => []
  | pre, b :: tail => msg pre :: msgsFrom msg (pre ++ [b]) tail

/-- The queries of a view of the prover are the chain of `blake2sNext`. -/
theorem viewInputs_msgsFrom (ctx : Context) (msg : List Block → List UInt8) (r : Digest)
    (pre tail : List Block) :
    viewInputs ctx (.absorbed r.toList :: roundEntries msg [] pre) (msgsFrom msg pre tail) tail =
      chainInputs (blake2sNext ctx msg r) pre tail := by
  induction tail generalizing pre with
  | nil => rfl
  | cons b tail ih =>
    rw [msgsFrom, viewInputs, chainInputs, ← ih (pre ++ [b]), roundEntries_append]
    rfl

/-- **A prover in the format of BLAKE2s.** `Ω` is its private state. `rows` are the committed
columns, `msg ω bs` is its message after the blocks `bs`, and `opened ω bs` are the positions that a
run with the blocks `bs` opens. -/
def blake2sProver (ctx : Context) (h : ℕ)
    (paths : List (List Digest) → Finset (Fin (2 ^ h)) → List Digest) {Ω : Type}
    (rows : Ω → Fin (2 ^ h) → List F128) (msg : Ω → List Block → List UInt8)
    (opened : Ω → List Block → Finset (Fin (2 ^ h))) :
    FSProver (blake2sFormat ctx h paths) Ω where
  rows := rows
  next ω r bs := blake2sNext ctx (msg ω) r bs
  view ω bs := ⟨msgsFrom (msg ω) [] bs, bs, opened ω bs, fun j _ => rows ω j⟩
  coins_view _ _ := rfl
  inputs_view ω r bs := viewInputs_msgsFrom ctx (msg ω) r [] bs
  openedRow_view _ _ _ _ := rfl

/-- The number of 32-byte blocks. -/
theorem card_block : (Fintype.card Block : ℝ≥0∞) = 2 ^ 256 := card_digest

end PQZcash.Hinoki.ZK
