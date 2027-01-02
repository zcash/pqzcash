module

public import PQZcash.Hinoki.ZK.FiatShamirTrees
public import PQZcash.Hinoki.ZK.Blake2sForget

@[expose] public section

/-!
# Two commitment trees over BLAKE2s

The transcript of a protocol with two salted Merkle trees over BLAKE2s, and the bound on finding a
node of either tree (`merkleLevels_stageGuess`). `Blake2sOpen.lean` builds its format with an early
opening from these.

## The format

Both trees are `merkleLevels` over leaves `saltedLeafBytes` under the leaf oracle, of the salted
kind, of heights `h₁` and `h₂`. The transcript absorbs the first root, runs `n₁` rounds, absorbs
the second root, and runs `n₂` rounds. A round absorbs a message of the prover and samples 32
bytes (`histNext`). Every sample query holds the whole history.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

/-! ## Sample queries after a history -/

/-- The steps that rounds with the messages `ms` and the blocks `bs` add to a transcript. -/
def histOf : List (List UInt8) → List Block → List Transcript.Entry
  | a :: ms, b :: bs => .absorbed a :: .sampled b.toList :: histOf ms bs
  | _, _ => []

/-- The steps of the messages and blocks of a prover are `roundEntries`. -/
theorem histOf_msgsFrom (msg : List Block → List UInt8) (pre tail : List Block) :
    histOf (msgsFrom msg pre tail) tail = roundEntries msg pre tail := by
  induction tail generalizing pre with
  | nil => rfl
  | cons b tail ih => rw [msgsFrom, histOf, roundEntries, ih]

/-- The query that samples the block after `bs`, for a transcript that starts with the steps
`H`: after `H` it ran one round for each block of `bs` and absorbed the next message. -/
def histNext (ctx : Context) (H : List Transcript.Entry) (msg : List Block → List UInt8)
    (bs : List Block) : Context × List UInt8 :=
  (⟨ctx, H ++ (roundEntries msg [] bs ++ [.absorbed (msg bs)])⟩ : Transcript).sampleQuery 32

/-- The queries of a view of the prover after the steps `H` are the chain of `histNext`. -/
theorem viewInputs_hist (ctx : Context) (H : List Transcript.Entry)
    (msg : List Block → List UInt8) (pre tail : List Block) :
    viewInputs ctx (H ++ roundEntries msg [] pre) (msgsFrom msg pre tail) tail =
      chainInputs (histNext ctx H msg) pre tail := by
  induction tail generalizing pre with
  | nil => rfl
  | cons b tail ih =>
    rw [msgsFrom, viewInputs, chainInputs, ← ih (pre ++ [b]), roundEntries_append]
    simp [histNext, roundEntries, List.append_assoc]

/-! ## The format with two trees -/

/-- A view of a public-coin protocol with two salted Merkle commitments, over `2 ^ h₁` and
`2 ^ h₂` columns: the prover's messages and the verifier's blocks of both stages, and the opened
columns. Positions count the columns of the first tree and then of the second. -/
structure Blake2sView₂ (h₁ h₂ : ℕ) where
  /-- The prover's messages before the second commitment, one before each block. -/
  msgs₁ : List (List UInt8)
  /-- The verifier's blocks before the second commitment. -/
  coins₁ : List Block
  /-- The prover's messages after the second commitment. -/
  msgs₂ : List (List UInt8)
  /-- The verifier's blocks after the second commitment. -/
  coins₂ : List Block
  /-- The opened positions. -/
  opened : Finset (Fin (2 ^ h₁ + 2 ^ h₂))
  /-- The columns at the opened positions. -/
  rows : (j : Fin (2 ^ h₁ + 2 ^ h₂)) → j ∈ opened → List F128

/-- The opened columns of one of the two trees, by increasing position, each with its salt.
`pos` places the columns of the tree among all columns. -/
def openedRowsAt {m k : ℕ} (pos : Fin k → Fin m) (I : Finset (Fin m))
    (rows : (j : Fin m) → j ∈ I → List F128) (salts : Fin m → Option Digest) :
    List Merkle.OpenedRow :=
  (List.finRange k).filterMap fun j =>
    if hj : pos j ∈ I then (salts (pos j)).map fun s => ⟨j, rows (pos j) hj, s⟩ else none

/-- The steps of a transcript before the rounds of the second stage: the first root, the rounds
of the first stage, and the second root. -/
def stageHist (msg₁ : List Block → List UInt8) (r₁ r₂ : Digest) (b₁ : List Block) :
    List Transcript.Entry :=
  .absorbed r₁.toList :: (roundEntries msg₁ [] b₁ ++ [.absorbed r₂.toList])

/-! ## The theorem for BLAKE2s -/

section Instance

variable {h₁ h₂ : ℕ} {Ω Aux β : Type}

/-- The new inputs of the Merkle tree of BLAKE2s are hard to find: `merkleLevels_treeGuess`, as
the hypothesis `StageGuess`. -/
theorem merkleLevels_stageGuess (h : ℕ) (qL qK : Blake2sOracle → ℕ) :
    StageGuess (spec := blake2s) Blake2sOracle.merkleLeaf (merkleLevels h) qL qK
      (qK .merkleNode * nodeGuess h (qL .merkleNode)) :=
  fun L K hL hK =>
    merkleLevels_treeGuess .openingWork h (fun _ _ => []) qL qK L K hL hK

end Instance

end PQZcash.Hinoki.ZK
