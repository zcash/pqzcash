module

public import PQZcash.Hinoki.ZK.FiatShamirOpenRoot
public import PQZcash.Hinoki.ZK.Blake2sTrees

@[expose] public section

/-!
# The format of BLAKE2s with two trees and an early opening

`Blake2sTrees.lean` has the format of BLAKE2s with two salted Merkle trees that are both opened
after the last round. This file has the format in which the first tree is opened before the last
rounds and the opening is absorbed into the transcript, as Hinoki does
(`pcs/beep/mod.rs:909-924`, then `:953-954`).

## The absorbed opening

`openingEntries` are the steps that the opening adds to the transcript, in the order of the
Rust: every field element of every opened column as one message of 16 bytes (`fields`,
`pcs/beep/mod.rs:602-606`, with `absorb_fields`, `transcript/mod.rs:44-65`), then every sibling
digest as one message (`hashes`, `pcs/beep/mod.rs:655-661`), then the salt of every opened column
as one message. The columns are by increasing position.

## Results

* `blake2sFormat₃`, `blake2sProver₃`: the format and a prover in it. The inputs of the third
  stage are sample queries of a transcript that holds both roots, the rounds of the first two
  stages and `openingEntries`.

## The bound

`blake2sOpenBound` adds these terms up in closed form. The rounds are those of three stages. An
attempt adds up to `2 * m` leaf entries to the cache, for `m` columns of the two trees, and not `m`:
the leaves of an attempt that failed after the first opening stay. The hiding of the leaves has the
term `C(c, 2) * m ^ 2 / 2 ^ 256` of `LeavesOpen.lean`, and a discarded attempt has the term
`(m * kL + C(m, 2)) / 2 ^ 256` for its salted columns.

## What is not covered

* A round absorbs one message and samples one block of 32 bytes, in one context. The Rust samples 16
  bytes for each field element with no message between two samples (`transcript/mod.rs:67-83`),
  draws the positions by rejection (`pcs/beep/mod.rs: 687-693`) and uses five contexts.
* The searches of the proofs of work are not in `blake2sProver₃`: its chains ask sample queries
  only. `OpenRules` lets a chain stop early, which covers the abort and a stop at a public
  test.
* The last opening is published and not absorbed. In the Rust it is absorbed, and nothing is
  sampled after it in the opening proof (`pcs/beep/mod.rs:937`).
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

/-- The steps that an absorbed opening adds to a transcript: each field element of each opened
column, then each sibling digest, then the salt of each opened column. Each is one absorbed
message. -/
def openingEntries (o : Merkle.Opening) : List Transcript.Entry :=
  (o.rows.flatMap fun r => r.row.map fun f => .absorbed (ByteCodec.encodeList [f])) ++
    (o.siblings.map fun d => .absorbed d.toList) ++ o.rows.map fun r => .absorbed r.salt.toList

/-- A view of a public-coin protocol with two salted Merkle commitments in which the first tree
is opened before the last rounds. It extends `Blake2sView₂` by the positions and columns of the
first opening and by the messages and blocks after it. `opened` and `rows` are those of the last
opening. -/
structure Blake2sView₃ (h₁ h₂ : ℕ) extends Blake2sView₂ h₁ h₂ where
  /-- The positions of the first opening. -/
  opened₁ : Finset (Fin (2 ^ h₁ + 2 ^ h₂))
  /-- The columns at the positions of the first opening. -/
  rows₁ : (j : Fin (2 ^ h₁ + 2 ^ h₂)) → j ∈ opened₁ → List F128
  /-- The prover's messages after the first opening. -/
  msgs₃ : List (List UInt8)
  /-- The verifier's blocks after the first opening. -/
  coins₃ : List Block

/-- A published proof with two commitments and an early opening, in the order of the wire. -/
structure Blake2sProof₃ where
  /-- The root of the first tree. -/
  root₁ : Digest
  /-- The prover's messages before the second commitment. -/
  msgs₁ : List (List UInt8)
  /-- The root of the second tree. -/
  root₂ : Digest
  /-- The prover's messages before the first opening. -/
  msgs₂ : List (List UInt8)
  /-- The first opening: columns of the first tree with their salts, and the digests of the
  paths. -/
  opening₁ : Merkle.Opening
  /-- The prover's messages after the first opening. -/
  msgs₃ : List (List UInt8)
  /-- The last opening. -/
  opening₂ : Merkle.Opening

/-- The first opening of a view: the columns of the first tree at the positions `I`, with the
salts `σ`, and the digests of the paths. -/
def firstOpening {h₁ h₂ : ℕ}
    (paths₁ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
    (t₁ : List (List Digest)) (I : Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
    (rows : (j : Fin (2 ^ h₁ + 2 ^ h₂)) → j ∈ I → List F128)
    (σ : Fin (2 ^ h₁ + 2 ^ h₂) → Option Digest) : Merkle.Opening :=
  ⟨openedRowsAt (Fin.castAdd (2 ^ h₂)) I rows σ, paths₁ t₁ I⟩

/-- **The format of BLAKE2s with two trees and an early opening.** Both trees are `merkleLevels`
over `saltedLeafBytes`. The transcript of the third stage holds the steps of the first two stages
and then `openingEntries` of the first opening. The published proof has both openings. -/
def blake2sFormat₃ (ctx : Context) (h₁ h₂ : ℕ)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest) :
    FSFormat₃ blake2s .transcript .merkleLeaf Digest (List F128) (Blake2sView₃ h₁ h₂)
      (List (List Digest)) (List (List Digest)) Digest Digest Blake2sProof₃ (2 ^ h₁) (2 ^ h₂)
    where
  enc := saltedLeafBytes
  tree₁ := merkleLevels h₁
  tree₂ := merkleLevels h₂
  root₁ := treeRoot
  root₂ := treeRoot
  inputs₁ r₁ v := viewInputs ctx [.absorbed r₁.toList] v.msgs₁ v.coins₁
  inputs₂ r₁ r₂ v :=
    viewInputs ctx (.absorbed r₁.toList :: (histOf v.msgs₁ v.coins₁ ++ [.absorbed r₂.toList]))
      v.msgs₂ v.coins₂
  coins₁ v := v.coins₁
  coins₂ v := v.coins₂
  opened v := v.opened
  openedRow v := v.rows
  publish t₁ t₂ v salts :=
    ⟨treeRoot t₁, v.msgs₁, treeRoot t₂, v.msgs₂, firstOpening paths₁ t₁ v.opened₁ v.rows₁ salts,
      v.msgs₃,
      ⟨openedRowsAt (Fin.natAdd (2 ^ h₁)) v.opened v.rows salts, paths₂ t₂ v.opened⟩⟩
  opened₁ v := v.opened₁
  openedRow₁ v := v.rows₁
  inputs₃ t₁ t₂ σ v :=
    viewInputs ctx
      (.absorbed (treeRoot t₁).toList ::
        (histOf v.msgs₁ v.coins₁ ++ [.absorbed (treeRoot t₂).toList]) ++
          histOf v.msgs₂ v.coins₂ ++
            openingEntries (firstOpening paths₁ t₁ v.opened₁ v.rows₁ σ))
      v.msgs₃ v.coins₃
  coins₃ v := v.coins₃

/-- The steps of a transcript before the rounds of the third stage: the steps before the second
stage, the rounds of the second stage, and the absorbed first opening. -/
def openHist (msg₁ msg₂ : List Block → List UInt8) (r₁ r₂ : Digest) (b₁ b₂ : List Block)
    (o : Merkle.Opening) : List Transcript.Entry :=
  stageHist msg₁ r₁ r₂ b₁ ++ roundEntries msg₂ [] b₂ ++ openingEntries o

/-- **A prover with two trees and an early opening in the format of BLAKE2s.** `Ω` is its
private state. `rows₁` are the columns of the first tree, and `rows₂ ω b₁` the columns of the second
after the blocks `b₁`. `msg₁`, `msg₂` and `msg₃` are its messages in the three stages.
`opened₁ ω b₁ b₂` are the positions of the first opening, and `opened ω b₁ b₂ b₃` those of the
last. -/
def blake2sProver₃ (ctx : Context) (h₁ h₂ : ℕ)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
    {Ω : Type} (rows₁ : Ω → Fin (2 ^ h₁) → List F128)
    (rows₂ : Ω → List Block → Fin (2 ^ h₂) → List F128) (msg₁ : Ω → List Block → List UInt8)
    (msg₂ : Ω → List Block → List Block → List UInt8)
    (msg₃ : Ω → List Block → List Block → List Block → List UInt8)
    (opened₁ : Ω → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
    (opened : Ω → List Block → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂))) :
    FSProver₃ (blake2sFormat₃ ctx h₁ h₂ paths₁ paths₂) Ω where
  rows₁ := rows₁
  rows₂ := rows₂
  next₁ ω r₁ (bs : List Block) := histNext ctx [.absorbed r₁.toList] (msg₁ ω) bs
  next₂ ω r₁ r₂ (b₁ bs : List Block) :=
    histNext ctx (stageHist (msg₁ ω) r₁ r₂ b₁) (msg₂ ω b₁) bs
  next₃ ω t₁ t₂ σ (b₁ b₂ bs : List Block) :=
    histNext ctx
      (openHist (msg₁ ω) (msg₂ ω b₁) (treeRoot t₁) (treeRoot t₂) b₁ b₂
        (firstOpening paths₁ t₁ (opened₁ ω b₁ b₂)
          (fun j _ => Fin.append (rows₁ ω) (rows₂ ω b₁) j) σ))
      (msg₃ ω b₁ b₂) bs
  view ω (b₁ b₂ b₃ : List Block) :=
    { msgs₁ := msgsFrom (msg₁ ω) [] b₁
      coins₁ := b₁
      msgs₂ := msgsFrom (msg₂ ω b₁) [] b₂
      coins₂ := b₂
      opened := opened ω b₁ b₂ b₃
      rows := fun j _ => Fin.append (rows₁ ω) (rows₂ ω b₁) j
      opened₁ := opened₁ ω b₁ b₂
      rows₁ := fun j _ => Fin.append (rows₁ ω) (rows₂ ω b₁) j
      msgs₃ := msgsFrom (msg₃ ω b₁ b₂) [] b₃
      coins₃ := b₃ }
  coins₁_view _ _ _ _ := rfl
  coins₂_view _ _ _ _ := rfl
  coins₃_view _ _ _ _ := rfl
  inputs₁_view ω r₁ (b₁ _ _ : List Block) :=
    viewInputs_hist ctx [.absorbed r₁.toList] (msg₁ ω) [] b₁
  inputs₂_view ω r₁ r₂ (b₁ b₂ _ : List Block) := by
    have h := viewInputs_hist ctx (stageHist (msg₁ ω) r₁ r₂ b₁) (msg₂ ω b₁) [] b₂
    rw [show roundEntries (msg₂ ω b₁) [] [] = [] from rfl, List.append_nil] at h
    refine Eq.trans ?_ h
    change viewInputs ctx (.absorbed r₁.toList ::
      (histOf (msgsFrom (msg₁ ω) [] b₁) b₁ ++ [.absorbed r₂.toList])) _ _ = _
    rw [histOf_msgsFrom]
    rfl
  inputs₃_view ω t₁ t₂ σ (b₁ b₂ b₃ : List Block) := by
    have h := viewInputs_hist ctx
      (openHist (msg₁ ω) (msg₂ ω b₁) (treeRoot t₁) (treeRoot t₂) b₁ b₂
        (firstOpening paths₁ t₁ (opened₁ ω b₁ b₂)
          (fun j _ => Fin.append (rows₁ ω) (rows₂ ω b₁) j) σ)) (msg₃ ω b₁ b₂) [] b₃
    rw [show roundEntries (msg₃ ω b₁ b₂) [] [] = [] from rfl, List.append_nil] at h
    refine Eq.trans ?_ h
    change viewInputs ctx (.absorbed (treeRoot t₁).toList ::
      (histOf (msgsFrom (msg₁ ω) [] b₁) b₁ ++ [.absorbed (treeRoot t₂).toList]) ++
        histOf (msgsFrom (msg₂ ω b₁) [] b₂) b₂ ++ openingEntries _) _ _ = _
    rw [histOf_msgsFrom, histOf_msgsFrom]
    rfl
  opened₁_view _ _ _ _ := rfl
  openedRow₁_view _ _ _ _ _ _ := rfl
  openedRow_view _ _ _ _ _ _ := rfl

section Instance

variable {h₁ h₂ : ℕ} {Ω Aux β : Type}

/-- The steps of an absorbed opening have short payloads. -/
theorem openingEntries_valid (o : Merkle.Opening) :
    ∀ e ∈ openingEntries o, e.payload.length < 2 ^ 64 := by
  intro e he
  rw [openingEntries, List.mem_append, List.mem_append] at he
  rcases he with (he | he) | he
  · obtain ⟨r, -, he⟩ := List.mem_flatMap.mp he
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp he
    change (ByteCodec.encodeList [f]).length < 2 ^ 64
    rw [ByteCodec.length_encodeList, show ByteCodec.width F128 = 16 from rfl]
    norm_num
  · obtain ⟨d, -, rfl⟩ := List.mem_map.mp he
    simp [Transcript.Entry.payload]
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp he
    simp [Transcript.Entry.payload]

/-- What one attempt in the format of BLAKE2s adds to the cache at most: the nodes of both
trees, the rounds of the three stages, and the leaves of the two openings. -/
abbrev blake2sOpenFoot (h₁ h₂ N₁ N₂ N₃ : ℕ) : Blake2sOracle → ℕ :=
  fsFootprint₃ (Function.update (fun _ => 0) Blake2sOracle.merkleNode (2 ^ h₁ - 1))
    (Function.update (fun _ => 0) Blake2sOracle.merkleNode (2 ^ h₂ - 1)) Blake2sOracle.transcript
    Blake2sOracle.merkleLeaf (2 ^ h₁) (2 ^ h₂) N₁ N₂ N₃

/-- An attempt adds at most `2 ^ h₁ - 1 + (2 ^ h₂ - 1)` entries of the node oracle. -/
theorem blake2sOpenFoot_node (h₁ h₂ N₁ N₂ N₃ : ℕ) :
    blake2sOpenFoot h₁ h₂ N₁ N₂ N₃ .merkleNode = (2 ^ h₁ - 1) + (2 ^ h₂ - 1) := by
  simp [fsFootprint₃]

/-- An attempt adds at most `N₁ + N₂ + N₃` entries of the transcript oracle. -/
theorem blake2sOpenFoot_transcript (h₁ h₂ N₁ N₂ N₃ : ℕ) :
    blake2sOpenFoot h₁ h₂ N₁ N₂ N₃ .transcript = N₁ + N₂ + N₃ := by
  simp [fsFootprint₃]

/-- An attempt adds at most `2 * (2 ^ h₁ + 2 ^ h₂)` entries of the leaf oracle. -/
theorem blake2sOpenFoot_leaf (h₁ h₂ N₁ N₂ N₃ : ℕ) :
    blake2sOpenFoot h₁ h₂ N₁ N₂ N₃ .merkleLeaf = 2 * (2 ^ h₁ + 2 ^ h₂) := by
  simp [fsFootprint₃]

/-- The error of the retry theorem with an early opening over BLAKE2s, in closed form. `h₁` and
`h₂` are the heights of the trees, `N₁`, `N₂`, `N₃` the numbers of rounds of the three stages,
`c` the cap on the attempts, and `q₁`, `q₃` the budgets of the observer before and after the
proof. `qB` is the budget of the cache before the last attempt and `qK` the budget of all
queries outside one attempt, with `blake2sOpenFoot` for one attempt. `prog q` bounds a failure
to program on a cache within `q`: a transcript entry holds the first root, or a salted column of
an opening is in the cache or occurs twice. `junk` bounds the chance that a query outside a
discarded attempt finds one of its entries: a node of a tree, a transcript input, or a salted
column of the first opening. The first term over `2 ^ 256` is the hiding of the leaves. -/
noncomputable def blake2sOpenBound (h₁ h₂ N₁ N₂ N₃ c : ℕ) (q₁ q₃ : Blake2sOracle → ℕ)
    (εint : ℝ≥0∞) : ℝ≥0∞ :=
  let m := 2 ^ h₁ + 2 ^ h₂
  let qB : Blake2sOracle → ℕ := fun j => q₁ j + (c - 1) * blake2sOpenFoot h₁ h₂ N₁ N₂ N₃ j
  let qK : Blake2sOracle → ℕ := fun j => q₁ j + blake2sOpenFoot h₁ h₂ N₁ N₂ N₃ j + q₃ j
  let prog : (Blake2sOracle → ℕ) → ℝ≥0∞ := fun q =>
    (q .transcript : ℝ≥0∞) * rootGuess h₁ (q .merkleNode) +
      ((m * q .merkleLeaf + m.choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 256
  let junk := (qK .merkleNode : ℝ≥0∞) * nodeGuess h₁ (qB .merkleNode) +
    (qK .transcript : ℝ≥0∞) * rootGuess h₁ (qB .merkleNode) +
    ((qK .merkleNode : ℝ≥0∞) * nodeGuess h₂ (qB .merkleNode + (2 ^ h₁ - 1)) +
      ((m * qK .merkleLeaf + m.choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 256)
  c * εint +
    ((((c * m * (q₁ .merkleLeaf + q₃ .merkleLeaf) + (c * m).choose 2 +
        c.choose 2 * (m * m) : ℕ) : ℝ≥0∞) / 2 ^ 256 + c * prog qB) +
      (c * prog qB + c * prog q₁ + c * junk))

end Instance

end PQZcash.Hinoki.ZK
