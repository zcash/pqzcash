module

public import PQZcash.Hinoki.ZK.CoinHits
public import PQZcash.Hinoki.ZK.RustDecoder

@[expose] public section

/-!
# The leaf bound for the decoder and the code of the Rust

`roundsProver_leaf_expect_prob_le` (`CoinHits.lean`) takes three hypotheses about the opening: the
frame is read in rounds, its coins are `novelCoins β (rawOf f)` at the challenges `f`, and symbol
`j` of the code is the evaluation at a field element `pt j`. For the decoder
`RustDecoder.rustDecoder` and the code `RustDecoder.rustCode` of the endpoints, all three hold: the
frame is a `groupFrame` (`groupFrame_inRounds`), its coins are `rustFrame_coins`, and symbol `j` is
the evaluation at `bitsPoint β j` (`rustCode_ev₀`). This file states the bound with these
discharged.

## Results

* `rustCode_ev₀`: symbol `j` of `rustCode` is the evaluation at `bitsPoint β j`.
* `rustRawAt`: the field elements that the decoder of the Rust reads, for binding points `z`
  and the challenges `oc` of the opening.
* `rust_leaf_expect_prob_le`: the leaf bound averaged over the challenges and summed over the
  `2 ^ h₁` columns, for any prefix in rounds whose challenges are wide challenges of blocks.

## Hypotheses that remain

* `hunif`: the binding points and the DEEP points of the first round that the decoder reads
  from uniform challenges are uniform and independent. The binding points are `R.z` of the
  header, and the header reading is a parameter here. At the endpoints' reading `R₀.withPoints`
  it holds (`withPoints_hunif`, `LeafViewEndpoints.lean`), and `rust_withPoints_leaf_expect_prob_le`
  states the bound there without it.
* `hβ`, `hS`, `hroom`, `hn`: those of `LeafRank.leaf_rank_novel_capstone`; `LeafRank.LeafRoom`
  holds them at the six openings of `LeafRankMembers.lean`.

## What is not shown

No game and no random-oracle step here. The pads, the prover's tape and the challenges
are those of one attempt of the prover in rounds.
-/

namespace PQZcash.Hinoki.ZK.LeafView

open PQZcash.Oracle PQZcash.Fields Fold Peel Level Disclosures LayoutS Interactive CompactS
  NovelCoins GoodProb RustDecoder LeafRank Novel Recovery
open scoped ENNReal

attribute [local instance] zmodModule128

section Rust

variable {G : Geometry} {Hd : Type} {k : ℕ} [NeZero k] (β : ℕ → F128) (h₁ h₂ K₀ K₁ : ℕ)
  (hq₀ : G.queries₀ ≤ 2 ^ h₁) (hq₁ : G.queries₁ ≤ 2 ^ h₂)

/-- Symbol `j` of the encoding of a message of level 1 in the code of the Rust is the
evaluation at the field element `bitsPoint β j` of index `j`. -/
theorem rustCode_ev₀ (j : Fin (2 ^ h₁)) :
    (rustCode (Hd := Hd) (G := G) β k h₁ h₂ K₀ K₁ hq₀ hq₁).ev₀ j =
      evalPt (shiftPoint β 0 G.lanes₁ G.finalWords (bitsPoint β j)) :=
  rfl

/-- The encoding of a column of field elements determines the column: columns of different
lengths have encodings of different lengths, and one length decodes back. -/
theorem encodeList_injective :
    Function.Injective (CompPoly.ByteCodec.encodeList : List F128 → List UInt8) := by
  intro row row' h
  have hlen : row.length = row'.length := by
    have := congrArg List.length h
    rw [CompPoly.ByteCodec.length_encodeList, CompPoly.ByteCodec.length_encodeList] at this
    exact Nat.eq_of_mul_eq_mul_right (by simp) this
  have hdecode := CompPoly.ByteCodec.decodeList_encodeList row
  rw [h, hlen, CompPoly.ByteCodec.decodeList_encodeList] at hdecode
  exact (Option.some.inj hdecode).symm

/-- The field elements of an opening that the decoder of the Rust reads from the challenges
`oc`, with the binding points `z`: the coins of `rustFrame_coins`. -/
noncomputable def rustRawAt (z : Fin G.pins → F128) (oc : Fin G.groups → Fin k → Block) :
    Raw F128 G :=
  rawOf (withPins z (fieldsOf oc))
    (posOf β (loopPos h₁ G.queries₀ K₀ hq₀ (grpAt oc (G.lanes₀ + 2))))
    (posOf β (loopPos h₂ G.queries₁ K₁ hq₁ (grpAt oc (G.lanes₀ + G.lanes₁ + 4))))

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt HC : Type} {header : Stmt → HC → Hd} (R : HeaderReading Stmt HC Hd header G)
  (fq2 : Block → Fq2) (pf : Profile)
  {S : Placement G} {ι Pub : Type*} [Fintype ι] [DecidableEq ι] {Wit TV CS Ab : Type*}
  {TP : Type} {Mp : Type*} [Inhabited Mp]
  {Γ : PrefixGame F128 Stmt Wit HC Hd (Fin G.pins → F128) TP TV CS Ab Pub (ι → F128)}
  {τ : Tapes HC TP TV CS} {nh np : ℕ} {εh εv : ℝ≥0∞}
  {Pr : PrefixRounds Γ τ nh np (Fin k → Block) Mp εh εv}
  {D : DataLayout S ι} (piv : Fin G.pins → S.PadIdx) (u : ι)
  (good : Hd → (Fin G.pins → F128) → Hd × Pub × (Fin G.groups → Fin k → Block) → Bool)
  {n : ℕ}

/-- **The leaf bound for the decoder and the code of the Rust.** Fix the statement, the witness
and the prover's tape of an attempt of the prover in rounds with the frame of
`rustDecoder` and the code `rustCode`; the pads and the challenges are uniform and independent.
If the binding points and the DEEP points of the first round that the decoder reads are uniform
under the law of the challenges (`hunif`), then for every event `E` of the view and every string
`str j` that the view determines, the probability that the attempt is in `E`, the field element
`bitsPoint β j` of column `j` of the first tree is not an opened point, and `str j` is
`ByteCodec.encodeList` of that column, summed over the `2 ^ h₁` columns, is at most
`2 ^ h₁ · 2 ^ (pins + deep₀ k₀) · |F128| ^ -(2 ^ (lanes₀ - 1))`. For `h₁ ≤ n` the condition on
the point is "column `j` is not opened" (`rustRawAt_pos₀_ne_iff`, `LeafViewEndpoints.lean`). -/
theorem rust_leaf_expect_prob_le
    (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i))
    (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ)) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hroom : G.queries₀ + G.pins + G.deep₀ k₀ + 1 ≤ 2 ^ G.lanes₁ * S.cubeBlocks)
    (hn : 2 ^ G.lanes₁ * S.cubeBlocks ≤ 2 ^ n) (x : Stmt) (w : Wit) (s : TP)
    (hunif : (uniform (Fin (nh + np + G.groups) → Fin k → Block)).map (fun f =>
      hitCoins (rustRawAt β h₁ h₂ K₀ K₁ hq₀ hq₁ (R.z (Γ.header x (Pr.headerCoins (List.ofFn f))))
        (groupsOf G (nh + np) (List.ofFn f))) k₀) =
      uniform (Fin (G.pins + G.deep₀ k₀) → F128))
    (E : Rounds.View (RoundMsg (Fin G.pins → F128) Mp F128) (Fin k → Block)
      (Option (StagedView F128 G Hd Ab Pub (Fin k → Block))) → Prop)
    (str : Rounds.View (RoundMsg (Fin G.pins → F128) Mp F128) (Fin k → Block)
      (Option (StagedView F128 G Hd Ab Pub (Fin k → Block))) → Fin (2 ^ h₁) → List UInt8) :
    ∑ j : Fin (2 ^ h₁), expect (uniform (Fin (nh + np + G.groups) → Fin k → Block)) (fun f =>
      (uniform (S.PadIdx → F128)).toOuterMeasure
        {p | E ((roundsProver Γ Pr D piv u (rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁
              pf).frame good x w).view (s, p) (List.ofFn f)) ∧
          (∀ a, (rustRawAt β h₁ h₂ K₀ K₁ hq₀ hq₁
            (R.z (Γ.header x (Pr.headerCoins (List.ofFn f))))
              (groupsOf G (nh + np) (List.ofFn f))).pos₀ a ≠ bitsPoint β j) ∧
          CompPoly.ByteCodec.encodeList
              (rows₁ Γ D (rustCode (Hd := Hd) β k h₁ h₂ K₀ K₁ hq₀ hq₁) x w (s, p) j) =
            str ((roundsProver Γ Pr D piv u (rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁
              pf).frame good x w).view (s, p) (List.ofFn f)) j}) ≤
      (2 ^ h₁ : ℕ) * (2 ^ (G.pins + G.deep₀ k₀) *
        ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1)) :=
  roundsProver_leaf_expect_prob_le piv u good β hβ hS k₀ hk₀ hroom hn
    (groupFrame_inRounds _ _ _) _ (fun j => bitsPoint β j) (rustCode_ev₀ β h₁ h₂ K₀ K₁ hq₀ hq₁)
    x w s _ (fun _ => rustFrame_coins (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ pf _ _) hunif
    _ encodeList_injective E str

end Rust

end PQZcash.Hinoki.ZK.LeafView
