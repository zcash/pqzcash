module

public import PQZcash.Hinoki.ZK.LeafViewRust
public import PQZcash.Hinoki.ZK.HeaderSampled
public import PQZcash.Hinoki.ZK.RecoveryRom
public import PQZcash.Hinoki.ZK.LeafRankMembers

@[expose] public section

/-!
# The leaf bound at the endpoints' reading

`rust_leaf_expect_prob_le` (`LeafViewRust.lean`) is generic in the prefix game, its rounds and the
header reading, and takes the hypothesis `hunif`: the binding points and the DEEP points of the
first round that the decoder of the Rust reads are uniform and independent under the law of the
challenges. This file states the bound at the arguments of the endpoints of
`KeyOpeningRomPlain.lean`: the header reading `R₀.withPoints` (`HeaderSampled.lean`), the prefix
game `game M (replay P …) (schedule p)` with the rounds `Decoder.rounds` of the decoder
`rustDecoder R₀.withPoints`, the frame of that decoder, the code `rustCode`, the public check
`Decoder.good`, the blinding index `blindSq`, and the prover in rounds of `Recovery.romLayout`.
There `hunif` is proved, not assumed.

## Why `hunif` holds at `R₀.withPoints`

Binding point `i` is `f128OfBlock` of block `0` of header challenge `R₀.nh + i`
(`HeaderReading.withPoints`, `rustDecoder`). DEEP point `m` of the first round is
`f128OfBlock` of block `1 + pins + m` of the first challenge of the opening (`cellOf`,
`deepSlot`). These are `pins + deep₀ 0` distinct blocks of the uniform challenges when
`1 + pins + deep₀ 0 ≤ k`, and `f128OfBlock` sends a uniform block to a uniform field element
(`BlockField.map_f128OfBlock`). So the coins are uniform and independent
(`withPoints_hunif`). With `k = 64`, the first challenge uses nine slots for this reading at
`2 ^ 15` words and six at the five fixed-placement openings.

## Results

* `bitsPoint_fin_injective`, `rustRawAt_pos₀_ne_iff`: for `h₁ ≤ n` and `β 0, …, β (n - 1)`
  independent, the field element of column `j` is an opened point exactly when the loop of the
  positions opens column `j`. At `Novel.beta128` this holds for `h₁ ≤ 128`.
* `withPoints_hunif`: the hypothesis `hunif` at `R₀.withPoints`, for every number of
  challenges of the step list and every statement. `hitSlots_le_64`: its condition on `k` holds
  at the six openings of `LeafRankMembers.lean` for `k = 64`.
* `roundsProver_leaf_law_prob_le`: `roundsProver_leaf_expect_prob_le` (`CoinHits.lean`) for any
  law `ν` of the challenges under which the hit coins are uniform. The bound for fixed challenges is
  pointwise, so the uniform law is not used elsewhere.
* `rust_withPoints_view_staged_capstone`: `roundsProver_view_staged_capstone` at the endpoints'
  arguments. The view of the prover of `romLayout`, for fixed statement, witness, prover's tape
  and challenges, is a function of the staged view of the pads.
* `rust_withPoints_leaf_expect_prob_le`: **the averaged leaf bound at the endpoints' reading,
  with no hypothesis on the coins.** It is `rust_leaf_expect_prob_le` at these arguments and at
  `Novel.beta128`, with `hunif` discharged by `withPoints_hunif`, the conditions on the
  placement by `LeafRank.LeafRoom`, and "column `j` is not opened" stated by index.

## What is not shown

* The prover here is the prover in rounds, `(romLayout …).prover`, which `wideLayout` is at the
  table model. The endpoints' hashed prover `workProver₃` squeezes it, and also publishes the
  columns of the two trees, read from `wideRows₁` and `sqRows₂` rather than from the messages, the
  roots, the salts of level 1 and the nonces. The opened columns equal values of the view on a
  passing run (`wideLayout_open_rows`, `placementS_rows`); on a failed attempt no lemma ties
  them to the view of the prover in rounds.
* The law of the challenges is the uniform law of the interactive layer. In `keyPlainRealGame`
  the shadows and the loop tapes are `default` and the tapes are cut at the stops; that transfer
  for the leaf event is part of the squeeze, loop and hash layers, which are not unfolded here.
* No random-oracle step. The game without salts at level 0 and its endpoints are in
  `KeyPlainRom.lean`, `PlainColumnKeys.lean` and `KeyOpeningRomPlain.lean`. `PlainColumnKey.lean`
  uses `rustRawAt_pos₀_ne_iff` of this file with the bounds of `LeafView.lean` and
  `CoinHits.lean`.
-/

namespace PQZcash.Hinoki.ZK.LeafView

open PQZcash.Oracle PQZcash.Fields Fold Peel Level Disclosures LayoutS Interactive CompactS
  NovelCoins GoodProb RustDecoder LeafRank Novel Recovery Schedule BlockField
open scoped ENNReal

attribute [local instance] zmodModule128

/-! ## Opened columns by index -/

section Positions

variable {G : Geometry} {k : ℕ} [NeZero k] (β : ℕ → F128) (h₁ h₂ K₀ K₁ : ℕ)
  (hq₀ : G.queries₀ ≤ 2 ^ h₁) (hq₁ : G.queries₁ ≤ 2 ^ h₂)

/-- **Different columns of a tree of `2 ^ h₁` columns have different field elements**, when
`β 0, …, β (n - 1)` are independent over `ZMod 2` and `h₁ ≤ n`. -/
theorem bitsPoint_fin_injective {n : ℕ}
    (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i)) (hh : h₁ ≤ n) :
    Function.Injective fun j : Fin (2 ^ h₁) => bitsPoint β j := fun i j h =>
  Fin.ext (bitsPoint_inj β hβ (i.isLt.trans_le (Nat.pow_le_pow_right two_pos hh))
    (j.isLt.trans_le (Nat.pow_le_pow_right two_pos hh)) h)

/-- **The field element of column `j` is an opened point exactly when column `j` is opened.** The
condition "column `j` is not opened" of `rust_leaf_expect_prob_le` is stated on field elements:
no opened point of level 0 is `bitsPoint β j`. For `h₁ ≤ n` and `β 0, …, β (n - 1)`
independent it is the condition on indices: the loop of the positions does not draw `j`. -/
theorem rustRawAt_pos₀_ne_iff {n : ℕ}
    (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i)) (hh : h₁ ≤ n)
    (z : Fin G.pins → F128) (oc : Fin G.groups → Fin k → Block) (j : Fin (2 ^ h₁)) :
    (∀ a, (rustRawAt β h₁ h₂ K₀ K₁ hq₀ hq₁ z oc).pos₀ a ≠ bitsPoint β j) ↔
      ∀ a, posIdx (loopPos h₁ G.queries₀ K₀ hq₀ (grpAt oc (G.lanes₀ + 2))) a ≠ j :=
  forall_congr' fun _ => not_congr (bitsPoint_fin_injective β h₁ hβ hh).eq_iff

end Positions

/-! ## The hit coins at the sampled binding points -/

section Points

variable {Stmt HC Hd : Type} {header : Stmt → HC → Hd} {G : Geometry} {k : ℕ} [NeZero k]
  (R₀ : HeaderReading Stmt HC Hd header G) (β : ℕ → F128) (h₁ h₂ K₀ K₁ : ℕ)
  (hq₀ : G.queries₀ ≤ 2 ^ h₁) (hq₁ : G.queries₁ ≤ 2 ^ h₂)

/-- **The hit coins are uniform at the sampled binding points**: the hypothesis `hunif` of
`rust_leaf_expect_prob_le` for the header reading `R₀.withPoints`, read as the rounds of a
decoder read the header (block `0` of each header challenge), for any number `np` of
challenges of the step list and every statement `x`. Binding point `i` reads block `0` of
challenge `R₀.nh + i`; DEEP point `m` of the first round reads block `1 + pins + m` of the
first challenge of the opening. These are distinct blocks when `1 + pins + deep₀ k₀ ≤ k`, and
`f128OfBlock` sends a uniform block to a uniform field element. -/
theorem withPoints_hunif (np : ℕ) (x : Stmt) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hk : 1 + G.pins + G.deep₀ k₀ ≤ k) :
    (uniform (Fin (R₀.withPoints.nh + np + G.groups) → Fin k → Block)).map (fun f =>
      hitCoins (rustRawAt β h₁ h₂ K₀ K₁ hq₀ hq₁
        (R₀.withPoints.z (withPointsHeader header G.pins x
          (R₀.withPoints.decH fun i => blk ((List.ofFn f).getD i default) 0)))
        (groupsOf G (R₀.withPoints.nh + np) (List.ofFn f))) k₀) =
      uniform (Fin (G.pins + G.deep₀ k₀) → F128) := by
  have hN₁ : ∀ i : Fin G.pins, R₀.nh + i < R₀.withPoints.nh + np + G.groups := fun i => by
    change R₀.nh + i < R₀.nh + G.pins + np + (G.lanes₀ + G.lanes₁ + 5)
    omega
  have hN₂ : R₀.nh + G.pins + np < R₀.withPoints.nh + np + G.groups := by
    change R₀.nh + G.pins + np < R₀.nh + G.pins + np + (G.lanes₀ + G.lanes₁ + 5)
    omega
  -- The challenge and the block that each hit coin reads.
  let ι : Fin (G.pins + G.deep₀ k₀) → Fin (R₀.withPoints.nh + np + G.groups) × Fin k :=
    Fin.append (fun i => (⟨R₀.nh + i, hN₁ i⟩, ⟨0, by omega⟩))
      (fun m => (⟨R₀.nh + G.pins + np, hN₂⟩, ⟨1 + G.pins + m, by omega⟩))
  have hι : Function.Injective ι := by
    intro a b hab
    induction a using Fin.addCases with
    | left i =>
      induction b using Fin.addCases with
      | left i' =>
        simp only [ι, Fin.append_left, Prod.mk.injEq, Fin.mk.injEq] at hab
        exact Fin.ext (by simp only [Fin.val_castAdd]; omega)
      | right m' =>
        simp only [ι, Fin.append_left, Fin.append_right, Prod.mk.injEq, Fin.mk.injEq] at hab
        omega
    | right m =>
      induction b using Fin.addCases with
      | left i' =>
        simp only [ι, Fin.append_left, Fin.append_right, Prod.mk.injEq, Fin.mk.injEq] at hab
        omega
      | right m' =>
        simp only [ι, Fin.append_right, Prod.mk.injEq, Fin.mk.injEq] at hab
        exact Fin.ext (by simp only [Fin.val_natAdd]; omega)
  have hblk : ∀ (c : Fin k → Block) (n : ℕ) (hn : n < k), blk c n = c ⟨n, hn⟩ :=
    fun c n hn => congrArg c (Fin.ext (Nat.mod_eq_of_lt hn))
  have hfun : (fun f : Fin (R₀.withPoints.nh + np + G.groups) → Fin k → Block =>
      hitCoins (rustRawAt β h₁ h₂ K₀ K₁ hq₀ hq₁
        (R₀.withPoints.z (withPointsHeader header G.pins x
          (R₀.withPoints.decH fun i => blk ((List.ofFn f).getD i default) 0)))
        (groupsOf G (R₀.withPoints.nh + np) (List.ofFn f))) k₀) =
      (fun t j => f128OfBlock (t j)) ∘ (fun u => u ∘ ι) ∘
        ⇑(Equiv.curry (Fin (R₀.withPoints.nh + np + G.groups)) (Fin k) Block).symm := by
    funext f j
    induction j using Fin.addCases with
    | left i =>
      simp only [Function.comp_apply, hitCoins, ι, Fin.append_left]
      change f128OfBlock (blk ((List.ofFn f).getD (R₀.nh + i) default) 0) =
        f128OfBlock (f ⟨R₀.nh + i, hN₁ i⟩ ⟨0, by omega⟩)
      rw [getD_ofFn f default (hN₁ i), hblk _ 0 (by omega)]
    | right m =>
      simp only [Function.comp_apply, hitCoins, ι, Fin.append_right]
      change slotF (grpAt (groupsOf G (R₀.withPoints.nh + np) (List.ofFn f)) k₀)
          (deepSlot G.deep₀ (1 + G.pins) k₀ m) =
        f128OfBlock (f ⟨R₀.nh + G.pins + np, hN₂⟩ ⟨1 + G.pins + m, by omega⟩)
      have hg : 0 < G.groups := by unfold Geometry.groups; omega
      rw [slotF, deepSlot, ite_eq_left hk₀, hk₀, grpAt_of_lt _ hg, hblk _ _ (by omega)]
      change f128OfBlock ((List.ofFn f).getD (R₀.nh + G.pins + np + 0) default _) = _
      rw [Nat.add_zero, getD_ofFn f default hN₂]
  rw [hfun, ← PMF.map_comp, ← PMF.map_comp, map_uniform_equiv,
    map_uniform_comp_injective ι hι, map_uniform_pi_map _ map_f128OfBlock]

/-- **The hit coins of the first round fit in one challenge of 64 blocks** at the six openings
of `LeafRankMembers.lean`: `1 + pins + deep₀ 0` is `9` at `2 ^ 15` words and `6` at the five
fixed-placement openings. This is the hypothesis `hk` of `withPoints_hunif` for `k = 64`,
and so for every `k ≥ 64`. -/
theorem hitSlots_le_64 :
    1 + Geometry.recovery.pins + Geometry.recovery.deep₀ ⟨0, by decide⟩ ≤ 64 ∧
      1 + Geometry.joinSplit2.pins + Geometry.joinSplit2.deep₀ ⟨0, by decide⟩ ≤ 64 ∧
      1 + Geometry.orchardRecovery.pins + Geometry.orchardRecovery.deep₀ ⟨0, by decide⟩ ≤ 64 ∧
      1 + Geometry.saplingRecovery.pins + Geometry.saplingRecovery.deep₀ ⟨0, by decide⟩ ≤ 64 ∧
      1 + Geometry.joinSplit5.pins + Geometry.joinSplit5.deep₀ ⟨0, by decide⟩ ≤ 64 ∧
      1 + Geometry.keySwitch.pins + Geometry.keySwitch.deep₀ ⟨0, by decide⟩ ≤ 64 := by
  decide

end Points

/-! ## Any law of the challenges -/

section Law

variable {B : Type} [Field B] [DecidableEq B] [Fintype B] [CharP B 2] [Module (ZMod 2) B]
  {G : Geometry} {Hd C : Type*} [Fintype C] [Inhabited C] {S : Placement G} {ι Pub : Type*}
  [Fintype ι] [DecidableEq ι] {Stmt Wit HC TV CS Ab : Type*} {TP : Type} {Mp : Type*}
  [Inhabited Mp]
  {Γ : PrefixGame B Stmt Wit HC Hd (Fin G.pins → B) TP TV CS Ab Pub (ι → B)}
  {τ : Tapes HC TP TV CS} {nh np : ℕ} {εh εv : ℝ≥0∞} {Pr : PrefixRounds Γ τ nh np C Mp εh εv}
  {D : DataLayout S ι} (piv : Fin G.pins → S.PadIdx) (u : ι)
  {F : Frame B G Hd (Fin G.groups → C)}
  (good : Hd → (Fin G.pins → B) → Hd × Pub × (Fin G.groups → C) → Bool) {n : ℕ}

/-- **The averaged leaf bound for any law of the challenges.** `roundsProver_leaf_expect_prob_le`
with the uniform law of the challenges replaced by any law `ν` under which the coins that
`coinHits` counts are uniform (`hunif`). The bound for fixed challenges does not read the law,
so only `hunif` is used. This is the form for a law of the challenges other than the uniform
law of the interactive layer, such as the law of the challenges of a hashed game. -/
theorem roundsProver_leaf_law_prob_le (β : ℕ → B)
    (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i))
    (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ)) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hroom : G.queries₀ + G.pins + G.deep₀ k₀ + 1 ≤ 2 ^ G.lanes₁ * S.cubeBlocks)
    (hn : 2 ^ G.lanes₁ * S.cubeBlocks ≤ 2 ^ n) (hF : F.InRounds) {m₁ m₂ : ℕ}
    (K : ColumnCode B G Hd (Fin G.groups → C) m₁ m₂) (pt : Fin m₁ → B)
    (hev : ∀ j, K.ev₀ j = evalPt (shiftPoint β 0 G.lanes₁ G.finalWords (pt j)))
    (x : Stmt) (w : Wit) (s : TP) (rawOf : (Fin (nh + np + G.groups) → C) → Raw B G)
    (hκ : ∀ f, F.coins (Γ.header x (Pr.headerCoins (List.ofFn f)))
      (groupsOf G (nh + np) (List.ofFn f)) = novelCoins β (rawOf f))
    (ν : PMF (Fin (nh + np + G.groups) → C))
    (hunif : ν.map (fun f => hitCoins (rawOf f) k₀) = uniform (Fin (G.pins + G.deep₀ k₀) → B))
    {Str : Type*} (enc : List B → Str) (henc : Function.Injective enc)
    (E : Rounds.View (RoundMsg (Fin G.pins → B) Mp B) C (Option (StagedView B G Hd Ab Pub C)) →
      Prop)
    (str : Rounds.View (RoundMsg (Fin G.pins → B) Mp B) C (Option (StagedView B G Hd Ab Pub C)) →
      Fin m₁ → Str) :
    ∑ j : Fin m₁, expect ν (fun f =>
      (uniform (S.PadIdx → B)).toOuterMeasure
        {p | E ((roundsProver Γ Pr D piv u F good x w).view (s, p) (List.ofFn f)) ∧
          (∀ a, (rawOf f).pos₀ a ≠ pt j) ∧
          enc (rows₁ Γ D K x w (s, p) j) =
            str ((roundsProver Γ Pr D piv u F good x w).view (s, p) (List.ofFn f)) j}) ≤
      m₁ * (2 ^ (G.pins + G.deep₀ k₀) * ((Fintype.card B : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1)) := by
  -- For fixed challenges, the bound of `roundsProver_leaf_guess_prob_le` with `t = coinHits`.
  have hfix : ∀ (j : Fin m₁) (f : Fin (nh + np + G.groups) → C),
      (uniform (S.PadIdx → B)).toOuterMeasure
        {p | E ((roundsProver Γ Pr D piv u F good x w).view (s, p) (List.ofFn f)) ∧
          (∀ a, (rawOf f).pos₀ a ≠ pt j) ∧
          enc (rows₁ Γ D K x w (s, p) j) =
            str ((roundsProver Γ Pr D piv u F good x w).view (s, p) (List.ofFn f)) j} ≤
        ((Fintype.card B : ℝ≥0∞)⁻¹) ^ (2 ^ (G.lanes₀ - 1) - coinHits (rawOf f) k₀ (pt j)) := by
    intro j f
    by_cases hx : ∀ a, (rawOf f).pos₀ a ≠ pt j
    · have hsub : {p : S.PadIdx → B |
          E ((roundsProver Γ Pr D piv u F good x w).view (s, p) (List.ofFn f)) ∧
          (∀ a, (rawOf f).pos₀ a ≠ pt j) ∧
          enc (rows₁ Γ D K x w (s, p) j) =
            str ((roundsProver Γ Pr D piv u F good x w).view (s, p) (List.ofFn f)) j} ⊆
          {p | E ((roundsProver Γ Pr D piv u F good x w).view (s, p) (List.ofFn f)) ∧
            rows₁ Γ D K x w (s, p) j =
              Function.invFun enc
                (str ((roundsProver Γ Pr D piv u F good x w).view (s, p) (List.ofFn f)) j)} :=
        fun p hp => ⟨hp.1, by rw [← hp.2.2, Function.leftInverse_invFun henc]⟩
      refine (MeasureTheory.OuterMeasure.mono _ hsub).trans ?_
      refine (roundsProver_leaf_guess_prob_le piv u good β hβ hS k₀ hk₀ hroom hn hF K pt hev
        x w s f (rawOf f) (hκ f) j hx _ le_rfl E fun v => Function.invFun enc (str v j)).trans ?_
      calc ((Fintype.card B : ℝ≥0∞)⁻¹) ^ (2 ^ (G.lanes₀ - 1) - coinHits (rawOf f) k₀ (pt j)) *
            (uniform (S.PadIdx → B)).toOuterMeasure _
          ≤ ((Fintype.card B : ℝ≥0∞)⁻¹) ^ (2 ^ (G.lanes₀ - 1) - coinHits (rawOf f) k₀ (pt j)) *
            1 := by
            gcongr
            exact toOuterMeasure_apply_le_one _ _
        _ = _ := mul_one _
    · have hempty : {p : S.PadIdx → B |
          E ((roundsProver Γ Pr D piv u F good x w).view (s, p) (List.ofFn f)) ∧
          (∀ a, (rawOf f).pos₀ a ≠ pt j) ∧
          enc (rows₁ Γ D K x w (s, p) j) =
            str ((roundsProver Γ Pr D piv u F good x w).view (s, p) (List.ofFn f)) j} = ∅ :=
        Set.eq_empty_of_forall_notMem fun p hp => hx hp.2.1
      rw [hempty, MeasureTheory.measure_empty]
      exact zero_le
  calc ∑ j : Fin m₁, expect ν (fun f =>
        (uniform (S.PadIdx → B)).toOuterMeasure
          {p | E ((roundsProver Γ Pr D piv u F good x w).view (s, p) (List.ofFn f)) ∧
            (∀ a, (rawOf f).pos₀ a ≠ pt j) ∧
            enc (rows₁ Γ D K x w (s, p) j) =
              str ((roundsProver Γ Pr D piv u F good x w).view (s, p) (List.ofFn f)) j})
      ≤ ∑ _j : Fin m₁,
          2 ^ (G.pins + G.deep₀ k₀) * ((Fintype.card B : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1) :=
        Finset.sum_le_sum fun j _ => (expect_mono fun f _ => hfix j f).trans
          (expect_coinHits_le ν rawOf k₀ hunif _ (pt j))
    _ = m₁ * (2 ^ (G.pins + G.deep₀ k₀) * ((Fintype.card B : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Law

/-! ## The endpoints' arguments -/

section Endpoints

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} (R₀ : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2)
  {k : ℕ} [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) {Why : Type}
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
    (Fin G.pins → F128) (Data p P.witnessWords))
  (Satisfies : Stmt → Wit → Prop)

/-- The decoder of the endpoints at the basis `β`. -/
local notation "ℰ" β:max =>
  rustDecoder (Fp := Fp) (HeaderReading.withPoints R₀) fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p

/-- The prefix game of the endpoints. -/
local notation "𝔊" =>
  game M (replay (Why := Why) P (withPointsHeader header G.pins)) (schedule p)

/-- **The view of the endpoints' prover in rounds is a function of the staged view of the
pads.** `roundsProver_view_staged_capstone` at the arguments of the endpoints of
`KeyOpeningRomPlain.lean`: the prover of `romLayout` for the decoder `rustDecoder R₀.withPoints`
(the prover that `wideLayout` is at the table model, and that the hashed prover `workProver₃`
squeezes), its frame, the public check `Decoder.good` and the blinding index `blindSq`. For a
fixed statement, witness, prover's tape and list of all challenges, there is a function `φ` with
`view (s, p) cs = φ (roundsStaged … p)` for every pad vector `p`. The columns of the trees, which
the hashed prover also publishes, are not part of this view. -/
theorem rust_withPoints_view_staged_capstone (β : ℕ → F128) (x : Stmt) (w : Wit)
    (s : ProverTape (sorts Fp Fq2) (kind p) (schedule p)) (cs : List (Fin k → Block))
    (hlen : cs.length = (ℰ β).nh + (ℰ β).np + G.groups) :
    ∃ φ : (Fin G.pins → F128) × (Fin G.laterCount → F128) →
        Rounds.View (RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128) (Fin k → Block)
          (Option (StagedView F128 G (Hd × (Fin G.pins → F128))
            (Schedule.Halt (sorts Fp Fq2) (kind p) Stmt (Hd × (Fin G.pins → F128))
              (Fin G.pins → F128) Why)
            (Pub (sorts Fp Fq2) (kind p) Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128))
            (Fin k → Block))),
      ∀ pd, ((romLayout (Why := Why) (ℰ β) D M piv Satisfies).prover x w).view (s, pd) cs =
        φ (roundsStaged 𝔊 ((ℰ β).rounds (Why := Why) M) D (ℰ β).frame x w s cs pd) :=
  roundsProver_view_staged_capstone piv (blindSq p P.witnessWords) ((ℰ β).good (Why := Why) D)
    (groupFrame_inRounds _ _ _) x w s cs hlen

/-- **The averaged leaf bound at the endpoints' reading, with no hypothesis on the coins.** For
the prover in rounds of `romLayout` at the endpoints' arguments, which the module docstring
lists, with uniform pads and challenges, every event `E` of the view and every
string `str j` from the view: the probability of `E`, column `j` of the first tree not opened, and
`str j = ByteCodec.encodeList (row j)`, summed over the `2 ^ h₁` columns, is at most
`2 ^ h₁ · 2 ^ (pins + deep₀ k₀) · |F128| ^ -(2 ^ (lanes₀ - 1))`. It is
`rust_leaf_expect_prob_le` with `hunif` from `withPoints_hunif` (`hk`), the placement
conditions from `LeafRoom`, and "not opened" by index (`rustRawAt_pos₀_ne_iff`). -/
theorem rust_withPoints_leaf_expect_prob_le (L : LeafRoom G S) (hh₁ : h₁ ≤ 128)
    (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0) (hk : 1 + G.pins + G.deep₀ k₀ ≤ k) (x : Stmt)
    (w : Wit) (s : ProverTape (sorts Fp Fq2) (kind p) (schedule p))
    (E : Rounds.View (RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128) (Fin k → Block)
      (Option (StagedView F128 G (Hd × (Fin G.pins → F128))
        (Schedule.Halt (sorts Fp Fq2) (kind p) Stmt (Hd × (Fin G.pins → F128))
          (Fin G.pins → F128) Why)
        (Pub (sorts Fp Fq2) (kind p) Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128))
        (Fin k → Block))) → Prop)
    (str : Rounds.View (RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128) (Fin k → Block)
      (Option (StagedView F128 G (Hd × (Fin G.pins → F128))
        (Schedule.Halt (sorts Fp Fq2) (kind p) Stmt (Hd × (Fin G.pins → F128))
          (Fin G.pins → F128) Why)
        (Pub (sorts Fp Fq2) (kind p) Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128))
        (Fin k → Block))) → Fin (2 ^ h₁) → List UInt8) :
    ∑ j : Fin (2 ^ h₁),
      expect (uniform (Fin ((ℰ beta128).nh + (ℰ beta128).np + G.groups) → Fin k → Block))
        (fun f => (uniform (S.PadIdx → F128)).toOuterMeasure
          {pd | E (((romLayout (Why := Why) (ℰ beta128) D M piv Satisfies).prover x w).view
                (s, pd) (List.ofFn f)) ∧
            (∀ a, posIdx (loopPos h₁ G.queries₀ K₀ hq₀
              (grpAt (groupsOf G ((ℰ beta128).nh + (ℰ beta128).np) (List.ofFn f))
                (G.lanes₀ + 2))) a ≠ j) ∧
            CompPoly.ByteCodec.encodeList
                (rows₁ 𝔊 D (rustCode (Hd := Hd × (Fin G.pins → F128)) beta128 k h₁ h₂ K₀ K₁ hq₀
                  hq₁) x w (s, pd) j) =
              str (((romLayout (Why := Why) (ℰ beta128) D M piv Satisfies).prover x w).view
                (s, pd) (List.ofFn f)) j}) ≤
      (2 ^ h₁ : ℕ) * (2 ^ (G.pins + G.deep₀ k₀) *
        ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1)) := by
  refine le_trans (Finset.sum_le_sum fun j _ => expect_mono fun f _ =>
    MeasureTheory.OuterMeasure.mono _ ?_)
    (rust_leaf_expect_prob_le (Fp := Fp) (Γ := 𝔊) (D := D) (Pr := (ℰ beta128).rounds (Why := Why) M)
      beta128 h₁ h₂ K₀ K₁ hq₀ hq₁ (HeaderReading.withPoints R₀) fq2 p piv
      (blindSq p P.witnessWords) ((ℰ beta128).good (Why := Why) D) linearIndependent_beta128
      L.cube_first k₀ hk₀ (L.room k₀ hk₀) L.size x w s
      (withPoints_hunif R₀ beta128 h₁ h₂ K₀ K₁ hq₀ hq₁ (ℰ beta128).np x k₀ hk₀ hk) E str)
  intro pd hpd
  exact ⟨hpd.1, (rustRawAt_pos₀_ne_iff beta128 h₁ h₂ K₀ K₁ hq₀ hq₁ linearIndependent_beta128 hh₁
    _ _ j).mpr hpd.2.1, hpd.2.2⟩

end Endpoints

end PQZcash.Hinoki.ZK.LeafView
