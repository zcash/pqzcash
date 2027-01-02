module

public import PQZcash.Hinoki.ZK.PruneComplete

@[expose] public section

/-!
# The part of `Level.Good` without a coin, for a basis equal to its own twist

This file is evidence for a design decision, not a change of the design: the code and the
other files keep the basis `Novel.beta128`. It answers one question. If the basis of the novel
polynomial basis were equal to its own twist, how often would the pruned public check
`Prune.goodCheckPruned` reject an honest attempt? It is completeness of the retry policy and
says nothing about hiding.

## The setting

A position `y` of level 0 enters level 1 as a single whose value functional reads the final
vector against `i ↦ X_(2^L i)(y)`, with `L` the number of lane bits of level 1. By
`Novel.eval_Xpoly_two_pow_mul` this is the evaluation at `Shat β L y` in the twisted basis
`CoinFreeBound.twistBasis β L`. A column of level 1 is an evaluation in the basis `β`. For
`beta128` the two bases have different basis polynomials, and the independence of columns and
values is `Prune.CoinFreeIndepPruned`, which is not proved.

`SelfTwisted β L r` says that the first `r` elements of the twisted basis give the same
subspace polynomials as `β`. Then every value is an evaluation in the basis `β` itself
(`typeVal_eq_evalFun_of_selfTwisted`). The rule `Prune.prune` drops the values that are opened
columns. What is left, columns and values, are evaluations of one basis at distinct points, and at
most `d` of them are linearly independent on the vectors supported on the first `d`
coordinates.

## Results

All but the last four are for a general geometry and placement.

* `evalFun_congr_lt`: two bases with the same first `r` subspace polynomials have the same
  evaluation functionals on `m ≤ 2 ^ r` coordinates.
* `selfTwisted_of_twistBasis_eq`: a basis whose twisted elements are its own is `SelfTwisted`.
* `mem_prune_iff_of_selfTwisted`: the rule keeps the single of `y` exactly when `Shat β L y`
  is not the point of an opened column.
* `coinFree_prune_of_selfTwisted`: `CoinFree` holds for the pruned singles, for all positions.
* `coinFreeBadPruned_eq_empty_of_selfTwisted`, `coinFreeIndepPruned_of_selfTwisted`: no
  pattern is bad, so `CoinFreeIndepPruned` holds with every `nb`.
* `goodCheckPruned_fail_pins_selfTwisted_prob_le`: the pruned check fails for one header with
  probability at most the three counts of the field coins over `|B|`.
* `recovery_coinFreeBadPruned_eq_empty_of_selfTwisted`: no bad pattern at Recovery, for a
  basis of `F128`.
* `recovery_goodCheckPruned_fail_pins_basis_struct_prob_le`: the bound of
  `Prune.recovery_goodCheckPruned_fail_pins_struct_prob_le` for every basis of `F128` whose
  first `17` elements are linearly independent over `ZMod 2`.
* `recovery_goodCheckPruned_fail_pins_selfTwisted_prob_le`: at Recovery the bound is
  `(74 + 57 · 2 ^ 15 + 155822) / 2 ^ 128`. No term for the positions is left.

`CoinFreeCantorExists.lean` proves that `F128` has such a basis.

## The hypothesis on the geometry

The only condition that ties the positions to the placement is `hqd`: the number of opened
positions of level 0 plus that of level 1 is at most `d`, where `lowFinal S` contains the
final vectors supported on the first `d` coordinates. At Recovery it is `37 + 28 ≤ 80`. The
lane bits and the rounds need no condition beyond `lanes₁ < n`.

## What is not here

For a `SelfTwisted` basis the check without pruning (`GoodCheck.goodCheck`) fails whenever the
octet of an opened position of level 0 is an opened position of level 1: about `1.6 / 10 ^ 2`
of the attempts at Recovery. This is on paper (`notes/cantor.md`), not in Lean.
-/

namespace PQZcash.Hinoki.ZK.CoinFreeCantor

open PQZcash.Oracle PQZcash.Fields LinearMap Module Polynomial Fold Peel Level Disclosures
  LayoutS GoodCheck RankCheck NovelCoins Novel NovelRows GoodProb CoinFreeBound Prune
open scoped ENNReal

/-! ## Bases with the same first subspace polynomials -/

section Congr

variable {B : Type*} [Field B] (γ : ℕ → B) {γ' : ℕ → B} {r : ℕ}

/-- If `S γ b` has the same value at `γ' b` and at `γ b` for `b < r`, the two bases have the
same subspace polynomials up to index `r`. -/
theorem S_congr_le (h : ∀ b < r, (Novel.S γ b).eval (γ' b) = (Novel.S γ b).eval (γ b)) (b : ℕ)
    (hb : b ≤ r) : Novel.S γ' b = Novel.S γ b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [S_succ, S_succ, normalizer, normalizer, ih (by omega), h b (by omega)]

/-- Under the same hypothesis, the normalized subspace polynomials `Shat` of the two bases agree
below index `r`. A step of `Xpoly_congr_lt`. -/
theorem Shat_congr_lt (h : ∀ b < r, (Novel.S γ b).eval (γ' b) = (Novel.S γ b).eval (γ b))
    {b : ℕ} (hb : b < r) : Shat γ' b = Shat γ b := by
  rw [Shat, Shat, normalizer, normalizer, S_congr_le γ h b hb.le, h b hb]

/-- Under the same hypothesis, the basis polynomials `Xpoly` of the two bases agree at every
index `i < 2 ^ r`, each being a product of `Shat` at indices below `r`. A step of
`evalFun_congr_lt`. -/
theorem Xpoly_congr_lt (h : ∀ b < r, (Novel.S γ b).eval (γ' b) = (Novel.S γ b).eval (γ b))
    {i : ℕ} (hi : i < 2 ^ r) : Xpoly γ' i = Xpoly γ i := by
  unfold Xpoly
  exact Finset.prod_congr rfl fun b hb =>
    Shat_congr_lt γ h (testBit_lt hi (Finset.mem_filter.mp hb).2)

/-- Two bases with the same first `r` subspace polynomials have the same evaluation
functionals on `m ≤ 2 ^ r` coordinates. -/
theorem evalFun_congr_lt (h : ∀ b < r, (Novel.S γ b).eval (γ' b) = (Novel.S γ b).eval (γ b))
    {m : ℕ} (hm : m ≤ 2 ^ r) (y : B) : evalFun γ' m y = evalFun γ m y :=
  LinearMap.ext fun u => by
    rw [evalFun_apply, evalFun_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Xpoly_congr_lt γ h (i.isLt.trans_le hm)]

end Congr

/-! ## A basis equal to its own twist -/

section SelfTwisted

variable {B : Type*} [Field B] (β : ℕ → B)

/-- The first `r` elements of the basis `β` twisted `k` times give the subspace polynomials of
`β`: `S β b` has the same value at `twistBasis β k b` and at `β b`, for `b < r`. Under the
independence hypothesis this says that `twistBasis β k b - β b` is in the span of
`β 0, …, β (b - 1)`, the kernel of `S β b`. For `beta128` it fails at `k = 3`, `b = 1`
(`CoinFreeBound.coincide_ne_beta128`). -/
def SelfTwisted (k r : ℕ) : Prop :=
  ∀ b < r, (Novel.S β b).eval (twistBasis β k b) = normalizer β b

/-- A basis whose first `r` twisted elements are its own elements is `SelfTwisted`. A Cantor
basis is of this kind (`CoinFreeCantorExists.lean`). -/
theorem selfTwisted_of_twistBasis_eq {k r : ℕ} (h : ∀ b < r, twistBasis β k b = β b) :
    SelfTwisted β k r := fun b hb => by
  rw [h b hb]
  rfl

/-- A basis `SelfTwisted` on its first `r` elements is `SelfTwisted` on any fewer. -/
theorem SelfTwisted.mono {k r r' : ℕ} (h : SelfTwisted β k r) (hr : r' ≤ r) :
    SelfTwisted β k r' := fun b hb => h b (hb.trans_le hr)

variable [CharP B 2] [Module (ZMod 2) B] {n : ℕ}

/-- **For a `SelfTwisted` basis a value functional of type `k` is an evaluation functional of
the basis itself**, at `Shat β k y`, on `m ≤ 2 ^ r` coordinates. For a general basis it is an
evaluation functional of the twisted basis (`CoinFreeBound.typeVal_eq_evalFun_twist`). -/
theorem typeVal_eq_evalFun_of_selfTwisted (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i)
    {k r : ℕ} (hk : k < n) (htw : SelfTwisted β k r) {m : ℕ} (hm : m ≤ 2 ^ r) (y : B) :
    typeVal β k m y = evalFun β m ((Shat β k).eval y) := by
  rw [typeVal_eq_evalFun_twist β hβ hk m y]
  exact evalFun_congr_lt β htw hm _

omit [CharP B 2] in
/-- Two points with the same evaluation functional on at least two coordinates are equal: the
coordinate `1` reads `y / β 0`. -/
theorem evalFun_injective (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) (hn : 0 < n)
    {m : ℕ} (hm : 1 < m) : Function.Injective (evalFun β m) := by
  intro τ τ' h
  have h0 : β 0 ≠ 0 := hβ.ne_zero ⟨0, hn⟩
  have h2 : ∀ y : B, evalFun β m y (Pi.single ⟨1, hm⟩ 1) = y * (β 0)⁻¹ := fun y => by
    rw [← typeVal_zero, typeVal_single]
    change xVal β (2 ^ 0 * 1) y = _
    rw [mul_one, xVal_two_pow]
    rfl
  have h1 := h2 τ
  rw [h, h2 τ'] at h1
  exact (mul_right_cancel₀ (inv_ne_zero h0) h1).symm

/-- **For a `SelfTwisted` basis the rule `Prune.prune` keeps the single of a point `y` exactly
when `Shat β L y` is not the point of an opened column.** So the rule drops the opened positions
of level 0 whose block of `2 ^ L` positions is mapped to an opened position of level 1. -/
theorem mem_prune_iff_of_selfTwisted (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i)
    {L r m : ℕ} (hL : L < n) (htw : SelfTwisted β L r) (hmr : m ≤ 2 ^ r) (hm : 1 < m)
    {q₀ q₁ : ℕ} (p₀ : Fin q₀ → B) (p₁ : Fin q₁ → B) (a : Fin q₀) :
    shiftPoint β 0 L m (p₀ a) ∈ prune (fun a => typeVal β 0 m (p₁ a))
        (Set.range fun a => shiftPoint β 0 L m (p₀ a)) ↔
      (Shat β L).eval (p₀ a) ∉ Set.range p₁ := by
  have hval : (shiftPoint β 0 L m (p₀ a)).2 = evalFun β m ((Shat β L).eval (p₀ a)) := by
    change typeVal β (0 + L) m (p₀ a) = _
    rw [Nat.zero_add]
    exact typeVal_eq_evalFun_of_selfTwisted β hβ hL htw hmr (p₀ a)
  constructor
  · rintro ⟨-, h⟩ ⟨a', ha'⟩
    refine h ⟨a', ?_⟩
    change typeVal β 0 m (p₁ a') = _
    rw [hval, typeVal_zero, ha']
  · intro h
    refine ⟨⟨a, rfl⟩, ?_⟩
    rintro ⟨a', ha'⟩
    refine h ⟨a', ?_⟩
    have h1 : evalFun β m (p₁ a') = evalFun β m ((Shat β L).eval (p₀ a)) := by
      rw [← typeVal_zero, ← hval]
      exact ha'
    exact evalFun_injective β hβ (by omega) hm h1

/-- **For a `SelfTwisted` basis the part of `Level.Good` without a coin holds for the pruned
singles, at all positions.** The columns are at the distinct points `p₁`, the singles at any
points `p₀`. Conditions: `β 0, …, β (n - 1)` are linearly independent over `ZMod 2`; the basis
is `SelfTwisted` at the `L` lane bits for `r` elements, with `m ≤ 2 ^ r` final words; `N`
contains the vectors supported on the first `d` coordinates, and `q₀ + q₁ ≤ d ≤ 2 ^ n`.
The proof is stepped through in the body. -/
theorem coinFree_prune_of_selfTwisted (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i)
    {d L r m : ℕ} (hL : L < n) (htw : SelfTwisted β L r) (hmr : m ≤ 2 ^ r) (hd : d ≤ 2 ^ n)
    (hdm : d ≤ m) (hm : 1 < m) (N : Submodule B (Fin m → B))
    (hN : ∀ u : Fin m → B, (∀ i : Fin m, d ≤ (i : ℕ) → u i = 0) → u ∈ N) {q₀ q₁ : ℕ}
    (hq : q₀ + q₁ ≤ d) (p₀ : Fin q₀ → B) (p₁ : Fin q₁ → B) (hp₁ : Function.Injective p₁) :
    CoinFree N (fun a => typeVal β 0 m (p₁ a))
      (prune (fun a => typeVal β 0 m (p₁ a))
        (Set.range fun a => shiftPoint β 0 L m (p₀ a))) := by
  classical
  set ρ : Fin q₁ → Dual B (Fin m → B) := fun a => typeVal β 0 m (p₁ a) with hρ
  -- The values that are kept: those of the singles, without the opened columns.
  let T : Set (Dual B (Fin m → B)) := {ψ | ψ ∈ valSet β m L p₀ ∧ ψ ∉ Set.range ρ}
  have hval : ∀ y, (shiftPoint β 0 L m y).2 = typeVal β L m y := fun y => by
    change typeVal β (0 + L) m y = _
    rw [Nat.zero_add]
  -- Each kept value is the evaluation functional of `β` at a point `τ`.
  have hex : ∀ ψ : ↥T, ∃ τ : B, (ψ : Dual B (Fin m → B)) = evalFun β m τ := by
    rintro ⟨_, ⟨a, rfl⟩, -⟩
    exact ⟨_, typeVal_eq_evalFun_of_selfTwisted β hβ hL htw hmr (p₀ a)⟩
  choose τ hτ using hex
  -- There are at most `q₀` of them.
  have hsec : ∀ ψ : ↥T, ∃ a, typeVal β L m (p₀ a) = (ψ : Dual B (Fin m → B)) := fun ψ => ψ.2.1
  choose sec hsec using hsec
  have hsecinj : Function.Injective sec := fun ψ ψ' e =>
    Subtype.ext (by rw [← hsec ψ, ← hsec ψ', e])
  let _ : Fintype ↥T := Fintype.ofInjective sec hsecinj
  have hcT : Fintype.card ↥T ≤ q₀ := by
    simpa using Fintype.card_le_of_injective sec hsecinj
  -- The points of the columns and of the kept values are distinct.
  have hσ : Function.Injective (Sum.elim p₁ τ) := by
    refine Function.Injective.sumElim hp₁ (fun ψ ψ' e => Subtype.ext ?_) fun a ψ e => ?_
    · rw [hτ ψ, hτ ψ', e]
    · refine ψ.2.2 ⟨a, ?_⟩
      rw [hτ ψ, ← e]
      exact typeVal_zero β m (p₁ a)
  have hli := linearIndependent_evalFun_domRestrict β hβ hd hdm N hN (Sum.elim p₁ τ) hσ (by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega)
  refine coinFree_of_indep N ρ T ?_ _ ?_ ?_
  · convert hli using 1
    funext x
    rcases x with a | ψ
    · simp only [Sum.elim_inl, hρ, typeVal_zero]
    · simp only [Sum.elim_inr, hτ ψ]
  · rintro _ ⟨p, ⟨⟨a, rfl⟩, hp⟩, rfl⟩
    exact ⟨⟨a, (hval _).symm⟩, hp⟩
  · have e : (Set.range fun a => shiftPoint β 0 L m (p₀ a)) =
        shiftPoint β 0 L m '' Set.range p₀ := Set.range_comp (shiftPoint β 0 L m) p₀
    refine WeightsIndep.mono (prune_subset _ _) ?_
    rw [e]
    exact weightsIndep_shiftPoint β hβ hm L 0 (Set.range p₀) (by omega)

end SelfTwisted

/-! ## No pattern of positions is bad -/

section Patterns

variable {B : Type*} [Field B] [CharP B 2] [Module (ZMod 2) B] (β : ℕ → B) {G : Geometry}
  {n : ℕ}

/-- **For a `SelfTwisted` basis no pattern of opened positions is bad for the pruned
singles.** Conditions: `β 0, …, β (n - 1)` are linearly independent over `ZMod 2`, the basis is
`SelfTwisted` at the lane bits of level 1 for `r` elements with `finalWords ≤ 2 ^ r`,
`lowFinal S` contains the final vectors supported on the first `d` coordinates,
`queries₀ + queries₁ ≤ d ≤ 2 ^ n`, and the positions of level 1 have indices below
`N₁ ≤ 2 ^ n`. -/
theorem coinFreeBadPruned_eq_empty_of_selfTwisted (S : Placement G)
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {d r : ℕ} (hL : G.lanes₁ < n)
    (htw : SelfTwisted β G.lanes₁ r) (hmr : G.finalWords ≤ 2 ^ r) (hd : d ≤ 2 ^ n)
    (hdm : d ≤ G.finalWords) (hm : 1 < G.finalWords)
    (hN : ∀ u : Final B G, (∀ i : Fin G.finalWords, d ≤ (i : ℕ) → u i = 0) → u ∈ lowFinal S)
    (N₀ N₁ : ℕ) (hN₁ : N₁ ≤ 2 ^ n) (hqd : G.queries₀ + G.queries₁ ≤ d) :
    coinFreeBadPruned β S N₀ N₁ = ∅ :=
  Set.eq_empty_of_forall_notMem fun s hs =>
    hs (coinFree_prune_of_selfTwisted β hβ hL htw hmr hd hdm hm (lowFinal S) hN hqd
      (posOf β s.1) (posOf β s.2) (posOf_injective β hβ hN₁ s.2))

/-- For a `SelfTwisted` basis `Prune.CoinFreeIndepPruned` holds with every `nb`: no family of
positions has to be counted. Same conditions as `coinFreeBadPruned_eq_empty_of_selfTwisted`. -/
theorem coinFreeIndepPruned_of_selfTwisted (S : Placement G)
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {d r : ℕ} (hL : G.lanes₁ < n)
    (htw : SelfTwisted β G.lanes₁ r) (hmr : G.finalWords ≤ 2 ^ r) (hd : d ≤ 2 ^ n)
    (hdm : d ≤ G.finalWords) (hm : 1 < G.finalWords)
    (hN : ∀ u : Final B G, (∀ i : Fin G.finalWords, d ≤ (i : ℕ) → u i = 0) → u ∈ lowFinal S)
    (N₀ N₁ : ℕ) (hN₁ : N₁ ≤ 2 ^ n) (hqd : G.queries₀ + G.queries₁ ≤ d) (nb : ℕ) :
    CoinFreeIndepPruned β S N₀ N₁ nb := by
  rw [CoinFreeIndepPruned,
    coinFreeBadPruned_eq_empty_of_selfTwisted β S hβ hL htw hmr hd hdm hm hN N₀ N₁ hN₁ hqd]
  exact Set.empty_subset _

end Patterns

/-! ## The pruned check, for a general geometry and placement -/

section Check

variable {B : Type*} [Field B] [Fintype B] [DecidableEq B] [CharP B 2] [Module (ZMod 2) B]
  (β : ℕ → B) {G : Geometry} {n : ℕ}

/-- **For a `SelfTwisted` basis the pruned check fails for one header with probability at most
the terms of the field coins**: the scalars, `H2` at level 0, and the test of level 1, each a
count over `|B|`. No set of positions is counted. For binding points `z` outside `HeaderBad`,
under `coinLawPins`, for every geometry `G` and placement `S`.

Conditions on the basis: `hβ`, `htw`, `hmr`. On the vectors that the pads reach: `hN`, with
`hqd` (the opened positions of the two levels are at most `d`), `hd`, `hdm`, `hm`. On the
sizes: `hl₁`, `hn`, `hP₀`, `hP₁`. On the placement and the room for the functionals with a
coin: `hS`, `hroom₀`, `hq`, `hroom₁`, as in `Prune.rankCheckPruned_fail_pins_prob_le` and
`Prune.level₁CheckPruned_fail_prob_le`. On the rounds of level 0: `hn₀`, `hk₂`, `hk₃`, `hk0`,
`hmi`. -/
theorem goodCheckPruned_fail_pins_selfTwisted_prob_le (S : Placement G)
    (ℓ' : Dual B (Words B G)) (n₀ : ℕ) (hn₀ : G.lanes₀ = n₀ + 3) (i₀ i₁ : Fin G.pins)
    (hi : i₀ ≠ i₁) (m₀ : Fin (G.deep₀ ⟨0, by omega⟩))
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) {d r : ℕ}
    (htw : SelfTwisted β G.lanes₁ r) (hmr : G.finalWords ≤ 2 ^ r) (hd : d ≤ 2 ^ n)
    (hdm : d ≤ G.finalWords) (hm : 1 < G.finalWords)
    (hN : ∀ u : Final B G, (∀ i : Fin G.finalWords, d ≤ (i : ℕ) → u i = 0) → u ∈ lowFinal S)
    (hqd : G.queries₀ + G.queries₁ ≤ d) (hl₁ : G.lanes₁ < n)
    (hn : 2 ^ (G.lanes₀ + G.lanes₁) * G.finalWords ≤ 2 ^ n) (P₀ P₁ : ℕ)
    (h₀ : G.queries₀ ≤ P₀) (h₁ : G.queries₁ ≤ P₁) (hP₀ : P₀ ≤ 2 ^ n) (hP₁ : P₁ ≤ 2 ^ n)
    (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ))
    (hroom₀ : Room G.queries₀ (2 ^ G.lanes₁ * S.cubeBlocks) G.deep₀ G.pins 0)
    (hq : G.queries₀ + G.pins ≤ 2 ^ G.lanes₁ * S.cubeBlocks) (k₂ k₃ : Fin G.lanes₀)
    (hk₂ : (k₂ : ℕ) + 2 = G.lanes₀) (hk₃ : (k₃ : ℕ) + 1 = G.lanes₀) (hk0 : (k₂ : ℕ) ≠ 0)
    (mi : Fin 2 → Fin (G.deep₀ k₂)) (hmi : Function.Injective mi)
    (hroom₁ : RoomL G.queries₁ (S.cubeBlocks + S.homeBlocks + S.laneBlocks) G.queries₀ G.deep₁
      (G.switchPins + G.deep₀ k₃))
    (z : Fin G.pins → B) (hz : ¬ HeaderBad β P₀ G.lanes₀ i₀ i₁ z) :
    (coinLawPins β P₀ P₁ h₀ h₁ z).toOuterMeasure
        {raw | goodCheckPruned S (novelCoins β raw) ℓ' = false} ≤
      (scalarCount G : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ +
        (((h2Count G.deep₀ 0 * (2 ^ G.lanes₀ * (2 ^ G.lanes₁ * G.finalWords)) : ℕ) : ℝ≥0∞) *
            (Fintype.card B : ℝ≥0∞)⁻¹ +
          ((4 + goodCount (2 ^ (G.lanes₁ + 1) * G.finalWords) (2 ^ G.lanes₁) G.queries₀ G.deep₁
            (G.switchPins + G.deep₀ k₃) : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹) := by
  have hinj := injective_of_not_headerBad hz
  have hn₁ : 2 ^ (G.lanes₁ + 1) * G.finalWords ≤ 2 ^ n :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by omega))).trans hn
  have hl₀ : G.lanes₀ ≤ n := by
    have h1 : 2 ^ (G.lanes₀ + G.lanes₁) ≤ 2 ^ n :=
      (Nat.le_mul_of_pos_right _ (by omega)).trans hn
    have h2 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h1
    omega
  have h := goodCheckPruned_fail_pins_prob_le β P₀ P₁ h₀ h₁ S ℓ' n₀ hn₀ i₀ i₁ m₀ z
    (hinj.ne hi) (mul_ne_one_of_not_headerBad hz) ∅ fun s _ =>
      rankCheckPruned_fail_posOf_pins_prob_le β S hβ hl₀ hn hS hroom₀ hq hP₀ ℓ' z hinj
        (pow_ne_bitsPoint_of_not_headerBad hz) s
        (level₁CheckPruned_fail_prob_le β hβ hl₁ hn₁ S ℓ' z _ _ k₂ k₃ hk₂ hk₃ hk0 mi hmi
          (coinFree_prune_of_selfTwisted β hβ hl₁ htw hmr hd hdm hm (lowFinal S) hN hqd
            (posOf β s.1) (posOf β s.2) (posOf_injective β hβ hP₁ s.2)) hroom₁)
  rwa [MeasureTheory.measure_empty, zero_add] at h

end Check

/-! ## Recovery, for a basis of `F128` -/

section Recovery

attribute [local instance] zmodModule128

variable (β : ℕ → F128) {n : ℕ}

/-- **At Recovery, for a `SelfTwisted` basis of `F128`, no pattern of opened positions is bad
for the pruned singles.** Conditions: `β 0, …, β (n - 1)` are linearly independent over
`ZMod 2` with `16 ≤ n`, and the basis is `SelfTwisted` at the `3` lane bits of level 1 for `8`
elements. -/
theorem recovery_coinFreeBadPruned_eq_empty_of_selfTwisted
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) (hn : 16 ≤ n)
    (htw : SelfTwisted β 3 8) : coinFreeBadPruned β recoveryS (2 ^ 17) (2 ^ 16) = ∅ :=
  coinFreeBadPruned_eq_empty_of_selfTwisted β recoveryS hβ (d := 80) (r := 8)
    (show 3 < n by omega) htw (by decide)
    ((show 80 ≤ 2 ^ 16 by decide).trans (Nat.pow_le_pow_right two_pos hn)) (by decide)
    (by decide) recovery_lowFinal_of_low (2 ^ 17) (2 ^ 16) (Nat.pow_le_pow_right two_pos hn)
    (by decide)

/-- At Recovery the pruned test of level 1 fails with probability at most `155822 / 2 ^ 128`
over the field coins, given its part without a coin, for every basis of `F128` with
`β 0, …, β (n - 1)` linearly independent over `ZMod 2` and `12 ≤ n`.
`Prune.recovery_level₁CheckPruned_fail_prob_le` is the case `beta128`. -/
theorem recovery_level₁CheckPruned_fail_basis_prob_le
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) (hn : 12 ≤ n)
    (ℓ' : Dual F128 (Words F128 Geometry.recovery)) (z : Fin Geometry.recovery.pins → F128)
    (p₀ : Fin Geometry.recovery.queries₀ → F128) (p₁ : Fin Geometry.recovery.queries₁ → F128)
    (hcf : CoinFree (lowFinal recoveryS) (rows₁ β Geometry.recovery p₁)
      (prune (rows₁ β Geometry.recovery p₁) (fixedSingles β Geometry.recovery p₀))) :
    (uniform (FieldIdx Geometry.recovery → F128)).toOuterMeasure
        {f | level₁CheckPruned recoveryS (novelCoins β (rawOf (withPins z f) p₀ p₁)) ℓ' =
          false} ≤ 155822 / 2 ^ 128 := by
  have hn' : 2 ^ (Geometry.recovery.lanes₁ + 1) * Geometry.recovery.finalWords ≤ 2 ^ n :=
    show 2 ^ 12 ≤ 2 ^ n from Nat.pow_le_pow_right two_pos hn
  have h := level₁CheckPruned_fail_prob_le β hβ (show 3 < n by omega) hn'
    recoveryS ℓ' z p₀ p₁ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide)
    ![⟨0, by decide⟩, ⟨1, by decide⟩] (by decide) hcf
    ⟨by decide, by decide, by decide, trivial⟩
  have e : 4 + goodCount (2 ^ (Geometry.recovery.lanes₁ + 1) * Geometry.recovery.finalWords)
      (2 ^ Geometry.recovery.lanes₁) Geometry.recovery.queries₀ Geometry.recovery.deep₁
      (Geometry.recovery.switchPins + Geometry.recovery.deep₀ ⟨3, by decide⟩) = 155822 := by
    decide
  rw [e, mul_inv_card_F128] at h
  exact h

/-- **Completeness of the pruned check at Recovery for one header, for every basis of `F128`.**
`Prune.recovery_goodCheckPruned_fail_pins_struct_prob_le` with `beta128` replaced by a basis
`β` with `β 0, …, β (n - 1)` linearly independent over `ZMod 2` and `17 ≤ n`. No other fact
about `beta128` enters that bound. -/
theorem recovery_goodCheckPruned_fail_pins_basis_struct_prob_le
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) (hn : 17 ≤ n)
    (ℓ' : Dual F128 (Words F128 Geometry.recovery)) (z : Fin Geometry.recovery.pins → F128)
    (hz : ¬ HeaderBad β (2 ^ 17) Geometry.recovery.lanes₀ ⟨0, by decide⟩ ⟨1, by decide⟩ z)
    (Struct : Set (PosSet (2 ^ 17) Geometry.recovery.queries₀ ×
      PosSet (2 ^ 16) Geometry.recovery.queries₁))
    (hcf : coinFreeBadPruned β recoveryS (2 ^ 17) (2 ^ 16) ⊆ Struct) :
    (coinLawPins β (2 ^ 17) (2 ^ 16) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned recoveryS (novelCoins β raw) ℓ' = false} ≤
      (patternLaw (2 ^ 17) (2 ^ 16) (by decide) (by decide)).toOuterMeasure Struct +
        (74 / 2 ^ 128 + (57 * 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128)) := by
  have h64 : 64 ≤ 2 ^ Geometry.recovery.lanes₁ * recoveryS.cubeBlocks := by decide
  have hinj := injective_of_not_headerBad hz
  have hn' : 2 ^ (Geometry.recovery.lanes₀ + Geometry.recovery.lanes₁) *
      Geometry.recovery.finalWords ≤ 2 ^ n :=
    show 2 ^ 15 ≤ 2 ^ n from Nat.pow_le_pow_right two_pos (by omega)
  have h := goodCheckPruned_fail_pins_prob_le β (2 ^ 17) (2 ^ 16) (by decide) (by decide)
    recoveryS ℓ' 1 rfl ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ z (hinj.ne (by decide))
    (mul_ne_one_of_not_headerBad hz) Struct fun s hs =>
      rankCheckPruned_fail_posOf_pins_prob_le β recoveryS hβ (show 4 ≤ n by omega)
        hn' recoveryS_cube_first
        (recovery_room_pins.mono_dim h64) (le_trans (by decide) h64)
        (Nat.pow_le_pow_right two_pos hn) ℓ' z hinj (pow_ne_bitsPoint_of_not_headerBad hz) s
        (recovery_level₁CheckPruned_fail_basis_prob_le β hβ (by omega) ℓ' z _ _
          (not_not.mp fun hbad => hs (hcf hbad)))
  have e₂ : scalarCount Geometry.recovery = 74 := by decide
  have e₃ : h2Count Geometry.recovery.deep₀ 0 *
      (2 ^ Geometry.recovery.lanes₀ * (2 ^ Geometry.recovery.lanes₁ *
        Geometry.recovery.finalWords)) = 57 * 2 ^ 15 := by
    rw [recovery_h2Count_zero]
    rfl
  rw [e₂, e₃, mul_inv_card_F128, mul_inv_card_F128] at h
  refine h.trans_eq ?_
  norm_num

/-- **For a `SelfTwisted` basis of `F128` the pruned check at Recovery fails for one header
with probability at most `74 / 2 ^ 128 + 57 · 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128`**, for
binding points `z` outside `HeaderBad`, under `coinLawPins`. Only the terms of the field coins
are left: no set of positions is counted. Conditions on the basis: `β 0, …, β (n - 1)` are
linearly independent over `ZMod 2` with `17 ≤ n`, and `SelfTwisted β 3 8`. For `beta128` the
second condition fails and the proved bound has the term `687 / 10 ^ 6`
(`Prune.recovery_goodCheckPruned_fail_pins_tier2_prob_le`). The check is the pruned check
without the zero-coin rule of the designed prover, which adds `85 / 2 ^ 128`. -/
theorem recovery_goodCheckPruned_fail_pins_selfTwisted_prob_le
    (hβ : LinearIndependent (ZMod 2) fun i : Fin n => β i) (hn : 17 ≤ n)
    (htw : SelfTwisted β 3 8) (ℓ' : Dual F128 (Words F128 Geometry.recovery))
    (z : Fin Geometry.recovery.pins → F128)
    (hz : ¬ HeaderBad β (2 ^ 17) Geometry.recovery.lanes₀ ⟨0, by decide⟩ ⟨1, by decide⟩ z) :
    (coinLawPins β (2 ^ 17) (2 ^ 16) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned recoveryS (novelCoins β raw) ℓ' = false} ≤
      74 / 2 ^ 128 + (57 * 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128) := by
  have h64 : 64 ≤ 2 ^ Geometry.recovery.lanes₁ * recoveryS.cubeBlocks := by decide
  have hn' : 2 ^ (Geometry.recovery.lanes₀ + Geometry.recovery.lanes₁) *
      Geometry.recovery.finalWords ≤ 2 ^ n :=
    show 2 ^ 15 ≤ 2 ^ n from Nat.pow_le_pow_right two_pos (by omega)
  have h := goodCheckPruned_fail_pins_selfTwisted_prob_le β recoveryS ℓ' 1 rfl ⟨0, by decide⟩
    ⟨1, by decide⟩ (by decide) ⟨0, by decide⟩ hβ (d := 80) (r := 8) htw (by decide)
    ((show 80 ≤ 2 ^ 17 by decide).trans (Nat.pow_le_pow_right two_pos hn))
    (by decide) (by decide) recovery_lowFinal_of_low (by decide) (show 3 < n by omega) hn'
    (2 ^ 17) (2 ^ 16) (by decide) (by decide) (Nat.pow_le_pow_right two_pos hn)
    (Nat.pow_le_pow_right two_pos (by omega)) recoveryS_cube_first
    (recovery_room_pins.mono_dim h64) (le_trans (by decide) h64) ⟨2, by decide⟩ ⟨3, by decide⟩
    (by decide) (by decide) (by decide) ![⟨0, by decide⟩, ⟨1, by decide⟩] (by decide)
    ⟨by decide, by decide, by decide, trivial⟩ z hz
  have e₁ : 4 + goodCount (2 ^ (Geometry.recovery.lanes₁ + 1) * Geometry.recovery.finalWords)
      (2 ^ Geometry.recovery.lanes₁) Geometry.recovery.queries₀ Geometry.recovery.deep₁
      (Geometry.recovery.switchPins + Geometry.recovery.deep₀ ⟨3, by decide⟩) = 155822 := by
    decide
  have e₂ : scalarCount Geometry.recovery = 74 := by decide
  have e₃ : h2Count Geometry.recovery.deep₀ 0 *
      (2 ^ Geometry.recovery.lanes₀ * (2 ^ Geometry.recovery.lanes₁ *
        Geometry.recovery.finalWords)) = 57 * 2 ^ 15 := by
    rw [recovery_h2Count_zero]
    rfl
  rw [e₁, e₂, e₃, mul_inv_card_F128, mul_inv_card_F128, mul_inv_card_F128] at h
  refine h.trans_eq ?_
  norm_num

end Recovery

end PQZcash.Hinoki.ZK.CoinFreeCantor
