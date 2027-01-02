module

public import PQZcash.Hinoki.ZK.LeafView
public import PQZcash.Hinoki.ZK.Program

@[expose] public section

/-!
# The field coins that fall on a position: the average over the coins

The bound on a closed column of level 0 is `|B| ^ -(T - u(x))`, where `T = 2 ^ (lanes₀ - 1)` and
`u(x)` counts the field coins that fall on the position `x` (`LeafRank.coinHits`): the binding
points `z` with `z ^ 2 ^ lanes₀ = x` and the DEEP points `ζ` of the first round with
`ζ ^ 2 ^ (lanes₀ - 1) = x`. This file takes the average over these coins when they are
independent and uniform, and the sum over the positions (the closed form in
`notes/drop-salts-lean.md`, § Corrections to the paper proof):
`Σ_x E[|B| ^ -(T - u(x))] ≤ 2 ^ u · N₀ · |B| ^ -T` with `u` the number of coins.

## Results

* `inv_pow_sub_le`: `a ^ (T - c) ≤ a ^ T · |B| ^ c` for `a = |B|⁻¹`, also when `c > T`.
* `expect_hits_le`: for `u` independent uniform coins `z i` and exponents `e i`, the average of
  `|B| ^ -(T - #{i | z i ^ 2 ^ e i = x})` is at most `2 ^ u · |B| ^ -T`. Each coin contributes a
  factor `E[|B| ^ [hit]] ≤ 1 + |B| · Pr[hit] ≤ 2`: in characteristic two `z ↦ z ^ 2 ^ e` is
  injective, so one value at most hits.
* `coinHits_eq_hits`: `coinHits raw k₀ x` is that count for the coins `hitCoins raw k₀`, the
  binding points followed by the DEEP points of round `k₀`.
* `expect_coinHits_le`, `sum_expect_coinHits_le`: the same for `coinHits`, for any law of
  challenges under which the coins `hitCoins` are uniform (`hunif`), one position and then the
  sum over a set of `N₀` positions.
* `roundsProver_leaf_expect_prob_le`: **the leaf bound averaged over the challenges.** For the
  prover in rounds with uniform pads and uniform challenges, the probability that the attempt is in
  an event `E` of its view, that column `j` is closed, and that a string from the view is the
  encoding of column `j`, summed over all columns `j`, is at most
  `m₁ · 2 ^ (pins + deep₀ k₀) · |B| ^ -T`.

## Hypotheses

* `hunif`: the coins that `coinHits` counts are uniform and independent under the law of the
  challenges. It is a hypothesis here because the header reading is generic. At the endpoints'
  reading it is proved: with the decoder `RustDecoder.rustDecoder` at `R₀.withPoints`, the
  binding points are `f128OfBlock` of header blocks and the DEEP points of the first round are
  `f128OfBlock` of distinct blocks of the first challenge of the opening
  (`withPoints_hunif`, `LeafViewEndpoints.lean`). It is false for readings with constant binding
  points, such as those of the miniatures, where the statements are vacuous.
* `hκ`: the coins that the frame reads at the challenges `f` are `novelCoins β (rawOf f)`. For
  the decoder of the Rust this is `RustDecoder.rustFrame_coins`.

## What is not shown

No game, no number of queries and no random-oracle step here: the probabilities are
for one attempt with fixed statement, witness and prover's tape.
-/

namespace PQZcash.Hinoki.ZK.LeafView

open PQZcash.Oracle LinearMap Module Fold Peel Level Disclosures LayoutS Interactive CompactS
  Fibre LeafRank NovelCoins
open scoped ENNReal

/-! ## Independent uniform coins -/

section Hits

variable {B : Type*} [Field B] [Fintype B] [DecidableEq B] [CharP B 2]

omit [DecidableEq B] [CharP B 2] in
/-- `a ^ (T - c) ≤ a ^ T · |B| ^ c` for `a = |B|⁻¹`; when `c > T` the right side is at least
`1`. -/
theorem inv_pow_sub_le (T c : ℕ) :
    ((Fintype.card B : ℝ≥0∞)⁻¹) ^ (T - c) ≤
      ((Fintype.card B : ℝ≥0∞)⁻¹) ^ T * (Fintype.card B : ℝ≥0∞) ^ c := by
  have h0 : (Fintype.card B : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htop : (Fintype.card B : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hone : ((Fintype.card B : ℝ≥0∞)⁻¹) ^ c * (Fintype.card B : ℝ≥0∞) ^ c = 1 := by
    rw [← mul_pow, ENNReal.inv_mul_cancel h0 htop, one_pow]
  have hle : ((Fintype.card B : ℝ≥0∞)⁻¹) ≤ 1 :=
    ENNReal.inv_le_one.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
  calc ((Fintype.card B : ℝ≥0∞)⁻¹) ^ (T - c)
      = ((Fintype.card B : ℝ≥0∞)⁻¹) ^ (T - c) *
          (((Fintype.card B : ℝ≥0∞)⁻¹) ^ c * (Fintype.card B : ℝ≥0∞) ^ c) := by
        rw [hone, mul_one]
    _ = ((Fintype.card B : ℝ≥0∞)⁻¹) ^ (T - c + c) * (Fintype.card B : ℝ≥0∞) ^ c := by
        rw [← mul_assoc, ← pow_add]
    _ ≤ ((Fintype.card B : ℝ≥0∞)⁻¹) ^ T * (Fintype.card B : ℝ≥0∞) ^ c := by
        gcongr ?_ * _
        exact pow_le_pow_of_le_one zero_le hle (by omega)

omit [DecidableEq B] in
/-- At most one field element `z` has `z ^ 2 ^ e = x`, in characteristic two. -/
theorem card_pow_eq_le_one (e : ℕ) (x : B) [DecidablePred fun z : B => z ^ 2 ^ e = x] :
    (Finset.univ.filter fun z : B => z ^ 2 ^ e = x).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun z hz z' hz' => ?_
  rw [Finset.mem_filter] at hz hz'
  have h0 : (z - z') ^ 2 ^ e = 0 := by
    rw [sub_pow_char_pow, hz.2, hz'.2, sub_self]
  exact sub_eq_zero.mp ((pow_eq_zero_iff (pow_ne_zero e two_ne_zero)).mp h0)

/-- The number of coins `z i` that fall on `x`, with the exponents `e i`. -/
def hits {u : ℕ} (e : Fin u → ℕ) (z : Fin u → B) (x : B) : ℕ :=
  (Finset.univ.filter fun i => z i ^ 2 ^ e i = x).card

/-- One coin: `E[|B| ^ [z ^ 2 ^ e = x]] ≤ 2` for a uniform `z`. -/
theorem expect_hit_factor_le (e : ℕ) (x : B) :
    expect (uniform B) (fun z => if z ^ 2 ^ e = x then (Fintype.card B : ℝ≥0∞) else 1) ≤ 2 := by
  have h0 : (Fintype.card B : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htop : (Fintype.card B : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [expect, tsum_fintype]
  simp only [uniform_apply]
  rw [← Finset.mul_sum]
  have hsplit : ∀ z : B, (if z ^ 2 ^ e = x then (Fintype.card B : ℝ≥0∞) else 1) ≤
      1 + (if z ^ 2 ^ e = x then (Fintype.card B : ℝ≥0∞) else 0) := by
    intro z
    split_ifs
    · exact le_add_self
    · rw [add_zero]
  calc (Fintype.card B : ℝ≥0∞)⁻¹ *
        ∑ z : B, (if z ^ 2 ^ e = x then (Fintype.card B : ℝ≥0∞) else 1)
      ≤ (Fintype.card B : ℝ≥0∞)⁻¹ *
        ∑ z : B, (1 + if z ^ 2 ^ e = x then (Fintype.card B : ℝ≥0∞) else 0) :=
        by gcongr with z; exact hsplit z
    _ = (Fintype.card B : ℝ≥0∞)⁻¹ * (Fintype.card B : ℝ≥0∞) +
        (Fintype.card B : ℝ≥0∞)⁻¹ *
          (((Finset.univ.filter fun z : B => z ^ 2 ^ e = x).card : ℝ≥0∞) *
            (Fintype.card B : ℝ≥0∞)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          mul_add, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul]
    _ ≤ 1 + (Fintype.card B : ℝ≥0∞)⁻¹ * (1 * (Fintype.card B : ℝ≥0∞)) := by
        rw [ENNReal.inv_mul_cancel h0 htop]
        gcongr
        exact_mod_cast card_pow_eq_le_one e x
    _ = 2 := by
        rw [one_mul, ENNReal.inv_mul_cancel h0 htop, one_add_one_eq_two]

/-- **The average over independent uniform coins.** For `u` uniform coins `z i` and exponents
`e i`, `E[|B| ^ -(T - #{i | z i ^ 2 ^ e i = x})] ≤ 2 ^ u · |B| ^ -T`. -/
theorem expect_hits_le {u : ℕ} (e : Fin u → ℕ) (T : ℕ) (x : B) :
    expect (uniform (Fin u → B))
        (fun z => ((Fintype.card B : ℝ≥0∞)⁻¹) ^ (T - hits e z x)) ≤
      2 ^ u * ((Fintype.card B : ℝ≥0∞)⁻¹) ^ T := by
  set a : ℝ≥0∞ := (Fintype.card B : ℝ≥0∞)⁻¹
  set f : Fin u → B → ℝ≥0∞ := fun i z => if z ^ 2 ^ e i = x then (Fintype.card B : ℝ≥0∞) else 1
  -- `|B| ^ hits` is the product of the factors of the coins.
  have hprod : ∀ z : Fin u → B, (Fintype.card B : ℝ≥0∞) ^ hits e z x = ∏ i, f i (z i) := by
    intro z
    rw [hits, Finset.card_filter, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [f]
    split_ifs <;> simp
  -- The average of a product of factors of independent coins is the product of the averages.
  have hind : expect (uniform (Fin u → B)) (fun z => ∏ i, f i (z i)) =
      ∏ i, expect (uniform B) (f i) := by
    simp only [expect, tsum_fintype, uniform_apply, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_univ_sum (fun _ => (Finset.univ : Finset B))
      (fun i b => (Fintype.card B : ℝ≥0∞)⁻¹ * f i b), Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_pow, ENNReal.inv_pow]
  calc expect (uniform (Fin u → B)) (fun z => a ^ (T - hits e z x))
      ≤ expect (uniform (Fin u → B))
          (fun z => a ^ T * (Fintype.card B : ℝ≥0∞) ^ hits e z x) :=
        expect_mono fun z _ => inv_pow_sub_le T (hits e z x)
    _ = a ^ T * ∏ i, expect (uniform B) (f i) := by
        rw [expect_const_mul]
        simp only [hprod, hind]
    _ ≤ a ^ T * ∏ _i : Fin u, (2 : ℝ≥0∞) := by
        gcongr with i
        exact expect_hit_factor_le (e i) x
    _ = 2 ^ u * a ^ T := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]

end Hits

/-! ## The coins that `coinHits` counts -/

section CoinHits

variable {B : Type*} [Field B] [Fintype B] [DecidableEq B] [CharP B 2] {G : Geometry}

/-- The coins that `coinHits raw k₀` counts: the binding points, then the DEEP points of round
`k₀`. -/
def hitCoins (raw : Raw B G) (k₀ : Fin G.lanes₀) : Fin (G.pins + G.deep₀ k₀) → B :=
  Fin.append raw.pinPoint (raw.deepPoint₀ k₀)

/-- The exponents of these coins: `lanes₀` for a binding point, `lanes₀ - 1` for a DEEP
point. -/
def hitExps (G : Geometry) (k₀ : Fin G.lanes₀) : Fin (G.pins + G.deep₀ k₀) → ℕ :=
  Fin.append (fun _ => G.lanes₀) (fun _ => G.lanes₀ - 1)

omit [Fintype B] [CharP B 2] in
/-- `coinHits` counts the coins `hitCoins` that fall on `x`. -/
theorem coinHits_eq_hits (raw : Raw B G) (k₀ : Fin G.lanes₀) (x : B) :
    coinHits raw k₀ x = hits (hitExps G k₀) (hitCoins raw k₀) x := by
  rw [coinHits, hits, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_add]
  simp only [hitCoins, hitExps, Fin.append_left, Fin.append_right]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by congr

/-- **The average of the leaf bound over the coins, at one position.** For any law `ν` of
challenges and coins `rawOf` under which the coins `hitCoins` are uniform (`hunif`),
`E[|B| ^ -(T - coinHits)] ≤ 2 ^ (pins + deep₀ k₀) · |B| ^ -T`. -/
theorem expect_coinHits_le {Ch : Type*} (ν : PMF Ch) (rawOf : Ch → Raw B G) (k₀ : Fin G.lanes₀)
    (hunif : ν.map (fun c => hitCoins (rawOf c) k₀) = uniform (Fin (G.pins + G.deep₀ k₀) → B))
    (T : ℕ) (x : B) :
    expect ν (fun c => ((Fintype.card B : ℝ≥0∞)⁻¹) ^ (T - coinHits (rawOf c) k₀ x)) ≤
      2 ^ (G.pins + G.deep₀ k₀) * ((Fintype.card B : ℝ≥0∞)⁻¹) ^ T := by
  have h := expect_hits_le (hitExps G k₀) T x
  rw [← hunif, expect_map] at h
  simpa only [coinHits_eq_hits] using h

/-- **The sum over positions.** Under `hunif`, the averages of the leaf bound over a set `X` of
`N₀` positions sum to at most `N₀ · 2 ^ (pins + deep₀ k₀) · |B| ^ -T`. -/
theorem sum_expect_coinHits_le {Ch : Type*} (ν : PMF Ch) (rawOf : Ch → Raw B G)
    (k₀ : Fin G.lanes₀)
    (hunif : ν.map (fun c => hitCoins (rawOf c) k₀) = uniform (Fin (G.pins + G.deep₀ k₀) → B))
    (T : ℕ) (X : Finset B) :
    ∑ x ∈ X, expect ν (fun c => ((Fintype.card B : ℝ≥0∞)⁻¹) ^ (T - coinHits (rawOf c) k₀ x)) ≤
      X.card * (2 ^ (G.pins + G.deep₀ k₀) * ((Fintype.card B : ℝ≥0∞)⁻¹) ^ T) := by
  calc ∑ x ∈ X, expect ν (fun c => ((Fintype.card B : ℝ≥0∞)⁻¹) ^ (T - coinHits (rawOf c) k₀ x))
      ≤ ∑ _x ∈ X, 2 ^ (G.pins + G.deep₀ k₀) * ((Fintype.card B : ℝ≥0∞)⁻¹) ^ T :=
        Finset.sum_le_sum fun x _ => expect_coinHits_le ν rawOf k₀ hunif T x
    _ = X.card * (2 ^ (G.pins + G.deep₀ k₀) * ((Fintype.card B : ℝ≥0∞)⁻¹) ^ T) := by
        rw [Finset.sum_const, nsmul_eq_mul]

end CoinHits

/-! ## The prover in rounds, averaged over its challenges -/

section Rounds

variable {B : Type} [Field B] [DecidableEq B] [Fintype B] [CharP B 2] [Module (ZMod 2) B]
  {G : Geometry} {Hd C : Type*} [Fintype C] [Inhabited C] {S : Placement G} {ι Pub : Type*}
  [Fintype ι] [DecidableEq ι] {Stmt Wit HC TV CS Ab : Type*} {TP : Type} {Mp : Type*}
  [Inhabited Mp]
  {Γ : PrefixGame B Stmt Wit HC Hd (Fin G.pins → B) TP TV CS Ab Pub (ι → B)}
  {τ : Tapes HC TP TV CS} {nh np : ℕ} {εh εv : ℝ≥0∞} {Pr : PrefixRounds Γ τ nh np C Mp εh εv}
  {D : DataLayout S ι} (piv : Fin G.pins → S.PadIdx) (u : ι)
  {F : Frame B G Hd (Fin G.groups → C)}
  (good : Hd → (Fin G.pins → B) → Hd × Pub × (Fin G.groups → C) → Bool) {n : ℕ}

/-- **The leaf bound for the prover in rounds, averaged over the challenges and summed over the
columns.** Fix the statement, the witness and the prover's tape; the pads and the challenges `f`
are uniform and independent. Let the coins at `f` be `novelCoins β (rawOf f)` (`hκ`), let the
coins that `coinHits` counts be uniform under the law of the challenges (`hunif`), and let
symbol `j` of the code be the evaluation at `pt j` (`hev`). Let `enc` be an injective encoding
of columns (`henc`); for `F128`, `ByteCodec.encodeList` (`encodeList_injective`, in
`LeafViewRust.lean`). Then for every event `E` of the view and every string `str j` that the
view determines, the probability that the attempt is in `E`, column `j` is not opened, and
`str j` is the encoding of column `j`, summed over the columns `j`, is at most
`m₁ · 2 ^ (pins + deep₀ k₀) · |B| ^ -(2 ^ (lanes₀ - 1))`. -/
theorem roundsProver_leaf_expect_prob_le (β : ℕ → B)
    (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i))
    (hS : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ)) (k₀ : Fin G.lanes₀) (hk₀ : (k₀ : ℕ) = 0)
    (hroom : G.queries₀ + G.pins + G.deep₀ k₀ + 1 ≤ 2 ^ G.lanes₁ * S.cubeBlocks)
    (hn : 2 ^ G.lanes₁ * S.cubeBlocks ≤ 2 ^ n) (hF : F.InRounds) {m₁ m₂ : ℕ}
    (K : ColumnCode B G Hd (Fin G.groups → C) m₁ m₂) (pt : Fin m₁ → B)
    (hev : ∀ j, K.ev₀ j = evalPt (shiftPoint β 0 G.lanes₁ G.finalWords (pt j)))
    (x : Stmt) (w : Wit) (s : TP) (rawOf : (Fin (nh + np + G.groups) → C) → Raw B G)
    (hκ : ∀ f, F.coins (Γ.header x (Pr.headerCoins (List.ofFn f)))
      (groupsOf G (nh + np) (List.ofFn f)) = novelCoins β (rawOf f))
    (hunif : (uniform (Fin (nh + np + G.groups) → C)).map (fun f => hitCoins (rawOf f) k₀) =
      uniform (Fin (G.pins + G.deep₀ k₀) → B))
    {Str : Type*} (enc : List B → Str) (henc : Function.Injective enc)
    (E : Rounds.View (RoundMsg (Fin G.pins → B) Mp B) C (Option (StagedView B G Hd Ab Pub C)) →
      Prop)
    (str : Rounds.View (RoundMsg (Fin G.pins → B) Mp B) C (Option (StagedView B G Hd Ab Pub C)) →
      Fin m₁ → Str) :
    ∑ j : Fin m₁, expect (uniform (Fin (nh + np + G.groups) → C)) (fun f =>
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
  calc ∑ j : Fin m₁, expect (uniform (Fin (nh + np + G.groups) → C)) (fun f =>
        (uniform (S.PadIdx → B)).toOuterMeasure
          {p | E ((roundsProver Γ Pr D piv u F good x w).view (s, p) (List.ofFn f)) ∧
            (∀ a, (rawOf f).pos₀ a ≠ pt j) ∧
            enc (rows₁ Γ D K x w (s, p) j) =
              str ((roundsProver Γ Pr D piv u F good x w).view (s, p) (List.ofFn f)) j})
      ≤ ∑ _j : Fin m₁,
          2 ^ (G.pins + G.deep₀ k₀) * ((Fintype.card B : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1) :=
        Finset.sum_le_sum fun j _ => (expect_mono fun f _ => hfix j f).trans
          (expect_coinHits_le _ rawOf k₀ hunif _ (pt j))
    _ = m₁ * (2 ^ (G.pins + G.deep₀ k₀) * ((Fintype.card B : ℝ≥0∞)⁻¹) ^ 2 ^ (G.lanes₀ - 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Rounds

end PQZcash.Hinoki.ZK.LeafView
