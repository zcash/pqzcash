module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod
public import PQZcash.Hinoki.ZK.Uniform

@[expose] public section

/-!
# The fibre lemma: what a linear view leaves of a linear function of uniform pads

A point `p` of a finite vector space over a finite field `F` is uniform. An observer sees a
view of `p` and guesses the value `L p` of a linear map `L`. If, for every value of the view,
the points with that view are a coset of a subspace on which `L` has rank at least `t`, the
guess is right with probability at most `|F|^-t`. This file has no protocol content.

## Results

* `natCard_ker_domRestrict_mul`: rank and nullity of `L` on a subspace `K`, as a count.
* `ncard_coset_inter_mul_le`: in a coset of `K`, the points where `L` has a given value are at
  most the share `|F|^-r` of the coset, `r` the rank of `L` on `K`.
* `guess_prob_le_of_coset_fibres`: **the fibre lemma**, for a view `W` that need not be linear.
  The guess is any function of the view, and the bound is relative to an event `E` of the
  view on which the rank is at least `t`: `Pr[E ∧ L p = g (W p)] ≤ |F|^-t · Pr[E]`.
* `linear_guess_prob_le`, `linear_fibre_prob_le`: the view is a linear map `V`, and `t` is at
  most the rank of `L` on `ker V`. The second form has a fixed guess `y` and a fixed view `v`:
  `Pr[L p = y ∧ V p = v] ≤ |F|^-t · Pr[V p = v]`.
* `affine_guess_prob_le`, `affine_fibre_prob_le`: the same for a word `w₀ + P p` with `w₀`
  fixed: the view and the guessed map are affine in the pads `p`.
* `staged_guess_prob_le`: the view is a first linear map `J` of the word and a second one that
  is chosen by the value of the first (`stagedView`), again relative to an event of the view.
* `value_prob_le`, `affine_value_prob_le`: with no view, a map onto a space of dimension `r`
  takes a fixed value with probability at most `|F|^-r`.
* `finrank_map_ker_mono`: a view that shows less leaves no smaller rank.

## Why the view is not taken linear in the main statement

In the opening, the rows shown after the pins depend on public data that the prefix of the
proof computes from the pins: the weights of the claim. The view is then linear only once the
pins are fixed. Its fibres are still cosets, of a subspace that depends on the view, and this is
all the count uses. `stagedView` has one stage, the order of the coins-first game and of the
programmed random-oracle game, where the coins do not depend on the pads. Coins that are hashes
of earlier disclosed values would need more stages; `guess_prob_le_of_coset_fibres` applies to
such a view as well, once its fibres are shown to be cosets.

## Why the bound is relative to an event of the view

The rank can depend on the view: in the application it drops by one for each field coin that
falls on the position of the column. With `E` the event that `j` coins do, the bound
`|F|^-(t - j) · Pr[E]` keeps the factor `Pr[E]`, which is small. Summed over `j` it gives the
expectation of `|F|^-rank`, where a bound without the factor would give only the worst case.
-/

namespace PQZcash.Hinoki.ZK.Fibre

open PQZcash.Oracle LinearMap Module Submodule
open scoped ENNReal

variable {F V R Ω : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
  [AddCommGroup R] [Module F R]

/-! ## Counting in a coset -/

section Count

variable [Finite V]

/-- Rank and nullity as a count: the vectors of `K` that `L` kills, times `|F|` to the rank of
`L` on `K`, are the vectors of `K`. -/
theorem natCard_ker_domRestrict_mul (K : Submodule F V) (L : V →ₗ[F] R) :
    Nat.card ↥(ker (L.domRestrict K)) * Fintype.card F ^ finrank F ↥(K.map L) = Nat.card ↥K := by
  have h := (L.domRestrict K).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at h
  rw [Module.natCard_eq_pow_finrank (K := F) (V := ↥K),
    Module.natCard_eq_pow_finrank (K := F) (V := ↥(ker (L.domRestrict K))), ← h,
    Nat.card_eq_fintype_card, pow_add, mul_comm]

/-- **Counting in a coset.** Among the points `q` of the coset `p₀ + K`, those with `L q = y`
are at most the share `|F|^-r`, where `r` is the rank of `L` on `K`. -/
theorem ncard_coset_inter_mul_le (K : Submodule F V) (L : V →ₗ[F] R) (p₀ : V) (y : R) :
    {q : V | q - p₀ ∈ K ∧ L q = y}.ncard * Fintype.card F ^ finrank F ↥(K.map L) ≤
      {q : V | q - p₀ ∈ K}.ncard := by
  rcases Set.eq_empty_or_nonempty {q : V | q - p₀ ∈ K ∧ L q = y} with h | ⟨p₁, hp₁, hy⟩
  · rw [h, Set.ncard_empty, zero_mul]
    exact Nat.zero_le _
  -- Both sets are translates: of the kernel of `L` on `K`, and of `K`.
  have e₁ : {q : V | q - p₀ ∈ K ∧ L q = y} =
      Set.range fun k : ↥(ker (L.domRestrict K)) => ((k : ↥K) : V) + p₁ := by
    ext q
    constructor
    · rintro ⟨hq, hqy⟩
      have hk : q - p₁ ∈ K := by
        have := K.sub_mem hq hp₁
        rwa [sub_sub_sub_cancel_right] at this
      refine ⟨⟨⟨q - p₁, hk⟩, ?_⟩, sub_add_cancel q p₁⟩
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply]
      change L (q - p₁) = 0
      rw [map_sub, hqy, hy, sub_self]
    · rintro ⟨k, rfl⟩
      have hk : L ((k : ↥K) : V) = 0 := LinearMap.mem_ker.mp k.2
      refine ⟨?_, ?_⟩
      · have : ((k : ↥K) : V) + p₁ - p₀ = ((k : ↥K) : V) + (p₁ - p₀) := by abel
        change ((k : ↥K) : V) + p₁ - p₀ ∈ K
        rw [this]
        exact K.add_mem (k : ↥K).2 hp₁
      · change L (((k : ↥K) : V) + p₁) = y
        rw [map_add, hk, zero_add, hy]
  have e₂ : {q : V | q - p₀ ∈ K} = Set.range fun k : ↥K => (k : V) + p₀ := by
    ext q
    constructor
    · intro hq
      exact ⟨⟨q - p₀, hq⟩, sub_add_cancel q p₀⟩
    · rintro ⟨k, rfl⟩
      change (k : V) + p₀ - p₀ ∈ K
      rw [add_sub_cancel_right]
      exact k.2
  have i₁ : Function.Injective fun k : ↥(ker (L.domRestrict K)) => ((k : ↥K) : V) + p₁ :=
    fun a b hab => Subtype.ext (Subtype.ext (add_right_cancel hab))
  have i₂ : Function.Injective fun k : ↥K => (k : V) + p₀ :=
    fun a b hab => Subtype.ext (add_right_cancel hab)
  rw [e₁, e₂, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_range_of_injective i₁, Nat.card_range_of_injective i₂]
  exact (natCard_ker_domRestrict_mul K L).le

end Count

/-- A count as a probability bound: `a · c^t ≤ b` gives `a ≤ c^-t · b` in the extended
nonnegative reals. -/
theorem cast_le_inv_pow_mul {a b c t : ℕ} (hc : 0 < c) (h : a * c ^ t ≤ b) :
    (a : ℝ≥0∞) ≤ ((c : ℝ≥0∞)⁻¹) ^ t * b := by
  have hne : (c : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  calc (a : ℝ≥0∞) = ((a * c ^ t : ℕ) : ℝ≥0∞) * ((c : ℝ≥0∞)⁻¹) ^ t := by
        rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, ← mul_pow,
          ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _), one_pow, mul_one]
    _ ≤ (b : ℝ≥0∞) * ((c : ℝ≥0∞)⁻¹) ^ t := by gcongr
    _ = ((c : ℝ≥0∞)⁻¹) ^ t * b := mul_comm _ _

/-! ## The fibre lemma -/

section Guess

variable [Fintype V]

/-- **The fibre lemma.** Let `p` be uniform, `W p` a view of it, `g` a guess of `L p` from the
view and `E` an event of the view. Suppose the points with the view of `p` are the coset of `p`
by a subspace `K (W p)` (`hW`), and `L` has rank at least `t` on each of these subspaces whose
view is in `E` (`ht`). Then `Pr[E ∧ the guess is right] ≤ |F|^-t · Pr[E]`. The view need not be
linear. -/
theorem guess_prob_le_of_coset_fibres (L : V →ₗ[F] R) (W : V → Ω) (K : Ω → Submodule F V)
    (hW : ∀ p q, W q = W p ↔ q - p ∈ K (W p)) (E : Ω → Prop) (t : ℕ)
    (ht : ∀ p, E (W p) → t ≤ finrank F ↥((K (W p)).map L)) (g : Ω → R) :
    (uniform V).toOuterMeasure {p | E (W p) ∧ L p = g (W p)} ≤
      ((Fintype.card F : ℝ≥0∞)⁻¹) ^ t * (uniform V).toOuterMeasure {p | E (W p)} := by
  classical
  have hc : 0 < Fintype.card F := Fintype.card_pos
  -- On each fibre of the view in `E`, the right guesses are at most the share `|F|^-t`.
  have key : ∀ ω, (Finset.univ.filter fun p => W p = ω ∧ E ω ∧ L p = g ω).card *
      Fintype.card F ^ t ≤ (Finset.univ.filter fun p => W p = ω ∧ E ω).card := by
    intro ω
    by_cases hω : (∃ p₀, W p₀ = ω) ∧ E ω
    · obtain ⟨⟨p₀, rfl⟩, hE⟩ := hω
      have h₁ : (Finset.univ.filter fun p => W p = W p₀ ∧ E (W p₀) ∧ L p = g (W p₀)).card =
          {q : V | q - p₀ ∈ K (W p₀) ∧ L q = g (W p₀)}.ncard := by
        rw [Set.ncard_eq_toFinset_card']
        congr 1
        ext q
        simp [hW p₀ q, hE]
      have h₂ : (Finset.univ.filter fun p => W p = W p₀ ∧ E (W p₀)).card =
          {q : V | q - p₀ ∈ K (W p₀)}.ncard := by
        rw [Set.ncard_eq_toFinset_card']
        congr 1
        ext q
        simp [hW p₀ q, hE]
      rw [h₁, h₂]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc (ht p₀ hE))).trans
        (ncard_coset_inter_mul_le _ L p₀ _)
    · have h₁ : (Finset.univ.filter fun p => W p = ω ∧ E ω ∧ L p = g ω) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun p _ hp => hω ⟨⟨p, hp.1⟩, hp.2.1⟩
      rw [h₁, Finset.card_empty, zero_mul]
      exact Nat.zero_le _
  have hfib : ∀ Q : V → Ω → Prop, (Finset.univ.filter fun p => Q p (W p)).card =
      ∑ ω ∈ Finset.univ.image W, (Finset.univ.filter fun p => W p = ω ∧ Q p ω).card := by
    intro Q
    rw [Finset.card_eq_sum_card_fiberwise (f := W) (t := Finset.univ.image W)
      fun p _ => Finset.mem_image_of_mem W (Finset.mem_univ p)]
    refine Finset.sum_congr rfl fun ω _ => ?_
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h2 ▸ h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1 ▸ h2, h1⟩
  have hsum : (Finset.univ.filter fun p => E (W p) ∧ L p = g (W p)).card * Fintype.card F ^ t ≤
      (Finset.univ.filter fun p => E (W p)).card := by
    have h₁ : (Finset.univ.filter fun p => E (W p) ∧ L p = g (W p)).card =
        ∑ ω ∈ Finset.univ.image W,
          (Finset.univ.filter fun p => W p = ω ∧ E ω ∧ L p = g ω).card :=
      by convert hfib fun p ω => E ω ∧ L p = g ω
    have h₂ : (Finset.univ.filter fun p => E (W p)).card =
        ∑ ω ∈ Finset.univ.image W, (Finset.univ.filter fun p => W p = ω ∧ E ω).card :=
      by convert hfib fun _ ω => E ω
    rw [h₁, h₂, Finset.sum_mul]
    exact Finset.sum_le_sum fun ω _ => key ω
  have hset₁ : {p : V | E (W p) ∧ L p = g (W p)}.toFinset =
      Finset.univ.filter fun p => E (W p) ∧ L p = g (W p) := by
    ext p
    simp
  have hset₂ : {p : V | E (W p)}.toFinset = Finset.univ.filter fun p => E (W p) := by
    ext p
    simp
  rw [uniform_apply_set, uniform_apply_set, Set.ncard_eq_toFinset_card',
    Set.ncard_eq_toFinset_card', hset₁, hset₂, ← mul_div_assoc]
  exact ENNReal.div_le_div_right (cast_le_inv_pow_mul hc hsum) _

/-- A bound `Pr[E ∧ X] ≤ c · Pr[E]` with the event `E` always true is the bound
`Pr[X] ≤ c`. -/
theorem prob_le_of_true_and {α : Type*} [Fintype α] [Nonempty α] {X : α → Prop} {c : ℝ≥0∞}
    (h : (uniform α).toOuterMeasure {p | True ∧ X p} ≤
      c * (uniform α).toOuterMeasure {_p | True}) :
    (uniform α).toOuterMeasure {p | X p} ≤ c := by
  have e₁ : {p : α | True ∧ X p} = {p | X p} :=
    Set.ext fun p => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  have e₂ : (uniform α).toOuterMeasure {_p : α | True} = 1 := by
    rw [uniform_apply_set]
    have : {_p : α | True} = Set.univ := Set.ext fun _ => iff_of_true trivial trivial
    rw [this, Set.ncard_univ, Nat.card_eq_fintype_card]
    exact ENNReal.div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
  rwa [e₁, e₂, mul_one] at h

end Guess

/-! ## A linear view -/

section Linear

variable {O : Type*} [AddCommGroup O] [Module F O] [Fintype V]

/-- **The fibre lemma for a linear view.** If `L` has rank at least `t` on the kernel of the
view `A`, a guess of `L p` from `A p` is right with probability at most `|F|^-t`. -/
theorem linear_guess_prob_le (L : V →ₗ[F] R) (A : V →ₗ[F] O) (t : ℕ)
    (ht : t ≤ finrank F ↥((ker A).map L)) (g : O → R) :
    (uniform V).toOuterMeasure {p | L p = g (A p)} ≤ ((Fintype.card F : ℝ≥0∞)⁻¹) ^ t :=
  prob_le_of_true_and (guess_prob_le_of_coset_fibres L A (fun _ => ker A)
    (fun p q => by rw [LinearMap.mem_ker, map_sub, sub_eq_zero]) (fun _ => True) t
    (fun _ _ => ht) g)

/-- **The fibre lemma with a fixed guess and a fixed view.** If `L` has rank at least `t` on
the kernel of `A`, then `Pr[L p = y ∧ A p = v] ≤ |F|^-t · Pr[A p = v]`. -/
theorem linear_fibre_prob_le (L : V →ₗ[F] R) (A : V →ₗ[F] O) (t : ℕ)
    (ht : t ≤ finrank F ↥((ker A).map L)) (y : R) (v : O) :
    (uniform V).toOuterMeasure {p | L p = y ∧ A p = v} ≤
      ((Fintype.card F : ℝ≥0∞)⁻¹) ^ t * (uniform V).toOuterMeasure {p | A p = v} := by
  have hc : 0 < Fintype.card F := Fintype.card_pos
  have hcount : {p : V | L p = y ∧ A p = v}.ncard * Fintype.card F ^ t ≤
      {p : V | A p = v}.ncard := by
    by_cases hv : ∃ p₀, A p₀ = v
    · obtain ⟨p₀, rfl⟩ := hv
      have h₁ : {p : V | L p = y ∧ A p = A p₀} = {q : V | q - p₀ ∈ ker A ∧ L q = y} := by
        ext q
        change L q = y ∧ A q = A p₀ ↔ q - p₀ ∈ ker A ∧ L q = y
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero, and_comm]
      have h₂ : {p : V | A p = A p₀} = {q : V | q - p₀ ∈ ker A} := by
        ext q
        change A q = A p₀ ↔ q - p₀ ∈ ker A
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      rw [h₁, h₂]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc ht)).trans
        (ncard_coset_inter_mul_le _ L p₀ y)
    · have h₁ : {p : V | L p = y ∧ A p = v} = ∅ :=
        Set.eq_empty_of_forall_notMem fun p hp => hv ⟨p, hp.2⟩
      rw [h₁, Set.ncard_empty, zero_mul]
      exact Nat.zero_le _
  rw [uniform_apply_set, uniform_apply_set, ← mul_div_assoc]
  exact ENNReal.div_le_div_right (cast_le_inv_pow_mul hc hcount) _

/-- **With no view.** If `L` is onto a space of dimension `r`, a fixed value is taken with
probability at most `|F|^-r`. -/
theorem value_prob_le (L : V →ₗ[F] R) (hL : Function.Surjective L) (y : R) :
    (uniform V).toOuterMeasure {p | L p = y} ≤ ((Fintype.card F : ℝ≥0∞)⁻¹) ^ finrank F R := by
  refine linear_guess_prob_le L (0 : V →ₗ[F] F) _ (le_of_eq ?_) fun _ => y
  rw [LinearMap.ker_zero, Submodule.map_top, LinearMap.range_eq_top.mpr hL, finrank_top]

omit [Fintype F] in
/-- A view that shows less leaves no smaller rank: if every vector that `A` kills is killed by
`A'`, the rank of `L` on `ker A` is at most its rank on `ker A'`. -/
theorem finrank_map_ker_mono [Module.Finite F R] {O' : Type*} [AddCommGroup O'] [Module F O']
    (L : V →ₗ[F] R) {A : V →ₗ[F] O} {A' : V →ₗ[F] O'} (h : ker A ≤ ker A') :
    finrank F ↥((ker A).map L) ≤ finrank F ↥((ker A').map L) :=
  Submodule.finrank_mono (Submodule.map_mono h)

end Linear

/-! ## A word of fixed data and uniform pads -/

section Affine

variable {Pads O Pins Rest : Type*} [AddCommGroup Pads] [Module F Pads] [Fintype Pads]
  [AddCommGroup O] [Module F O] [AddCommGroup Pins] [Module F Pins]
  [AddCommGroup Rest] [Module F Rest]

/-- **The fibre lemma for a word of fixed data and uniform pads.** The word is `w₀ + P p`. If
`L ∘ P` has rank at least `t` on the kernel of `A ∘ P`, a guess of `L` of the word from `A` of
the word is right with probability at most `|F|^-t`. -/
theorem affine_guess_prob_le (L : V →ₗ[F] R) (A : V →ₗ[F] O) (P : Pads →ₗ[F] V) (t : ℕ)
    (ht : t ≤ finrank F ↥((ker (A ∘ₗ P)).map (L ∘ₗ P))) (w₀ : V) (g : O → R) :
    (uniform Pads).toOuterMeasure {p | L (w₀ + P p) = g (A (w₀ + P p))} ≤
      ((Fintype.card F : ℝ≥0∞)⁻¹) ^ t := by
  have h := linear_guess_prob_le (L ∘ₗ P) (A ∘ₗ P) t ht fun o => g (A w₀ + o) - L w₀
  refine le_of_eq_of_le (congrArg _ (Set.ext fun p => ?_)) h
  change L (w₀ + P p) = g (A (w₀ + P p)) ↔ L (P p) = g (A w₀ + A (P p)) - L w₀
  rw [map_add, map_add, eq_sub_iff_add_eq']

/-- **The same with a fixed guess and a fixed view**:
`Pr[L w = y ∧ A w = v] ≤ |F|^-t · Pr[A w = v]` for the word `w = w₀ + P p`. -/
theorem affine_fibre_prob_le (L : V →ₗ[F] R) (A : V →ₗ[F] O) (P : Pads →ₗ[F] V) (t : ℕ)
    (ht : t ≤ finrank F ↥((ker (A ∘ₗ P)).map (L ∘ₗ P))) (w₀ : V) (y : R) (v : O) :
    (uniform Pads).toOuterMeasure {p | L (w₀ + P p) = y ∧ A (w₀ + P p) = v} ≤
      ((Fintype.card F : ℝ≥0∞)⁻¹) ^ t *
        (uniform Pads).toOuterMeasure {p | A (w₀ + P p) = v} := by
  have h := linear_fibre_prob_le (L ∘ₗ P) (A ∘ₗ P) t ht (y - L w₀) (v - A w₀)
  have e₁ : {p : Pads | L (w₀ + P p) = y ∧ A (w₀ + P p) = v} =
      {p | (L ∘ₗ P) p = y - L w₀ ∧ (A ∘ₗ P) p = v - A w₀} := by
    ext p
    change L (w₀ + P p) = y ∧ A (w₀ + P p) = v ↔ L (P p) = y - L w₀ ∧ A (P p) = v - A w₀
    rw [map_add, map_add, eq_sub_iff_add_eq', eq_sub_iff_add_eq']
  have e₂ : {p : Pads | A (w₀ + P p) = v} = {p | (A ∘ₗ P) p = v - A w₀} := by
    ext p
    change A (w₀ + P p) = v ↔ A (P p) = v - A w₀
    rw [map_add, eq_sub_iff_add_eq']
  rw [e₁, e₂]
  exact h

/-- **With no view**, for a word of fixed data and uniform pads: if `L ∘ P` is onto a space of
dimension `r`, the word has a fixed value of `L` with probability at most `|F|^-r`. -/
theorem affine_value_prob_le (L : V →ₗ[F] R) (P : Pads →ₗ[F] V)
    (hL : Function.Surjective (L ∘ₗ P)) (w₀ : V) (y : R) :
    (uniform Pads).toOuterMeasure {p | L (w₀ + P p) = y} ≤
      ((Fintype.card F : ℝ≥0∞)⁻¹) ^ finrank F R := by
  refine le_of_eq_of_le (congrArg _ (Set.ext fun p => ?_)) (value_prob_le (L ∘ₗ P) hL (y - L w₀))
  change L (w₀ + P p) = y ↔ L (P p) = y - L w₀
  rw [map_add, eq_sub_iff_add_eq']

/-- The view in two stages of the word `w₀ + P p`: the value of `J`, and the value of the map
`Lt h` that the value `h` of `J` chooses. -/
def stagedView (J : V →ₗ[F] Pins) (Lt : Pins → V →ₗ[F] Rest) (P : Pads →ₗ[F] V) (w₀ : V)
    (p : Pads) : Pins × Rest :=
  (J (w₀ + P p), Lt (J (w₀ + P p)) (w₀ + P p))

/-- **The fibre lemma for a view in two stages.** The word is `w₀ + P p` and the view is
`stagedView J Lt P w₀ p`. Let `E` be an event of the view, and let `L ∘ P` have rank at least
`t` on the kernel of `J ∘ P` and `Lt h ∘ P` together, for every view `(h, r)` in `E`. Then a
guess `g` of `L` of the word from the view satisfies
`Pr[E ∧ the guess is right] ≤ |F|^-t · Pr[E]`. -/
theorem staged_guess_prob_le (L : V →ₗ[F] R) (J : V →ₗ[F] Pins) (Lt : Pins → V →ₗ[F] Rest)
    (P : Pads →ₗ[F] V) (E : Pins × Rest → Prop) (t : ℕ)
    (ht : ∀ ω, E ω → t ≤ finrank F ↥((ker ((J.prod (Lt ω.1)) ∘ₗ P)).map (L ∘ₗ P))) (w₀ : V)
    (g : Pins × Rest → R) :
    (uniform Pads).toOuterMeasure
        {p | E (stagedView J Lt P w₀ p) ∧ L (w₀ + P p) = g (stagedView J Lt P w₀ p)} ≤
      ((Fintype.card F : ℝ≥0∞)⁻¹) ^ t *
        (uniform Pads).toOuterMeasure {p | E (stagedView J Lt P w₀ p)} := by
  have h := guess_prob_le_of_coset_fibres (L ∘ₗ P) (stagedView J Lt P w₀)
    (fun ω => ker ((J.prod (Lt ω.1)) ∘ₗ P)) (fun p q => ?_) E t (fun p hp => ht _ hp)
    fun ω => g ω - L w₀
  · refine le_of_eq_of_le (congrArg _ (Set.ext fun p => ?_)) h
    change _ ∧ L (w₀ + P p) = _ ↔ _ ∧ L (P p) = _ - L w₀
    rw [map_add, eq_sub_iff_add_eq']
  · have e : ∀ r : V, J (w₀ + r) = J w₀ + J r := fun r => map_add J w₀ r
    have hker : q - p ∈ ker ((J.prod (Lt (J (w₀ + P p)))) ∘ₗ P) ↔
        J (P q) = J (P p) ∧ Lt (J (w₀ + P p)) (P q) = Lt (J (w₀ + P p)) (P p) := by
      rw [LinearMap.mem_ker]
      change (J (P (q - p)), Lt (J (w₀ + P p)) (P (q - p))) = ((0 : Pins), (0 : Rest)) ↔ _
      rw [Prod.mk.injEq, map_sub, map_sub, map_sub, sub_eq_zero, sub_eq_zero]
    change (J (w₀ + P q), Lt (J (w₀ + P q)) (w₀ + P q)) =
      (J (w₀ + P p), Lt (J (w₀ + P p)) (w₀ + P p)) ↔
        q - p ∈ ker ((J.prod (Lt (J (w₀ + P p)))) ∘ₗ P)
    rw [hker, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨add_left_cancel ((e _).symm.trans (h1.trans (e _))), ?_⟩
      rw [h1] at h2
      generalize Lt (J (w₀ + P p)) = M at h2 ⊢
      rw [map_add, map_add] at h2
      exact add_left_cancel h2
    · rintro ⟨h1, h2⟩
      have h1' : J (w₀ + P q) = J (w₀ + P p) := by rw [e, e, h1]
      refine ⟨h1', ?_⟩
      rw [h1']
      generalize Lt (J (w₀ + P p)) = M at h2 ⊢
      rw [map_add, map_add, h2]

end Affine

end PQZcash.Hinoki.ZK.Fibre
