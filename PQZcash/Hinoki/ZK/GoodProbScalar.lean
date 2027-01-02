module

public import Mathlib.Algebra.CharP.Reduced
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import PQZcash.Hinoki.ZK.GoodCheck
public import PQZcash.Hinoki.ZK.GoodProbCoins

@[expose] public section

/-!
# How often the scalar part of the public check fails

`GoodCheck.scalarCheck` is the part of the public check that tests scalars only: the fold
challenges and batching scalars of level 0, `Fold.delta` of every batched vector at every round,
and the determinants of `Level0.LinkDet`. This file bounds the probability that it fails for
uniform field coins, for any opened positions. This is a statement of completeness. Hiding is
exact given the check and is not touched here.

## Results

* `nonzeroCheck_of_nonzero`, `deltaCheck_of_forall`, `rigidCheck_of_linkDet`: the three tests
  pass when the predicates they test hold. `GoodCheck` proves the other direction only.
* `link_det3`: the `3 × 3` determinant of `Level0.LinkDet` for three vectors in the round after
  their first is `w₀ w₁ w₂ s² (D₂ - (x + 1) D₁) / (δ₀ δ₁ δ₂)`. Here `x` is the challenge of
  the last round, and `D₁`, `D₂` are determinants in the challenge of the round before and in
  the directions of the three vectors (`linkD1`, `linkD2`). So it is affine in `x`.
* `linkDet_tail_of_linkCond`: `Level0.LinkDet` from closed conditions on three batched vectors
  (`LinkCond`), by induction on the rounds with `Level0.link_mul_wt_sub`.
* `scalarCheck_of_scalarCond`: for the coins of the novel basis in characteristic 2, at a
  geometry with at least three rounds at level 0, two binding points and one DEEP point in the
  first round, `scalarCheck` passes under the closed conditions `ScalarCond` on the field
  elements. The three vectors are two binding points and that DEEP point.

The bound on the probability is `scalarCheck_fail_prob_le`, in `GoodProbScalarBound`.
-/

namespace PQZcash.Hinoki.ZK.GoodProb

open Fold Peel Level Disclosures LayoutS GoodCheck NovelCoins

/-! ## The tests pass when the predicates hold -/

section Converse

variable {B M : Type*} [Field B] [DecidableEq B] [AddCommGroup M] [Module B M]

/-- `nonzeroCheck` passes when the coins satisfy `Level0.Nonzero`. -/
theorem nonzeroCheck_of_nonzero {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep)
    (h : Level0.Nonzero c) : nonzeroCheck c = true := by
  refine List.all_eq_true.mpr fun k _ => ?_
  simp [(h k).1, (h k).2]

/-- `deltaCheck` passes when `Fold.delta` is nonzero for every batched vector and every DEEP
point at every round after it was batched. -/
theorem deltaCheck_of_forall : ∀ {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep)
    (st : Level0.Batch B M L) (en : List st.Q),
    (∀ t q, delta (c.x t) ((st.pt q).1 t) ≠ 0) →
    (∀ k t : Fin L, k < t → ∀ m, delta (c.x t) (c.dir k m t) ≠ 0) → deltaCheck c st en = true
  | 0, _, _, _, _, _, _ => rfl
  | L + 1, deep, c, st, en, h1, h2 => by
    simp only [deltaCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun q _ => h1 0 q, deltaCheck_of_forall c.tail (st.next c) _ ?_ ?_⟩
    · intro t (q : st.Q ⊕ Fin (deep 0))
      rcases q with q | m
      · exact h1 t.succ q
      · exact h2 0 t.succ (Fin.succ_pos t) m
    · intro k t hkt m
      exact h2 k.succ t.succ (Fin.succ_lt_succ_iff.mpr hkt) m

/-- `linkDetCheck` passes when `Level0.LinkDet` holds, the list `en` holds every batched vector,
and the flags `nf` mark every vector that is not fresh. `rigidCheck_of_linkDet` applies it from
the second round on. -/
theorem linkDetCheck_of_linkDet : ∀ {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep)
    (st : Level0.Batch B M L) (en : List st.Q) (nf : st.Q → Bool), (∀ q, q ∈ en) →
    (∀ q, ¬ st.fresh q → nf q = true) → Level0.LinkDet c st → linkDetCheck c st en nf = true
  | 0, _, _, _, _, _, _, _, h => h.elim
  | 1, _, c, st, en, nf, hen, hnf, ⟨q₁, q₂, q₃, f₁, f₂, f₃, hd⟩ => by
    simp only [linkDetCheck, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨q₁, hen q₁, q₂, hen q₂, q₃, hen q₃, ⟨⟨⟨hnf _ f₁, hnf _ f₂⟩, hnf _ f₃⟩, hd⟩⟩
  | L + 2, deep, c, st, en, nf, hen, hnf, ⟨⟨q₁, q₂, f₁, f₂, hd⟩, hnext⟩ => by
    simp only [linkDetCheck, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨q₁, hen q₁, q₂, hen q₂, ⟨⟨hnf _ f₁, hnf _ f₂⟩, hd⟩⟩,
      linkDetCheck_of_linkDet c.tail (st.next c) _ _ (mem_nextEnum c st hen) ?_ hnext⟩
    intro (q : st.Q ⊕ Fin (deep 0)) hq
    rcases q with q | m
    · rfl
    · exact (hq trivial).elim

/-- `rigidCheck` passes when `Level0.LinkDet` holds from the second round on. -/
theorem rigidCheck_of_linkDet {L : ℕ} {deep : Fin (L + 1) → ℕ} (c : Coins B M (L + 1) deep)
    (st : Level0.Batch B M (L + 1)) (en : List st.Q) (hen : ∀ q, q ∈ en)
    (h : Level0.LinkDet c.tail (st.next c)) : rigidCheck c st en = true := by
  refine linkDetCheck_of_linkDet c.tail (st.next c) _ _ (mem_nextEnum c st hen) ?_ h
  intro (q : st.Q ⊕ Fin (deep 0)) hq
  rcases q with q | m
  · rfl
  · exact (hq trivial).elim

end Converse

/-! ## The determinant of the last round -/

section Det

variable {B : Type*} [Field B]

/-- The determinant of the rows `(a i, b i, c i)`, in the form of `Level0.LinkDet`. -/
def det3 (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : B) : B :=
  a₁ * (b₂ * c₃ - b₃ * c₂) - b₁ * (a₂ * c₃ - a₃ * c₂) + c₁ * (a₂ * b₃ - a₃ * b₂)

/-- The product `θ δ` of `notes/coverage.md` (`Fold.theta`, `Fold.delta`) for the direction `p`,
as a function of `y = x² + x`. -/
def linkT (y p : B) : B := p + y * (1 + p) ^ 2

/-- The factor of the last challenge in the determinant of the last round. `p` are the
directions of the three vectors on the bit folded before, `r` those on the last bit. -/
def linkD1 (y : B) (p r : Fin 3 → B) : B :=
  det3 ((1 + p 0) ^ 2 * (1 + r 0)) (linkT y (p 0)) (linkT y (p 0) * (1 + r 0))
    ((1 + p 1) ^ 2 * (1 + r 1)) (linkT y (p 1)) (linkT y (p 1) * (1 + r 1))
    ((1 + p 2) ^ 2 * (1 + r 2)) (linkT y (p 2)) (linkT y (p 2) * (1 + r 2))

/-- The part of the determinant of the last round that is free of the last challenge. -/
def linkD2 (y : B) (p r : Fin 3 → B) : B :=
  det3 ((1 + p 0) ^ 2) (linkT y (p 0)) (linkT y (p 0) * (1 + r 0))
    ((1 + p 1) ^ 2) (linkT y (p 1)) (linkT y (p 1) * (1 + r 1))
    ((1 + p 2) ^ 2) (linkT y (p 2)) (linkT y (p 2) * (1 + r 2))

/-- The part of `linkD2` that is free of `y`. -/
def linkE0 (p r : Fin 3 → B) : B :=
  det3 ((1 + p 0) ^ 2) (p 0) (p 0 * (1 + r 0)) ((1 + p 1) ^ 2) (p 1) (p 1 * (1 + r 1))
    ((1 + p 2) ^ 2) (p 2) (p 2 * (1 + r 2))

/-- The factor of `y` in `linkD2`. -/
def linkE1 (p r : Fin 3 → B) : B :=
  det3 ((1 + p 0) ^ 2) (p 0) ((1 + p 0) ^ 2 * (1 + r 0)) ((1 + p 1) ^ 2) (p 1)
    ((1 + p 1) ^ 2 * (1 + r 1)) ((1 + p 2) ^ 2) (p 2) ((1 + p 2) ^ 2 * (1 + r 2))

/-- `linkD2` is affine in `y`: the constant term is `linkE0` and the factor of `y` is `linkE1`,
whose roots `GoodProbScalarBound` counts. -/
theorem linkD2_eq (y : B) (p r : Fin 3 → B) : linkD2 y p r = linkE0 p r + y * linkE1 p r := by
  simp only [linkD2, linkE0, linkE1, det3, linkT]
  generalize p 0 = p0, p 1 = p1, p 2 = p2, r 0 = r0, r 1 = r1, r 2 = r2
  ring

set_option maxRecDepth 10000 in
/-- **The determinant of the last round, in closed form.** For three vectors with scalars `w`
before the round `x'`, directions `p` on the bit of that round and `r` on the bit of the last
round `x`, and batching scalar `s`, the rows `(link δ, wt δ, wt (1 + r))` of `Level0.LinkDet`
have the determinant `w₀ w₁ w₂ s² (D₂ - (x + 1) D₁) / (δ'₀ δ'₁ δ'₂)`. -/
theorem link_det3 (s x' x : B) (w p r : Fin 3 → B) (hδ : ∀ i, delta x' (p i) ≠ 0) :
    det3
      (w 0 * (1 + p 0) ^ 2 / delta x' (p 0) * delta x (r 0))
      (s * theta x' (p 0) * w 0 * delta x (r 0)) (s * theta x' (p 0) * w 0 * (1 + r 0))
      (w 1 * (1 + p 1) ^ 2 / delta x' (p 1) * delta x (r 1))
      (s * theta x' (p 1) * w 1 * delta x (r 1)) (s * theta x' (p 1) * w 1 * (1 + r 1))
      (w 2 * (1 + p 2) ^ 2 / delta x' (p 2) * delta x (r 2))
      (s * theta x' (p 2) * w 2 * delta x (r 2)) (s * theta x' (p 2) * w 2 * (1 + r 2)) =
    w 0 * w 1 * w 2 * s ^ 2 *
        (linkD2 (x' * (x' + 1)) p r - (x + 1) * linkD1 (x' * (x' + 1)) p r) /
      (delta x' (p 0) * delta x' (p 1) * delta x' (p 2)) := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 3 → B, ∀ i, w i = k i * delta x' (p i) :=
    ⟨fun i => w i / delta x' (p i), fun i => (div_mul_cancel₀ _ (hδ i)).symm⟩
  have hc : ∀ i, k i * delta x' (p i) * (1 + p i) ^ 2 / delta x' (p i) = k i * (1 + p i) ^ 2 :=
    fun i => by rw [mul_right_comm, mul_div_assoc, div_self (hδ i), mul_one]
  have main : det3
      (k 0 * (1 + p 0) ^ 2 * delta x (r 0))
      (s * theta x' (p 0) * (k 0 * delta x' (p 0)) * delta x (r 0))
      (s * theta x' (p 0) * (k 0 * delta x' (p 0)) * (1 + r 0))
      (k 1 * (1 + p 1) ^ 2 * delta x (r 1))
      (s * theta x' (p 1) * (k 1 * delta x' (p 1)) * delta x (r 1))
      (s * theta x' (p 1) * (k 1 * delta x' (p 1)) * (1 + r 1))
      (k 2 * (1 + p 2) ^ 2 * delta x (r 2))
      (s * theta x' (p 2) * (k 2 * delta x' (p 2)) * delta x (r 2))
      (s * theta x' (p 2) * (k 2 * delta x' (p 2)) * (1 + r 2)) =
      k 0 * k 1 * k 2 * s ^ 2 *
        (linkD2 (x' * (x' + 1)) p r - (x + 1) * linkD1 (x' * (x' + 1)) p r) := by
    simp only [det3, linkD1, linkD2, linkT, Fold.delta, Fold.theta]
    generalize p 0 = p0, p 1 = p1, p 2 = p2, r 0 = r0, r 1 = r1, r 2 = r2, k 0 = k0, k 1 = k1,
      k 2 = k2
    ring
  rw [hk 0, hk 1, hk 2, hc 0, hc 1, hc 2, main,
    eq_div_iff (mul_ne_zero (mul_ne_zero (hδ 0) (hδ 1)) (hδ 2))]
  ring

end Det

/-! ## `LinkDet` from closed conditions on three vectors -/

section Link

variable {B M : Type*} [Field B] [AddCommGroup M] [Module B M]

/-- Closed conditions on three batched vectors `q 0`, `q 1`, `q 2` under which `Level0.LinkDet`
holds from the next round on: the batching scalars are nonzero, `δ` and `θ` are nonzero for the
three vectors at every round, their scalars are nonzero, the first two have different
directions with product other than `1` on every bit, and the determinant of the last round in
the closed form of `link_det3` is nonzero. -/
structure LinkCond {L : ℕ} {deep : Fin (L + 2) → ℕ} (c : Coins B M (L + 2) deep)
    (st : Level0.Batch B M (L + 2)) (q : Fin 3 → st.Q) : Prop where
  hscale : ∀ t, c.scale t ≠ 0
  hdelta : ∀ t i, delta (c.x t) ((st.pt (q i)).1 t) ≠ 0
  htheta : ∀ t i, theta (c.x t) ((st.pt (q i)).1 t) ≠ 0
  hwt : ∀ i, st.wt (q i) ≠ 0
  hne : ∀ t, (st.pt (q 0)).1 t ≠ (st.pt (q 1)).1 t
  hmul : ∀ t, (st.pt (q 0)).1 t * (st.pt (q 1)).1 t ≠ 1
  hdet : linkD2 (c.x (Fin.last L).castSucc * (c.x (Fin.last L).castSucc + 1))
      (fun i => (st.pt (q i)).1 (Fin.last L).castSucc)
      (fun i => (st.pt (q i)).1 (Fin.last (L + 1))) -
    (c.x (Fin.last (L + 1)) + 1) *
      linkD1 (c.x (Fin.last L).castSucc * (c.x (Fin.last L).castSucc + 1))
        (fun i => (st.pt (q i)).1 (Fin.last L).castSucc)
        (fun i => (st.pt (q i)).1 (Fin.last (L + 1))) ≠ 0

/-- The conditions `LinkCond` pass to the next round. -/
theorem LinkCond.tail {L : ℕ} {deep : Fin (L + 3) → ℕ} {c : Coins B M (L + 3) deep}
    {st : Level0.Batch B M (L + 3)} {q : Fin 3 → st.Q} (h : LinkCond c st q) :
    LinkCond c.tail (st.next c) (fun i => (Sum.inl (q i) : st.Q ⊕ Fin (deep 0))) where
  hscale t := h.hscale t.succ
  hdelta t i := h.hdelta t.succ i
  htheta t i := h.htheta t.succ i
  hwt i := mul_ne_zero (mul_ne_zero (h.hscale 0) (h.htheta 0 i)) (h.hwt i)
  hne t := h.hne t.succ
  hmul t := h.hmul t.succ
  hdet := h.hdet

/-- The `2 × 2` determinant of `Level0.LinkDet` for two vectors in the round after their first
is nonzero, from `Level0.link_mul_wt_sub`. -/
theorem link_pair_ne_zero {L : ℕ} {deep : Fin (L + 2) → ℕ} (c : Coins B M (L + 2) deep)
    (st : Level0.Batch B M (L + 2)) (q₁ q₂ : st.Q) (hs : c.scale 0 ≠ 0)
    (h₁ : delta (c.x 0) ((st.pt q₁).1 0) ≠ 0) (h₂ : delta (c.x 0) ((st.pt q₂).1 0) ≠ 0)
    (h₁' : delta (c.x 1) ((st.pt q₁).1 1) ≠ 0) (h₂' : delta (c.x 1) ((st.pt q₂).1 1) ≠ 0)
    (hw₁ : st.wt q₁ ≠ 0) (hw₂ : st.wt q₂ ≠ 0) (hne : (st.pt q₁).1 0 ≠ (st.pt q₂).1 0)
    (hmul : (st.pt q₁).1 0 * (st.pt q₂).1 0 ≠ 1) :
    (st.next c).link (Sum.inl q₁) * delta (c.x 1) ((st.pt q₁).1 1) *
        ((st.next c).wt (Sum.inl q₂) * delta (c.x 1) ((st.pt q₂).1 1)) -
      (st.next c).wt (Sum.inl q₁) * delta (c.x 1) ((st.pt q₁).1 1) *
        ((st.next c).link (Sum.inl q₂) * delta (c.x 1) ((st.pt q₂).1 1)) ≠ 0 := by
  have e := Level0.link_mul_wt_sub c st q₁ q₂ h₁ h₂
  have hne' : (st.next c).link (Sum.inl q₁) * (st.next c).wt (Sum.inl q₂) -
      (st.next c).wt (Sum.inl q₁) * (st.next c).link (Sum.inl q₂) ≠ 0 := by
    rw [e]
    refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs hw₁) hw₂)
      (sub_ne_zero.mpr (Ne.symm hne))) (sub_ne_zero.mpr (Ne.symm hmul))) (mul_ne_zero h₁ h₂)
  intro h0
  refine mul_ne_zero (mul_ne_zero h₁' h₂') hne' ?_
  linear_combination h0

/-- **`LinkDet` from the closed conditions.** Under `LinkCond` for three batched vectors,
`Level0.LinkDet` holds from the next round on: its `2 × 2` determinants are those of the first
two vectors and its `3 × 3` determinant is that of the three. -/
theorem linkDet_tail_of_linkCond : ∀ {L : ℕ} {deep : Fin (L + 2) → ℕ}
    (c : Coins B M (L + 2) deep) (st : Level0.Batch B M (L + 2)) (q : Fin 3 → st.Q),
    LinkCond c st q → Level0.LinkDet c.tail (st.next c)
  | 0, deep, c, st, q, h => by
    have key := link_det3 (c.scale 0) (c.x 0) (c.x 1) (fun i => st.wt (q i))
      (fun i => (st.pt (q i)).1 0) (fun i => (st.pt (q i)).1 1) (fun i => h.hdelta 0 i)
    have hne : c.scale 0 ≠ 0 := h.hscale 0
    have hrhs : st.wt (q 0) * st.wt (q 1) * st.wt (q 2) * c.scale 0 ^ 2 *
        (linkD2 (c.x 0 * (c.x 0 + 1)) (fun i => (st.pt (q i)).1 0) (fun i => (st.pt (q i)).1 1) -
          (c.x 1 + 1) * linkD1 (c.x 0 * (c.x 0 + 1)) (fun i => (st.pt (q i)).1 0)
            (fun i => (st.pt (q i)).1 1)) /
        (delta (c.x 0) ((st.pt (q 0)).1 0) * delta (c.x 0) ((st.pt (q 1)).1 0) *
          delta (c.x 0) ((st.pt (q 2)).1 0)) ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (h.hwt 0) (h.hwt 1))
        (h.hwt 2)) (pow_ne_zero 2 hne)) h.hdet)
        (mul_ne_zero (mul_ne_zero (h.hdelta 0 0) (h.hdelta 0 1)) (h.hdelta 0 2))
    exact ⟨(Sum.inl (q 0) : st.Q ⊕ Fin (deep 0)), (Sum.inl (q 1) : st.Q ⊕ Fin (deep 0)),
      (Sum.inl (q 2) : st.Q ⊕ Fin (deep 0)), fun hf => hf, fun hf => hf, fun hf => hf,
      fun h0 => hrhs (key.symm.trans h0)⟩
  | L + 1, deep, c, st, q, h => by
    refine ⟨⟨(Sum.inl (q 0) : st.Q ⊕ Fin (deep 0)), (Sum.inl (q 1) : st.Q ⊕ Fin (deep 0)),
      fun hf => hf, fun hf => hf, ?_⟩, linkDet_tail_of_linkCond c.tail (st.next c) _ h.tail⟩
    exact link_pair_ne_zero c st (q 0) (q 1) (h.hscale 0) (h.hdelta 0 0) (h.hdelta 0 1)
      (h.hdelta 1 0) (h.hdelta 1 1) (h.hwt 0) (h.hwt 1) (h.hne 0) (h.hmul 0)

end Link

/-! ## The scalar tests of a level from closed conditions -/

section Tests

variable {B M : Type*} [Field B] [DecidableEq B] [AddCommGroup M] [Module B M]

/-- **The scalar tests of a level from closed conditions.** For a level with at least three
rounds, two batched vectors `i₀`, `i₁` and a DEEP point `m₀` of the first round, the tests
`nonzeroCheck`, `deltaCheck` and `rigidCheck` pass when the challenges and scalars are nonzero,
`δ` is nonzero for every vector at every round after it is batched, `θ` is nonzero for the three
vectors, their scalars are nonzero, `i₀` and `i₁` have different directions with product other
than `1` on every bit, and the determinant of the last round in the closed form of `link_det3`
is nonzero. -/
theorem scalarTests_of_cond {n : ℕ} {deep : Fin (n + 3) → ℕ} (c : Coins B M (n + 3) deep)
    (st : Level0.Batch B M (n + 3)) (en : List st.Q) (hen : ∀ q, q ∈ en) (i₀ i₁ : st.Q)
    (m₀ : Fin (deep 0)) (hnz : Level0.Nonzero c)
    (hδ : ∀ t q, delta (c.x t) ((st.pt q).1 t) ≠ 0)
    (hδ' : ∀ k t : Fin (n + 3), k < t → ∀ m, delta (c.x t) (c.dir k m t) ≠ 0)
    (hθ₀ : ∀ t, theta (c.x t) ((st.pt i₀).1 t) ≠ 0)
    (hθ₁ : ∀ t, theta (c.x t) ((st.pt i₁).1 t) ≠ 0)
    (hθ₂ : ∀ t, theta (c.x t) (c.dir 0 m₀ t) ≠ 0)
    (hw₀ : st.wt i₀ ≠ 0) (hw₁ : st.wt i₁ ≠ 0) (hw₂ : c.coeff 0 m₀ ≠ 0)
    (hne : ∀ t, (st.pt i₀).1 t ≠ (st.pt i₁).1 t)
    (hmul : ∀ t, (st.pt i₀).1 t * (st.pt i₁).1 t ≠ 1)
    (hdet : linkD2 (c.x ⟨n + 1, by omega⟩ * (c.x ⟨n + 1, by omega⟩ + 1))
        ![(st.pt i₀).1 ⟨n + 1, by omega⟩, (st.pt i₁).1 ⟨n + 1, by omega⟩,
          c.dir 0 m₀ ⟨n + 1, by omega⟩]
        ![(st.pt i₀).1 (Fin.last (n + 2)), (st.pt i₁).1 (Fin.last (n + 2)),
          c.dir 0 m₀ (Fin.last (n + 2))] -
      (c.x (Fin.last (n + 2)) + 1) *
        linkD1 (c.x ⟨n + 1, by omega⟩ * (c.x ⟨n + 1, by omega⟩ + 1))
          ![(st.pt i₀).1 ⟨n + 1, by omega⟩, (st.pt i₁).1 ⟨n + 1, by omega⟩,
            c.dir 0 m₀ ⟨n + 1, by omega⟩]
          ![(st.pt i₀).1 (Fin.last (n + 2)), (st.pt i₁).1 (Fin.last (n + 2)),
            c.dir 0 m₀ (Fin.last (n + 2))] ≠ 0) :
    nonzeroCheck c = true ∧ deltaCheck c st en = true ∧ rigidCheck c st en = true := by
  refine ⟨nonzeroCheck_of_nonzero c hnz, deltaCheck_of_forall c st en hδ hδ',
    rigidCheck_of_linkDet c st en hen ?_⟩
  refine ⟨⟨(Sum.inl i₀ : st.Q ⊕ Fin (deep 0)), (Sum.inl i₁ : st.Q ⊕ Fin (deep 0)),
    fun hf => hf, fun hf => hf, ?_⟩,
    linkDet_tail_of_linkCond c.tail (st.next c)
      (![Sum.inl i₀, Sum.inl i₁, Sum.inr m₀] : Fin 3 → st.Q ⊕ Fin (deep 0)) ?_⟩
  · exact link_pair_ne_zero c st i₀ i₁ (hnz 0).2 (hδ 0 i₀) (hδ 0 i₁) (hδ 1 i₀) (hδ 1 i₁) hw₀ hw₁
      (hne 0) (hmul 0)
  · refine ⟨fun t => (hnz t.succ).2, fun t i => ?_, fun t i => ?_, fun i => ?_,
      fun t => hne t.succ, fun t => hmul t.succ, ?_⟩
    · fin_cases i
      · exact hδ t.succ i₀
      · exact hδ t.succ i₁
      · exact hδ' 0 t.succ (Fin.succ_pos t) m₀
    · fin_cases i
      · exact hθ₀ t.succ
      · exact hθ₁ t.succ
      · exact hθ₂ t.succ
    · fin_cases i
      · exact mul_ne_zero (mul_ne_zero (hnz 0).2 (hθ₀ 0)) hw₀
      · exact mul_ne_zero (mul_ne_zero (hnz 0).2 (hθ₁ 0)) hw₁
      · exact hw₂
    · simp only [linkD1, linkD2] at hdet ⊢
      exact hdet

end Tests

/-! ## The scalar check of the coins of the novel basis -/

section Novel

variable {B : Type*} [Field B] (β : ℕ → B) {G : Geometry}

omit β in
/-- In characteristic 2 the map `z ↦ z ^ 2 ^ n` is injective. -/
theorem pow_two_pow_injective [CharP B 2] (n : ℕ) : Function.Injective fun z : B => z ^ 2 ^ n := by
  have : ExpChar B 2 := ExpChar.prime Nat.prime_two
  intro a b h
  exact iterateFrobenius_inj B 2 n (by simpa [iterateFrobenius_def] using h)

/-- Closed conditions on the field elements `raw` of an opening under which the scalar check
passes, at a geometry with `n + 3` rounds at level 0, for two binding points `i₀`, `i₁` and a
DEEP point `m₀` of the first round. Each field is the nonvanishing of a scalar, and
`scalarCond_fail_prob_le` counts the roots of each in one coin. -/
structure ScalarCond (raw : Raw B G) (n : ℕ) (hn : G.lanes₀ = n + 3) (i₀ i₁ : Fin G.pins)
    (m₀ : Fin (G.deep₀ ⟨0, by omega⟩)) : Prop where
  /-- The fold challenges of level 0 are nonzero. -/
  hx : ∀ k, raw.x₀ k ≠ 0
  /-- The batching scalars of level 0 are nonzero. -/
  hscale : ∀ k, raw.scale₀ k ≠ 0
  /-- The scalar at the switch is nonzero. -/
  hswitch : raw.switchScale ≠ 0
  /-- `δ ≠ 0` for every binding point at every round. -/
  hpin : ∀ (t : Fin G.lanes₀) (i : Fin G.pins),
    delta (raw.x₀ t) (raw.pinPoint i ^ 2 ^ (t : ℕ)) ≠ 0
  /-- `δ ≠ 0` for every DEEP point at every round after its own. -/
  hdeep : ∀ k t : Fin G.lanes₀, k < t → ∀ m,
    delta (raw.x₀ t) ((novelCoins β raw).dir₀ k m t) ≠ 0
  /-- `θ ≠ 0` for the binding point `i₀` at every round. -/
  htheta₀ : ∀ t : Fin G.lanes₀, theta (raw.x₀ t) (raw.pinPoint i₀ ^ 2 ^ (t : ℕ)) ≠ 0
  /-- `θ ≠ 0` for the binding point `i₁` at every round. -/
  htheta₁ : ∀ t : Fin G.lanes₀, theta (raw.x₀ t) (raw.pinPoint i₁ ^ 2 ^ (t : ℕ)) ≠ 0
  /-- `θ ≠ 0` for the DEEP point `m₀` at every round. -/
  htheta₂ : ∀ t : Fin G.lanes₀,
    theta (raw.x₀ t) (raw.deepPoint₀ ⟨0, by omega⟩ m₀ ^ 2 ^ ((t : ℕ) - 1)) ≠ 0
  /-- The scalar of the binding point `i₀` is nonzero. -/
  hw₀ : raw.pinCoeff i₀ ≠ 0
  /-- The scalar of the binding point `i₁` is nonzero. -/
  hw₁ : raw.pinCoeff i₁ ≠ 0
  /-- The scalar of the DEEP point `m₀` is nonzero. -/
  hw₂ : raw.coeff₀ ⟨0, by omega⟩ m₀ ≠ 0
  /-- The two binding points differ. -/
  hne : raw.pinPoint i₀ ≠ raw.pinPoint i₁
  /-- The product of the two binding points is not `1`. -/
  hmul : raw.pinPoint i₀ * raw.pinPoint i₁ ≠ 1
  /-- The determinant of the last round, in the closed form of `link_det3`. -/
  hdet : linkD2 (raw.x₀ ⟨n + 1, by omega⟩ * (raw.x₀ ⟨n + 1, by omega⟩ + 1))
      ![raw.pinPoint i₀ ^ 2 ^ (n + 1), raw.pinPoint i₁ ^ 2 ^ (n + 1),
        raw.deepPoint₀ ⟨0, by omega⟩ m₀ ^ 2 ^ n]
      ![raw.pinPoint i₀ ^ 2 ^ (n + 2), raw.pinPoint i₁ ^ 2 ^ (n + 2),
        raw.deepPoint₀ ⟨0, by omega⟩ m₀ ^ 2 ^ (n + 1)] -
    (raw.x₀ ⟨n + 2, by omega⟩ + 1) *
      linkD1 (raw.x₀ ⟨n + 1, by omega⟩ * (raw.x₀ ⟨n + 1, by omega⟩ + 1))
        ![raw.pinPoint i₀ ^ 2 ^ (n + 1), raw.pinPoint i₁ ^ 2 ^ (n + 1),
          raw.deepPoint₀ ⟨0, by omega⟩ m₀ ^ 2 ^ n]
        ![raw.pinPoint i₀ ^ 2 ^ (n + 2), raw.pinPoint i₁ ^ 2 ^ (n + 2),
          raw.deepPoint₀ ⟨0, by omega⟩ m₀ ^ 2 ^ (n + 1)] ≠ 0

/-- **The scalar check passes under the closed conditions.** In characteristic 2, at a geometry
with `n + 3` rounds at level 0, `scalarCheck` passes for the coins of the novel basis when
`ScalarCond` holds for two binding points and a DEEP point of the first round. -/
theorem scalarCheck_of_scalarCond [DecidableEq B] [CharP B 2] (raw : Raw B G) (n : ℕ)
    (hn : G.lanes₀ = n + 3) (i₀ i₁ : Fin G.pins) (m₀ : Fin (G.deep₀ ⟨0, by omega⟩))
    (h : ScalarCond β raw n hn i₀ i₁ m₀) : scalarCheck (novelCoins β raw) = true := by
  rcases G with ⟨l₀, l₁, fw, d₀, d₁, q₀, q₁, pn, sp⟩
  obtain rfl : l₀ = n + 3 := hn
  have key := scalarTests_of_cond (level₀ (novelCoins β raw)) (pinBatch (novelCoins β raw))
    (List.finRange pn) List.mem_finRange i₀ i₁ m₀ (fun k => ⟨h.hx k, h.hscale k⟩) h.hpin h.hdeep
    h.htheta₀ h.htheta₁ h.htheta₂ h.hw₀ h.hw₁ h.hw₂
    (fun t e => h.hne (pow_two_pow_injective (t : ℕ) e))
    (fun t e => h.hmul (pow_two_pow_injective (t : ℕ) (by
      change (raw.pinPoint i₀ * raw.pinPoint i₁) ^ 2 ^ (t : ℕ) = 1 ^ 2 ^ (t : ℕ)
      rw [mul_pow, one_pow]
      exact e)))
    h.hdet
  simp only [scalarCheck, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨key.1, h.hswitch⟩, key.2.1⟩, key.2.2⟩

end Novel

end PQZcash.Hinoki.ZK.GoodProb
