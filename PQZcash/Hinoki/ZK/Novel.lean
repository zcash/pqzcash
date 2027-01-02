module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.Two
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.Coprime.Lemmas
public import PQZcash.Fields.Binary128

@[expose] public section

/-!
# The novel polynomial basis of Hinoki's Reed–Solomon code

Hinoki writes each lane of a message in the novel polynomial basis of Lin, Chung and Han over
`GF(2^128)`, and evaluates it at the points `F::from_bits(position)`. This file defines that basis
as the Rust code computes it (`NovelBasis` in zakura-core's `common/crates/hinoki/src/pcs/
commitment.rs`, cited below as `hinoki/src/…`). It proves the facts about the evaluation
functionals that the coverage argument for the compact mask uses (notes/coverage.md).

## Objects

Fix elements `β 0, β 1, …` of a field `B` of characteristic two. `V β b` is the `GF(2)`-span of
`β 0, …, β (b - 1)`. The subspace polynomial `S β b` is built by the Rust recursion
`S (b + 1) = S b * (S b + S b (β b))`. Its value at `β b` is `normalizer β b`, `Shat β b` is `S β b`
divided by it, and the basis polynomial `Xpoly β i` is the product of `Shat β b` over the set bits
`b` of `i`. For `F128` the code takes `β b = X^b` (`beta128`).

## What is proved

The independence hypothesis is that `β 0, …, β (n - 1)` are linearly independent over `ZMod 2`.

* Lemma N: `S β b` is monic of degree `2^b` and additive (`natDegree_S`, `eval_S_add`), it is the
  product of `X - v` over `V β b` (`S_eq_prod`), and `Xpoly β i` has degree `i` (`natDegree_Xpoly`).
  So a vector of values at distinct points is interpolated (`exists_interpolant`).
* Lemma Z: on `V β c` the basis polynomials of index at least `2^c` vanish (`eval_Xpoly_of_mem`).
* Lemma Q: the basis polynomial of index `2^k * i` at `y` is the basis polynomial of index `i` of a
  twisted basis, at `Shat β k y` (`eval_Xpoly_two_pow_mul`). For a Cantor basis the twist is
  trivial, and for `β b = X^b` it is not (not proved here).
* For `F128`, `beta128 0, …, beta128 127` are independent (`linearIndependent_beta128`).

## A correction to the note

The note says that `X_(2^k i)(y) = X_i(Ŝ_k(y))` holds iff `Ŝ_k(β_(k+i)) = β_i` for all `i`. Equality
is sufficient but not necessary: `Ŝ_k(β_(k+b)) ∈ β_b + V_b` for all `b` is enough. This remark has
no Lean theorem in this file.
-/

namespace PQZcash.Hinoki.ZK.Novel

open Polynomial Finset

/-! ## Index bits -/

/-- The set bits of a number below `2^n` are below `n`. -/
theorem testBit_lt {i n b : ℕ} (hi : i < 2 ^ n) (hb : i.testBit b = true) : b < n := by
  by_contra hnb
  rw [Nat.testBit_eq_false_of_lt (hi.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hnb)))]
    at hb
  exact Bool.false_ne_true hb

/-- A product over the bits of `i` does not depend on the range, once the range covers them. -/
theorem prod_range_testBit {M : Type*} [CommMonoid M] (f : ℕ → M) {i k K : ℕ} (hi : i < 2 ^ k)
    (hk : k ≤ K) :
    ∏ b ∈ range K, (if i.testBit b then f b else 1) =
      ∏ b ∈ range k, (if i.testBit b then f b else 1) := by
  refine (Finset.prod_subset (Finset.range_subset_range.2 hk) fun b _ hb => ?_).symm
  rw [Finset.mem_range, not_lt] at hb
  rw [Nat.testBit_eq_false_of_lt (hi.trans_le (Nat.pow_le_pow_right two_pos hb))]
  rfl

/-- The low `n` bits of `i`, summed with their weights, give `i % 2^n`. -/
theorem sum_testBit (i n : ℕ) :
    ∑ b ∈ range n, (if i.testBit b then 2 ^ b else 0) = i % 2 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (i / 2 ^ n) with h | h <;> simp [h]

/-! ## The subspace polynomials and the basis -/

section Basis

variable {B : Type*} [Field B] (β : ℕ → B)

/-- The subspace polynomial of `β 0, …, β (b - 1)`, by the recursion of `NovelBasis::new`
(`hinoki/src/pcs/commitment.rs:204-217`): `S (b + 1) = S b * (S b + S b (β b))`. Under the
independence hypothesis it is the product of `X - v` over `V β b` (`S_eq_prod`). -/
noncomputable def S : ℕ → B[X]
  | 0 => X
  | b + 1 => S b * (S b + C ((S b).eval (β b)))

/-- The value of `S β b` at `β b`, which the code stores as `normalizers[b]`
(`hinoki/src/pcs/commitment.rs:205-212`). -/
noncomputable def normalizer (b : ℕ) : B := (S β b).eval (β b)

/-- The normalized subspace polynomial `S β b / normalizer β b`, which is `1` at `β b`
(`NovelBasis::subspace`, `hinoki/src/pcs/commitment.rs:238-243`). -/
noncomputable def Shat (b : ℕ) : B[X] := C (normalizer β b)⁻¹ * S β b

/-- The novel basis polynomial of index `i`: the product of `Shat β b` over the set bits `b`
of `i`. -/
noncomputable def Xpoly (i : ℕ) : B[X] :=
  ∏ b ∈ (range i).filter (fun b => i.testBit b), Shat β b

/-- The recursion starts at `S β 0 = X`, the subspace polynomial of the zero space. -/
theorem S_zero : S β 0 = X := rfl

/-- One step of the recursion of `S`, with the constant written as `normalizer β b`. Proofs rewrite
with it instead of unfolding `S`. -/
theorem S_succ (b : ℕ) : S β (b + 1) = S β b * (S β b + C (normalizer β b)) := rfl

/-- The step of the loop in `NovelBasis::new` and `NovelBasis::scaled_at`:
`value *= value + normalizers[b]`. -/
theorem eval_S_succ (b : ℕ) (y : B) :
    (S β (b + 1)).eval y = (S β b).eval y * ((S β b).eval y + normalizer β b) := by
  simp [S_succ]

/-- `S β b` is monic of degree `2^b`. -/
theorem monic_S_and_natDegree (b : ℕ) : (S β b).Monic ∧ (S β b).natDegree = 2 ^ b := by
  induction b with
  | zero => exact ⟨monic_X, by simp [S_zero]⟩
  | succ b ih =>
    obtain ⟨hm, hd⟩ := ih
    have hm' : (S β b + C (normalizer β b)).Monic := by
      refine hm.add_of_left ((degree_C_le).trans_lt ?_)
      rw [degree_eq_natDegree hm.ne_zero, hd]
      exact_mod_cast Nat.two_pow_pos b
    refine ⟨hm.mul hm', ?_⟩
    rw [S_succ, hm.natDegree_mul hm', natDegree_add_C, hd, pow_succ, mul_two]

/-- `S β b` is monic. Half of `monic_S_and_natDegree`, for `S_eq_prod` and `Shat_ne_zero`. -/
theorem monic_S (b : ℕ) : (S β b).Monic := (monic_S_and_natDegree β b).1

/-- `S β b` has degree `2 ^ b`. Half of `monic_S_and_natDegree`, for `S_eq_prod` and
`natDegree_Shat`. -/
theorem natDegree_S (b : ℕ) : (S β b).natDegree = 2 ^ b := (monic_S_and_natDegree β b).2

/-- `S β b` vanishes at `0`. -/
theorem eval_S_zero_point (b : ℕ) : (S β b).eval 0 = 0 := by
  induction b with
  | zero => simp [S_zero]
  | succ b ih => rw [eval_S_succ, ih, zero_mul]

/-- The value of `Shat β b` at `y` is `S β b (y)` divided by `normalizer β b`, the division
`NovelBasis::subspace` performs. Used to evaluate `Shat` in `NovelCoins.lean` and the coin-free
bounds. -/
theorem eval_Shat (b : ℕ) (y : B) : (Shat β b).eval y = (S β b).eval y * (normalizer β b)⁻¹ := by
  simp [Shat, mul_comm]

/-- The basis polynomial of index `0` is the constant `1`: index `0` has no set bits. -/
theorem Xpoly_zero : Xpoly β 0 = 1 := by simp [Xpoly]

/-- The basis polynomial as a product over the first `k` index bits, for any `k` with
`i < 2^k`. -/
theorem Xpoly_eq_prod_range {i k : ℕ} (hi : i < 2 ^ k) :
    Xpoly β i = ∏ b ∈ range k, (if i.testBit b then Shat β b else 1) := by
  rw [Xpoly, Finset.prod_filter]
  exact (prod_range_testBit _ Nat.lt_two_pow_self (le_max_left i k)).symm.trans
    (prod_range_testBit _ hi (le_max_right i k))

/-- The doubling step of `NovelBasis::scaled_at` (`hinoki/src/pcs/commitment.rs:227-234`): the
entry `i + 2^k` is the entry `i` times `Shat β k`. -/
theorem Xpoly_add_two_pow {i k : ℕ} (hi : i < 2 ^ k) :
    Xpoly β (i + 2 ^ k) = Xpoly β i * Shat β k := by
  have hi' : i + 2 ^ k < 2 ^ (k + 1) := by rw [pow_succ]; omega
  rw [Xpoly_eq_prod_range β hi', Xpoly_eq_prod_range β hi, Finset.prod_range_succ, add_comm i,
    Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hi]
  congr 1
  exact Finset.prod_congr rfl fun b hb => by
    rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.1 hb)]

/-- The basis polynomial of index `2^k` is `Shat β k`. -/
theorem Xpoly_two_pow (k : ℕ) : Xpoly β (2 ^ k) = Shat β k := by
  simpa [Xpoly_zero] using Xpoly_add_two_pow β (Nat.two_pow_pos k)

/-! ### Twisting and scaling (Lemma Q) -/

/-- The values `S β k (β (k + i))`: the images of the later basis elements under `S β k`. -/
noncomputable def twist (k i : ℕ) : B := (S β k).eval (β (k + i))

/-- `S β (k + b)` is the subspace polynomial of the twisted elements, composed with `S β k`. -/
theorem S_add_eq_comp (k b : ℕ) : S β (k + b) = (S (twist β k) b).comp (S β k) := by
  induction b with
  | zero => simp [S_zero]
  | succ b ih =>
    show S β (k + b + 1) = _
    rw [S_succ, S_succ, mul_comp, add_comp, C_comp, ← ih]
    congr 3
    rw [normalizer, normalizer, twist, ← eval_comp, ← ih]

/-- The normalizers of the twisted elements `twist β k` are the later normalizers of `β`:
`normalizer (twist β k) b = normalizer β (k + b)`. A step of `eval_Xpoly_two_pow_mul`. -/
theorem normalizer_twist (k b : ℕ) : normalizer (twist β k) b = normalizer β (k + b) := by
  rw [normalizer, twist, ← eval_comp, ← S_add_eq_comp, normalizer]

/-- Scaling every `β i` by `a` scales `S β b` at `a * y` by `a^(2^b)`. -/
theorem eval_S_mul (a : B) (b : ℕ) (y : B) :
    (S (fun i => a * β i) b).eval (a * y) = a ^ 2 ^ b * (S β b).eval y := by
  induction b generalizing y with
  | zero => simp [S_zero]
  | succ b ih =>
    simp only [eval_S_succ, normalizer, ih]
    rw [pow_succ, pow_mul]
    ring

/-- `Shat` does not change when every `β i` and the point are scaled by the same `a ≠ 0`. -/
theorem eval_Shat_mul {a : B} (ha : a ≠ 0) (b : ℕ) (y : B) :
    (Shat (fun i => a * β i) b).eval (a * y) = (Shat β b).eval y := by
  simp only [eval_Shat, normalizer, eval_S_mul]
  rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ (pow_ne_zero _ ha), one_mul]

/-- The basis polynomials do not change when every `β j` and the point are scaled by the same
`a ≠ 0`, by `eval_Shat_mul` on each factor. `eval_Xpoly_two_pow_mul` uses it to absorb the
normalizer of the twist. -/
theorem eval_Xpoly_mul {a : B} (ha : a ≠ 0) (i : ℕ) (y : B) :
    (Xpoly (fun j => a * β j) i).eval (a * y) = (Xpoly β i).eval y := by
  simp only [Xpoly, eval_prod, eval_Shat_mul β ha]

/-- Lemma Q: the basis polynomial of index `2^k * i` at `y` is the basis polynomial of index `i`
of the twisted basis `Shat β k (β (k + j))`, at `Shat β k y`. -/
theorem eval_Xpoly_two_pow_mul {k : ℕ} (hk : normalizer β k ≠ 0) (i : ℕ) (y : B) :
    (Xpoly β (2 ^ k * i)).eval y =
      (Xpoly (fun j => (Shat β k).eval (β (k + j))) i).eval ((Shat β k).eval y) := by
  have htw : (fun j => (Shat β k).eval (β (k + j))) =
      fun j => (normalizer β k)⁻¹ * twist β k j := by
    funext j; rw [eval_Shat, twist, mul_comm]
  rw [htw, eval_Shat, mul_comm ((S β k).eval y), eval_Xpoly_mul _ (inv_ne_zero hk)]
  have hlt : 2 ^ k * i < 2 ^ (k + i) := by
    rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (Nat.two_pow_pos k)
  rw [Xpoly_eq_prod_range β hlt, Xpoly_eq_prod_range (twist β k) Nat.lt_two_pow_self,
    Finset.prod_range_add, eval_mul, eval_prod, eval_prod, eval_prod]
  rw [Finset.prod_eq_one fun b hb => ?_, one_mul]
  · refine Finset.prod_congr rfl fun b _ => ?_
    rw [Nat.testBit_two_pow_mul, Nat.add_sub_cancel_left]
    simp only [ge_iff_le, Nat.le_add_right, decide_true, Bool.true_and]
    split_ifs
    · rw [eval_Shat, eval_Shat, normalizer_twist, ← eval_comp, ← S_add_eq_comp]
    · simp
  · rw [Nat.testBit_two_pow_mul]
    simp [not_le.2 (Finset.mem_range.1 hb)]

/-! ### Evaluation functionals -/

/-- The evaluation functional `u ↦ Σ_(i<m) u_i X_i(y)` on coefficient vectors: one row of the
`q × m` matrix `[X_i(y_a)]`. -/
noncomputable def evalFun (m : ℕ) (y : B) : Module.Dual B (Fin m → B) where
  toFun u := ∑ i, u i * (Xpoly β i).eval y
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a u := by simp [Finset.mul_sum, mul_assoc]

/-- Unfolds `evalFun` to its sum `Σ_i u_i X_i(y)`. -/
@[simp] theorem evalFun_apply (m : ℕ) (y : B) (u : Fin m → B) :
    evalFun β m y u = ∑ i, u i * (Xpoly β i).eval y := rfl

end Basis

/-! ## Characteristic two: additivity -/

section CharTwo

variable {B : Type*} [Field B] [CharP B 2] (β : ℕ → B)

/-- `S β b` is an additive polynomial: `S β b (X + a) = S β b + S β b (a)`. -/
theorem S_comp_X_add_C (b : ℕ) (a : B) :
    (S β b).comp (X + C a) = S β b + C ((S β b).eval a) := by
  induction b with
  | zero => simp [S_zero]
  | succ b ih =>
    have h2 : (2 : B[X]) = 0 := by
      rw [show (2 : B[X]) = C 2 from (map_ofNat C 2).symm, CharTwo.two_eq_zero, map_zero]
    rw [S_succ, mul_comp, add_comp, C_comp, ih]
    simp only [eval_mul, eval_add, eval_C, C_mul, C_add]
    linear_combination (C ((S β b).eval a) * S β b) * h2

/-- Lemma N, additivity: `S β b (y + z) = S β b y + S β b z`. -/
theorem eval_S_add (b : ℕ) (y z : B) :
    (S β b).eval (y + z) = (S β b).eval y + (S β b).eval z := by
  simpa [eval_comp] using congrArg (eval y) (S_comp_X_add_C β b z)

/-- `S β b` vanishes at `β i` for `i < b`. -/
theorem eval_S_beta {i b : ℕ} (h : i < b) : (S β b).eval (β i) = 0 := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [eval_S_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [ih h, zero_mul]
    · rw [normalizer, CharTwo.add_self_eq_zero, mul_zero]

end CharTwo

/-! ## The subspaces and the independence hypothesis -/

section Span

variable {B : Type*} [Field B] [CharP B 2] [Module (ZMod 2) B] (β : ℕ → B)

/-- The `GF(2)`-span of `β 0, …, β (b - 1)`. -/
def V (b : ℕ) : Submodule (ZMod 2) B := Submodule.span (ZMod 2) (Set.range fun i : Fin b => β i)

omit [CharP B 2] in
/-- The spans grow with `b`: `V β b ≤ V β c` for `b ≤ c`. Lemma Z (`eval_Xpoly_of_mem`) uses it to
put a point of `V β c` in `V β b` for a set bit `b ≥ c` of the index. -/
theorem V_mono {b c : ℕ} (h : b ≤ c) : V β b ≤ V β c := by
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨Fin.castLE h i, rfl⟩

omit [CharP B 2] in
/-- A `ZMod 2`-combination of `β 0, …, β (b - 1)` lies in `V β b`. Gives the roots of `S β b` in
`S_eq_prod` and `eval_S_eq_zero_iff`. -/
theorem sum_smul_mem_V {b : ℕ} (c : Fin b → ZMod 2) : ∑ i, c i • β i ∈ V β b :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- `S β b` vanishes on `V β b`. -/
theorem eval_S_of_mem {b : ℕ} {y : B} (hy : y ∈ V β b) : (S β b).eval y = 0 := by
  induction hy using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact eval_S_beta β i.isLt
  | zero => exact eval_S_zero_point β b
  | add x y _ _ hx hy => rw [eval_S_add, hx, hy, add_zero]
  | smul a x _ hx =>
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
    · rw [zero_smul]; exact eval_S_zero_point β b
    · rwa [one_smul]

/-- `Shat β b` vanishes on `V β b`, as `S β b` does. The vanishing factor in Lemma Z
(`eval_Xpoly_of_mem`). -/
theorem eval_Shat_of_mem {b : ℕ} {y : B} (hy : y ∈ V β b) : (Shat β b).eval y = 0 := by
  rw [eval_Shat, eval_S_of_mem β hy, zero_mul]

omit [CharP B 2] in
/-- The independence hypothesis on `β 0, …, β (n - 1)` passes to any shorter prefix. Used by
`beta_notMem_V` and `sum_smul_injective`. -/
theorem linearIndependent_le {n b : ℕ} (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i))
    (h : b ≤ n) : LinearIndependent (ZMod 2) (fun i : Fin b => β i) :=
  hβ.comp (Fin.castLE h) (Fin.castLE_injective h)

omit [CharP B 2] in
/-- Under the independence hypothesis, `β b ∉ V β b` for `b < n`. -/
theorem beta_notMem_V {n b : ℕ} (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i))
    (h : b < n) : β b ∉ V β b := by
  have hli := linearIndependent_le β hβ (b := b + 1) h
  have heq : (fun i : Fin (b + 1) => β i) = Fin.snoc (fun i : Fin b => β i) (β b) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  rw [heq, linearIndependent_finSnoc] at hli
  exact hli.2

omit [CharP B 2] in
/-- Under the independence hypothesis, distinct `ZMod 2`-combinations of `β 0, …, β (b - 1)` are
distinct. So the `2 ^ b` factors `X - Σ c_i β_i` of `S_eq_prod` are pairwise coprime. -/
theorem sum_smul_injective {n b : ℕ} (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i))
    (h : b ≤ n) : Function.Injective (fun c : Fin b → ZMod 2 => ∑ i, c i • β i) := fun c c' hc =>
  funext (Fintype.linearIndependent_iffₛ.1 (linearIndependent_le β hβ h) c c' hc)

/-- Lemma N, product form: `S β b` is the product of `X - v` over the `2^b` elements `v` of
`V β b`, written as the combinations `Σ_i c_i β_i`. -/
theorem S_eq_prod {n b : ℕ} (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i))
    (h : b ≤ n) : S β b = ∏ c : Fin b → ZMod 2, (X - C (∑ i, c i • β i)) := by
  have hP : (∏ c : Fin b → ZMod 2, (X - C (∑ i, c i • β i))).Monic :=
    monic_prod_of_monic _ _ fun c _ => monic_X_sub_C _
  refine eq_of_monic_of_dvd_of_natDegree_le hP (monic_S β b) ?_ ?_
  · refine Fintype.prod_dvd_of_coprime
      (pairwise_coprime_X_sub_C (sum_smul_injective β hβ h)) fun c => ?_
    rw [dvd_iff_isRoot]
    exact eval_S_of_mem β (sum_smul_mem_V β c)
  · rw [natDegree_S, natDegree_prod_of_monic _ _ fun c _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, le_refl]

/-- The roots of `S β b` are exactly `V β b`. -/
theorem eval_S_eq_zero_iff {n b : ℕ} (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i))
    (h : b ≤ n) {y : B} : (S β b).eval y = 0 ↔ y ∈ V β b := by
  refine ⟨fun hy => ?_, eval_S_of_mem β⟩
  rw [S_eq_prod β hβ h, eval_prod, Finset.prod_eq_zero_iff] at hy
  obtain ⟨c, -, hc⟩ := hy
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hc
  rw [hc]
  exact sum_smul_mem_V β c

/-- The normalizers are nonzero: the code's `inverse()` of each is a true inverse. -/
theorem normalizer_ne_zero {n b : ℕ} (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i))
    (h : b < n) : normalizer β b ≠ 0 := fun h0 =>
  beta_notMem_V β hβ h ((eval_S_eq_zero_iff β hβ h.le).1 h0)

/-- Under the independence hypothesis `Shat β b` is `1` at `β b`: the normalizer is nonzero, so the
division cancels. Used by `NovelCheckMini.lean`. -/
theorem eval_Shat_beta {n b : ℕ} (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i))
    (h : b < n) : (Shat β b).eval (β b) = 1 := by
  rw [eval_Shat]
  exact mul_inv_cancel₀ (normalizer_ne_zero β hβ h)

/-- Under the independence hypothesis, `Shat β b` is a nonzero polynomial for `b < n`. Gives
`Xpoly_ne_zero` and the degree count of `natDegree_Xpoly`. -/
theorem Shat_ne_zero {n b : ℕ} (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i))
    (h : b < n) : Shat β b ≠ 0 :=
  mul_ne_zero (C_ne_zero.2 (inv_ne_zero (normalizer_ne_zero β hβ h))) (monic_S β b).ne_zero

/-- Under the independence hypothesis, `Shat β b` has degree `2 ^ b`, as `S β b` does. Summed over
the set bits of `i` it gives `natDegree_Xpoly`. -/
theorem natDegree_Shat {n b : ℕ} (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i))
    (h : b < n) : (Shat β b).natDegree = 2 ^ b := by
  rw [Shat, natDegree_C_mul (inv_ne_zero (normalizer_ne_zero β hβ h)), natDegree_S]

/-- Under the independence hypothesis, the roots of `Shat β b` are exactly `V β b`. Used by the
coin-free bounds to tell when a value of a basis polynomial vanishes. -/
theorem eval_Shat_eq_zero_iff {n b : ℕ} (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i))
    (h : b < n) {y : B} : (Shat β b).eval y = 0 ↔ y ∈ V β b := by
  rw [eval_Shat, mul_eq_zero, inv_eq_zero, or_iff_left (normalizer_ne_zero β hβ h),
    eval_S_eq_zero_iff β hβ h.le]

/-! ### Lemma N: degrees and interpolation -/

/-- Under the independence hypothesis, the basis polynomials of index below `2 ^ n` are nonzero.
Their leading coefficients are then nonzero in `exists_sum_Xpoly`. -/
theorem Xpoly_ne_zero {n i : ℕ} (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i))
    (hi : i < 2 ^ n) : Xpoly β i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hb =>
    Shat_ne_zero β hβ (testBit_lt hi (Finset.mem_filter.1 hb).2)

/-- Lemma N: `Xpoly β i` has degree `i`. -/
theorem natDegree_Xpoly {n i : ℕ} (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i))
    (hi : i < 2 ^ n) : (Xpoly β i).natDegree = i := by
  rw [Xpoly, natDegree_prod _ _ fun b hb =>
      Shat_ne_zero β hβ (testBit_lt hi (Finset.mem_filter.1 hb).2),
    Finset.sum_congr rfl fun b hb =>
      natDegree_Shat β hβ (testBit_lt hi (Finset.mem_filter.1 hb).2),
    Finset.sum_filter, sum_testBit, Nat.mod_eq_of_lt Nat.lt_two_pow_self]

/-- Lemma N: for `m ≤ 2^n`, every polynomial of degree below `m` is `Σ_(i<m) c_i Xpoly β i`. -/
theorem exists_sum_Xpoly {n : ℕ} (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i)) :
    ∀ {m : ℕ}, m ≤ 2 ^ n → ∀ p : B[X], p.degree < m →
      ∃ c : Fin m → B, ∑ i, C (c i) * Xpoly β i = p := by
  intro m
  induction m with
  | zero =>
    intro _ p hp
    refine ⟨Fin.elim0, ?_⟩
    ext k
    simpa using ((degree_lt_iff_coeff_zero p 0).1 (by exact_mod_cast hp) k (Nat.zero_le k)).symm
  | succ m ih =>
    intro hm p hp
    have hm' : m < 2 ^ n := hm
    have hlc : (Xpoly β m).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (Xpoly_ne_zero β hβ hm')
    have hcoeff : (Xpoly β m).coeff m = (Xpoly β m).leadingCoeff := by
      rw [leadingCoeff, natDegree_Xpoly β hβ hm']
    set a := p.coeff m / (Xpoly β m).leadingCoeff
    have hq : (p - C a * Xpoly β m).degree < m := by
      rw [degree_lt_iff_coeff_zero]
      intro k hk
      rw [coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le hk with rfl | hk
      · rw [hcoeff, div_mul_cancel₀ _ hlc, sub_self]
      · rw [(degree_lt_iff_coeff_zero p (m + 1)).1 (by exact_mod_cast hp) k hk,
          coeff_eq_zero_of_natDegree_lt (by rw [natDegree_Xpoly β hβ hm']; exact hk), mul_zero,
          sub_zero]
    obtain ⟨c, hc⟩ := ih hm'.le _ hq
    refine ⟨Fin.snoc c a, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    rw [hc]
    ring

/-- Interpolation in the novel basis: for at most `m ≤ 2^n` points and one of them, `p`, some
`c` gives `Σ_i c_i X_i` equal to `1` at `p` and `0` at the other points. -/
theorem exists_interpolant {n m : ℕ} (hβ : LinearIndependent (ZMod 2) (fun i : Fin n => β i))
    (hm : m ≤ 2 ^ n) {P : Finset B} (hP : P.card ≤ m) {p : B} (hp : p ∈ P) :
    ∃ c : Fin m → B, ∑ i, c i * (Xpoly β i).eval p = 1 ∧
      ∀ p' ∈ P, p' ≠ p → ∑ i, c i * (Xpoly β i).eval p' = 0 := by
  classical
  have hinj : Set.InjOn id (P : Set B) := Set.injOn_id _
  have hdeg : (Lagrange.basis P id p).degree < m := by
    rw [Lagrange.degree_basis hinj hp]
    have := Finset.card_pos.2 ⟨p, hp⟩
    exact_mod_cast (by omega : P.card - 1 < m)
  obtain ⟨c, hc⟩ := exists_sum_Xpoly β hβ hm _ hdeg
  have hev : ∀ y, ∑ i, c i * (Xpoly β i).eval y = (Lagrange.basis P id p).eval y := by
    intro y
    rw [← hc, eval_finsetSum]
    simp
  refine ⟨c, ?_, fun p' hp' hne => ?_⟩
  · rw [hev]; exact Lagrange.eval_basis_self hinj hp
  · rw [hev]; exact Lagrange.eval_basis_of_ne (s := P) (v := id) hne.symm hp'

/-! ### Lemma Z -/

/-- Lemma Z: on `V β c` every basis polynomial of index at least `2^c` vanishes. -/
theorem eval_Xpoly_of_mem {c i : ℕ} {r : B} (hr : r ∈ V β c) (hi : 2 ^ c ≤ i) :
    (Xpoly β i).eval r = 0 := by
  obtain ⟨b, hcb, hb⟩ : ∃ b, c ≤ b ∧ i.testBit b = true := by
    by_contra hne
    refine absurd (Nat.lt_pow_two_of_testBit i fun b hb => ?_) (not_lt.2 hi)
    exact Bool.eq_false_iff.2 fun h => hne ⟨b, hb, h⟩
  have hbi : b < i := Nat.lt_two_pow_self.trans_le (Nat.ge_two_pow_of_testBit hb)
  rw [Xpoly, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_range.2 hbi, hb⟩)
    (eval_Shat_of_mem β (V_mono β hcb hr))

end Span

/-! ## The basis of the code over `F128` -/

section F128

open PQZcash.Fields BF128Ghash

/-- The `ZMod 2`-module structure of `F128` given by its characteristic. -/
abbrev zmodModule128 : Module (ZMod 2) F128 := (ZMod.algebra F128 2).toModule

attribute [local instance] zmodModule128

/-- `β b = F::from_bits(1 << b)`, the word with only bit `b` set, which is `X^b`
(`hinoki/src/pcs/commitment.rs:207`). -/
def beta128 (b : ℕ) : F128 := ofBitVec (BitVec.twoPow 128 b)

/-- The bits of a word, as a `ZMod 2`-linear map. -/
def bits128 : F128 →ₗ[ZMod 2] (Fin 128 → ZMod 2) where
  toFun x j := if x.toBitVec.getLsbD j then 1 else 0
  map_add' x y := by
    funext j
    simp only [toBitVec_add, BitVec.getLsbD_xor, Pi.add_apply]
    cases x.toBitVec.getLsbD j <;> cases y.toBitVec.getLsbD j <;> rfl
  map_smul' c x := by
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) c with rfl | rfl
    · funext j; simp
    · simp

/-- The bits of `beta128 b` are the unit vector at `b`. This maps `β 0, …, β 127` onto the standard
basis in `linearIndependent_beta128`. -/
theorem bits128_beta128 (b : Fin 128) : bits128 (beta128 b) = Pi.single b 1 := by
  funext j
  simp only [bits128, LinearMap.coe_mk, AddHom.coe_mk, beta128, toBitVec_ofBitVec,
    BitVec.getLsbD_twoPow, b.isLt, decide_true, Bool.true_and, Pi.single_apply]
  by_cases h : j = b
  · subst h; simp
  · have : (b : ℕ) ≠ j := fun h' => h (Fin.ext h'.symm)
    simp [h, this]

/-- For `F128` the independence hypothesis holds: `β 0, …, β 127` are linearly independent over
`ZMod 2`. The code uses `b < 17`. -/
theorem linearIndependent_beta128 :
    LinearIndependent (ZMod 2) (fun b : Fin 128 => beta128 b) := by
  refine LinearIndependent.of_comp bits128 ?_
  have : bits128 ∘ (fun b : Fin 128 => beta128 b) = Pi.basisFun (ZMod 2) (Fin 128) := by
    funext b; simp [bits128_beta128]
  rw [this]
  exact (Pi.basisFun _ _).linearIndependent

/-- The normalizers of the `F128` basis are nonzero for `b < 128`, from `linearIndependent_beta128`.
So the code's inversions are true inverses; `CoinFreeCoincide.lean` divides by them. -/
theorem normalizer_beta128_ne_zero {b : ℕ} (h : b < 128) : normalizer beta128 b ≠ 0 :=
  normalizer_ne_zero beta128 linearIndependent_beta128 h

/-! ### The type obstruction for `β b = X^b` -/

/-- The first basis element of `F128` is `1`, so `Shat beta128 0` is `X` and position `1` is the
field element `1`. Used to compute basis values of low index in `CoinFreeTier2Bound.lean`,
`CoinFreeCoincide.lean` and `PruneStructAny.lean`. -/
theorem beta128_zero : beta128 0 = 1 := by decide

end F128

end PQZcash.Hinoki.ZK.Novel
