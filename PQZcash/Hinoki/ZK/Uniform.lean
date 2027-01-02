module

public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import PQZcash.Oracle.Random

@[expose] public section

/-!
# Transport of uniform distributions

A simulation proof changes variables in a uniform draw. The real prover adds a fresh uniform mask
to a secret value. The simulator draws the sum directly. Both give the same law because adding a
fixed value is a permutation. This file proves that step once, for `PQZcash.Oracle.uniform`, in the
forms that the later files use. It has no protocol content.

## Contents

* Maps. `map_uniform_apply` counts a fibre. `map_uniform_equiv` and `map_uniform_of_card_fibres` say
  that a bijection, and more generally a map whose fibres all have the same size, sends uniform to
  uniform. Surjective homomorphisms of finite groups are such maps (`map_uniform_addMonoidHom`), and
  so are translations (`map_uniform_add_right`).
* Independent draws. `prodLaw` and `piLaw` draw a pair and a tuple independently. On uniform
  inputs they give the uniform law of the product (`prodLaw_uniform`, `piLaw_uniform`).
* Continuations. `bind_uniform_equiv` changes variables under a continuation.
  `bind_uniform_add_left_hidden` is the form for a continuation that also reads the mask: the
  mask becomes the announced value minus the secret. `bind_eq_map_bind_of_support` replaces a
  continuation that reads only a visible part of its input by one on that part.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle
open scoped ENNReal

variable {α β γ σ : Type*}

/-! ## Congruence of continuations -/

/-- Two continuations that agree on the support of `p` give the same law after `p`. -/
theorem bind_congr_of_support {p : PMF α} {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  refine PMF.ext fun b => ?_
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(p.apply_eq_zero_iff a).mpr ha, zero_mul, zero_mul]

/-- A continuation `f` that reads only the part `π a` of each possible input `a` can be run on the
law of that part. This is the step that drops a hidden state from a real experiment. -/
theorem bind_eq_map_bind_of_support {p : PMF α} (π : α → β) {f : α → PMF γ} {g : β → PMF γ}
    (h : ∀ a ∈ p.support, f a = g (π a)) : p.bind f = (p.map π).bind g := by
  rw [PMF.bind_map]
  exact bind_congr_of_support h

/-! ## Images of the uniform distribution -/

section Map

variable [Fintype α] [Nonempty α]

/-- Every element has uniform probability `1 / |α|`. -/
theorem uniform_apply (a : α) : uniform α a = (Fintype.card α : ℝ≥0∞)⁻¹ := rfl

/-- Every element is in the support of the uniform distribution. -/
theorem mem_support_uniform (a : α) : a ∈ (uniform α).support := by
  rw [PMF.mem_support_iff, uniform_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- The image of a uniform element under `f` equals `b` with probability the size of the fibre of
`f` over `b`, divided by `|α|`. -/
theorem map_uniform_apply (f : α → β) (b : β) :
    (uniform α).map f b = (f ⁻¹' {b}).ncard / Fintype.card α := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, uniform_apply_set]

variable [Fintype β] [Nonempty β]

/-- **A map with fibres of equal size sends uniform to uniform.** If each `b` has exactly `k`
preimages under `f`, the image of a uniform element of `α` is uniform on `β`. Such a map is onto,
since `α` is not empty. -/
theorem map_uniform_of_card_fibres {f : α → β} {k : ℕ} (hf : ∀ b, (f ⁻¹' {b}).ncard = k) :
    (uniform α).map f = uniform β := by
  classical
  -- The fibres partition `α`, so `|α| = |β| * k`, and `k` is not zero.
  have hcard : Fintype.card α = Fintype.card β * k := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      fun a _ => Finset.mem_univ (f a)]
    rw [Finset.sum_congr rfl fun b _ => ?_, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← hf b, Set.ncard_eq_toFinset_card']
    congr 1
    ext a
    simp
  have hk : k ≠ 0 := by
    rintro rfl
    exact Fintype.card_ne_zero (hcard.trans (mul_zero _))
  refine PMF.ext fun b => ?_
  rw [map_uniform_apply, hf, hcard, uniform_apply, Nat.cast_mul, ← one_div,
    ← ENNReal.mul_div_mul_right 1 _ (Nat.cast_ne_zero.mpr hk) (ENNReal.natCast_ne_top k), one_mul]

/-- **A bijection sends uniform to uniform.** -/
theorem map_uniform_equiv (e : α ≃ β) : (uniform α).map e = uniform β := by
  refine map_uniform_of_card_fibres (k := 1) fun b => ?_
  rw [show (e ⁻¹' {b}) = {e.symm b} by ext a; simp [Equiv.eq_symm_apply], Set.ncard_singleton]

end Map

section Group

variable {G H : Type*} [AddGroup G] [Fintype G] [AddGroup H] [Fintype H]

/-- A surjective homomorphism of finite groups sends uniform to uniform. Each fibre is a translate
of the kernel. A two-to-one map such as `s ↦ s² + s` in characteristic two is covered by taking `H`
to be its range. -/
theorem map_uniform_addMonoidHom (f : G →+ H) (hf : Function.Surjective f) :
    (uniform G).map f = uniform H := by
  refine map_uniform_of_card_fibres (k := (f ⁻¹' {0}).ncard) fun b => ?_
  obtain ⟨a, rfl⟩ := hf b
  have himage : f ⁻¹' {f a} = (fun x => x + a) '' (f ⁻¹' {0}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · intro hx
      exact ⟨x - a, by rw [map_sub, hx, sub_self], sub_add_cancel x a⟩
    · rintro ⟨y, hy, rfl⟩
      rw [map_add, hy, zero_add]
  rw [himage, Set.ncard_image_of_injective _ (add_left_injective a)]

/-- A surjective linear map of finite modules sends uniform to uniform. -/
theorem map_uniform_linearMap {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [Fintype M] [AddCommGroup N] [Module R N] [Fintype N] (f : M →ₗ[R] N)
    (hf : Function.Surjective f) : (uniform M).map f = uniform N :=
  map_uniform_addMonoidHom f.toAddMonoidHom hf

/-- Adding a fixed element on the right keeps a uniform element uniform. -/
theorem map_uniform_add_right (c : G) : (uniform G).map (· + c) = uniform G :=
  map_uniform_equiv (Equiv.addRight c)

/-- Subtracting a fixed element keeps a uniform element uniform. -/
theorem map_uniform_sub_right (c : G) : (uniform G).map (· - c) = uniform G :=
  map_uniform_equiv (Equiv.subRight c)

end Group

/-! ## Independent draws -/

/-- The law of a pair drawn independently, the first part from `p` and the second from `q`. -/
noncomputable def prodLaw (p : PMF α) (q : PMF β) : PMF (α × β) :=
  p.bind fun a => q.map (Prod.mk a)

/-- An independent pair has the product of the two probabilities. -/
theorem prodLaw_apply (p : PMF α) (q : PMF β) (a : α) (b : β) :
    prodLaw p q (a, b) = p a * q b := by
  classical
  have hmap : ∀ a' : α, q.map (Prod.mk a') (a, b) = if a' = a then q b else 0 := by
    intro a'
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    split_ifs with h
    · subst h
      rw [← PMF.toOuterMeasure_apply_singleton q b]
      congr 1
      ext b'
      simp
    · rw [PMF.toOuterMeasure_apply_eq_zero_iff]
      refine Set.disjoint_right.mpr fun b' hb' => ?_
      simp [h] at hb'
  rw [prodLaw, PMF.bind_apply, tsum_eq_single a fun a' ha => by simp [hmap, ha], hmap]
  simp

/-- A continuation after an independent pair is the continuation after two draws. -/
theorem prodLaw_bind (p : PMF α) (q : PMF β) (f : α × β → PMF γ) :
    (prodLaw p q).bind f = p.bind fun a => q.bind fun b => f (a, b) := by
  simp only [prodLaw, PMF.bind_bind, PMF.bind_map, Function.comp_def]

/-- A function of an independent pair, as two draws. -/
theorem prodLaw_map (p : PMF α) (q : PMF β) (f : α × β → γ) :
    (prodLaw p q).map f = p.bind fun a => q.map fun b => f (a, b) := by
  simp only [prodLaw, PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- The pair may be drawn in the other order. -/
theorem prodLaw_eq_bind_swap (p : PMF α) (q : PMF β) :
    prodLaw p q = q.bind fun b => p.map fun a => (a, b) := by
  simp only [prodLaw, ← PMF.bind_pure_comp, Function.comp_def]
  exact PMF.bind_comm p q _

/-- The law of a tuple drawn independently, entry `i` from `μ i`. Entry `0` is drawn first. -/
noncomputable def piLaw : (n : ℕ) → (Fin n → PMF α) → PMF (Fin n → α)
  | 0, _ => PMF.pure Fin.elim0
  | n + 1, μ => (μ 0).bind fun a => (piLaw n fun i => μ i.succ).map (Fin.cons a)

section Product

variable [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]

/-- Two independent uniform draws are a uniform pair. -/
theorem prodLaw_uniform : prodLaw (uniform α) (uniform β) = uniform (α × β) := by
  refine PMF.ext fun ⟨a, b⟩ => ?_
  rw [prodLaw_apply, uniform_apply, uniform_apply, uniform_apply, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]

/-- A uniform pair is a uniform first part followed by a uniform second part. -/
theorem uniform_prod :
    uniform (α × β) = (uniform α).bind fun a => (uniform β).map (Prod.mk a) :=
  prodLaw_uniform.symm

/-- A uniform pair is a uniform second part followed by a uniform first part. -/
theorem uniform_prod_swap :
    uniform (α × β) = (uniform β).bind fun b => (uniform α).map fun a => (a, b) :=
  prodLaw_uniform.symm.trans (prodLaw_eq_bind_swap _ _)

/-- A continuation after a uniform pair is the continuation after two uniform draws. -/
theorem bind_uniform_prod (f : α × β → PMF γ) :
    (uniform (α × β)).bind f = (uniform α).bind fun a => (uniform β).bind fun b => f (a, b) := by
  rw [← prodLaw_uniform, prodLaw_bind]

/-- A uniform tuple of length `n + 1` is a uniform first entry followed by a uniform tuple of
length `n`. -/
theorem uniform_fin_succ (n : ℕ) :
    uniform (Fin (n + 1) → α) =
      (uniform α).bind fun a => (uniform (Fin n → α)).map (Fin.cons a) := by
  rw [← map_uniform_equiv (Fin.consEquiv fun _ => α), uniform_prod, PMF.map_bind]
  simp only [PMF.map_comp]
  rfl

/-- Independent uniform entries are a uniform tuple. -/
theorem piLaw_uniform (n : ℕ) : piLaw n (fun _ => uniform α) = uniform (Fin n → α) := by
  induction n with
  | zero =>
    refine PMF.ext fun x => ?_
    rw [piLaw, uniform_apply, Subsingleton.elim x Fin.elim0, PMF.pure_apply_self]
    simp
  | succ n ih => rw [piLaw, ih, uniform_fin_succ]

end Product

/-! ## Changing variables under a continuation -/

section Bind

variable [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]

/-- A continuation that reads a uniform `a` only through a bijection `e` can read a uniform
element of the target directly. -/
theorem bind_uniform_equiv (e : α ≃ β) (g : β → PMF γ) :
    ((uniform α).bind fun a => g (e a)) = (uniform β).bind g := by
  rw [← map_uniform_equiv e, PMF.bind_map]
  rfl

/-- `bind_uniform_equiv` for two continuations that are related by the bijection. -/
theorem bind_uniform_congr_equiv (e : α ≃ β) {f : α → PMF γ} {g : β → PMF γ}
    (h : ∀ a, f a = g (e a)) : (uniform α).bind f = (uniform β).bind g := by
  rw [← bind_uniform_equiv e g]
  exact congrArg _ (funext h)

/-- **Change of variables with the hidden draw kept.** A continuation that reads both the image
`e a` and the draw `a` is the same as one that draws the image `b` uniformly and recovers the draw
as `e.symm b`. In a simulation proof `e a` is the announced value and `a` is the mask. -/
theorem bind_uniform_equiv_hidden (e : α ≃ β) (F : β → α → PMF γ) :
    ((uniform α).bind fun a => F (e a) a) = (uniform β).bind fun b => F b (e.symm b) :=
  bind_uniform_congr_equiv e fun a => by rw [e.symm_apply_apply]

end Bind

section BindGroup

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A continuation that reads a uniform mask `u` only through the sum `c + u` reads a uniform
element. The value `c` may be secret. -/
theorem bind_uniform_add_left (c : G) (g : G → PMF γ) :
    ((uniform G).bind fun u => g (c + u)) = (uniform G).bind g :=
  bind_uniform_equiv (Equiv.addLeft c) g

/-- **Translation with the mask kept.** A continuation that reads the masked value `c + u` and
the mask `u` is the same as one that draws the masked value `m` uniformly and recovers the mask as
`m - c`. -/
theorem bind_uniform_add_left_hidden (c : G) (F : G → G → PMF γ) :
    ((uniform G).bind fun u => F (c + u) u) = (uniform G).bind fun m => F m (m - c) := by
  rw [← bind_uniform_equiv (Equiv.addLeft c) fun m => F m (m - c)]
  simp

end BindGroup

end PQZcash.Hinoki.ZK
