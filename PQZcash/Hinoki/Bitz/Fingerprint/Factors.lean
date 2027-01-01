module

public import PQZcash.Hinoki.Bitz.Fingerprint.Small

@[expose] public section

/-!
# Factoring the residual for the BitZ count

A factor with multiplicity m has m positions, numbered from 0. The pool
retains every position that can occur in a passing divisor. For a small
prime it suffices to retain the first. We partition the pool by signature.
A passing divisor uses positions from just one part.
-/

namespace PQZcash.Hinoki.Bitz.Fingerprint

open Finset

abbrev Position := ℕ × ℕ

def factors (n : ℕ) : Finset Position :=
  n.primeFactors.biUnion fun p => (range (n.factorization p)).image (Prod.mk p)

def weight (s : Finset Position) := ∏ x ∈ s, x.1

theorem mem_factors {x : Position} {n : ℕ} :
    x ∈ factors n ↔ x.1.Prime ∧ x.1 ∣ n ∧ n ≠ 0 ∧ x.2 < n.factorization x.1 := by
  obtain ⟨p, i⟩ := x
  simp [factors, Nat.mem_primeFactors, and_assoc, and_comm, and_left_comm]

theorem weight_factors {n : ℕ} (hn : n ≠ 0) : weight (factors n) = n := by
  unfold weight factors
  rw [prod_biUnion]
  · refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hn).symm
    refine prod_congr rfl fun p _ => ?_
    rw [prod_image (fun i _ j _ e => (Prod.mk.inj e).2)]
    simp
  · intro p _ q _ ne
    rw [Function.onFun, disjoint_left]
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, e⟩ := mem_image.mp hy
    exact ne (Prod.mk.inj e).1.symm

def pool (r : ℕ) : Finset Position :=
  (factors r).filter fun x => x.1 < 8192 → x.2 = 0 ∧ x.1 ∈ smallFactors

noncomputable def part (r k : ℕ) : Finset Position :=
  (pool r).filter fun x => signature x.1 = k

variable {n r k : ℕ} {s : Finset Position}

theorem Passes.ne (h : Passes n) : n ≠ 0 := by have := h.large; omega

theorem Passes.subset (h : Passes n) (hr : r ≠ 0) (hd : n ∣ r) :
    factors n ⊆ part r (signature n) := by
  intro x hx
  obtain ⟨hp, dp, hn, hi⟩ := mem_factors.mp hx
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_factors.mpr ⟨hp, dp.trans hd, hr,
    hi.trans_le ((Nat.factorization_le_iff_dvd hn hr).mpr hd x.1)⟩, ?_⟩, h.same hp dp⟩
  intro lt
  refine ⟨?_, h.mem hp dp lt⟩
  by_contra bad
  exact h.squareFreeBelow hp lt ((hp.pow_dvd_iff_le_factorization hn).mpr (by omega))

theorem weight_le (sub : s ⊆ factors r) (hr : r ≠ 0) : weight s ≤ r := by
  refine le_trans ?_ (weight_factors hr).le
  exact prod_le_prod_of_subset_of_one_le sub fun _ hx _ => (mem_factors.mp hx).1.pos

theorem part_subset (r k : ℕ) : part r k ⊆ factors r :=
  (filter_subset _ _).trans (filter_subset _ _)

theorem part_pos (r k : ℕ) : 0 < weight (part r k) :=
  prod_pos fun _ hx => (mem_factors.mp (part_subset r k hx)).1.pos

/-- The discount of 26 bits for the whole part covers all its small factors. -/
theorem weight_lower (sub : s ⊆ part r k) : 2 ^ (13 * s.card) ≤ 2 ^ 26 * weight s := by
  let t := s.filter fun x => x.1 < 8192
  let u := s.filter fun x => ¬ x.1 < 8192
  have sm : ∀ x ∈ t, x.2 = 0 ∧ x.1 ∈ smallFactors := fun _ hx =>
    (mem_filter.mp (mem_filter.mp (sub (mem_filter.mp hx).1)).1).2 (mem_filter.mp hx).2
  have inj : Set.InjOn Prod.fst (t : Set Position) := fun x hx y hy eq =>
    Prod.ext eq ((sm x hx).1.trans (sm y hy).1.symm)
  have h := small_product (t.image Prod.fst) (fun p hp => by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    exact (sm x hx).2) k (fun p hp => by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp (sub (mem_filter.mp hx).1)).2)
  rw [prod_image inj, card_image_of_injOn inj] at h
  have big : 8192 ^ u.card ≤ weight u := by
    rw [← prod_const]
    exact prod_le_prod fun x hx => le_of_not_gt (mem_filter.mp hx).2
  have split : weight s = weight t * weight u :=
    (prod_filter_mul_prod_filter_not s (fun x => x.1 < 8192) Prod.fst).symm
  have size : t.card + u.card = s.card := card_filter_add_card_filter_not _
  rw [split, ← size, pow_mul, show 2 ^ 13 = 8192 by decide, pow_add, ← mul_assoc]
  exact Nat.mul_le_mul h big

theorem Passes.card_le (h : Passes n) : (factors n).card ≤ 6 := by
  have e := weight_lower (h.subset h.ne dvd_rfl)
  rw [weight_factors h.ne] at e
  have lt := e.trans_lt (Nat.mul_lt_mul_of_pos_left h.small (by positivity))
  rw [← pow_add, Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at lt
  omega

def bits (s : Finset Position) := Nat.log 2 (weight s)

theorem part_size (r k : ℕ) : 13 * (part r k).card ≤ 26 + bits (part r k) := by
  have lt := (weight_lower (Subset.rfl : part r k ⊆ part r k)).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
      (by positivity))
  rw [← pow_add, Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at lt
  unfold bits
  omega

/-- Across all signatures the sum of the integer logarithms is below 280. -/
theorem bits_sum {b : ℕ} (hr : r ≠ 0) (lt : r < 2 ^ b) :
    ∑ k ∈ (pool r).image (fun x => signature x.1), bits (part r k) < b := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  rw [← prod_pow_eq_pow_sum]
  refine (prod_le_prod (g := fun k => weight (part r k))
    (fun k _ => Nat.pow_log_le_self 2 (part_pos r k).ne')).trans_lt ?_
  have eq (s : Finset Position) (f : Position → ℕ) :
      ∏ k ∈ s.image f, weight (s.filter fun x => f x = k) = weight s :=
    prod_fiberwise_of_maps_to (g := f) (s := s) (t := s.image f)
      (fun x hx => mem_image.mpr ⟨x, hx, rfl⟩) Prod.fst
  unfold part
  rw [eq (pool r) (fun x => signature x.1)]
  have sub : pool r ⊆ factors r := filter_subset _ _
  exact (weight_le sub hr).trans_lt lt

end PQZcash.Hinoki.Bitz.Fingerprint
