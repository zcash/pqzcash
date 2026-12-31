module

public import PQZcash.Hinoki.Bitz.Fingerprint.Branches

@[expose] public section

/-!
# Counting all passing divisors of a BitZ residual

The integer logarithms of the signature groups sum to less than 280.
A group needs at least 63 bits to contain a passing divisor. If one group
has at least 217 bits, it is the only possible source of divisors. In that
case the small-factor calculation handles up to 23 positions.

Otherwise each group has at most 18 positions. The LYM inequality on sets
of at most six positions gives a bound of 90 divisors per bit in this case.
-/

namespace PQZcash.Hinoki.Bitz.Fingerprint

open Finset

variable {s : Finset Position} {t : Finset ℕ}

theorem factor_antichain (pass : ∀ n ∈ t, Passes n) : Incomparable t factors := by
  intro a ha b hb sub
  have pa := pass a ha
  have pb := pass b hb
  have dvd : weight (factors a) ∣ weight (factors b) :=
    prod_dvd_prod_of_subset _ _ _ sub
  rw [weight_factors pa.ne, weight_factors pb.ne] at dvd
  have := pa.large
  have := pb.small
  exact (Nat.eq_of_dvd_of_lt_two_mul pb.ne dvd (by omega)).symm

theorem bits_of_mem {n : ℕ} (pass : Passes n) (sub : factors n ⊆ s)
    (hp : ∀ x ∈ s, 0 < x.1) : 63 ≤ bits s := by
  apply Nat.le_log_of_pow_le (by decide)
  exact pass.large.trans ((weight_factors pass.ne).ge.trans
    (prod_le_prod_of_subset_of_one_le sub fun _ h _ => hp _ h))

theorem layer_bound {m b i : ℕ} (size : 13 * m ≤ 26 + b) (lo : 63 ≤ b) (hi : b < 217)
    (small : i ≤ 6) : m.choose i ≤ 90 * b := by
  have table : ∀ n : Fin 19, ∀ j : Fin 7,
      n.val.choose j.val ≤ 90 * max 63 (13 * n.val - 26) := by decide +kernel
  exact (table ⟨m, by omega⟩ ⟨i, by omega⟩).trans (Nat.mul_le_mul_left 90
    (show max 63 (13 * m - 26) ≤ b by omega))

theorem count_part (hs : 13 * s.card ≤ 26 + bits s) (hi : bits s < 217)
    (hp : ∀ x ∈ s, 0 < x.1) (ht : ∀ n ∈ t, Passes n ∧ factors n ⊆ s) :
    t.card ≤ 90 * bits s := by
  obtain empty | ⟨n, hn⟩ := t.eq_empty_or_nonempty
  · simp [empty]
  have lo := bits_of_mem (ht n hn).1 (ht n hn).2 hp
  exact count_layers (fun a ha => (ht a ha).2)
    (factor_antichain fun a ha => (ht a ha).1) (by omega)
    (fun a ha => layer_bound hs lo hi (ht a ha).1.card_le)

theorem count_one_signature {r k : ℕ} (hi : bits (part r k) < 280)
    (ht : ∀ n ∈ t, Passes n ∧ factors n ⊆ part r k) :
    t.card ≤ divisorBound := by
  obtain ⟨g, ok, subset, all⟩ := group_of_check branches_checked k
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at ok
  have valid : ∀ p ∈ g, 0 < p ∧ p ≤ 8192 := by
    intro p hp
    have pm := List.mem_filter.mp (List.mem_filter.mp (subset hp)).1
    have lo := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp pm.2).1
    exact ⟨by omega, (List.mem_range.mp pm.1).le⟩
  have cover : Covers g (part r k) := by
    intro x hx lt
    obtain ⟨mem, eq⟩ := mem_filter.mp hx
    obtain ⟨first, small⟩ := (mem_filter.mp mem).2 lt
    exact ⟨first, all _ small ((key_eq small).trans eq)⟩
  have size := part_size r k
  refine le_trans (count_branches valid (by omega) (by omega) cover (by decide)
    (fun n hn => (ht n hn).2) (factor_antichain fun n hn => (ht n hn).1) ?_) ok.2
  intro n hn
  have pass := (ht n hn).1
  rw [weight_factors pass.ne]
  exact Nat.le_sub_one_of_lt pass.small

theorem count {r : ℕ} (hr : r ≠ 0) (lt : r < 2 ^ 280)
    (ht : ∀ n ∈ t, Passes n ∧ n ∣ r) : t.card ≤ divisorBound := by
  let tags := (pool r).image (fun x => signature x.1)
  have image : ∀ n ∈ t, signature n ∈ tags := by
    intro n hn
    obtain ⟨pass, hd⟩ := ht n hn
    have ne : (factors n).Nonempty := by
      by_contra! empty
      have one := weight_factors pass.ne
      rw [empty, weight, prod_empty] at one
      have := pass.large
      omega
    obtain ⟨x, hx⟩ := ne
    exact mem_image.mpr ⟨x, mem_filter.mp (pass.subset hr hd hx)⟩
  have total : ∑ k ∈ tags, bits (part r k) < 280 := bits_sum hr lt
  have pos : ∀ k, ∀ x ∈ part r k, 0 < x.1 :=
    fun k _ hx => (mem_factors.mp (part_subset r k hx)).1.pos
  by_cases large : ∃ k ∈ tags, 217 ≤ bits (part r k)
  · obtain ⟨k, hk, big⟩ := large
    rw [← add_sum_erase _ _ hk] at total
    refine count_one_signature (r := r) (k := k) (by omega) ?_
    intro n hn
    obtain ⟨pass, hd⟩ := ht n hn
    have sub := pass.subset hr hd
    have eq : signature n = k := by
      by_contra ne
      have lo := bits_of_mem pass sub (pos _)
      have bound := single_le_sum (fun j _ => Nat.zero_le (bits (part r j)))
        (mem_erase.mpr ⟨ne, image n hn⟩)
      omega
    exact ⟨pass, eq ▸ sub⟩
  push Not at large
  calc
    t.card = ∑ k ∈ tags, (t.filter fun n => signature n = k).card := by
      simpa using (sum_fiberwise_of_maps_to image (fun _ => (1 : ℕ))).symm
    _ ≤ ∑ k ∈ tags, 90 * bits (part r k) := by
      refine sum_le_sum fun k hk => count_part (part_size r k) (large k hk) (pos k) ?_
      intro n hn
      obtain ⟨mem, eq⟩ := mem_filter.mp hn
      obtain ⟨pass, hd⟩ := ht n mem
      exact ⟨pass, eq ▸ pass.subset hr hd⟩
    _ ≤ divisorBound := by rw [← mul_sum]; unfold divisorBound; omega

end PQZcash.Hinoki.Bitz.Fingerprint
