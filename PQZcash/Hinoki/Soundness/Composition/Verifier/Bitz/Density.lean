module

public import PQZcash.Hinoki.Soundness.Composition.Blocks

@[expose] public section

/-!
# A block whose coordinates have sets of their own

The composition bounds the chance of a block of challenges by the density of a set of whole
blocks (`PQZcash/Hinoki/Soundness/Composition/Blocks.lean`). The lemmas of the product tree
give a set for each challenge, for the challenges before it. This file is the step between the
two: the blocks with a coordinate in its set.

* `Hits S block`: some coordinate of the block is in the set that `S` gives for the coordinates
  before it.
* `hits_of_getD`: a coordinate in its set, by its place, gives `Hits`.
* `ncard_hits_mul_le`: if every set has at most `n` elements, the blocks of `k` coordinates
  with a coordinate in its set have density at most `k * n / 2 ^ 128`.

Proved: the count, for any sets. Not proved here: anything about a verifier.
-/

namespace PQZcash.Hinoki.Composition.BitzTie

open PQZcash.Fields

/-- **A coordinate of the block is in its set.** `S earlier` is the set of the coordinate after
the coordinates `earlier`. -/
def Hits : (List F128 → Set F128) → List F128 → Prop
  | _, [] => False
  | S, a :: block => a ∈ S [] ∨ Hits (fun earlier => S (a :: earlier)) block

/-- A coordinate that is in its set, by its place in the block. -/
theorem hits_of_getD : ∀ (S : List F128 → Set F128) (block : List F128) (i : ℕ),
    i < block.length → block.getD i 0 ∈ S (block.take i) → Hits S block
  | _, [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _, _ :: _, 0, _, h => Or.inl h
  | S, a :: block, i + 1, hi, h =>
    Or.inr (hits_of_getD (fun earlier => S (a :: earlier)) block i
      (Nat.lt_of_succ_lt_succ hi) h)

/-- A block with a coordinate in its set has a set that is not empty. -/
theorem exists_mem_of_hits : ∀ {S : List F128 → Set F128} {block : List F128},
    Hits S block → ∃ earlier c, c ∈ S earlier
  | _, [], h => h.elim
  | _, a :: _, h => by
    rcases h with h | h
    · exact ⟨[], a, h⟩
    · obtain ⟨earlier, c, hc⟩ := exists_mem_of_hits h
      exact ⟨a :: earlier, c, hc⟩

open Classical in
/-- **The density of the blocks with a coordinate in its set.** If every set has at most `n`
elements, at most `k * n * (2 ^ 128) ^ k / 2 ^ 128` blocks of `k` coordinates have a coordinate
in its set. -/
theorem ncard_hits_mul_le {n : ℕ} : ∀ (k : ℕ) (S : List F128 → Set F128),
    (∀ earlier, (S earlier).ncard ≤ n) →
    {p : Fin k → F128 | Hits S (List.ofFn p)}.ncard * 2 ^ 128 ≤ k * n * (2 ^ 128) ^ k
  | 0, S, _ => by
    have hempty : {p : Fin 0 → F128 | Hits S (List.ofFn p)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun p hp => by simp [Hits] at hp
    rw [hempty, Set.ncard_empty]
    simp
  | k + 1, S, hS => by
    have hcard : Fintype.card (Fin k → F128) = (2 ^ 128) ^ k := by
      rw [Fintype.card_fun, Fintype.card_fin, F128.card]
    -- The blocks are counted by their first coordinate.
    have hsplit : {p : Fin (k + 1) → F128 | Hits S (List.ofFn p)}.ncard
        = ∑ a : F128, {p : Fin k → F128 | Hits S (a :: List.ofFn p)}.ncard := by
      have h := ncard_accepted_succ (fun block => decide (Hits S block)) k
      simpa using h
    -- A first coordinate in its set takes every block, and another one takes the blocks that
    -- have a later coordinate in its set.
    have hone (a : F128) : {p : Fin k → F128 | Hits S (a :: List.ofFn p)}.ncard
        ≤ (if a ∈ S [] then (2 ^ 128) ^ k else 0)
          + {p : Fin k → F128 | Hits (fun earlier => S (a :: earlier)) (List.ofFn p)}.ncard := by
      by_cases ha : a ∈ S []
      · rw [ite_eq_left ha, ← hcard, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
        exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (Nat.le_add_right _ _)
      · rw [ite_eq_right ha, Nat.zero_add]
        refine le_of_eq (congrArg Set.ncard (Set.ext fun p => ?_))
        exact ⟨fun h => h.resolve_left ha, Or.inr⟩
    have hfirst : ∑ a : F128, (if a ∈ S [] then (2 ^ 128) ^ k else 0)
        = (S []).ncard * (2 ^ 128) ^ k := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card']
      congr 2
      ext a
      simp
    have hrest : (∑ a : F128,
        {p : Fin k → F128 | Hits (fun earlier => S (a :: earlier)) (List.ofFn p)}.ncard)
          * 2 ^ 128 ≤ 2 ^ 128 * (k * n * (2 ^ 128) ^ k) := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum fun a _ =>
        ncard_hits_mul_le k (fun earlier => S (a :: earlier)) fun earlier => hS _).trans ?_
      rw [Finset.sum_const, Finset.card_univ, F128.card, smul_eq_mul]
    calc {p : Fin (k + 1) → F128 | Hits S (List.ofFn p)}.ncard * 2 ^ 128
        ≤ ((S []).ncard * (2 ^ 128) ^ k
          + ∑ a : F128, {p : Fin k → F128 |
            Hits (fun earlier => S (a :: earlier)) (List.ofFn p)}.ncard) * 2 ^ 128 := by
          rw [hsplit, ← hfirst, ← Finset.sum_add_distrib]
          exact Nat.mul_le_mul_right _ (Finset.sum_le_sum fun a _ => hone a)
      _ ≤ n * (2 ^ 128) ^ k * 2 ^ 128 + 2 ^ 128 * (k * n * (2 ^ 128) ^ k) := by
          rw [Nat.add_mul]
          exact Nat.add_le_add
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hS []))) hrest
      _ = (k + 1) * n * (2 ^ 128) ^ (k + 1) := by ring

end PQZcash.Hinoki.Composition.BitzTie
