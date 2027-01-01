module

public import PQZcash.Hinoki.Soundness.Beep.Search

@[expose] public section

/-!
# A count over the field

Some sets of the opening are given by a bound on the number of elements of another set
(`Set.encard`). This file counts the elements of the field that a test takes, by going through the
numbers below `2 ^ 128` and reading each as an element (`fieldOfNat`), and proves that the count
is the `encard` of the set that the test decides. It is a program that goes through `2 ^ 128`
elements, not one that one could run, and it goes through no `Fintype F128`.
-/

namespace PQZcash.Hinoki.Beep

open PQZcash.Fields BF128Ghash

/-- **The count below a bound**: the numbers below `n` that `g` takes. -/
def countBelow (g : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countBelow g n + if g n then 1 else 0

/-- The count below a bound is the number of the numbers below it that `g` takes. -/
theorem countBelow_eq (g : ℕ → Bool) :
    ∀ n, countBelow g n = ((Finset.range n).filter fun k => g k = true).card
  | 0 => rfl
  | n + 1 => by
    rw [countBelow, countBelow_eq g n, Finset.range_add_one, Finset.filter_insert]
    split
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rw [Nat.add_zero]

/-- **The count over the field**: the elements that a test takes, counted through the numbers
below `2 ^ 128`. -/
def countF128 (f : F128 → Bool) : ℕ :=
  countBelow (fun k => f (fieldOfNat k)) (2 ^ 128)

/-- The element of a number below `2 ^ 128` reads back as the number. -/
theorem toNat_fieldOfNat {k : ℕ} (hk : k < 2 ^ 128) : (fieldOfNat k).toBitVec.toNat = k := by
  show (BitVec.ofNat 128 k).toNat = k
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

/-- **The count over the field is the `encard` of the set that the test decides.** -/
theorem countF128_eq_encard {f : F128 → Bool} {S : Set F128} (hf : ∀ a, f a = true ↔ a ∈ S) :
    (countF128 f : ℕ∞) = S.encard := by
  classical
  have hS : S = ((Finset.univ : Finset F128).filter fun a => f a = true : Set F128) := by
    ext a
    simp [hf]
  have hcard : ((Finset.range (2 ^ 128)).filter fun k => f (fieldOfNat k) = true).card
      = ((Finset.univ : Finset F128).filter fun a => f a = true).card := by
    refine Finset.card_nbij' fieldOfNat (fun a => a.toBitVec.toNat) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hk
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact hk.2
    · intro a ha
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      exact ⟨a.toBitVec.isLt, by rwa [fieldOfNat_toNat]⟩
    · intro k hk
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hk
      exact toNat_fieldOfNat hk.1
    · intro a _
      exact fieldOfNat_toNat a
  rw [countF128, countBelow_eq, hcard, hS, Set.encard_coe_eq_coe_finsetCard]

end PQZcash.Hinoki.Beep
