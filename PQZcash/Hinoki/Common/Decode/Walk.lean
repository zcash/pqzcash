module

public import PQZcash.Hinoki.Common.Decode.Degrees
public import PQZcash.Hinoki.Common.Decode.Splitter

/-!
# Meter the residual search before candidate filtering

The first projection is the library's exact sequence of prefixes. The
second charges every node of the recursion, including dead ends.
-/

@[expose] public section

namespace PQZcash.Hinoki.Common.Decode.RR

open PQZcash.Fields CompPoly CompPoly.GuruswamiSudan _root_.Polynomial

abbrev Prefix := CPolynomial F128
abbrev Charge := Bi → ℕ → ℕ

/-- Retain the refinement count from the field-root computation. -/
def level (Q : Bi) : List F128 × ℕ :=
  let p := equation Q
  if p == 0 then ([], 0)
  else
    let result := Split.field p
    (result.1.toList.dedup, result.2)

theorem level_eq (Q : Bi) : (level Q).1 = choices Q := by
  unfold level choices rootsInFieldForNonzeroEquation
  dsimp only
  split
  · rfl
  · simp [Split.field_eq, Decode.roots]

theorem level_le {Q : Bi} {x y : ℕ} (h : Fits Q x y) :
    (level Q).2 ≤ 128 * (y + 1) := by
  unfold level
  dsimp only
  split
  · exact Nat.zero_le _
  · apply (Split.field_bound _).trans
    apply Nat.mul_le_mul_left
    unfold Split.size
    rw [CPolynomial.natDegree_toPoly]
    exact max_le (Nat.succ_pos _) (h.weight_le.trans (Nat.le_succ _))

variable (charge : Charge)

/-- Each recursive call computes its prefixes and work together. -/
def walk : ℕ → Bi → ℕ → Prefix → List Prefix × ℕ
  | 0, Q, _, p => ([p], charge Q 0)
  | k+1, Q, i, p =>
    if Q.stripXAdicFactor == 0 then ([], charge Q 0)
    else
      let layer := level Q
      let sub := layer.1.map fun a =>
        walk k (child Q a) (i + 1) (extendPrefix p i a)
      (sub.flatMap Prod.fst, charge Q layer.2 + (sub.map Prod.snd).sum)

private theorem append_fold (f : F128 → Array Prefix) (xs : List F128) (init : Array Prefix) :
    (xs.foldl (fun out a => out ++ f a) init).toList =
      init.toList ++ xs.flatMap (fun a => (f a).toList) := by
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih => simp [ih]

theorem walk_eq (k : ℕ) (Q : Bi) (i : ℕ) (p : Prefix) :
    (walk charge k Q i p).1 =
      (transformedRothRuckensteinRootPrefixesWithFuel Decode.roots k Q i p).toList := by
  induction k generalizing Q i p with
  | zero => rfl
  | succ k ih =>
    rw [walk, transformedRothRuckensteinRootPrefixesWithFuel]
    split
    · rfl
    · rw [← Array.foldl_toList, append_fold]
      simp only [level_eq, List.nil_append, List.flatMap_map,
        ih, choices, equation, child]

theorem leaves_le (k : ℕ) (Q : Bi) (i : ℕ) (p : Prefix) :
    (walk charge k Q i p).1.length ≤ mass Q := by
  induction k generalizing Q i p with
  | zero => exact le_max_left ..
  | succ k ih =>
    rw [walk]
    split
    · exact Nat.zero_le _
    · simp only [level_eq, List.length_flatMap, List.map_map, Function.comp_def]
      apply le_trans _ (sum_mass Q)
      exact List.sum_le_sum fun _ _ => ih _ _ _

/-- A degree ceiling at the last level covers every node above it.
At most `mass Q` nodes are visited at any given depth. -/
theorem work_le {x y limit rate : ℕ}
    (hc : ∀ Q f, Fits Q limit y → f ≤ 128 * (y + 1) → charge Q f ≤ rate)
    (k : ℕ) (Q : Bi) (i : ℕ) (p : Prefix) (h : Fits Q x y) (bound : x + k * y ≤ limit) :
    (walk charge k Q i p).2 ≤ (k + 1) * rate * mass Q := by
  induction k generalizing Q i p x with
  | zero =>
    simp only [walk, zero_add, one_mul]
    apply (hc Q 0 _ (Nat.zero_le _)).trans (Nat.le_mul_of_pos_right _ (show 1 ≤ mass Q from le_max_left ..))
    exact fun a b nz => ⟨(h a b nz).1.trans (by omega), (h a b nz).2⟩
  | succ k ih =>
    have here (f : ℕ) (hf : f ≤ 128 * (y + 1)) : charge Q f ≤ rate * mass Q := by
      apply (hc Q f _ hf).trans (Nat.le_mul_of_pos_right _ (show 1 ≤ mass Q from le_max_left ..))
      exact fun a b nz => ⟨(h a b nz).1.trans (by omega), (h a b nz).2⟩
    rw [walk, Nat.succ_mul _ rate, add_mul, add_comm _ (rate * _)]
    split
    · exact (here 0 (Nat.zero_le _)).trans (Nat.le_add_right ..)
    · simp only [level_eq, List.map_map, Function.comp_def]
      apply Nat.add_le_add (here _ (level_le h))
      apply le_trans _ (Nat.mul_le_mul_left ((k + 1) * rate) (sum_mass Q))
      rw [← List.sum_map_mul_left]
      rw [Nat.succ_mul] at bound
      exact List.sum_le_sum fun a _ => ih _ _ _ (h.child_le a) (by omega)

end PQZcash.Hinoki.Common.Decode.RR
