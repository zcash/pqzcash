module

public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Function.Iterate

@[expose] public section

/-!
# Loops as folds

The Rust's loops are `for` loops in the Lean, over a list or over a range, in the monad `Id`.
A loop whose body always goes on is a fold of the body over the list, and one whose body does
not look at its place is an iterate. These lemmas say so, for the proofs that replace the loops
of a function by folds.
-/

namespace PQZcash.Hinoki

/-- A loop over a list whose body always goes on is a fold. -/
theorem forIn_eq_foldl {α β : Type} (l : List α) (init : β) (f : α → β → Id (ForInStep β))
    (g : β → α → β) (h : ∀ a b, f a b = pure (ForInStep.yield (g b a))) :
    forIn l init f = pure (l.foldl g init) := by
  have hf : f = fun a b => pure (ForInStep.yield (g b a)) := funext fun a => funext fun b => h a b
  rw [hf, List.forIn_pure_yield_eq_foldl]

/-- A loop over a range whose body always goes on is a fold over the numbers below its end. -/
theorem forIn_range_eq_foldl {β : Type} (n : ℕ) (init : β) (f : ℕ → β → Id (ForInStep β))
    (g : β → ℕ → β) (h : ∀ a b, f a b = pure (ForInStep.yield (g b a))) :
    forIn [0:n] init f = pure ((List.range' 0 n).foldl g init) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', forIn_eq_foldl _ _ _ g h]
  simp [Std.Legacy.Range.size]

/-- A loop over a range whose body always goes on, and does not look at its place, is an
iterate. -/
theorem forIn_range_eq_iterate {β : Type} (n : ℕ) (init : β) (f : ℕ → β → Id (ForInStep β))
    (g : β → β) (h : ∀ a b, f a b = pure (ForInStep.yield (g b))) :
    forIn [0:n] init f = pure (g^[n] init) := by
  rw [forIn_range_eq_foldl n init f (fun b _ => g b) h, List.foldl_const]
  simp

/-- A loop over a list whose body always goes on, started from the image of a state under `φ`,
is the image of a fold over the states that `φ` is from. -/
theorem forIn_image_eq_foldl {α β γ : Type} (φ : γ → β) (l : List α) (init : γ)
    (f : α → β → Id (ForInStep β)) (g : γ → α → γ)
    (h : ∀ a c, f a (φ c) = pure (ForInStep.yield (φ (g c a)))) :
    forIn l (φ init) f = pure (φ (l.foldl g init)) := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, h, pure_bind, List.foldl_cons]
    exact ih (g init a)

/-- A loop over a range whose body always goes on, started from the image of a state under `φ`,
is the image of a fold over the numbers below its end. -/
theorem forIn_range_image_eq_foldl {β γ : Type} (φ : γ → β) (n : ℕ) (init : γ)
    (f : ℕ → β → Id (ForInStep β)) (g : γ → ℕ → γ)
    (h : ∀ a c, f a (φ c) = pure (ForInStep.yield (φ (g c a)))) :
    forIn [0:n] (φ init) f = pure (φ ((List.range' 0 n).foldl g init)) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', forIn_image_eq_foldl φ _ init f g h]
  simp [Std.Legacy.Range.size]

/-- A loop over a range whose body always goes on, and does not look at its place, started from
the image of a state under `φ`, is the image of an iterate over the states that `φ` is from. -/
theorem forIn_range_image_eq_iterate {β γ : Type} (φ : γ → β) (n : ℕ) (init : γ)
    (f : ℕ → β → Id (ForInStep β)) (g : γ → γ)
    (h : ∀ a c, f a (φ c) = pure (ForInStep.yield (φ (g c)))) :
    forIn [0:n] (φ init) f = pure (φ (g^[n] init)) := by
  rw [forIn_range_image_eq_foldl φ n init f (fun c _ => g c) h, List.foldl_const]
  simp

end PQZcash.Hinoki
