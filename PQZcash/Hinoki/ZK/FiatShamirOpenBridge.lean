module

public import PQZcash.Hinoki.ZK.FiatShamirOpen
public import PQZcash.Hinoki.ZK.FiatShamirTreesBridge

@[expose] public section

/-!
# The cut tape of a run that did not stop

A stage of the format `FSFormat₃` of `FiatShamirOpen.lean` consumes a prefix of its tape: the blocks
up to the round before which its stop rule holds (`cutTape`). This file proves that the prefix is
the whole tape when no rule holds before the last round, which is the case of a passing run.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

/-- A chain with a stop rule consumes the whole tape, or the rule holds of what it consumed. -/
theorem cutTape_eq_or {B : Type*} (stop : List B → Bool) (tape : List B) :
    cutTape stop tape = tape ∨ stop (cutTape stop tape) = true := by
  have key : ∀ (tail bs : List B), tail.take (haltLen stop bs tail) = tail ∨
      stop (bs ++ tail.take (haltLen stop bs tail)) = true := by
    intro tail
    induction tail with
    | nil => exact fun _ => Or.inl rfl
    | cons b t ih =>
      intro bs
      rw [haltLen]
      cases hs : stop bs with
      | true => exact Or.inr (by simpa using hs)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.take_succ_cons]
        rcases ih (bs ++ [b]) with h | h
        · exact Or.inl (by rw [h])
        · exact Or.inr (by simpa using h)
  simpa [cutTape] using key tape []

/-- A chain whose stop rule holds of no proper prefix of the tape consumes the whole tape. -/
theorem cutTape_eq_self {B : Type*} (stop : List B → Bool) (tape : List B)
    (h : ∀ i < tape.length, stop (tape.take i) = false) : cutTape stop tape = tape := by
  rw [cutTape, haltLen_eq_length stop [] tape (by simpa using h), List.take_length]

end PQZcash.Hinoki.ZK
