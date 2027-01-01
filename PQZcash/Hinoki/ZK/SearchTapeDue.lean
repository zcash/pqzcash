module

public import PQZcash.Hinoki.ZK.SearchTape

@[expose] public section

/-!
# Two more choices of the rounds at which the prover sends

`SearchTape.lean` splits the tape of a stage with proofs of work for any rounds `due` at which
the prover sends its message and the stage reads the stop rule of the game, given `DueLaws`.
The rounds of the statements of the library are the gates of the `coin` steps (`gateAt`). This
file has two more.

* `firstAt`, `firstAt_laws`: the first round of a stage and the round after every block of the
  game, while a `coin` step is left. This is the order of the Rust, which absorbs a message,
  then searches, then samples. Such a round is the first round of a step (`search_of_firstAt`).
  At a search it is the round before the digest of the transcript is asked, so the message is
  sent and absorbed before the search.
* `stepAt`, `stepAt_laws`: the first round of every step. Every step between two blocks of the
  game sees the message before the next block, so a framer can split the message over these
  steps; the view holds the message once for each of them.

## What is not covered

The bounds on the probability that a stage ends in order (`SearchTapeComplete.lean`) are proved
for the gates only.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle
open MeasureTheory
open scoped ENNReal

/-! ## The round after a block of the game: the order of the Rust -/

section First

variable {B : Type}

/-- The step is a `coin` step. -/
def WStep.isCoin : WStep B → Bool
  | .coin _ => true
  | .work _ _ _ => false

/-- The rounds at which a stage in the order of the Rust sends and reads its stop rule: the
first round of the stage and the round after every block of the game, while the schedule has
not stopped and a `coin` step is left. Such a round is the first round of a step
(`search_of_firstAt`). If the step is a search, the message is sent before the search and the
block of the game comes after it: the Rust absorbs a message, then searches, then samples. If
the step is a `coin` step, the round is its gate.

After the last `coin` step no round is due, so the searches that are left run and no message
is sent for them, as at the gates. -/
def firstAt (steps : List (WStep B)) (bs : List B) : Bool :=
  !(wrun steps bs).stopped && (bs.isEmpty || coinDue (wrun steps bs.dropLast)) &&
    (wrun steps bs).todo.any WStep.isCoin

/-- The first round of a stage is due if its schedule has a `coin` step. -/
theorem firstAt_nil (steps : List (WStep B)) :
    firstAt steps [] = steps.any WStep.isCoin := by
  cases steps <;> simp [firstAt, wrun, WState.stopped]

/-- The round after a block is due if the block was a block of the game, the schedule has not
stopped and a `coin` step is left. -/
theorem firstAt_snoc (steps : List (WStep B)) (bs : List B) (b : B) :
    firstAt steps (bs ++ [b]) =
      (!(wrun steps (bs ++ [b])).stopped && coinDue (wrun steps bs) &&
        (wrun steps (bs ++ [b])).todo.any WStep.isCoin) := by
  have h : (bs ++ [b]).isEmpty = false := by cases bs <;> rfl
  rw [firstAt, h, List.dropLast_concat, Bool.false_or]

/-- A block takes steps off the schedule and puts none on it. -/
theorem WState.todo_step_suffix (s : WState B) (b : B) : (s.step b).todo <:+ s.todo := by
  rcases s with ⟨todo, search, dead, len⟩
  by_cases hst : (WState.mk todo search dead len).stopped = true
  · simp [WState.step, hst]
  · rw [Bool.not_eq_true] at hst
    rcases todo with _ | ⟨st, rest⟩
    · simp [WState.stopped] at hst
    · rcases st with lead | ⟨lead, ok, cap⟩ <;> rcases search with _ | ⟨p, k⟩ <;>
        simp only [WState.step, hst, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
        first | exact List.suffix_refl _ | exact List.suffix_cons _ _

/-- A block of the game is due only at a `coin` step. -/
theorem any_isCoin_of_coinDue {s : WState B} (h : coinDue s = true) :
    s.todo.any WStep.isCoin = true := by
  rcases s with ⟨todo, search, dead, len⟩
  rcases todo with _ | ⟨st, rest⟩
  · simp [coinDue] at h
  · rcases st with lead | ⟨lead, ok, cap⟩
    · simp [WStep.isCoin]
    · simp [coinDue] at h

/-- After a block of the game no step is open. -/
theorem search_step_of_coinDue {s : WState B} (h : coinDue s = true) (b : B) :
    (s.step b).search = none := by
  rcases s with ⟨todo, search, dead, len⟩
  have hst := stopped_of_coinDue h
  rcases todo with _ | ⟨st, rest⟩
  · simp [WState.stopped] at hst
  · rcases st with lead | ⟨lead, ok, cap⟩
    · rcases search with _ | ⟨p, k⟩
      · obtain rfl : lead = 0 := by simpa [coinDue, hst] using h
        simp [WState.step, hst]
      · have hk : ¬k + 1 < lead := by
          have : lead ≤ k + 1 := by simpa [coinDue, hst] using h
          omega
        simp [WState.step, hst, hk]
    · simp [coinDue] at h

/-- **A block that ends a step.** If no step is open after a block and the schedule has not
stopped, the block ended the first step left, and it was a block of the game exactly if that
step is a `coin` step. -/
theorem WState.step_done {s : WState B} {b : B} (hst : (s.step b).stopped = false)
    (hs : (s.step b).search = none) :
    ∃ st, s.todo = st :: (s.step b).todo ∧ coinDue s = st.isCoin := by
  have hst' : s.stopped = false := by
    by_contra h'
    rw [Bool.not_eq_false] at h'
    rw [WState.stopped_step h'] at hst
    cases hst
  rcases s with ⟨todo, search, dead, len⟩
  rcases todo with _ | ⟨st, rest⟩
  · simp [WState.stopped] at hst'
  obtain rfl : dead = false := by simpa [WState.stopped] using hst'
  rcases st with lead | ⟨lead, ok, cap⟩ <;> rcases search with _ | ⟨p, k⟩
  · by_cases hl : lead = 0
    · subst hl
      exact ⟨.coin 0, by simp [WState.step, WState.stopped],
        by simp [coinDue, WState.stopped, WStep.isCoin]⟩
    · simp [WState.step, WState.stopped, hl] at hs
  · by_cases hk : k + 1 < lead
    · simp [WState.step, WState.stopped, hk] at hs
    · refine ⟨.coin lead, by simp [WState.step, WState.stopped, hk], ?_⟩
      simp only [coinDue, WState.stopped, WStep.isCoin, List.isEmpty_cons, Bool.or_self,
        Bool.not_false, Bool.true_and, decide_eq_true_eq]
      omega
  · by_cases hc : cap = 0
    · simp [WState.step, WState.stopped, hc] at hst
    · simp [WState.step, WState.stopped, hc] at hs
  · by_cases hk : k < lead
    · simp [WState.step, WState.stopped, hk] at hs
    · by_cases hok : ok b = true
      · exact ⟨.work lead ok cap, by simp [WState.step, WState.stopped, hk, hok],
          by simp [coinDue, WStep.isCoin]⟩
      · by_cases hcap : k - lead + 1 < cap
        · simp [WState.step, WState.stopped, hk, hok, hcap] at hs
        · simp [WState.step, WState.stopped, hk, hok, hcap] at hst

/-- A due round is the first round of a step: the round at which the transcript absorbs what
the framer of the stage gives (`workAdd`, `OpenWorkLayout.lean`). -/
theorem search_of_firstAt {steps : List (WStep B)} {bs : List B}
    (h : firstAt steps bs = true) : (wrun steps bs).search = none := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton bs b _ =>
    rw [firstAt_snoc] at h
    simp only [Bool.and_eq_true] at h
    rw [wrun_snoc]
    exact search_step_of_coinDue h.1.2 b

/-- While a `coin` step is left and the schedule has not stopped, the round is due or a message
is pending. -/
theorem firstAt_or_pendOf (steps : List (WStep B)) : ∀ bs : List B,
    (wrun steps bs).stopped = false → (wrun steps bs).todo.any WStep.isCoin = true →
      firstAt steps bs = true ∨ pendOf (firstAt steps) steps bs = true := by
  intro bs
  induction bs using List.reverseRecOn with
  | nil =>
    intro _ hany
    exact Or.inl ((firstAt_nil steps).trans hany)
  | append_singleton bs b ih =>
    intro hst hany
    by_cases hc : coinDue (wrun steps bs) = true
    · exact Or.inl (by rw [firstAt_snoc, hst, hc, hany]; rfl)
    · rw [Bool.not_eq_true] at hc
      rw [wrun_snoc] at hst hany
      have hst' : (wrun steps bs).stopped = false := by
        by_contra h'
        rw [Bool.not_eq_false] at h'
        rw [WState.stopped_step h'] at hst
        cases hst
      have hany' : (wrun steps bs).todo.any WStep.isCoin = true := by
        rw [List.any_eq_true] at hany ⊢
        obtain ⟨x, hx, hx'⟩ := hany
        exact ⟨x, ((wrun steps bs).todo_step_suffix b).subset hx, hx'⟩
      refine Or.inr ?_
      rw [pendOf_snoc, hc]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
      exact (ih hst' hany').symm

/-- The rounds after the blocks of the game obey the laws of due rounds: the message of a block
of the game was sent after the block of the game before it, or at the first round of the
stage. -/
theorem firstAt_laws (steps : List (WStep B)) : DueLaws steps (firstAt steps) where
  running bs h := by
    simp only [firstAt, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1.1
  before_coin bs h := firstAt_or_pendOf steps bs (stopped_of_coinDue h) (any_isCoin_of_coinDue h)

end First

/-! ## The first round of every step -/

section Step

variable {B : Type}

/-- The rounds at which a stage sends at the first round of every step, a `coin` step or a
search, while a `coin` step is left. Between two blocks of the game every step sees the message
before the next block of the game, so a framer can absorb one part of it at one step and
another part at a later step (`Framer`, `OpenWorkLayout.lean`). The view of this prover holds
that message once for each of these steps; with `firstAt` it holds it once. -/
def stepAt (steps : List (WStep B)) (bs : List B) : Bool :=
  !(wrun steps bs).stopped && (wrun steps bs).search.isNone &&
    (wrun steps bs).todo.any WStep.isCoin

/-- A round after a block of the game is the first round of a step: the rounds `firstAt` are
among the rounds `stepAt`. -/
theorem stepAt_of_firstAt {steps : List (WStep B)} {bs : List B}
    (h : firstAt steps bs = true) : stepAt steps bs = true := by
  have hs := search_of_firstAt h
  simp only [firstAt, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp [stepAt, h.1.1, h.2, hs]

/-- Inside a step, while a `coin` step is left, the message sent at its first round is
pending. -/
theorem pendOf_stepAt_of_search (steps : List (WStep B)) : ∀ bs : List B,
    (wrun steps bs).stopped = false → (wrun steps bs).search.isSome = true →
      (wrun steps bs).todo.any WStep.isCoin = true →
        pendOf (stepAt steps) steps bs = true := by
  intro bs
  induction bs using List.reverseRecOn with
  | nil =>
    intro _ h
    simp [wrun] at h
  | append_singleton bs b ih =>
    intro hst hs hany
    rw [wrun_snoc] at hst hs hany
    have hst' : (wrun steps bs).stopped = false := by
      by_contra h'
      rw [Bool.not_eq_false] at h'
      rw [WState.stopped_step h'] at hst
      cases hst
    have hc : coinDue (wrun steps bs) = false := by
      by_contra h'
      rw [Bool.not_eq_false] at h'
      rw [search_step_of_coinDue h'] at hs
      cases hs
    have hany' : (wrun steps bs).todo.any WStep.isCoin = true := by
      rw [List.any_eq_true] at hany ⊢
      obtain ⟨x, hx, hx'⟩ := hany
      exact ⟨x, ((wrun steps bs).todo_step_suffix b).subset hx, hx'⟩
    rw [pendOf_snoc, hc]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
    by_cases hn : (wrun steps bs).search.isSome = true
    · exact Or.inl (ih hst' hn hany')
    · exact Or.inr (by simp [stepAt, hst', hany', Option.not_isSome_iff_eq_none.mp hn])

/-- The first rounds of the steps obey the laws of due rounds: a block of the game is read at
the first round of a `coin` step without lead blocks, or inside a `coin` step. -/
theorem stepAt_laws (steps : List (WStep B)) : DueLaws steps (stepAt steps) where
  running bs h := by
    simp only [stepAt, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1.1
  before_coin bs h := by
    have hst := stopped_of_coinDue h
    have hany := any_isCoin_of_coinDue h
    by_cases hn : (wrun steps bs).search.isSome = true
    · exact Or.inr (pendOf_stepAt_of_search steps bs hst hn hany)
    · exact Or.inl (by simp [stepAt, hst, hany, Option.not_isSome_iff_eq_none.mp hn])

end Step

end PQZcash.Hinoki.ZK
