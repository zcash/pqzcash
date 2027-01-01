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
* `pendOf_firstAt`, `stageOkAt_firstAt`: in this order the public test of a stage never
  rejects for a pending message: at a due round and after the last step none is pending. What
  the order needs is that the stop rule is read at the due rounds.
* `stageOkAt_firstAt_search_coin`: a stage of one search and one sample that sends before the
  search and ends in order. The public test in this order is not empty.
* `stepAt`, `stepAt_laws`: the first round of every step. Every step between two blocks of the
  game sees the message before the next block, so a framer can split the message over these
  steps; the view holds the message once for each of them.

* `DueEnds`, `gateAt_ends`, `firstAt_ends`: two more laws, which the gates and the rounds
  `firstAt` have. A due round is the first round of a step, and a `coin` step is left there.
  With them a stage ends in order unless a search is at its cap, and the bound on that is the
  one at the gates (`stageOkAt_weaveAt_of_alive`, `weaveAt_dead_prob_le`,
  `SearchTapeComplete.lean`).

## What is not covered

`DueEnds` is not proved for `stepAt`. Above a stage, the bound on a key whose attempts publish
nothing is stated for `firstAt` at the key switch authorization
(`KeyRomFirstUpperComplete.lean`), and for the gates at the other keys; the release and the
composed statements are stated for `firstAt` at that key (`ReleaseFirstUpper.lean`,
`TraceRefinement/Internal/ComposedFirstUpper.lean`) and for the gates at the others.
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

/-- A block that is not a block of the game leaves a `coin` step on the schedule. -/
theorem any_isCoin_step {s : WState B} (hc : coinDue s = false)
    (h : s.todo.any WStep.isCoin = true) (b : B) :
    (s.step b).todo.any WStep.isCoin = true := by
  rcases s with ⟨todo, search, dead, len⟩
  by_cases hst : (WState.mk todo search dead len).stopped = true
  · simpa [WState.step, hst] using h
  · rw [Bool.not_eq_true] at hst
    rcases todo with _ | ⟨st, rest⟩
    · simp at h
    · rcases st with lead | ⟨lead, ok, cap⟩ <;> rcases search with _ | ⟨p, k⟩
      · have hl : lead ≠ 0 := by simpa [coinDue, hst] using hc
        simpa [WState.step, hst, hl] using h
      · have hk : k + 1 < lead := by
          have : ¬lead ≤ k + 1 := by simpa [coinDue, hst] using hc
          omega
        simpa [WState.step, hst, hk] using h
      · have h' : rest.any WStep.isCoin = true := by simpa [WStep.isCoin] using h
        simp only [WState.step, hst, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> simp [WStep.isCoin, h']
      · have h' : rest.any WStep.isCoin = true := by simpa [WStep.isCoin] using h
        simp only [WState.step, hst, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> simp [WStep.isCoin, h']

/-- **Due rounds at which a stage can end in order.** Two laws beside `DueLaws`: a due round is
the first round of a step, so no step is open there, and a `coin` step is left at a due round,
so the message sent there is for a block of the game that the schedule still reads. The public
test `stageOkAt` asks that no step is open and that no message is pending; without the first law
a stage can end at a due round inside a step, and without the second a message sent after the
last `coin` step stays pending to the end of the schedule. Both are needed for the statement
that a stage ends in order unless a search is at its cap (`stageOkAt_weaveAt_of_alive`,
`SearchTapeComplete.lean`); `DueLaws` alone does not give it. -/
structure DueEnds (steps : List (WStep B)) (due : List B → Bool) : Prop where
  first : ∀ bs, due bs = true → (wrun steps bs).search = none
  coin_left : ∀ bs, due bs = true → (wrun steps bs).todo.any WStep.isCoin = true

/-- While a message is pending, a `coin` step is left, if one is left at every due round: the
step of the block of the game that the message was sent for. -/
theorem any_isCoin_of_pendOf {steps : List (WStep B)} {due : List B → Bool}
    (hdue : ∀ bs, due bs = true → (wrun steps bs).todo.any WStep.isCoin = true) :
    ∀ bs : List B, pendOf due steps bs = true →
      (wrun steps bs).todo.any WStep.isCoin = true := by
  intro bs
  induction bs using List.reverseRecOn with
  | nil =>
    intro h
    simp [pendOf_nil] at h
  | append_singleton bs b ih =>
    intro h
    rw [pendOf_snoc] at h
    by_cases hc : coinDue (wrun steps bs) = true
    · simp [hc] at h
    · rw [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h
      rw [wrun_snoc]
      refine any_isCoin_step hc ?_ b
      rcases h with h | h
      · exact ih h
      · exact hdue bs h

/-- With a `coin` step left at every due round, no message is pending once the schedule is
complete. -/
theorem pendOf_of_todo_isEmpty {steps : List (WStep B)} {due : List B → Bool}
    (hdue : ∀ bs, due bs = true → (wrun steps bs).todo.any WStep.isCoin = true) {bs : List B}
    (h : (wrun steps bs).todo.isEmpty = true) : pendOf due steps bs = false := by
  by_contra hp
  rw [Bool.not_eq_false] at hp
  have hany := any_isCoin_of_pendOf hdue bs hp
  rw [List.isEmpty_iff.mp h] at hany
  simp at hany

/-- At the gate of a `coin` step a `coin` step is left: that step. -/
theorem any_isCoin_of_gateDue {s : WState B} (h : gateDue s = true) :
    s.todo.any WStep.isCoin = true := by
  rcases s with ⟨todo, search, dead, len⟩
  rcases todo with _ | ⟨st, rest⟩
  · simp [gateDue] at h
  · rcases st with lead | ⟨lead, ok, cap⟩
    · simp [WStep.isCoin]
    · simp [gateDue] at h

/-- The gates of the `coin` steps are rounds at which a stage can end in order. -/
theorem gateAt_ends (steps : List (WStep B)) : DueEnds steps (gateAt steps) where
  first _ h := search_of_gateDue h
  coin_left _ h := any_isCoin_of_gateDue h

/-- While a message is pending in the order `firstAt`, a `coin` step is left: the step of the
block of the game that the message was sent for. -/
theorem any_isCoin_of_pendOf_firstAt (steps : List (WStep B)) : ∀ bs : List B,
    pendOf (firstAt steps) steps bs = true → (wrun steps bs).todo.any WStep.isCoin = true :=
  any_isCoin_of_pendOf fun bs h => by
    simp only [firstAt, Bool.and_eq_true] at h
    exact h.2

/-- The rounds after the blocks of the game are rounds at which a stage can end in order. -/
theorem firstAt_ends (steps : List (WStep B)) : DueEnds steps (firstAt steps) where
  first _ h := search_of_firstAt h
  coin_left _ h := by
    simp only [firstAt, Bool.and_eq_true] at h
    exact h.2

/-- **In the order `firstAt` no message is pending where the public test looks.** At a due
round the last block was a block of the game, or no block was read. After the last step of the
schedule every `coin` step was read. So the conjunct `pendOf` of `stageOkAt` rejects nothing
in this order (`stageOkAt_firstAt`): what the order needs is that the stage reads the stop
rule at the due rounds (`stopWithAt`). -/
theorem pendOf_firstAt {steps : List (WStep B)} {bs : List B}
    (h : firstAt steps bs = true ∨ (wrun steps bs).todo.isEmpty = true) :
    pendOf (firstAt steps) steps bs = false := by
  rcases h with h | h
  · induction bs using List.reverseRecOn with
    | nil => rfl
    | append_singleton bs b _ =>
      rw [firstAt_snoc] at h
      simp only [Bool.and_eq_true] at h
      rw [pendOf_snoc, h.1.2]
      simp only [↓reduceIte]
  · by_contra hp
    rw [Bool.not_eq_false] at hp
    have hany := any_isCoin_of_pendOf_firstAt steps bs hp
    rw [List.isEmpty_iff.mp h] at hany
    simp at hany

/-- **The public test of a stage in the order `firstAt`, without the pending message**: the
stage is not dead, no step is open, and either the round is due and a block is left for it, or
the schedule is complete and the stage read `n` blocks of the game. -/
theorem stageOkAt_firstAt (steps : List (WStep B)) (n K : ℕ) (bs : List B) :
    stageOkAt (firstAt steps) steps n K bs =
      (!(wrun steps bs).dead && (wrun steps bs).search.isNone &&
        ((firstAt steps bs &&
            (coinDue (wrun steps bs) || decide (bs.length < K + (coinsOf steps bs).length))) ||
          ((wrun steps bs).todo.isEmpty && decide ((coinsOf steps bs).length = n)))) := by
  unfold stageOkAt
  by_cases h : firstAt steps bs = true ∨ (wrun steps bs).todo.isEmpty = true
  · rw [pendOf_firstAt h]
    simp
  · simp only [not_or, Bool.not_eq_true] at h
    simp [h.1, h.2]

/-- **A stage in the order `firstAt` can end in order.** The schedule is one search without
lead blocks and with one try, then one sample. The first round is due, so the prover sends its
message before the search. On the seed `y`, an answer `a` that the search accepts and a block
`x`, the stage reads `x` as its block of the game and passes the public test, for any number
`K` of other blocks.

This is one run of one stage. It does not bound the probability that a stage ends in order;
that bound is `weaveAt_dead_prob_le` with `stageOkAt_weaveAt_of_alive`
(`SearchTapeComplete.lean`). -/
theorem stageOkAt_firstAt_search_coin {ok : B → Bool} (y : B) {a : B} (ha : ok a = true) (x : B)
    (K : ℕ) :
    firstAt [.work 0 ok 1, .coin 0] ([] : List B) = true ∧
      coinsOf [.work 0 ok 1, .coin 0] [y, a, x] = [x] ∧
        stageOkAt (firstAt [.work 0 ok 1, .coin 0]) [.work 0 ok 1, .coin 0] 1 K [y, a, x] =
          true := by
  refine ⟨by simp [firstAt_nil, WStep.isCoin], ?_, ?_⟩
  · simp [coinsOf, coinsFrom, coinDue, WState.step, WState.stopped, ha]
  · rw [stageOkAt_firstAt]
    simp [wrun, coinsOf, coinsFrom, coinDue, WState.step, WState.stopped, ha]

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
among the rounds `stepAt`. No proof uses this: it says how the two orders are related, for a
reader who chooses between them. -/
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
