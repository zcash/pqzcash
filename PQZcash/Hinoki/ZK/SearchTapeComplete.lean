module

public import PQZcash.Hinoki.ZK.OpenWorkRounds
public import PQZcash.Hinoki.ZK.SearchTapeDue
public import PQZcash.Hinoki.ZK.SearchTapeOverflow

@[expose] public section

/-!
# Completeness with proofs of work: an attempt fails for a search only at a cap

`OpenWorkRounds.lean` adds searches to an attempt of a prover in rounds, and an attempt with
searches fails if a stage does not end in order (`stageOk`). This file shows that, with
enough blocks for the searches, a stage ends in order unless a search reached its cap, and
bounds the probability that an attempt with searches fails.

## Results

Each is proved for any rounds `due` at which the stage sends its message and reads its stop
rule, and the statement named without `At` is the instance at the gates (`gateAt`).

* `stageOkAt_weaveAt_of_alive`, `stageOk_weave_of_alive`: a stage whose schedule has `n` `coin`
  rounds, with a block for every lead block of its steps and for the seed and every answer of
  each of its searches (`searchBlocks`), ends in order unless a search is at its cap. The
  rounds obey `DueLaws` and `DueEnds` (`SearchTapeDue.lean`).
* `weaveAt_dead_prob_le`, `weave_dead_prob_le`: for any blocks of the `coin` rounds, a stage on
  a uniform tape for its searches ends with a search at its cap with probability at most
  `overflowBound`. The bound does not read the rounds; `DueLaws` is enough.
* `weaveSimAt_fail_prob_le`, `weaveSim_fail_prob_le`: the same for the simulator `weaveSimAt`
  and any simulator of the attempt without searches.

## The argument, and what changes with the rounds

A stage ends where its blocks of the game are used up: before a block of the game, or at a due
round. The induction of `weaveFromAt_end` carries one invariant, that a block of the game is
left while a message is pending (`pendOf`). At the gates a message is pending exactly inside a
`coin` step, and a stage that ends at a gate has read the searches before it. In the order
`firstAt` the due round is before the searches of the next block of the game, so a stage
that ends there leaves those searches unread; it still needs a block of the tape for the round
unless that round reads a block of the game, and the tape has one, since a block is needed
while the schedule has not stopped. The number of blocks asked of the tape is `searchBlocks`
in both orders.

## Scope

This is completeness of one attempt, not zero knowledge: nothing here is used by the retry
theorems. The probability that the attempt without searches fails is not bounded here.
`DueEnds` is proved for the gates and for `firstAt`, not for `stepAt`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

/-! ## A stage ends in order unless a search is at its cap -/

section Stage

variable {B : Type}

/-- The blocks of a schedule that are not blocks of `coin` rounds, at most: the lead blocks
of each step and, for each search, the seed and `cap` answers. -/
def searchBlocks : List (WStep B) → ℕ
  | [] => 0
  | .coin lead :: rest => lead + searchBlocks rest
  | .work lead _ cap :: rest => lead + 1 + cap + searchBlocks rest

/-- The number of `coin` rounds of a schedule. -/
def coinCount : List (WStep B) → ℕ
  | [] => 0
  | .coin _ :: rest => coinCount rest + 1
  | .work _ _ _ :: rest => coinCount rest

/-- A state that is not dead is inside a step only at that step of the schedule: inside a
`coin` step it has read fewer blocks than the step has lead blocks, and in a search fewer
than its lead blocks, its seed and `cap` answers. -/
def WState.Sound (s : WState B) : Prop :=
  s.dead = false → ∀ p k, s.search = some (p, k) →
    (∃ lead rest, s.todo = .coin lead :: rest ∧ k < lead) ∨
      ∃ lead ok cap rest, s.todo = .work lead ok cap :: rest ∧ k < lead + cap ∧ 0 < cap

/-- The blocks that are not blocks of `coin` rounds and that the steps still to run consume
at most, from a state. -/
def WState.need (s : WState B) : ℕ :=
  searchBlocks s.todo - s.search.elim 0 fun pk => pk.2 + 1

/-- One block keeps a state sound. -/
theorem WState.sound_step {s : WState B} (hs : s.Sound) (b : B) : (s.step b).Sound := by
  rcases s with ⟨todo, search, dead, len⟩
  intro hd p k hpk
  rcases dead with _ | _
  · rcases todo with _ | ⟨st, rest⟩
    · simp only [WState.step, WState.stopped, List.isEmpty_nil, Bool.or_true, ↓reduceIte]
        at hpk
      rcases hs rfl p k hpk with ⟨_, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> cases h
    · rcases st with lead | ⟨lead, ok, cap⟩
      · rcases search with _ | ⟨p', k'⟩
        · by_cases hl : lead = 0
          · subst hl
            simp [WState.step, WState.stopped] at hpk
          · simp only [WState.step, WState.stopped, Bool.false_or, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, hl, Option.some.injEq, Prod.mk.injEq] at hpk ⊢
            exact Or.inl ⟨lead, rest, rfl, by omega⟩
        · simp only [WState.step, WState.stopped, Bool.false_or, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte] at hpk ⊢
          split_ifs at hpk ⊢ with h₁
          simp only [Option.some.injEq, Prod.mk.injEq] at hpk
          exact Or.inl ⟨lead, rest, rfl, by omega⟩
      · rcases search with _ | ⟨p', k'⟩
        · by_cases hc : cap = 0
          · subst hc
            simp [WState.step, WState.stopped] at hpk
          · simp only [WState.step, WState.stopped, Bool.false_or, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, hc, Option.some.injEq, Prod.mk.injEq] at hpk ⊢
            exact Or.inr ⟨lead, ok, cap, rest, rfl, by omega, by omega⟩
        · rcases hs rfl p' k' rfl with ⟨_, _, h', _⟩ | ⟨lead', ok', cap', rest', h', hk', hc'⟩
          · cases h'
          cases h'
          simp only [WState.step, WState.stopped, Bool.false_or, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte] at hpk hd ⊢
          split_ifs at hpk hd ⊢ with h₁ h₂ h₃
          all_goals
            simp only [Option.some.injEq, Prod.mk.injEq] at hpk
            exact Or.inr ⟨lead, ok, cap, rest, rfl, by omega, hc'⟩
  · simp [WState.step, WState.stopped] at hd

/-- Every state of a run is sound. -/
theorem wrun_sound (steps : List (WStep B)) (bs : List B) : (wrun steps bs).Sound := by
  induction bs using List.reverseRecOn with
  | nil =>
    intro _ p k h
    simp [wrun] at h
  | append_singleton bs b ih =>
    rw [wrun_snoc]
    exact WState.sound_step ih b

/-- A block of a `coin` round consumes no other block. -/
theorem WState.need_step_coin {s : WState B} (hs : s.Sound) (h : coinDue s = true) (b : B) :
    (s.step b).need = s.need := by
  rcases s with ⟨todo, search, dead, len⟩
  rcases dead with _ | _
  · rcases todo with _ | ⟨st, rest⟩
    · simp [coinDue, WState.stopped] at h
    · rcases st with lead | ⟨lead, ok, cap⟩
      · rcases search with _ | ⟨p, k⟩
        · obtain rfl : lead = 0 := by simpa [coinDue, WState.stopped] using h
          simp [WState.step, WState.stopped, WState.need, searchBlocks]
        · have hk : lead ≤ k + 1 := by simpa [coinDue, WState.stopped] using h
          rcases hs rfl p k rfl with ⟨_, _, h', hk'⟩ | ⟨_, _, _, _, h', _⟩
          · cases h'
            simp only [WState.step, WState.stopped, Bool.false_or, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, show ¬k + 1 < lead by omega, WState.need,
              searchBlocks, Option.elim]
            omega
          · cases h'
      · rcases search with _ | ⟨p, k⟩ <;> simp [coinDue, WState.stopped] at h
  · simp [coinDue, WState.stopped] at h

/-- A block that is not of a `coin` round, and after which no search is at its cap, lowers
the blocks still needed. -/
theorem WState.need_step_search {s : WState B} (hs : s.Sound) (h : coinDue s = false)
    (hst : s.stopped = false) (b : B) (hd : (s.step b).dead = false) :
    (s.step b).need + 1 ≤ s.need := by
  rcases s with ⟨todo, search, dead, len⟩
  rcases dead with _ | _
  · rcases todo with _ | ⟨st, rest⟩
    · simp [WState.stopped] at hst
    · rcases st with lead | ⟨lead, ok, cap⟩
      · rcases search with _ | ⟨p, k⟩
        · have hl : lead ≠ 0 := by simpa [coinDue, WState.stopped] using h
          simp only [WState.step, WState.stopped, Bool.false_or, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, hl, WState.need, searchBlocks, Option.elim]
          omega
        · have hk : k + 1 < lead := by simpa [coinDue, WState.stopped] using h
          simp only [WState.step, WState.stopped, Bool.false_or, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, hk, WState.need, searchBlocks, Option.elim]
          omega
      · rcases search with _ | ⟨p, k⟩
        · by_cases hc : cap = 0
          · subst hc
            simp [WState.step, WState.stopped] at hd
          · simp only [WState.step, WState.stopped, Bool.false_or, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, hc, WState.need, searchBlocks, Option.elim]
            omega
        · rcases hs rfl p k rfl with ⟨_, _, h', _⟩ | ⟨lead', ok', cap', rest', h', hk, hc⟩
          · cases h'
          cases h'
          simp only [WState.step, WState.stopped, Bool.false_or, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte] at hd ⊢
          split_ifs at hd ⊢ with h₁ h₂ h₃ <;>
            (simp only [WState.need, searchBlocks, Option.elim]; omega)
  · simp [WState.stopped] at hst

/-- Before a block that is not of a `coin` round, a block is still needed. -/
theorem WState.one_le_need {s : WState B} (hs : s.Sound) (h : coinDue s = false)
    (hst : s.stopped = false) : 1 ≤ s.need := by
  rcases s with ⟨todo, search, dead, len⟩
  rcases dead with _ | _
  · rcases todo with _ | ⟨st, rest⟩
    · simp [WState.stopped] at hst
    · rcases st with lead | ⟨lead, ok, cap⟩
      · rcases search with _ | ⟨p, k⟩
        · have hl : lead ≠ 0 := by simpa [coinDue, WState.stopped] using h
          simp only [WState.need, searchBlocks, Option.elim]
          omega
        · have hk : k + 1 < lead := by simpa [coinDue, WState.stopped] using h
          simp only [WState.need, searchBlocks, Option.elim]
          omega
      · rcases search with _ | ⟨p, k⟩
        · simp only [WState.need, searchBlocks, Option.elim]
          omega
        · rcases hs rfl p k rfl with ⟨_, _, h', _⟩ | ⟨lead', ok', cap', rest', h', hk, hc⟩
          · cases h'
          cases h'
          simp only [WState.need, searchBlocks, Option.elim]
          omega
  · simp [WState.stopped] at hst

/-- One block takes a `coin` round off the schedule if one is due, and none otherwise. -/
theorem WState.coinCount_step (s : WState B) (b : B) :
    coinCount (s.step b).todo + (if coinDue s then 1 else 0) = coinCount s.todo := by
  rcases s with ⟨todo, search, dead, len⟩
  rcases dead with _ | _
  · rcases todo with _ | ⟨st, rest⟩
    · simp [WState.step, WState.stopped, coinDue]
    · rcases st with lead | ⟨lead, ok, cap⟩
      · rcases search with _ | ⟨p, k⟩
        · by_cases hl : lead = 0
          · subst hl
            simp [WState.step, WState.stopped, coinDue, coinCount]
          · simp [WState.step, WState.stopped, coinDue, coinCount, hl]
        · by_cases hk : k + 1 < lead
          · simp [WState.step, WState.stopped, coinDue, coinCount, hk]
          · simp [WState.step, WState.stopped, coinDue, coinCount, hk, Nat.le_of_not_lt hk]
      · rcases search with _ | ⟨p, k⟩
        · by_cases hc : cap = 0
          · subst hc
            simp [WState.step, WState.stopped, coinDue, coinCount]
          · simp [WState.step, WState.stopped, coinDue, coinCount, hc]
        · simp only [WState.step, WState.stopped, Bool.false_or, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, coinDue, Bool.not_false, Bool.and_false, add_zero]
          split_ifs <;> simp [coinCount]
  · simp [WState.step, WState.stopped, coinDue]

/-- The blocks of the `coin` rounds so far and the `coin` rounds still on the schedule are the
`coin` rounds of the schedule. -/
theorem coinsOf_length_add (steps : List (WStep B)) (bs : List B) :
    (coinsOf steps bs).length + coinCount (wrun steps bs).todo = coinCount steps := by
  induction bs using List.reverseRecOn with
  | nil => simp [coinsOf_nil, wrun]
  | append_singleton bs b ih =>
    have h := (wrun steps bs).coinCount_step b
    rw [coinsOf_snoc, wrun_snoc, List.length_append]
    by_cases hc : coinDue (wrun steps bs) = true
    · simp only [hc, ↓reduceIte, List.length_cons, List.length_nil] at h ⊢
      omega
    · rw [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte, List.length_nil] at h ⊢
      omega

variable {steps : List (WStep B)} {due : List B → Bool}

/-- **Where a stage ends, for any due rounds.** With a block for every lead block, seed and
answer still needed, a stage that sends at the rounds `due` and does not end at a cap ends at
a due round with no message pending, or with its schedule complete; and at a due round that
does not read a block of the game a block of the tape is left. `K` is the number of blocks of
the tape and of the blocks so far that are not of `coin` rounds. While a message is pending a
block of `c` is left: the stage takes a block of the tape at a due round only with one.

The argument is that of the gates with `pendOf` for `inCoin`. After a block of the game no
message is pending (`pendOf_snoc`). A block of the tape taken at a due round is taken with a
block of `c` left, since with `c` used up the stage ends there. At a due round that does not
read a block of the game the schedule has not stopped (`DueLaws.running`), so a block is still
needed (`WState.one_le_need`) and the tape has it. -/
theorem weaveFromAt_end (hD : DueLaws steps due) {K : ℕ} :
    ∀ (m : ℕ) (pre c u : List B), c.length + u.length = m →
    (wrun steps pre).need ≤ u.length →
    pre.length + u.length = K + (coinsOf steps pre).length →
    (pendOf due steps pre = true → c ≠ []) →
    (wrun steps (pre ++ weaveFromAt due steps pre c u)).dead = false →
    (due (pre ++ weaveFromAt due steps pre c u) = true ∧
        pendOf due steps (pre ++ weaveFromAt due steps pre c u) = false ∧
        (coinDue (wrun steps (pre ++ weaveFromAt due steps pre c u)) = true ∨
          (pre ++ weaveFromAt due steps pre c u).length <
            K + (coinsOf steps (pre ++ weaveFromAt due steps pre c u)).length)) ∨
      (wrun steps (pre ++ weaveFromAt due steps pre c u)).todo.isEmpty = true := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro pre c u h hn hK hin hd
    by_cases hc : coinDue (wrun steps pre) = true
    · cases c with
      | nil =>
        rw [weaveFromAt_coin_nil hc, List.append_nil] at hd ⊢
        have hp : pendOf due steps pre = false := by
          by_contra hp
          rw [Bool.not_eq_false] at hp
          exact hin hp rfl
        rcases hD.before_coin pre hc with hg | hi
        · exact Or.inl ⟨hg, hp, Or.inl hc⟩
        · rw [hp] at hi
          cases hi
      | cons x c =>
        rw [weaveFromAt_coin hc, List.append_cons] at hd ⊢
        refine ih _ (by simp only [List.length_cons] at h; omega) (pre ++ [x]) c u rfl ?_ ?_
          (fun hi => ?_) hd
        · rw [wrun_snoc, WState.need_step_coin (wrun_sound steps pre) hc]
          exact hn
        · rw [coinsOf_snoc]
          simp only [hc, ↓reduceIte, List.length_append, List.length_singleton]
          omega
        · rw [pendOf_snoc, hc] at hi
          simp at hi
    · rw [Bool.not_eq_true] at hc
      by_cases hs : (wrun steps pre).stopped = true
      · rw [weaveFromAt_stopped hs (hD.running pre), List.append_nil] at hd ⊢
        rw [WState.stopped, hd, Bool.false_or] at hs
        exact Or.inr hs
      · rw [Bool.not_eq_true] at hs
        have h1 := WState.one_le_need (wrun_sound steps pre) hc hs
        cases u with
        | nil =>
          simp only [List.length_nil] at hn
          omega
        | cons y u =>
          -- A block of the tape that the stage takes.
          have hgo : ∀ c' : List B, c' = c →
              weaveFromAt due steps pre c' (y :: u) =
                y :: weaveFromAt due steps (pre ++ [y]) c' u →
              (pendOf due steps (pre ++ [y]) = true → c' ≠ []) →
              (due (pre ++ weaveFromAt due steps pre c (y :: u)) = true ∧
                  pendOf due steps (pre ++ weaveFromAt due steps pre c (y :: u)) = false ∧
                  (coinDue (wrun steps (pre ++ weaveFromAt due steps pre c (y :: u))) = true ∨
                    (pre ++ weaveFromAt due steps pre c (y :: u)).length <
                      K + (coinsOf steps
                        (pre ++ weaveFromAt due steps pre c (y :: u))).length)) ∨
                (wrun steps (pre ++ weaveFromAt due steps pre c (y :: u))).todo.isEmpty =
                  true := by
            rintro c' rfl hw hin'
            rw [hw, List.append_cons] at hd ⊢
            have hdy : ((wrun steps pre).step y).dead = false := by
              rw [← wrun_snoc]
              exact wrun_dead_append _ hd
            have := WState.need_step_search (wrun_sound steps pre) hc hs y hdy
            refine ih _ (by simp only [List.length_cons] at h; omega) (pre ++ [y]) c' u rfl ?_
              ?_ hin' hd
            · rw [wrun_snoc]
              simp only [List.length_cons] at hn
              omega
            · rw [coinsOf_snoc]
              simp only [hc, Bool.false_eq_true, ↓reduceIte, List.append_nil,
                List.length_append, List.length_singleton]
              simp only [List.length_cons] at hK
              omega
          by_cases hg : due pre = true
          · cases c with
            | nil =>
              rw [weaveFromAt_due_nil hg, List.append_nil] at hd ⊢
              have hp : pendOf due steps pre = false := by
                by_contra hp
                rw [Bool.not_eq_false] at hp
                exact hin hp rfl
              refine Or.inl ⟨hg, hp, Or.inr ?_⟩
              simp only [List.length_cons] at hK
              omega
            | cons x c =>
              exact hgo _ rfl (weaveFromAt_lead hc hs x c y u) fun _ => List.cons_ne_nil _ _
          · rw [Bool.not_eq_true] at hg
            refine hgo _ rfl (weaveFromAt_search hc hg hs c y u) fun hi => ?_
            rw [pendOf_snoc, hc] at hi
            simp only [Bool.false_eq_true, ↓reduceIte, hg, Bool.or_false] at hi
            exact hin hi

/-- With a block for every lead block, seed and answer still needed, a stage that does not
end at a cap ends at the gate of a `coin` step or with its schedule complete, and at the gate
of a step with lead blocks a block of the tape is left. `K` is the number of blocks of the
tape and of the blocks so far that are not of `coin` rounds. Inside a `coin` step a block of
`c` is left: the stage entered the step with one. It is `weaveFromAt_end` at the gates, where a
message is pending exactly inside a `coin` step (`pendOf_gateAt`). -/
theorem weaveFrom_end {K : ℕ} : ∀ (m : ℕ) (pre c u : List B), c.length + u.length = m →
    (wrun steps pre).need ≤ u.length →
    pre.length + u.length = K + (coinsOf steps pre).length →
    (inCoin (wrun steps pre) = true → c ≠ []) →
    (wrun steps (pre ++ weaveFrom steps pre c u)).dead = false →
    (gateDue (wrun steps (pre ++ weaveFrom steps pre c u)) = true ∧
        (coinDue (wrun steps (pre ++ weaveFrom steps pre c u)) = true ∨
          (pre ++ weaveFrom steps pre c u).length <
            K + (coinsOf steps (pre ++ weaveFrom steps pre c u)).length)) ∨
      (wrun steps (pre ++ weaveFrom steps pre c u)).todo.isEmpty = true := by
  intro m pre c u h hn hK hin hd
  have hend := weaveFromAt_end (gateAt_laws steps) (K := K) m pre c u h hn hK
    (by rw [pendOf_gateAt]; exact hin) (by rw [weaveFromAt_gateAt]; exact hd)
  rw [weaveFromAt_gateAt] at hend
  exact hend.imp (fun h' => ⟨h'.1, h'.2.2⟩) id

/-- **A stage ends in order unless a search is at its cap, for any due rounds.** For a schedule
with `n` `coin` rounds and a tape `u` with a block for every lead block of each step and for
the seed and every answer of each search, the blocks that a stage sending at the rounds `due`
weaves from any blocks `c` of the `coin` rounds and `u` pass `stageOkAt`, unless a search
reached its cap. The rounds obey `DueLaws` and `DueEnds`: the second gives that no step is open
at the due round where the stage ends, and that no message is pending after a complete
schedule. The tape needs `searchBlocks steps` blocks for every choice of the rounds: a stage
that ends before a search leaves the blocks of that search unread. -/
theorem stageOkAt_weaveAt_of_alive (hD : DueLaws steps due) (hE : DueEnds steps due) {n : ℕ}
    (c u : List B) (hn : coinCount steps = n) (hu : searchBlocks steps ≤ u.length)
    (hd : (wrun steps (weaveAt due steps c u)).dead = false) :
    stageOkAt due steps n u.length (weaveAt due steps c u) = true := by
  have hend : (due (weaveAt due steps c u) = true ∧
        pendOf due steps (weaveAt due steps c u) = false ∧
        (coinDue (wrun steps (weaveAt due steps c u)) = true ∨
          (weaveAt due steps c u).length <
            u.length + (coinsOf steps (weaveAt due steps c u)).length)) ∨
      (wrun steps (weaveAt due steps c u)).todo.isEmpty = true :=
    weaveFromAt_end hD (K := u.length) _ [] c u rfl
      (by simpa [wrun, WState.need] using hu) (by simp [coinsOf_nil])
      (fun h => by simp [pendOf_nil] at h) hd
  have hsearch : (wrun steps (weaveAt due steps c u)).search = none := by
    rcases hend with h | h
    · exact hE.first _ h.1
    · rcases hs : (wrun steps (weaveAt due steps c u)).search with _ | ⟨p, k⟩
      · rfl
      · rcases wrun_sound steps (weaveAt due steps c u) hd p k hs with
          ⟨_, _, ht, _⟩ | ⟨_, _, _, _, ht, _⟩ <;> simp [ht] at h
  have hpend : pendOf due steps (weaveAt due steps c u) = false := by
    rcases hend with h | h
    · exact h.2.1
    · exact pendOf_of_todo_isEmpty hE.coin_left h
  have hcount := coinsOf_length_add steps (weaveAt due steps c u)
  rw [stageOkAt, hd, hsearch, hpend]
  rcases hend with h | h
  · rcases h.2.2 with h' | h'
    · simp [h.1, h']
    · simp [h.1, h']
  · rw [List.isEmpty_iff] at h
    rw [h] at hcount
    simp only [coinCount, add_zero] at hcount
    simp [h, hcount, hn]

/-- **A stage ends in order unless a search is at its cap.** For a schedule with `n` `coin`
rounds and a tape `u` with a block for every lead block of each step and for the seed and
every answer of each search, the blocks woven from any blocks `c` of the `coin` rounds and
`u` pass `stageOk`, unless a search reached its cap. It is `stageOkAt_weaveAt_of_alive` at the
gates. -/
theorem stageOk_weave_of_alive {n : ℕ} (c u : List B) (hn : coinCount steps = n)
    (hu : searchBlocks steps ≤ u.length)
    (hd : (wrun steps (weave steps c u)).dead = false) :
    stageOk steps n u.length (weave steps c u) = true := by
  rw [← weaveAt_gateAt] at hd ⊢
  rw [← stageOkAt_gateAt]
  exact stageOkAt_weaveAt_of_alive (gateAt_laws steps) (gateAt_ends steps) c u hn hu hd

end Stage

/-! ## The probability that a stage ends at a cap, for any blocks of its `coin` rounds -/

section Prob

variable {B : Type} [Fintype B] [Nonempty B] {steps : List (WStep B)}

/-- The bound of a state is at least the indicator that it is dead. -/
theorem WState.dead_prob_le_pot {α : Type} (p : PMF α) (s : WState B) :
    p.toOuterMeasure {_u | s.dead = true} ≤ s.pot := by
  by_cases hd : s.dead = true
  · refine (toOuterMeasure_apply_le_one _ _).trans (le_of_eq ?_)
    simp [WState.pot, hd]
  · refine le_of_eq_of_le ?_ zero_le
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    exact fun _ _ h => hd h

/-- A `coin` round does not raise the bound. -/
theorem WState.pot_step_coin {s : WState B} (h : coinDue s = true) (b : B) :
    (s.step b).pot ≤ s.pot := by
  rcases s with ⟨todo, search, dead, len⟩
  rcases dead with _ | _
  · rcases todo with _ | ⟨st, rest⟩
    · simp [coinDue, WState.stopped] at h
    · rcases st with lead | ⟨lead, ok, cap⟩
      · refine le_of_eq ?_
        rcases search with _ | ⟨p, k⟩
        · obtain rfl : lead = 0 := by simpa [coinDue, WState.stopped] using h
          simp [WState.step, WState.stopped, WState.pot, overflowBound]
        · have hk : ¬k + 1 < lead := by
            have : lead ≤ k + 1 := by simpa [coinDue, WState.stopped] using h
            omega
          simp [WState.step, WState.stopped, WState.pot, overflowBound, hk]
      · rcases search with _ | ⟨p, k⟩ <;> simp [coinDue, WState.stopped] at h
  · simp [coinDue, WState.stopped] at h

/-- A stage that sends at the rounds `due`, woven from fixed blocks of its `coin` rounds and a
uniform tape for its searches, ends dead with probability at most the bound of its state. The
rounds enter only where the stage ends: a stage that ends earlier reads fewer blocks, and the
bound of a state is at least the indicator that it is dead. -/
theorem weaveFromAt_dead_prob_le {due : List B → Bool} (hD : DueLaws steps due) :
    ∀ (m K : ℕ) (pre c : List B), c.length + K = m →
    (uniform (Fin K → B)).toOuterMeasure
      {u | (wrun steps (pre ++ weaveFromAt due steps pre c (List.ofFn u))).dead = true} ≤
      (wrun steps pre).pot := by
  intro m
  induction m with
  | zero =>
    intro K pre c h
    obtain rfl : c = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : K = 0 := by omega
    refine le_of_eq_of_le (congrArg _ (Set.ext fun u => ?_)) (WState.dead_prob_le_pot _ _)
    simp only [Set.mem_ofPred_eq, List.ofFn_zero]
    rw [show weaveFromAt due steps pre [] [] = [] by rw [weaveFromAt], List.append_nil]
  | succ m ih =>
    intro K pre c h
    by_cases hc : coinDue (wrun steps pre) = true
    · cases c with
      | nil =>
        refine le_of_eq_of_le (congrArg _ (Set.ext fun u => ?_)) (WState.dead_prob_le_pot _ _)
        simp only [Set.mem_ofPred_eq]
        rw [weaveFromAt_coin_nil hc, List.append_nil]
      | cons x c =>
        refine le_trans (le_of_eq (congrArg _ (Set.ext fun u => ?_)))
          ((ih K (pre ++ [x]) c (by simp only [List.length_cons] at h; omega)).trans ?_)
        · simp only [Set.mem_ofPred_eq]
          rw [weaveFromAt_coin hc, List.append_cons]
        · rw [wrun_snoc]
          exact WState.pot_step_coin hc x
    · rw [Bool.not_eq_true] at hc
      by_cases hs : (wrun steps pre).stopped = true
      · refine le_of_eq_of_le (congrArg _ (Set.ext fun u => ?_)) (WState.dead_prob_le_pot _ _)
        simp only [Set.mem_ofPred_eq]
        rw [weaveFromAt_stopped hs (hD.running pre), List.append_nil]
      · rw [Bool.not_eq_true] at hs
        cases K with
        | zero =>
          refine le_of_eq_of_le (congrArg _ (Set.ext fun u => ?_))
            (WState.dead_prob_le_pot _ _)
          simp only [Set.mem_ofPred_eq, List.ofFn_zero]
          rw [weaveFromAt_search_nil hc, List.append_nil]
        | succ K =>
          by_cases hgc : due pre = true ∧ c = []
          · obtain ⟨hg, rfl⟩ := hgc
            refine le_of_eq_of_le (congrArg _ (Set.ext fun u => ?_))
              (WState.dead_prob_le_pot _ _)
            simp only [Set.mem_ofPred_eq]
            rw [weaveFromAt_due_nil hg, List.append_nil]
          have hw : ∀ (y : B) (u : List B),
              weaveFromAt due steps pre c (y :: u) =
                y :: weaveFromAt due steps (pre ++ [y]) c u := by
            intro y u
            by_cases hg : due pre = true
            · cases c with
              | nil => exact absurd ⟨hg, rfl⟩ hgc
              | cons x c => exact weaveFromAt_lead hc hs x c y u
            · exact weaveFromAt_search hc (by simpa using hg) hs c y u
          rw [uniform_fin_succ, ← expect_indicator, expect_bind]
          simp only [expect_map]
          refine le_trans (expect_mono fun a _ => ?_) (wrun steps pre).expect_pot_step_le
          refine le_trans (le_of_eq ?_)
            ((ih K (pre ++ [a]) c (by omega)).trans_eq (by rw [wrun_snoc]))
          rw [← expect_indicator]
          refine congrArg _ (funext fun f => ?_)
          have hcons : List.ofFn (Fin.cons a f : Fin (K + 1) → B) = a :: List.ofFn f := by
            rw [List.ofFn_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, hcons]
          rw [hw, List.append_cons]

/-- A stage woven from fixed blocks of its `coin` rounds and a uniform tape for its searches
ends dead with probability at most the bound of its state. It is `weaveFromAt_dead_prob_le` at
the gates. -/
theorem weaveFrom_dead_prob_le : ∀ (m K : ℕ) (pre c : List B), c.length + K = m →
    (uniform (Fin K → B)).toOuterMeasure
      {u | (wrun steps (pre ++ weaveFrom steps pre c (List.ofFn u))).dead = true} ≤
      (wrun steps pre).pot := by
  intro m K pre c h
  have hle := weaveFromAt_dead_prob_le (gateAt_laws steps) m K pre c h
  simp only [weaveFromAt_gateAt] at hle
  exact hle

/-- **A stage ends at a cap with a probability that depends neither on its `coin` rounds nor
on the rounds at which it sends.** For any blocks `c` of the `coin` rounds and any rounds
`due` with `DueLaws`, the stage woven from `c` and a uniform tape for its searches ends with a
search at its cap with probability at most `overflowBound steps`, the bound at the gates. -/
theorem weaveAt_dead_prob_le {due : List B → Bool} (steps : List (WStep B))
    (hD : DueLaws steps due) (c : List B) (K : ℕ) :
    (uniform (Fin K → B)).toOuterMeasure
      {u | (wrun steps (weaveAt due steps c (List.ofFn u))).dead = true} ≤
      overflowBound steps := by
  refine (weaveFromAt_dead_prob_le (steps := steps) hD _ K [] c rfl).trans (le_of_eq ?_)
  change WState.pot ⟨steps, none, false, 0⟩ = _
  rw [WState.pot]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- **A stage ends at a cap with a probability that does not depend on its `coin` rounds.**
For any blocks `c` of the `coin` rounds, the stage woven from `c` and a uniform tape for its
searches ends with a search at its cap with probability at most `overflowBound steps`. It is
`weaveAt_dead_prob_le` at the gates. -/
theorem weave_dead_prob_le (steps : List (WStep B)) (c : List B) (K : ℕ) :
    (uniform (Fin K → B)).toOuterMeasure
      {u | (wrun steps (weave steps c (List.ofFn u))).dead = true} ≤ overflowBound steps := by
  have hle := weaveAt_dead_prob_le steps (gateAt_laws steps) c K
  simp only [weaveAt_gateAt] at hle
  exact hle

/-- Three events, one for each tape of an attempt: the probability that one holds is at most
the sum of the three. -/
theorem openTapes_union_prob_le (K₁ K₂ K₃ : ℕ) (A₁ : Set (Fin K₁ → B))
    (A₂ : Set (Fin K₂ → B)) (A₃ : Set (Fin K₃ → B)) {a₁ a₂ a₃ : ℝ≥0∞}
    (h₁ : (uniform (Fin K₁ → B)).toOuterMeasure A₁ ≤ a₁)
    (h₂ : (uniform (Fin K₂ → B)).toOuterMeasure A₂ ≤ a₂)
    (h₃ : (uniform (Fin K₃ → B)).toOuterMeasure A₃ ≤ a₃) :
    (openTapes B K₁ K₂ K₃).toOuterMeasure {u | u.1 ∈ A₁ ∨ u.2.1 ∈ A₂ ∨ u.2.2 ∈ A₃} ≤
      a₁ + (a₂ + a₃) := by
  have e₁ : openTapes B K₁ K₂ K₃ =
      (uniform (Fin K₂ → B)).bind fun b₂ => (uniform (Fin K₃ → B)).bind fun b₃ =>
        (uniform (Fin K₁ → B)).map fun b₁ => (b₁, b₂, b₃) := by
    rw [openTapes, PMF.bind_comm]
    exact congrArg _ (funext fun b₂ => PMF.bind_comm _ _ _)
  have e₂ : openTapes B K₁ K₂ K₃ =
      (uniform (Fin K₁ → B)).bind fun b₁ => (uniform (Fin K₃ → B)).bind fun b₃ =>
        (uniform (Fin K₂ → B)).map fun b₂ => (b₁, b₂, b₃) := by
    rw [openTapes]
    exact congrArg _ (funext fun b₁ => PMF.bind_comm _ _ _)
  have p₁ : (openTapes B K₁ K₂ K₃).toOuterMeasure {u | u.1 ∈ A₁} ≤ a₁ := by
    rw [e₁]
    refine toOuterMeasure_bind_le fun b₂ _ => toOuterMeasure_bind_le fun b₃ _ => ?_
    rw [PMF.toOuterMeasure_map_apply]
    exact h₁
  have p₂ : (openTapes B K₁ K₂ K₃).toOuterMeasure {u | u.2.1 ∈ A₂} ≤ a₂ := by
    rw [e₂]
    refine toOuterMeasure_bind_le fun b₁ _ => toOuterMeasure_bind_le fun b₃ _ => ?_
    rw [PMF.toOuterMeasure_map_apply]
    exact h₂
  have p₃ : (openTapes B K₁ K₂ K₃).toOuterMeasure {u | u.2.2 ∈ A₃} ≤ a₃ := by
    rw [openTapes]
    refine toOuterMeasure_bind_le fun b₁ _ => toOuterMeasure_bind_le fun b₂ _ => ?_
    rw [PMF.toOuterMeasure_map_apply]
    exact h₃
  exact (measure_union_le _ _).trans (add_le_add p₁
    ((measure_union_le _ _).trans (add_le_add p₂ p₃)))

/-- A step that fails on a view with probability at most `c` adds at most `c` to the
probability of no view. -/
theorem bind_none_prob_le {α β : Type} (p : PMF (Option α)) (k : Option α → PMF (Option β))
    {c : ℝ≥0∞} (h : ∀ a, (k (some a)).toOuterMeasure {none} ≤ c) :
    (p.bind k).toOuterMeasure {none} ≤ p.toOuterMeasure {none} + c := by
  rw [← expect_indicator, expect_bind, ← expect_indicator p, ← expect_const p c, ← expect_add]
  refine expect_mono fun o _ => ?_
  rw [expect_indicator]
  rcases o with _ | a
  · exact (toOuterMeasure_apply_le_one _ _).trans (by simp)
  · exact (h a).trans (by simp)

end Prob

/-! ## An attempt with searches -/

section Attempt

variable {h₁ h₂ : ℕ} {Ω : Type} (st₁ st₂ st₃ : List (WStep Block)) (R R₀ : Rules₃)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (rows₁ : Ω → Fin (2 ^ h₁) → List F128) (rows₂ : Ω → List Block → Fin (2 ^ h₂) → List F128)
  (msg₁ : Ω → List Block → List UInt8) (msg₂ : Ω → List Block → List Block → List UInt8)
  (msg₃ : Ω → List Block → List Block → List Block → List UInt8)
  (opened₁ : Ω → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (opened : Ω → List Block → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))

section At

variable (due₁ due₂ due₃ : List Block → Bool)

/-- **A view is woven unless a search reaches its cap, for any due rounds.** For schedules
with `n₁`, `n₂`, `n₃` `coin` rounds, rounds with `DueLaws` and `DueEnds`, and tapes with a
block for the digest and every answer of each search, `weaveViewAt` returns a view unless a
stage ends with a search at its cap. -/
theorem weaveViewAt_ne_none_of_alive (hD₁ : DueLaws st₁ due₁) (hD₂ : DueLaws st₂ due₂)
    (hD₃ : DueLaws st₃ due₃) (hE₁ : DueEnds st₁ due₁) (hE₂ : DueEnds st₂ due₂)
    (hE₃ : DueEnds st₃ due₃) {n₁ n₂ n₃ : ℕ} (hn₁ : coinCount st₁ = n₁)
    (hn₂ : coinCount st₂ = n₂) (hn₃ : coinCount st₃ = n₃)
    (u : List Block × List Block × List Block) (hu₁ : searchBlocks st₁ ≤ u.1.length)
    (hu₂ : searchBlocks st₂ ≤ u.2.1.length) (hu₃ : searchBlocks st₃ ≤ u.2.2.length)
    (v : Blake2sView₃ h₁ h₂)
    (hd₁ : (wrun st₁ (weaveAt due₁ st₁ v.coins₁ u.1)).dead = false)
    (hd₂ : (wrun st₂ (weaveAt due₂ st₂ v.coins₂ u.2.1)).dead = false)
    (hd₃ : (wrun st₃ (weaveAt due₃ st₃ v.coins₃ u.2.2)).dead = false) :
    weaveViewAt due₁ due₂ due₃ st₁ st₂ st₃ n₁ n₂ n₃ u v ≠ none := by
  have o₁ : stageOkAt due₁ st₁ n₁ u.1.length (weaveAt due₁ st₁ v.coins₁ u.1) = true :=
    stageOkAt_weaveAt_of_alive hD₁ hE₁ _ _ hn₁ hu₁ hd₁
  have o₂ : stageOkAt due₂ st₂ n₂ u.2.1.length (weaveAt due₂ st₂ v.coins₂ u.2.1) = true :=
    stageOkAt_weaveAt_of_alive hD₂ hE₂ _ _ hn₂ hu₂ hd₂
  have o₃ : stageOkAt due₃ st₃ n₃ u.2.2.length (weaveAt due₃ st₃ v.coins₃ u.2.2) = true :=
    stageOkAt_weaveAt_of_alive hD₃ hE₃ _ _ hn₃ hu₃ hd₃
  rw [weaveViewAt, o₁, o₂, o₃]
  simp

/-- For any view and any due rounds with `DueLaws` and `DueEnds`, the tapes of the searches
leave no woven view with probability at most
`overflowBound st₁ + overflowBound st₂ + overflowBound st₃`: the bound at the gates. -/
theorem weaveViewAt_none_prob_le (hD₁ : DueLaws st₁ due₁) (hD₂ : DueLaws st₂ due₂)
    (hD₃ : DueLaws st₃ due₃) (hE₁ : DueEnds st₁ due₁) (hE₂ : DueEnds st₂ due₂)
    (hE₃ : DueEnds st₃ due₃) {n₁ n₂ n₃ : ℕ} (hn₁ : coinCount st₁ = n₁)
    (hn₂ : coinCount st₂ = n₂) (hn₃ : coinCount st₃ = n₃) (K₁ K₂ K₃ : ℕ)
    (hK₁ : searchBlocks st₁ ≤ K₁) (hK₂ : searchBlocks st₂ ≤ K₂) (hK₃ : searchBlocks st₃ ≤ K₃)
    (v : Blake2sView₃ h₁ h₂) :
    ((openTapes Block K₁ K₂ K₃).map fun u => weaveViewAt due₁ due₂ due₃ st₁ st₂ st₃ n₁ n₂ n₃
      (List.ofFn u.1, List.ofFn u.2.1, List.ofFn u.2.2) v).toOuterMeasure {none} ≤
      overflowBound st₁ + (overflowBound st₂ + overflowBound st₃) := by
  rw [PMF.toOuterMeasure_map_apply]
  refine (measure_mono fun u hu => ?_).trans
    (openTapes_union_prob_le K₁ K₂ K₃
      {u | (wrun st₁ (weaveAt due₁ st₁ v.coins₁ (List.ofFn u))).dead = true}
      {u | (wrun st₂ (weaveAt due₂ st₂ v.coins₂ (List.ofFn u))).dead = true}
      {u | (wrun st₃ (weaveAt due₃ st₃ v.coins₃ (List.ofFn u))).dead = true}
      (weaveAt_dead_prob_le st₁ hD₁ _ K₁) (weaveAt_dead_prob_le st₂ hD₂ _ K₂)
      (weaveAt_dead_prob_le st₃ hD₃ _ K₃))
  by_contra hcon
  have hd : (wrun st₁ (weaveAt due₁ st₁ v.coins₁ (List.ofFn u.1))).dead = false ∧
      (wrun st₂ (weaveAt due₂ st₂ v.coins₂ (List.ofFn u.2.1))).dead = false ∧
      (wrun st₃ (weaveAt due₃ st₃ v.coins₃ (List.ofFn u.2.2))).dead = false := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [← Bool.not_eq_true]
      exact fun h => hcon (by simp [h])
  exact weaveViewAt_ne_none_of_alive st₁ st₂ st₃ due₁ due₂ due₃ hD₁ hD₂ hD₃ hE₁ hE₂ hE₃ hn₁ hn₂
    hn₃ (List.ofFn u.1, List.ofFn u.2.1, List.ofFn u.2.2) (by simpa using hK₁)
    (by simpa using hK₂) (by simpa using hK₃) v hd.1 hd.2.1 hd.2.2 hu

/-- **The simulator with searches returns no view with the probability of the simulator
without them, plus that of a search at its cap, for any due rounds.** For any simulator `sim`
of an attempt without searches and any rounds with `DueLaws` and `DueEnds`, `weaveSimAt` on
uniform randomness returns `none` with probability at most that of `sim` plus
`overflowBound st₁ + overflowBound st₂ + overflowBound st₃`. The bound is that of the gates:
it does not read the rounds. Conditional on `hn₁`, `hn₂`, `hn₃`, `hK₁`, `hK₂`, `hK₃`. -/
theorem weaveSimAt_fail_prob_le (hD₁ : DueLaws st₁ due₁) (hD₂ : DueLaws st₂ due₂)
    (hD₃ : DueLaws st₃ due₃) (hE₁ : DueEnds st₁ due₁) (hE₂ : DueEnds st₂ due₂)
    (hE₃ : DueEnds st₃ due₃) {n₁ n₂ n₃ : ℕ} (hn₁ : coinCount st₁ = n₁)
    (hn₂ : coinCount st₂ = n₂) (hn₃ : coinCount st₃ = n₃) (K₁ K₂ K₃ : ℕ)
    (hK₁ : searchBlocks st₁ ≤ K₁) (hK₂ : searchBlocks st₂ ≤ K₂) (hK₃ : searchBlocks st₃ ≤ K₃)
    {R' : Type} [Fintype R'] [Nonempty R'] (sim : R' → Option (Blake2sView₃ h₁ h₂)) :
    ((uniform (R' × Tapes₃ Block K₁ K₂ K₃)).map
        (weaveSimAt due₁ due₂ due₃ st₁ st₂ st₃ n₁ n₂ n₃ sim)).toOuterMeasure {none} ≤
      ((uniform R').map sim).toOuterMeasure {none} +
        (overflowBound st₁ + (overflowBound st₂ + overflowBound st₃)) := by
  have e : (uniform (R' × Tapes₃ Block K₁ K₂ K₃)).map
        (weaveSimAt due₁ due₂ due₃ st₁ st₂ st₃ n₁ n₂ n₃ sim) =
      ((uniform R').map sim).bind fun o => (openTapes Block K₁ K₂ K₃).map fun u =>
        o.bind (weaveViewAt due₁ due₂ due₃ st₁ st₂ st₃ n₁ n₂ n₃
          (List.ofFn u.1, List.ofFn u.2.1, List.ofFn u.2.2)) := by
    rw [uniform_prod, PMF.map_bind, PMF.bind_map, openTapes_eq_uniform]
    refine congrArg _ (funext fun r => ?_)
    rw [PMF.map_comp]
    rfl
  rw [e]
  exact bind_none_prob_le _ _ fun v =>
    weaveViewAt_none_prob_le st₁ st₂ st₃ due₁ due₂ due₃ hD₁ hD₂ hD₃ hE₁ hE₂ hE₃ hn₁ hn₂ hn₃
      K₁ K₂ K₃ hK₁ hK₂ hK₃ v

end At

/-- **A view is woven unless a search reaches its cap.** For schedules with `n₁`, `n₂`, `n₃`
`coin` rounds and tapes with a block for the digest and every answer of each search,
`weaveView` returns a view unless a stage ends with a search at its cap. It is
`weaveViewAt_ne_none_of_alive` at the gates. -/
theorem weaveView_ne_none_of_alive {n₁ n₂ n₃ : ℕ} (hn₁ : coinCount st₁ = n₁)
    (hn₂ : coinCount st₂ = n₂) (hn₃ : coinCount st₃ = n₃)
    (u : List Block × List Block × List Block) (hu₁ : searchBlocks st₁ ≤ u.1.length)
    (hu₂ : searchBlocks st₂ ≤ u.2.1.length) (hu₃ : searchBlocks st₃ ≤ u.2.2.length)
    (v : Blake2sView₃ h₁ h₂) (hd₁ : (wrun st₁ (weave st₁ v.coins₁ u.1)).dead = false)
    (hd₂ : (wrun st₂ (weave st₂ v.coins₂ u.2.1)).dead = false)
    (hd₃ : (wrun st₃ (weave st₃ v.coins₃ u.2.2)).dead = false) :
    weaveView st₁ st₂ st₃ n₁ n₂ n₃ u v ≠ none := by
  rw [← weaveAt_gateAt] at hd₁ hd₂ hd₃
  have hne := weaveViewAt_ne_none_of_alive st₁ st₂ st₃ (gateAt st₁) (gateAt st₂) (gateAt st₃)
    (gateAt_laws st₁) (gateAt_laws st₂) (gateAt_laws st₃) (gateAt_ends st₁) (gateAt_ends st₂)
    (gateAt_ends st₃) hn₁ hn₂ hn₃ u hu₁ hu₂ hu₃ v hd₁ hd₂ hd₃
  rwa [weaveViewAt_gateAt] at hne

/-- For any view, the tapes of the searches leave no woven view with probability at most
`overflowBound st₁ + overflowBound st₂ + overflowBound st₃`. It is `weaveViewAt_none_prob_le`
at the gates. -/
theorem weaveView_none_prob_le {n₁ n₂ n₃ : ℕ} (hn₁ : coinCount st₁ = n₁)
    (hn₂ : coinCount st₂ = n₂) (hn₃ : coinCount st₃ = n₃) (K₁ K₂ K₃ : ℕ)
    (hK₁ : searchBlocks st₁ ≤ K₁) (hK₂ : searchBlocks st₂ ≤ K₂) (hK₃ : searchBlocks st₃ ≤ K₃)
    (v : Blake2sView₃ h₁ h₂) :
    ((openTapes Block K₁ K₂ K₃).map fun u => weaveView st₁ st₂ st₃ n₁ n₂ n₃
      (List.ofFn u.1, List.ofFn u.2.1, List.ofFn u.2.2) v).toOuterMeasure {none} ≤
      overflowBound st₁ + (overflowBound st₂ + overflowBound st₃) := by
  have hle := weaveViewAt_none_prob_le st₁ st₂ st₃ (gateAt st₁) (gateAt st₂) (gateAt st₃)
    (gateAt_laws st₁) (gateAt_laws st₂) (gateAt_laws st₃) (gateAt_ends st₁) (gateAt_ends st₂)
    (gateAt_ends st₃) hn₁ hn₂ hn₃ K₁ K₂ K₃ hK₁ hK₂ hK₃ v
  simp only [weaveViewAt_gateAt] at hle
  exact hle

/-- **The simulator with searches returns no view with the probability of the simulator without
them, plus that of a search at its cap.** For any simulator `sim` of an attempt without searches,
`weaveSim` on uniform randomness returns `none` with probability at most that of `sim` plus
`overflowBound st₁ + overflowBound st₂ + overflowBound st₃`. So the simulator with searches returns
a view with positive probability if `sim` does and the searches rarely reach their caps. Conditional
on `hn₁`, `hn₂`, `hn₃`, `hK₁`, `hK₂`, `hK₃`. It is `weaveSimAt_fail_prob_le` at the gates. -/
theorem weaveSim_fail_prob_le {n₁ n₂ n₃ : ℕ} (hn₁ : coinCount st₁ = n₁)
    (hn₂ : coinCount st₂ = n₂) (hn₃ : coinCount st₃ = n₃) (K₁ K₂ K₃ : ℕ)
    (hK₁ : searchBlocks st₁ ≤ K₁) (hK₂ : searchBlocks st₂ ≤ K₂) (hK₃ : searchBlocks st₃ ≤ K₃)
    {R' : Type} [Fintype R'] [Nonempty R'] (sim : R' → Option (Blake2sView₃ h₁ h₂)) :
    ((uniform (R' × Tapes₃ Block K₁ K₂ K₃)).map
        (weaveSim st₁ st₂ st₃ n₁ n₂ n₃ sim)).toOuterMeasure {none} ≤
      ((uniform R').map sim).toOuterMeasure {none} +
        (overflowBound st₁ + (overflowBound st₂ + overflowBound st₃)) := by
  have hle := weaveSimAt_fail_prob_le st₁ st₂ st₃ (gateAt st₁) (gateAt st₂) (gateAt st₃)
    (gateAt_laws st₁) (gateAt_laws st₂) (gateAt_laws st₃) (gateAt_ends st₁) (gateAt_ends st₂)
    (gateAt_ends st₃) hn₁ hn₂ hn₃ K₁ K₂ K₃ hK₁ hK₂ hK₃ sim
  rw [weaveSimAt_gateAt] at hle
  exact hle

end Attempt

end PQZcash.Hinoki.ZK
