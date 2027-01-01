module

public import PQZcash.Hinoki.ZK.SearchTape

@[expose] public section

/-!
# The tape of a stage with searches, for any round at which the prover sends

`SearchTape.lean` splits the tape of a stage with proofs of work for a prover that sends its
message, and a stage that reads the stop rule of the game, at the gate of a `coin` step
(`gateDue`). The Rust absorbs a message before the search that follows it: a prover in that
order sends its message at the first round of the search. This file has the same split for any
rounds `due` at which the prover sends.

## Why the stop rule moves with the message

The message of the prover before the next block of the game is a function of the blocks of the
game so far. The view of the game holds it only if the game did not stop at these blocks. So a
stage that sends the message at a round must read the stop rule of the game at that round: a
stage that read it at the gate of the `coin` step only would, after a game that stopped, run a
search whose first round has sent a message that no view of the game holds. Here `due` is both
the rounds at which the prover sends and the rounds at which the stage reads the stop rule
(`stopWithAt`), and the stage has ended in order only if no message was sent whose block of the
game was not read (`pendOf`, in `stageOkAt`).

## Definitions

* `pendOf due steps bs`: a round among the blocks `bs` was due and no block of the game was
  read since.
* `DueLaws steps due`: a due round is a round of a schedule that has not stopped, and every
  block of the game is read at a due round or after one.
* `weaveFromAt`, `weaveAt`, `stageOkAt`, `stopWithAt`: `weaveFrom`, `weave`, `stageOk` and
  `stopWith` of `SearchTape.lean` with `due` for `gateDue`, and in `stageOkAt` the test that no
  message is pending.

## Results

* `cutTape_merge_eq_weaveAt`: the blocks that a stage with the stop rule `stopWithAt` consumes
  from a merged tape are `weaveAt` of what the stop rule of the game consumes from the first
  tape, and of the second.
* `coinsOf_weaveAt_of_stageOk`: a stage that ended in order read all the blocks of the game.
* `gateAt_laws`, `pendOf_gateAt`, `stageOkAt_gateAt`, `stopWithAt_gateAt`, `weaveFromAt_gateAt`:
  at `due = gateDue` these are the definitions of `SearchTape.lean`.
* `firstAt`, `firstAt_laws`: the first round of a stage and the round after every block of the
  game are a second instance, the order of the Rust. Such a round is the first round of a step
  (`search_of_firstAt`). At a search it is the round before the digest of the transcript is
  asked, so the message is sent and absorbed before the search.
* `stepAt`, `stepAt_laws`: the first round of every step is a third instance. Every step
  between two blocks of the game sees the message before the next block, so a framer can split
  the message over these steps; the view holds the message once for each of them.

## What is not covered

The bounds on the probability that a stage ends in order (`SearchTapeComplete.lean`) are proved
for `gateDue` only.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle
open MeasureTheory
open scoped ENNReal

/-! ## Rounds at which the prover sends -/

section Due

variable {B : Type}

/-- A message is pending after the blocks `bs`: some round before them was due and no block of
the game was read since. The prover sent the message of the next block of the game, and the
game has not given that block. -/
def pendOf (due : List B → Bool) (steps : List (WStep B)) (bs : List B) : Bool :=
  (List.range bs.length).any fun i =>
    due (bs.take i) && decide ((coinsOf steps (bs.take i)).length = (coinsOf steps bs).length)

/-- The laws of the rounds `due` of a stage with the schedule `steps`: a due round is a round
of a schedule that has not stopped, and a block of the game is read at a due round or with a
message pending. So the prover has sent the message of every block of the game before that
block. -/
structure DueLaws (steps : List (WStep B)) (due : List B → Bool) : Prop where
  running : ∀ bs, due bs = true → (wrun steps bs).stopped = false
  before_coin : ∀ bs, coinDue (wrun steps bs) = true →
    due bs = true ∨ pendOf due steps bs = true

/-- No message is pending before the first block. -/
theorem pendOf_nil (due : List B → Bool) (steps : List (WStep B)) : pendOf due steps [] = false :=
  rfl

/-- **A message is pending after one more block** if the block was not a block of the game and
a message was pending or the round of the block was due. A block of the game ends the wait. -/
theorem pendOf_snoc (due : List B → Bool) (steps : List (WStep B)) (bs : List B) (b : B) :
    pendOf due steps (bs ++ [b]) =
      if coinDue (wrun steps bs) then false else pendOf due steps bs || due bs := by
  have htake : ∀ i ≤ bs.length, (bs ++ [b]).take i = bs.take i := fun i hi =>
    List.take_append_of_le_length hi
  by_cases hc : coinDue (wrun steps bs) = true
  · simp only [hc, ↓reduceIte]
    rw [pendOf, List.any_eq_false]
    intro i hi
    rw [List.mem_range, List.length_append, List.length_singleton] at hi
    have hle := (coinsOf_take_prefix steps bs i).length_le
    rw [htake i (by omega), coinsOf_snoc, hc]
    simp only [↓reduceIte, List.length_append, List.length_singleton, Bool.and_eq_true,
      decide_eq_true_eq, not_and]
    omega
  · rw [Bool.not_eq_true] at hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hco : coinsOf steps (bs ++ [b]) = coinsOf steps bs := by
      rw [coinsOf_snoc, hc]
      simp
    rw [Bool.eq_iff_iff]
    simp only [pendOf, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      Bool.or_eq_true, List.length_append, List.length_singleton, hco]
    constructor
    · rintro ⟨i, hi, hd, he⟩
      rw [htake i (by omega)] at hd he
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact Or.inl ⟨i, h, hd, he⟩
      · exact Or.inr (by rwa [List.take_length] at hd)
    · rintro (⟨i, hi, hd, he⟩ | hd)
      · exact ⟨i, by omega, by rwa [htake i hi.le], by rwa [htake i hi.le]⟩
      · exact ⟨bs.length, by omega, by rwa [htake _ le_rfl, List.take_length],
          by rw [htake _ le_rfl, List.take_length]⟩

/-- **A message sent and not answered is pending.** If the round after the blocks `bs` was due
and no block of the game is among the blocks `t` after them, a message is pending after `t`. -/
theorem pendOf_of_due {due : List B → Bool} {steps : List (WStep B)} {bs : List B}
    (hd : due bs = true) {t : List B} (ht : t ≠ [])
    (hco : (coinsOf steps (bs ++ t)).length = (coinsOf steps bs).length) :
    pendOf due steps (bs ++ t) = true := by
  rw [pendOf, List.any_eq_true]
  refine ⟨bs.length, List.mem_range.mpr ?_, ?_⟩
  · rw [List.length_append]
    have := List.length_pos_of_ne_nil ht
    omega
  · rw [List.take_left' rfl, hd, hco]
    simp

/-- With no message pending, every due round among the blocks was followed by a block of the
game. -/
theorem coinsOf_take_lt_of_pendOf {due : List B → Bool} {steps : List (WStep B)} {bs : List B}
    (hp : pendOf due steps bs = false) {i : ℕ} (hi : i < bs.length)
    (hd : due (bs.take i) = true) :
    (coinsOf steps (bs.take i)).length < (coinsOf steps bs).length := by
  have hle := (coinsOf_take_prefix steps bs i).length_le
  rw [pendOf, List.any_eq_false] at hp
  have := hp i (List.mem_range.mpr hi)
  simp only [hd, Bool.true_and, decide_eq_true_eq] at this
  omega

end Due

/-! ## The consumed blocks of a stage with searches -/

section Weave

variable {B : Type}

/-- `weaveFrom` for the rounds `due`: the blocks that a stage consumes after the blocks `pre`,
from the blocks `c` for its `coin` rounds and the tape `u` for its searches and its lead
blocks. It ends when the schedule stopped; before a block of the game, and at a due round,
when `c` is used up; and before any other block when `u` is used up. -/
def weaveFromAt (due : List B → Bool) (steps : List (WStep B)) :
    List B → List B → List B → List B
  | _, [], [] => []
  | pre, x :: c, [] =>
    if coinDue (wrun steps pre) then x :: weaveFromAt due steps (pre ++ [x]) c [] else []
  | pre, [], y :: u =>
    if coinDue (wrun steps pre) || due pre then []
    else if (wrun steps pre).stopped then [] else y :: weaveFromAt due steps (pre ++ [y]) [] u
  | pre, x :: c, y :: u =>
    if coinDue (wrun steps pre) then x :: weaveFromAt due steps (pre ++ [x]) c (y :: u)
    else if (wrun steps pre).stopped then []
    else y :: weaveFromAt due steps (pre ++ [y]) (x :: c) u
termination_by _ c u => c.length + u.length

/-- The blocks that a stage with the schedule `steps` and the rounds `due` consumes, from the
blocks `c` of its `coin` rounds and the tape `u` of its searches and lead blocks. -/
def weaveAt (due : List B → Bool) (steps : List (WStep B)) (c u : List B) : List B :=
  weaveFromAt due steps [] c u

variable {due : List B → Bool} {steps : List (WStep B)}

/-- Before a block of the game the stage takes the next block of `c`. -/
theorem weaveFromAt_coin {pre : List B} (h : coinDue (wrun steps pre) = true) (x : B)
    (c u : List B) :
    weaveFromAt due steps pre (x :: c) u = x :: weaveFromAt due steps (pre ++ [x]) c u := by
  cases u <;> (rw [weaveFromAt]; simp only [h, ↓reduceIte])

/-- Before a block of the game with `c` used up the stage ends. -/
theorem weaveFromAt_coin_nil {pre : List B} (h : coinDue (wrun steps pre) = true)
    (u : List B) : weaveFromAt due steps pre [] u = [] := by
  cases u with
  | nil => rw [weaveFromAt]
  | cons y u =>
    rw [weaveFromAt]
    simp only [h, Bool.true_or, ↓reduceIte]

/-- At a due round with `c` used up the stage ends. -/
theorem weaveFromAt_due_nil {pre : List B} (h : due pre = true) (u : List B) :
    weaveFromAt due steps pre [] u = [] := by
  cases u with
  | nil => rw [weaveFromAt]
  | cons y u =>
    rw [weaveFromAt]
    simp only [h, Bool.or_true, ↓reduceIte]

/-- A stage whose schedule stopped consumes nothing more. -/
theorem weaveFromAt_stopped {pre : List B} (h : (wrun steps pre).stopped = true)
    (hdue : due pre = true → (wrun steps pre).stopped = false) (c u : List B) :
    weaveFromAt due steps pre c u = [] := by
  have hc : ¬coinDue (wrun steps pre) = true := fun hc => by
    rw [stopped_of_coinDue hc] at h
    cases h
  have hd : ¬due pre = true := fun hd => by
    rw [hdue hd] at h
    cases h
  cases c <;> cases u <;> rw [weaveFromAt] <;> simp [hc, hd, h]

/-- In a search, and at a lead block that is not at a due round, the stage takes the next
block of `u`. -/
theorem weaveFromAt_search {pre : List B} (h : coinDue (wrun steps pre) = false)
    (hg : due pre = false) (hs : (wrun steps pre).stopped = false) (c : List B) (y : B)
    (u : List B) :
    weaveFromAt due steps pre c (y :: u) = y :: weaveFromAt due steps (pre ++ [y]) c u := by
  cases c <;> (rw [weaveFromAt]; simp [h, hg, hs])

/-- Before a block that is not of the game, with a block of `c` left, the stage takes the next
block of `u`. -/
theorem weaveFromAt_lead {pre : List B} (h : coinDue (wrun steps pre) = false)
    (hs : (wrun steps pre).stopped = false) (x : B) (c : List B) (y : B) (u : List B) :
    weaveFromAt due steps pre (x :: c) (y :: u) =
      y :: weaveFromAt due steps (pre ++ [y]) (x :: c) u := by
  rw [weaveFromAt]
  simp [h, hs]

/-- Before a block that is not of the game, with `u` used up, the stage ends. -/
theorem weaveFromAt_search_nil {pre : List B} (h : coinDue (wrun steps pre) = false)
    (c : List B) : weaveFromAt due steps pre c [] = [] := by
  cases c with
  | nil => rw [weaveFromAt]
  | cons x c =>
    rw [weaveFromAt]
    simp [h]

/-- **What the consumed blocks are.** The stage consumed first blocks `c₁` of `c` and first
blocks `u₁` of `u`. The blocks of its `coin` rounds are `c₁`. If it ended at a due round, and
that round reads a block of the game or `u` is not used up, then `c` is used up. -/
theorem coinsOf_weaveFromAt (hD : DueLaws steps due) :
    ∀ (m : ℕ) (pre c u : List B), c.length + u.length = m →
    ∃ c₁ c₂ u₁ u₂, c = c₁ ++ c₂ ∧ u = u₁ ++ u₂ ∧
      (weaveFromAt due steps pre c u).length = c₁.length + u₁.length ∧
      coinsOf steps (pre ++ weaveFromAt due steps pre c u) = coinsOf steps pre ++ c₁ ∧
      (due (pre ++ weaveFromAt due steps pre c u) = true →
        coinDue (wrun steps (pre ++ weaveFromAt due steps pre c u)) = true ∨ u₂ ≠ [] →
          c₂ = []) := by
  intro m
  induction m with
  | zero =>
    intro pre c u h
    obtain rfl : c = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : u = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨[], [], [], [], rfl, rfl, by rw [weaveFromAt]; rfl, by rw [weaveFromAt]; simp,
      fun _ _ => rfl⟩
  | succ m ih =>
    intro pre c u h
    by_cases hc : coinDue (wrun steps pre) = true
    · cases c with
      | nil =>
        exact ⟨[], [], [], u, rfl, rfl, by rw [weaveFromAt_coin_nil hc]; rfl,
          by rw [weaveFromAt_coin_nil hc]; simp, fun _ _ => rfl⟩
      | cons x c =>
        obtain ⟨c₁, c₂, u₁, u₂, e, eu, hl, h₁, h₂⟩ := ih (pre ++ [x]) c u
          (by simp only [List.length_cons] at h; omega)
        refine ⟨x :: c₁, c₂, u₁, u₂, by rw [e]; rfl, eu, ?_, ?_, ?_⟩
        · rw [weaveFromAt_coin hc, List.length_cons, hl, List.length_cons]
          omega
        · rw [weaveFromAt_coin hc, List.append_cons, h₁, coinsOf_snoc]
          simp [hc]
        · rw [weaveFromAt_coin hc, List.append_cons]
          exact h₂
    · rw [Bool.not_eq_true] at hc
      by_cases hs : (wrun steps pre).stopped = true
      · have hw := weaveFromAt_stopped (due := due) hs (hD.running pre) c u
        refine ⟨[], c, [], u, rfl, rfl, by rw [hw]; rfl, by rw [hw]; simp, fun h' => ?_⟩
        rw [hw, List.append_nil] at h'
        rw [hD.running pre h'] at hs
        cases hs
      · rw [Bool.not_eq_true] at hs
        cases u with
        | nil =>
          refine ⟨[], c, [], [], rfl, rfl, by rw [weaveFromAt_search_nil hc]; rfl,
            by rw [weaveFromAt_search_nil hc]; simp, fun _ h' => ?_⟩
          rw [weaveFromAt_search_nil hc, List.append_nil, hc] at h'
          rcases h' with h' | h'
          · cases h'
          · exact absurd rfl h'
        | cons y u =>
          have hstep : ∀ c' : List B,
              weaveFromAt due steps pre c' (y :: u) =
                y :: weaveFromAt due steps (pre ++ [y]) c' u →
              c' = c →
              ∃ c₁ c₂ u₁ u₂, c = c₁ ++ c₂ ∧ y :: u = u₁ ++ u₂ ∧
                (weaveFromAt due steps pre c (y :: u)).length = c₁.length + u₁.length ∧
                coinsOf steps (pre ++ weaveFromAt due steps pre c (y :: u)) =
                  coinsOf steps pre ++ c₁ ∧
                (due (pre ++ weaveFromAt due steps pre c (y :: u)) = true →
                  coinDue (wrun steps (pre ++ weaveFromAt due steps pre c (y :: u))) = true ∨
                    u₂ ≠ [] → c₂ = []) := by
            rintro c' hw rfl
            obtain ⟨c₁, c₂, u₁, u₂, e, eu, hl, h₁, h₂⟩ := ih (pre ++ [y]) c' u
              (by simp only [List.length_cons] at h; omega)
            refine ⟨c₁, c₂, y :: u₁, u₂, e, by rw [eu]; rfl, ?_, ?_, ?_⟩
            · rw [hw, List.length_cons, hl, List.length_cons]
              omega
            · rw [hw, List.append_cons, h₁, coinsOf_snoc, hc]
              simp
            · rw [hw, List.append_cons]
              exact h₂
          by_cases hg : due pre = true
          · cases c with
            | nil =>
              exact ⟨[], [], [], y :: u, rfl, rfl, by rw [weaveFromAt_due_nil hg]; rfl,
                by rw [weaveFromAt_due_nil hg]; simp, fun _ _ => rfl⟩
            | cons x c => exact hstep _ (weaveFromAt_lead hc hs x c y u) rfl
          · rw [Bool.not_eq_true] at hg
            exact hstep _ (weaveFromAt_search hc hg hs c y u) rfl

/-- `stageOk` for the rounds `due`: the stage ended in order. No search is at its cap, no step
is open and no message is pending, and the stage is at a due round or its schedule is complete
after `n` blocks of `coin` rounds. At a due round that does not read a block of the game the
stage has read fewer than `K` blocks that are not of the game. -/
def stageOkAt (due : List B → Bool) (steps : List (WStep B)) (n K : ℕ) (bs : List B) : Bool :=
  !(wrun steps bs).dead && (wrun steps bs).search.isNone && !pendOf due steps bs &&
    ((due bs &&
        (coinDue (wrun steps bs) || decide (bs.length < K + (coinsOf steps bs).length))) ||
      ((wrun steps bs).todo.isEmpty && decide ((coinsOf steps bs).length = n)))

/-- A stage that ended in order is not dead: no search is at its cap. -/
theorem dead_of_stageOkAt {n K : ℕ} {bs : List B} (h : stageOkAt due steps n K bs = true) :
    (wrun steps bs).dead = false := by
  simp only [stageOkAt, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1.1

/-- A stage that ended in order has no open search. -/
theorem search_of_stageOkAt {n K : ℕ} {bs : List B} (h : stageOkAt due steps n K bs = true) :
    (wrun steps bs).search = none := by
  simp only [stageOkAt, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact h.1.1.2

/-- A stage that ended in order has no message pending: every message that its prover sent
was followed by its block of the game. -/
theorem pendOf_of_stageOkAt {n K : ℕ} {bs : List B} (h : stageOkAt due steps n K bs = true) :
    pendOf due steps bs = false := by
  simp only [stageOkAt, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.2

/-- **A stage that ended in order read all of `c`.** If `stageOkAt` holds of the blocks that a
stage consumed from at most `n` blocks `c` for its `coin` rounds and a tape `u` of at least
`K` blocks, the blocks of its `coin` rounds are `c`. -/
theorem coinsOf_weaveAt_of_stageOk (hD : DueLaws steps due) {n K : ℕ} {c u : List B}
    (hc : c.length ≤ n) (hu : K ≤ u.length)
    (h : stageOkAt due steps n K (weaveAt due steps c u) = true) :
    coinsOf steps (weaveAt due steps c u) = c := by
  obtain ⟨c₁, c₂, u₁, u₂, e, eu, hl, h₁, h₂⟩ := coinsOf_weaveFromAt hD _ [] c u rfl
  simp only [List.nil_append, coinsOf_nil] at hl h₁ h₂
  change (weaveAt due steps c u).length = _ at hl
  change coinsOf steps (weaveAt due steps c u) = c₁ at h₁
  change due (weaveAt due steps c u) = true →
    coinDue (wrun steps (weaveAt due steps c u)) = true ∨ u₂ ≠ [] → c₂ = [] at h₂
  simp only [stageOkAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.2 with h' | h'
  · have : c₂ = [] := by
      refine h₂ h'.1 (h'.2.imp id fun hlt => ?_)
      rintro rfl
      rw [h₁, hl] at hlt
      have := congrArg List.length eu
      rw [List.append_nil] at this
      omega
    rw [h₁, e, this, List.append_nil]
  · have hl' := h'.2
    rw [h₁] at hl'
    have : c₂.length = 0 := by
      have := congrArg List.length e
      rw [List.length_append] at this
      omega
    rw [h₁, e, List.length_eq_zero_iff.mp this, List.append_nil]

end Weave

/-! ## The stop rule of a stage with searches -/

section Stop

variable {B : Type}

/-- `stopWith` for the rounds `due`: the stop rule of a stage with searches, for `n` blocks of
`coin` rounds at most, `K` other blocks at most, and the stop rule `stop₀` of the game. At a
due round the stage stops if `stop₀` holds of the blocks of the `coin` rounds or `n` of them
were read. Before a block that is not of the game it stops if the schedule stopped or `K` such
blocks were read. It stops after `n + K` blocks. -/
def stopWithAt (due : List B → Bool) (steps : List (WStep B)) (n K : ℕ)
    (stop₀ : List B → Bool) (bs : List B) : Bool :=
  (if coinDue (wrun steps bs) then decide (n ≤ (coinsOf steps bs).length)
    else (wrun steps bs).stopped || decide (K + (coinsOf steps bs).length ≤ bs.length)) ||
    (due bs && (stop₀ (coinsOf steps bs) || decide (n ≤ (coinsOf steps bs).length))) ||
    decide (n + K ≤ bs.length)

/-- A round runs only where the schedule has not stopped, and before `n + K` blocks. -/
theorem stopWithAt_running {due : List B → Bool} {steps : List (WStep B)} {n K : ℕ}
    {stop₀ : List B → Bool} {bs : List B} (h : stopWithAt due steps n K stop₀ bs = false) :
    (wrun steps bs).stopped = false ∧ bs.length < n + K := by
  simp only [stopWithAt, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at h
  refine ⟨?_, h.2⟩
  by_cases hc : coinDue (wrun steps bs) = true
  · exact stopped_of_coinDue hc
  · have := h.1.1
    simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff] at this
    exact this.1

/-- The consumed blocks of a merged tape, after the blocks `pre`: `weaveFromAt` of what `stop₀`
consumes of the first tape, and of the second. `t` and `u` are what is left of tapes of `n`
and `K` blocks. With a message pending, the stop rule `stop₀` did not hold at the round that
sent it and a block of the first tape is left. -/
theorem take_haltLen_mergeAt {due : List B → Bool} {steps : List (WStep B)}
    (hD : DueLaws steps due) (n K : ℕ) (stop₀ : List B → Bool) :
    ∀ (m : ℕ) (pre t u : List B), t.length + u.length = m →
      (coinsOf steps pre).length + t.length = n →
      pre.length + u.length = K + (coinsOf steps pre).length →
      (pendOf due steps pre = true → stop₀ (coinsOf steps pre) = false ∧ t ≠ []) →
      (mergeTapes (coinPick steps) pre t u).take
          (haltLen (stopWithAt due steps n K stop₀) pre (mergeTapes (coinPick steps) pre t u)) =
        weaveFromAt due steps pre (t.take (haltLen stop₀ (coinsOf steps pre) t)) u := by
  intro m
  induction m with
  | zero =>
    intro pre t u h _ _ _
    obtain rfl : t = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : u = [] := List.length_eq_zero_iff.mp (by omega)
    rw [mergeTapes_nil_left]
    simp [weaveFromAt]
  | succ m ih =>
    intro pre t u h hn hK hin
    by_cases hc : coinDue (wrun steps pre) = true
    · cases t with
      | nil =>
        -- A `coin` round is due and the `n` blocks are read: the stage stops.
        rw [mergeTapes_nil_left, List.take_nil, weaveFromAt_coin_nil hc]
        have hst : stopWithAt due steps n K stop₀ pre = true := by
          simp only [stopWithAt, hc, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
          exact Or.inl (Or.inl (by simpa using hn.ge))
        rw [haltLen_of_halt hst, List.take_zero]
      | cons x t =>
        have hst : stopWithAt due steps n K stop₀ pre = stop₀ (coinsOf steps pre) := by
          simp only [stopWithAt, hc, ↓reduceIte]
          have h₁ : decide (n ≤ (coinsOf steps pre).length) = false := by
            simp only [List.length_cons] at hn
            simpa using by omega
          have h₂ : decide (n + K ≤ pre.length) = false := by
            simp only [List.length_cons] at hn
            simpa using by omega
          rw [h₁, h₂, Bool.or_false, Bool.or_false, Bool.false_or]
          by_cases hg : due pre = true
          · rw [hg, Bool.true_and]
          · rw [Bool.not_eq_true] at hg
            have hp : pendOf due steps pre = true :=
              (hD.before_coin pre hc).resolve_left (by simp [hg])
            rw [(hin hp).1, Bool.and_false]
        rw [mergeTapes_cons_left (by exact hc), haltLen, haltLen, hst]
        by_cases hs : stop₀ (coinsOf steps pre) = true
        · simp only [hs, ↓reduceIte, List.take_zero, weaveFromAt_coin_nil hc]
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, List.take_succ_cons,
            weaveFromAt_coin hc]
          have hsn : coinsOf steps (pre ++ [x]) = coinsOf steps pre ++ [x] := by
            rw [coinsOf_snoc]
            simp only [hc, ↓reduceIte]
          have := ih (pre ++ [x]) t u (by simp only [List.length_cons] at h; omega)
            (by rw [hsn]; simp only [List.length_append, List.length_cons, List.length_nil]
                simp only [List.length_cons] at hn; omega)
            (by rw [hsn]; simp only [List.length_append, List.length_cons, List.length_nil]
                omega)
            (fun hi => by
              rw [pendOf_snoc, hc] at hi
              simp at hi)
          rw [hsn] at this
          rw [this]
    · rw [Bool.not_eq_true] at hc
      have hp : coinPick steps pre = false := hc
      -- With the second tape used up the stage stops.
      have hnil : u = [] → (mergeTapes (coinPick steps) pre t u).take
          (haltLen (stopWithAt due steps n K stop₀) pre (mergeTapes (coinPick steps) pre t u)) =
            weaveFromAt due steps pre (t.take (haltLen stop₀ (coinsOf steps pre) t)) u := by
        rintro rfl
        have hst : stopWithAt due steps n K stop₀ pre = true := by
          simp only [stopWithAt, hc, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
            decide_eq_true_eq]
          exact Or.inl (Or.inl (Or.inr (by simpa using hK.ge)))
        rw [haltLen_of_halt hst, List.take_zero, weaveFromAt_search_nil hc]
      -- A block of the second tape that the stage takes.
      have hgo : ∀ (y : B) (u' : List B), u = y :: u' →
          stopWithAt due steps n K stop₀ pre = false →
          weaveFromAt due steps pre (t.take (haltLen stop₀ (coinsOf steps pre) t)) (y :: u') =
            y :: weaveFromAt due steps (pre ++ [y])
              (t.take (haltLen stop₀ (coinsOf steps pre) t)) u' →
          (pendOf due steps (pre ++ [y]) = true →
            stop₀ (coinsOf steps pre) = false ∧ t ≠ []) →
          (mergeTapes (coinPick steps) pre t u).take
            (haltLen (stopWithAt due steps n K stop₀) pre
              (mergeTapes (coinPick steps) pre t u)) =
              weaveFromAt due steps pre (t.take (haltLen stop₀ (coinsOf steps pre) t)) u := by
        rintro y u' rfl hst hw hin'
        rw [mergeTapes_cons_right hp, haltLen, hst, hw]
        simp only [Bool.false_eq_true, ↓reduceIte, List.take_succ_cons]
        have hsn : coinsOf steps (pre ++ [y]) = coinsOf steps pre := by
          rw [coinsOf_snoc, hc]
          simp
        have := ih (pre ++ [y]) t u' (by simp only [List.length_cons] at h; omega)
          (by rw [hsn]; exact hn)
          (by rw [hsn]; simp only [List.length_append, List.length_cons, List.length_nil]
              simp only [List.length_cons] at hK; omega)
          (by rw [hsn]; exact hin')
        rw [hsn] at this
        rw [this]
      cases u with
      | nil => exact hnil rfl
      | cons y u =>
        have h₁ : decide (K + (coinsOf steps pre).length ≤ pre.length) = false := by
          simp only [List.length_cons] at hK
          simpa using by omega
        have h₂ : decide (n + K ≤ pre.length) = false := by
          simp only [List.length_cons] at hK
          simpa using by omega
        by_cases hg : due pre = true
        · -- A due round that reads no block of the game: the stop rule of the game is read.
          have hs := hD.running pre hg
          by_cases hstop : stop₀ (coinsOf steps pre) = true ∨ t = []
          · have hst : stopWithAt due steps n K stop₀ pre = true := by
              simp only [stopWithAt, hg, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
              refine Or.inl (Or.inr (hstop.imp id fun ht => ?_))
              rw [ht, List.length_nil] at hn
              omega
            have hc0 : t.take (haltLen stop₀ (coinsOf steps pre) t) = [] := by
              rcases hstop with h' | rfl
              · rw [haltLen_of_halt h', List.take_zero]
              · rfl
            rw [haltLen_of_halt hst, List.take_zero, hc0, weaveFromAt_due_nil hg]
          · rw [not_or, Bool.not_eq_true] at hstop
            obtain ⟨x, t', rfl⟩ := List.exists_cons_of_ne_nil hstop.2
            have hst : stopWithAt due steps n K stop₀ pre = false := by
              simp only [stopWithAt, hc, Bool.false_eq_true, ↓reduceIte, hs, h₁, h₂, hstop.1,
                Bool.or_false, Bool.false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not]
              simp only [List.length_cons] at hn
              exact Or.inr (by omega)
            refine hgo y u rfl hst ?_ fun _ => hstop
            rw [haltLen]
            simp only [hstop.1, Bool.false_eq_true, ↓reduceIte, List.take_succ_cons]
            exact weaveFromAt_lead hc hs x _ y u
        · rw [Bool.not_eq_true] at hg
          have hst : stopWithAt due steps n K stop₀ pre = (wrun steps pre).stopped := by
            simp only [stopWithAt, hc, Bool.false_eq_true, ↓reduceIte, hg, h₁, h₂,
              Bool.false_and, Bool.or_false]
          by_cases hs : (wrun steps pre).stopped = true
          · rw [haltLen_of_halt (hst.trans hs), List.take_zero,
              weaveFromAt_stopped hs (hD.running pre)]
          · rw [Bool.not_eq_true] at hs
            refine hgo y u rfl (hst.trans hs) (weaveFromAt_search hc hg hs _ y u) fun hi => ?_
            rw [pendOf_snoc, hc] at hi
            simp only [Bool.false_eq_true, ↓reduceIte, hg, Bool.or_false] at hi
            exact hin hi

/-- **The consumed blocks of a merged tape.** The blocks that a stage with the stop rule
`stopWithAt` consumes from the tape merged from `t`, of `n` blocks, and `u`, of `K` blocks, are
`weaveAt` of the blocks that `stop₀` consumes from `t`, and of `u`. -/
theorem cutTape_merge_eq_weaveAt {due : List B → Bool} {steps : List (WStep B)}
    (hD : DueLaws steps due) {n K : ℕ} (stop₀ : List B → Bool) (t : Fin n → B)
    (u : Fin K → B) :
    cutTape (stopWithAt due steps n K stop₀)
        (mergeTapes (coinPick steps) [] (List.ofFn t) (List.ofFn u)) =
      weaveAt due steps (cutTape stop₀ (List.ofFn t)) (List.ofFn u) :=
  take_haltLen_mergeAt hD n K stop₀ _ [] (List.ofFn t) (List.ofFn u) rfl (by simp [coinsOf_nil])
    (by simp [coinsOf_nil]) (fun h => by simp [pendOf_nil] at h)

end Stop

/-! ## The gate of a `coin` step: the rounds of `SearchTape.lean` -/

section Gate

variable {B : Type}

/-- The rounds at which a stage of `SearchTape.lean` sends and reads its stop rule: the gates
of its `coin` steps. -/
def gateAt (steps : List (WStep B)) (bs : List B) : Bool := gateDue (wrun steps bs)

/-- **At the gates, a message is pending exactly inside a `coin` step.** -/
theorem pendOf_gateAt (steps : List (WStep B)) (bs : List B) :
    pendOf (gateAt steps) steps bs = inCoin (wrun steps bs) := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro hp
    rw [pendOf, List.any_eq_true] at hp
    obtain ⟨i, hi, h⟩ := hp
    rw [List.mem_range] at hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : coinsOf steps (bs.take i) = coinsOf steps bs :=
      (coinsOf_take_prefix steps bs i).eq_of_length_le (by omega)
    have := inCoin_of_gateDue (steps := steps) (bs := bs.take i) h.1 (bs.drop i)
      (by rw [List.take_append_drop]; exact heq.symm)
      (fun h' => by rw [List.drop_eq_nil_iff] at h'; omega)
    rwa [List.take_append_drop] at this
  · induction bs using List.reverseRecOn with
    | nil =>
      intro h
      simp [inCoin, wrun] at h
    | append_singleton bs b ih =>
      intro h
      rw [wrun_snoc] at h
      obtain ⟨hc, hor⟩ := inCoin_step h
      rw [pendOf_snoc, hc]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
      exact hor.symm.imp ih id

/-- The gates of the `coin` steps obey the laws of due rounds. -/
theorem gateAt_laws (steps : List (WStep B)) : DueLaws steps (gateAt steps) where
  running _ h := stopped_of_gateDue h
  before_coin bs h := by
    rw [pendOf_gateAt]
    exact gateDue_or_inCoin_of_coinDue h

/-- At the gates, `stopWithAt` is `stopWith`. -/
theorem stopWithAt_gateAt (steps : List (WStep B)) (n K : ℕ) (stop₀ : List B → Bool) :
    stopWithAt (gateAt steps) steps n K stop₀ = stopWith steps n K stop₀ :=
  rfl

/-- At the gates, `stageOkAt` is `stageOk`: a stage with no open step is not inside a `coin`
step, so it has no message pending. -/
theorem stageOkAt_gateAt (steps : List (WStep B)) (n K : ℕ) (bs : List B) :
    stageOkAt (gateAt steps) steps n K bs = stageOk steps n K bs := by
  unfold stageOkAt stageOk
  rw [pendOf_gateAt]
  by_cases hs : (wrun steps bs).search.isNone = true
  · have : inCoin (wrun steps bs) = false := by simp [inCoin, Option.isNone_iff_eq_none.mp hs]
    simp [this, gateAt]
  · simp [hs]

/-- At the gates, `weaveFromAt` is `weaveFrom`. -/
theorem weaveFromAt_gateAt (steps : List (WStep B)) : ∀ (m : ℕ) (pre c u : List B),
    c.length + u.length = m →
      weaveFromAt (gateAt steps) steps pre c u = weaveFrom steps pre c u := by
  intro m
  induction m with
  | zero =>
    intro pre c u h
    obtain rfl : c = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : u = [] := List.length_eq_zero_iff.mp (by omega)
    rw [weaveFromAt, weaveFrom]
  | succ m ih =>
    intro pre c u h
    rcases c with _ | ⟨x, c⟩ <;> rcases u with _ | ⟨y, u⟩
    · rw [weaveFromAt, weaveFrom]
    · rw [weaveFromAt, weaveFrom, ih (pre ++ [y]) [] u (by simpa using h)]
      rfl
    · rw [weaveFromAt, weaveFrom, ih (pre ++ [x]) c [] (by simpa using h)]
    · rw [weaveFromAt, weaveFrom, ih (pre ++ [x]) c (y :: u)
        (by simp only [List.length_cons] at h ⊢; omega),
        ih (pre ++ [y]) (x :: c) u (by simp only [List.length_cons] at h ⊢; omega)]

/-- At the gates, `weaveAt` is `weave`. -/
theorem weaveAt_gateAt (steps : List (WStep B)) (c u : List B) :
    weaveAt (gateAt steps) steps c u = weave steps c u :=
  weaveFromAt_gateAt steps _ [] c u rfl

end Gate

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
