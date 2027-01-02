module

public import PQZcash.Hinoki.ZK.OpenWorkLayout

@[expose] public section

/-!
# A uniform tape split at the stopping times of the searches of a stage

A stage with proofs of work reads one tape of uniform blocks. A block of a `coin` round is a
block of the game: block `0` of the stream of a squeeze, or a later block of it. The other
blocks are the lead blocks of a step (the digest and the root of a squeeze), the seed of a
search, and the answers of a search up to the first accepted one. Where a search stops is
random, so which blocks of the tape are the blocks of the `coin` rounds is random too. This
file proves that the tape may be drawn as two independent uniform tapes, one for the `coin`
rounds and one for the other blocks, and gives the consumed blocks as a function of the two.

## Results

* `mergeTapes_tapeLaw`: two independent uniform tapes merged by a rule that reads the merged
  blocks so far are one uniform tape. The rule is any function `pick`. This is the split of a
  uniform tape at stopping times: the rule of a schedule (`coinPick`) hands a block to the
  first tape where a block of the game is next (`coinDue`), and to the second otherwise.
* `weave`: the blocks that a stage consumes, from the blocks `c` of its `coin` rounds and a
  tape `u` for the other blocks. A step takes its lead blocks from `u`, and a search its seed
  and its answers in order, so its rejected answers and the accepted one are blocks of a
  uniform tape, cut where the test passes or at the cap by the schedule (`WState.step`).
* `cutTape_merge_eq_weave`: the blocks that a stage with the stop rule `stopWith` consumes from
  a merged tape are `weave` of what the stop rule `stop₀` of the `coin` rounds consumes from
  the first tape, and of the second tape.
* `coinsOf_weave_of_stageOk`: if the stage ended where `stageOk` holds, the blocks of its
  `coin` rounds are all of `c`.

## Any rounds at which the prover sends

The message of the prover before the next block of the game is a function of the blocks of the
game so far, and the view of the game holds it only if the game did not stop at these blocks.
So a stage that sends the message at a round must read the stop rule of the game at that round:
a stage that read it later would, after a game that stopped, run a search whose first round has
sent a message that no view of the game holds. The rounds `due` are both, and a stage has ended
in order only if no message was sent whose block of the game was not read (`pendOf`).

* `DueLaws steps due`: a due round is a round of a schedule that has not stopped, and every
  block of the game is read at a due round or after one.
* `weaveFromAt`, `weaveAt`, `stageOkAt`, `stopWithAt`, `cutTape_merge_eq_weaveAt`,
  `coinsOf_weaveAt_of_stageOk`: the definitions and the two results above for any rounds with
  `DueLaws`.
* `gateAt`, `gateAt_laws`: the gates of the `coin` steps are such rounds. There a message is
  pending exactly inside a `coin` step (`pendOf_gateAt`), and `weaveAt`, `stageOkAt`,
  `stopWithAt` are `weave`, `stageOk`, `stopWith` (`weaveAt_gateAt`, `stageOkAt_gateAt`,
  `stopWithAt_gateAt`). `coinsOf_weaveFrom`, `coinsOf_weave_of_stageOk` and
  `take_haltLen_merge` are the general results at the gates.
* `SearchTapeDue.lean` has two more choices of the rounds, `firstAt` and `stepAt`.

## The stop rule

The stop rule `stop₀` of the game is read at the gate of a `coin` step, its first round
(`gateDue`): before the lead blocks of the step, where the Rust decides to squeeze. Inside the
step it is not read again, so a squeeze that started is completed.

`stopWith steps n K stop₀` stops a stage at the gate of a `coin` step if `stop₀` holds of the
blocks of the `coin` rounds so far or `n` of them were read; before a block that is not of the
game if `K` such blocks were read; when the schedule stopped (`WState.stopped`: complete, or a
search at its cap); and after `n + K` blocks. `stageOk steps n K` holds of the blocks of a
stage with no search at its cap and no step open, that ended at the gate of a `coin` step or
with its schedule complete after `n` blocks of `coin` rounds. At the gate of a step with lead
blocks it also asks that fewer than `K` blocks that are not of the game were read: a stage
that ran out of such blocks does not meet it. Nothing is assumed of `K`: with `K` at least
`searchBlocks` of the schedule (`SearchTapeComplete.lean`), no stage runs out.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle
open MeasureTheory
open scoped ENNReal

/-! ## Two tapes merged by a rule -/

section Merge

variable {B : Type}

/-- Two tapes merged into one, after the merged blocks `pre`. The rule `pick` reads the merged
blocks so far: `true` takes the next block of the first tape. When one tape is used up the rest
of the other follows. -/
def mergeTapes (pick : List B → Bool) : List B → List B → List B → List B
  | _, [], b => b
  | _, x :: a, [] => x :: a
  | pre, x :: a, y :: b =>
    if pick pre then x :: mergeTapes pick (pre ++ [x]) a (y :: b)
    else y :: mergeTapes pick (pre ++ [y]) (x :: a) b
termination_by _ a b => a.length + b.length

/-- With the first tape used up, the merge is the second tape. A base case of the
`mergeTapes_cons_*` equations and of `mergeTapes_tapeLaw`. -/
theorem mergeTapes_nil_left (pick : List B → Bool) (pre b : List B) :
    mergeTapes pick pre [] b = b := by
  rw [mergeTapes]

/-- With the second tape used up, the merge is the first tape; see `mergeTapes_nil_left`. -/
theorem mergeTapes_nil_right (pick : List B → Bool) (pre a : List B) :
    mergeTapes pick pre a [] = a := by
  cases a <;> rw [mergeTapes]

/-- If the rule takes the first tape, the merged tape starts with its first block. -/
theorem mergeTapes_cons_left {pick : List B → Bool} {pre : List B} (h : pick pre = true)
    (x : B) (a b : List B) :
    mergeTapes pick pre (x :: a) b = x :: mergeTapes pick (pre ++ [x]) a b := by
  cases b with
  | nil => rw [mergeTapes, mergeTapes_nil_right]
  | cons y b =>
    rw [mergeTapes]
    simp only [h, ↓reduceIte]

/-- If the rule takes the second tape, the merged tape starts with its first block. -/
theorem mergeTapes_cons_right {pick : List B → Bool} {pre : List B} (h : pick pre = false)
    (a : List B) (y : B) (b : List B) :
    mergeTapes pick pre a (y :: b) = y :: mergeTapes pick (pre ++ [y]) a b := by
  cases a with
  | nil => rw [mergeTapes, mergeTapes_nil_left]
  | cons x a =>
    rw [mergeTapes]
    simp only [h, Bool.false_eq_true, ↓reduceIte]

variable [Fintype B] [Nonempty B]

variable (B) in
/-- A uniform tape of `n` blocks, as a list. -/
noncomputable def tapeLaw (n : ℕ) : PMF (List B) := (uniform (Fin n → B)).map List.ofFn

/-- The uniform tape of no blocks is the empty list, surely. The base case of the induction in
`mergeTapes_tapeLaw`. -/
theorem tapeLaw_zero : tapeLaw B 0 = PMF.pure [] := by
  have h : (List.ofFn : (Fin 0 → B) → List B) = fun _ => [] := funext fun f => List.ofFn_zero
  rw [tapeLaw, h]
  exact PMF.map_const _ _

/-- A uniform tape of `n + 1` blocks is a uniform block and then a uniform tape of `n`. -/
theorem tapeLaw_succ (n : ℕ) :
    tapeLaw B (n + 1) = (uniform B).bind fun x => (tapeLaw B n).map (x :: ·) := by
  rw [tapeLaw, uniform_fin_succ, PMF.map_bind]
  refine congrArg _ (funext fun x => ?_)
  rw [tapeLaw, PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun f => ?_)
  simp only [Function.comp_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]

/-- **Two independent uniform tapes merged by a rule are one uniform tape.** For every rule
`pick` that reads the merged blocks so far, the tape merged from independent uniform tapes of
`n` and `K` blocks is a uniform tape of `n + K` blocks. Read backwards: a uniform tape split
by stopping times is two independent uniform tapes. -/
theorem mergeTapes_tapeLaw (pick : List B → Bool) : ∀ (m n K : ℕ) (pre : List B), n + K = m →
    ((tapeLaw B n).bind fun a => (tapeLaw B K).map fun b => mergeTapes pick pre a b) =
      tapeLaw B (n + K)
  | m, 0, K, pre, _ => by
    rw [tapeLaw_zero, PMF.pure_bind, Nat.zero_add]
    simp only [mergeTapes_nil_left]
    exact PMF.map_id _
  | m, n + 1, 0, pre, _ => by
    rw [tapeLaw_zero]
    simp only [PMF.pure_map, mergeTapes_nil_right, PMF.bind_pure, Nat.add_zero]
  | 0, n + 1, K + 1, pre, h => by omega
  | m + 1, n + 1, K + 1, pre, h => by
    by_cases hp : pick pre = true
    · -- The rule takes the first block of the first tape.
      have ih := fun x : B => mergeTapes_tapeLaw pick m n (K + 1) (pre ++ [x]) (by omega)
      rw [tapeLaw_succ n, PMF.bind_bind]
      simp only [PMF.bind_map, Function.comp_def, mergeTapes_cons_left hp]
      have e : n + 1 + (K + 1) = n + (K + 1) + 1 := by omega
      rw [e, tapeLaw_succ (n + (K + 1))]
      refine congrArg _ (funext fun x => ?_)
      rw [← ih x, PMF.map_bind]
      simp only [PMF.map_comp, Function.comp_def]
    · -- The rule takes the first block of the second tape.
      rw [Bool.not_eq_true] at hp
      have ih := fun y : B => mergeTapes_tapeLaw pick m (n + 1) K (pre ++ [y]) (by omega)
      rw [tapeLaw_succ K]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, mergeTapes_cons_right hp]
      rw [PMF.bind_comm]
      have e : n + 1 + (K + 1) = n + 1 + K + 1 := by omega
      rw [e, tapeLaw_succ (n + 1 + K)]
      refine congrArg _ (funext fun y => ?_)
      rw [← ih y, PMF.map_bind]
      simp only [PMF.map_comp, Function.comp_def]

/-- `mergeTapes_tapeLaw` for a function of the tape, on tuples. -/
theorem map_mergeTapes_uniform {γ : Type*} (pick : List B → Bool) (n K : ℕ)
    (f : List B → γ) :
    (uniform (Fin (n + K) → B)).map (fun T => f (List.ofFn T)) =
      (uniform (Fin n → B)).bind fun t => (uniform (Fin K → B)).map fun u =>
        f (mergeTapes pick [] (List.ofFn t) (List.ofFn u)) := by
  have h := congrArg (PMF.map f) (mergeTapes_tapeLaw pick (n + K) n K [] rfl)
  simp only [tapeLaw, PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def] at h
  exact h.symm

/-- `mergeTapes_tapeLaw` under a continuation, on tuples. -/
theorem bind_mergeTapes_uniform {γ : Type*} (pick : List B → Bool) (n K : ℕ)
    (f : List B → PMF γ) :
    (uniform (Fin (n + K) → B)).bind (fun T => f (List.ofFn T)) =
      (uniform (Fin n → B)).bind fun t => (uniform (Fin K → B)).bind fun u =>
        f (mergeTapes pick [] (List.ofFn t) (List.ofFn u)) := by
  have h := congrArg (PMF.bind · f) (mergeTapes_tapeLaw pick (n + K) n K [] rfl)
  simp only [tapeLaw, PMF.bind_bind, PMF.bind_map, Function.comp_def] at h
  exact h.symm

/-- Three independent uniform tapes are a uniform triple. -/
theorem openTapes_eq_uniform (N₁ N₂ N₃ : ℕ) :
    openTapes B N₁ N₂ N₃ = uniform (Tapes₃ B N₁ N₂ N₃) := by
  rw [openTapes, uniform_prod (α := Fin N₁ → B)]
  refine congrArg _ (funext fun b₁ => ?_)
  rw [uniform_prod, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]

/-- Five draws of which the second and the fourth are moved behind the fifth. -/
theorem bind_interleave {α₁ α₂ α₃ β₁ β₂ γ : Type*} (p₁ : PMF α₁) (q₁ : PMF β₁) (p₂ : PMF α₂)
    (q₂ : PMF β₂) (p₃ : PMF α₃) (G : α₁ → β₁ → α₂ → β₂ → α₃ → PMF γ) :
    (p₁.bind fun t₁ => q₁.bind fun u₁ => p₂.bind fun t₂ => q₂.bind fun u₂ => p₃.bind fun t₃ =>
        G t₁ u₁ t₂ u₂ t₃) =
      p₁.bind fun t₁ => p₂.bind fun t₂ => p₃.bind fun t₃ => q₁.bind fun u₁ => q₂.bind fun u₂ =>
        G t₁ u₁ t₂ u₂ t₃ := by
  refine congrArg _ (funext fun t₁ => ?_)
  calc (q₁.bind fun u₁ => p₂.bind fun t₂ => q₂.bind fun u₂ => p₃.bind fun t₃ =>
          G t₁ u₁ t₂ u₂ t₃)
      = q₁.bind fun u₁ => p₂.bind fun t₂ => p₃.bind fun t₃ => q₂.bind fun u₂ =>
          G t₁ u₁ t₂ u₂ t₃ :=
        congrArg _ (funext fun u₁ => congrArg _ (funext fun t₂ => PMF.bind_comm _ _ _))
    _ = p₂.bind fun t₂ => q₁.bind fun u₁ => p₃.bind fun t₃ => q₂.bind fun u₂ =>
          G t₁ u₁ t₂ u₂ t₃ := PMF.bind_comm _ _ _
    _ = _ := congrArg _ (funext fun t₂ => PMF.bind_comm _ _ _)

/-- **Three uniform tapes, each split in two by a rule.** A function of three independent
uniform tapes of `n₁ + K₁`, `n₂ + K₂` and `n₃ + K₃` blocks has the law of the function of the
tapes merged from three uniform tapes of `n₁`, `n₂`, `n₃` blocks and three independent uniform
tapes of `K₁`, `K₂`, `K₃` blocks, for any rules. -/
theorem openTapes_merge_map {γ : Type*} (pick₁ pick₂ pick₃ : List B → Bool)
    (n₁ n₂ n₃ K₁ K₂ K₃ : ℕ) (f : List B → List B → List B → γ) :
    (openTapes B (n₁ + K₁) (n₂ + K₂) (n₃ + K₃)).map
        (fun b => f (List.ofFn b.1) (List.ofFn b.2.1) (List.ofFn b.2.2)) =
      (openTapes B n₁ n₂ n₃).bind fun t => (openTapes B K₁ K₂ K₃).map fun u =>
        f (mergeTapes pick₁ [] (List.ofFn t.1) (List.ofFn u.1))
          (mergeTapes pick₂ [] (List.ofFn t.2.1) (List.ofFn u.2.1))
          (mergeTapes pick₃ [] (List.ofFn t.2.2) (List.ofFn u.2.2)) := by
  simp only [openTapes, PMF.map_bind, PMF.map_comp, PMF.bind_bind, PMF.bind_map,
    Function.comp_def]
  have e₃ (l₁ l₂ : List B) := map_mergeTapes_uniform pick₃ n₃ K₃ (f l₁ l₂)
  have e₂ (l₁ : List B) := bind_mergeTapes_uniform pick₂ n₂ K₂ fun l₂ =>
    (uniform (Fin n₃ → B)).bind fun t => (uniform (Fin K₃ → B)).map fun u =>
      f l₁ l₂ (mergeTapes pick₃ [] (List.ofFn t) (List.ofFn u))
  have e₁ := bind_mergeTapes_uniform pick₁ n₁ K₁ fun l₁ =>
    (uniform (Fin n₂ → B)).bind fun t₂ => (uniform (Fin K₂ → B)).bind fun u₂ =>
      (uniform (Fin n₃ → B)).bind fun t => (uniform (Fin K₃ → B)).map fun u =>
        f l₁ (mergeTapes pick₂ [] (List.ofFn t₂) (List.ofFn u₂))
          (mergeTapes pick₃ [] (List.ofFn t) (List.ofFn u))
  calc ((uniform (Fin (n₁ + K₁) → B)).bind fun b₁ => (uniform (Fin (n₂ + K₂) → B)).bind fun b₂ =>
          (uniform (Fin (n₃ + K₃) → B)).map fun b₃ =>
            f (List.ofFn b₁) (List.ofFn b₂) (List.ofFn b₃))
      = (uniform (Fin (n₁ + K₁) → B)).bind fun b₁ => (uniform (Fin (n₂ + K₂) → B)).bind fun b₂ =>
          (uniform (Fin n₃ → B)).bind fun t => (uniform (Fin K₃ → B)).map fun u =>
            f (List.ofFn b₁) (List.ofFn b₂) (mergeTapes pick₃ [] (List.ofFn t) (List.ofFn u)) :=
        congrArg _ (funext fun b₁ => congrArg _ (funext fun b₂ => e₃ _ _))
    _ = (uniform (Fin (n₁ + K₁) → B)).bind fun b₁ => (uniform (Fin n₂ → B)).bind fun t₂ =>
          (uniform (Fin K₂ → B)).bind fun u₂ => (uniform (Fin n₃ → B)).bind fun t =>
            (uniform (Fin K₃ → B)).map fun u =>
              f (List.ofFn b₁) (mergeTapes pick₂ [] (List.ofFn t₂) (List.ofFn u₂))
                (mergeTapes pick₃ [] (List.ofFn t) (List.ofFn u)) :=
        congrArg _ (funext fun b₁ => e₂ _)
    _ = _ := e₁
    _ = _ := bind_interleave _ _ _ _ _ _

end Merge

/-! ## The blocks of the `coin` rounds -/

section Coins

variable {B : Type}

/-- The next block of the stage is a block of the game: the schedule has not stopped and is at
the last block of a `coin` step, after its lead blocks. -/
def coinDue (s : WState B) : Bool :=
  !s.stopped && match s.todo, s.search with
    | .coin lead :: _, none => decide (lead = 0)
    | .coin lead :: _, some (_, k) => decide (lead ≤ k + 1)
    | _, _ => false

/-- The next round is the first round of a `coin` step: the gate of the step. The stop rule of
the game is read here and the prover sends its message here, before the lead blocks. -/
def gateDue (s : WState B) : Bool :=
  !s.stopped && s.search.isNone && match s.todo with
    | .coin _ :: _ => true
    | _ => false

/-- The stage is inside a `coin` step: it has read lead blocks of the step and not yet its
block. -/
def inCoin (s : WState B) : Bool :=
  !s.stopped && s.search.isSome && match s.todo with
    | .coin _ :: _ => true
    | _ => false

/-- A block of the game is due only while the schedule has not stopped. -/
theorem stopped_of_coinDue {s : WState B} (h : coinDue s = true) : s.stopped = false := by
  rw [coinDue, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1

/-- A gate is due only while the schedule has not stopped. -/
theorem stopped_of_gateDue {s : WState B} (h : gateDue s = true) : s.stopped = false := by
  rw [gateDue, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1

/-- At a gate no search is open: the gate is the first round of its step. -/
theorem search_of_gateDue {s : WState B} (h : gateDue s = true) : s.search = none := by
  rw [gateDue, Bool.and_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact h.1.2

/-- Inside a `coin` step a search is open: the stage is reading the lead blocks of the step. With
`search_of_gateDue` it separates the gate of a step from its inside. -/
theorem search_of_inCoin {s : WState B} (h : inCoin s = true) : s.search.isSome = true := by
  rw [inCoin, Bool.and_eq_true, Bool.and_eq_true] at h
  exact h.1.2

/-- A block of the game is read at the gate of a step without lead blocks, or inside a `coin`
step. -/
theorem gateDue_or_inCoin_of_coinDue {s : WState B} (h : coinDue s = true) :
    gateDue s = true ∨ inCoin s = true := by
  rcases s with ⟨todo, search, dead, len⟩
  have hst := stopped_of_coinDue h
  rcases todo with _ | ⟨st, rest⟩
  · simp [WState.stopped] at hst
  · rcases st with lead | ⟨lead, ok, cap⟩
    · rcases search with _ | ⟨p, k⟩
      · exact Or.inl (by simp [gateDue, hst])
      · exact Or.inr (by simp [inCoin, hst])
    · simp [coinDue] at h

/-- After one block the stage is inside a `coin` step only if the block was a lead block of
that step: no block of the game was read, and the stage was at the gate of the step or inside
it. -/
theorem inCoin_step {s : WState B} {b : B} (h : inCoin (s.step b) = true) :
    coinDue s = false ∧ (gateDue s = true ∨ inCoin s = true) := by
  rcases s with ⟨todo, search, dead, len⟩
  by_cases hst : (WState.mk todo search dead len).stopped = true
  · rw [inCoin, WState.stopped_step hst] at h
    simp at h
  rw [Bool.not_eq_true] at hst
  rcases todo with _ | ⟨st, rest⟩
  · simp [WState.stopped] at hst
  rcases st with lead | ⟨lead, ok, cap⟩
  · rcases search with _ | ⟨p, k⟩
    · by_cases hl : lead = 0
      · subst hl
        simp [inCoin, WState.step, hst] at h
      · exact ⟨by simp [coinDue, hl], Or.inl (by simp [gateDue, hst])⟩
    · by_cases hk : k + 1 < lead
      · exact ⟨by simp [coinDue]; omega, Or.inr (by simp [inCoin, hst])⟩
      · simp [inCoin, WState.step, hst, hk] at h
  · rcases search with _ | ⟨p, k⟩
    · by_cases hc : cap = 0
      · subst hc
        simp [inCoin, WState.step, hst] at h
      · simp [inCoin, WState.step, hst, hc] at h
    · simp only [inCoin, WState.step, hst, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h <;> simp at h

/-- The block of a `coin` step ends the step. -/
theorem inCoin_step_of_coinDue {s : WState B} (h : coinDue s = true) (b : B) :
    inCoin (s.step b) = false := by
  by_contra hc
  rw [Bool.not_eq_false] at hc
  rw [(inCoin_step hc).1] at h
  cases h

/-- The blocks of the `coin` rounds among the blocks `bs`, for a stage in the state `s`. -/
def coinsFrom (s : WState B) : List B → List B
  | [] => []
  | b :: bs => (if coinDue s then [b] else []) ++ coinsFrom (s.step b) bs

/-- The blocks of the `coin` rounds among the blocks `bs` of a stage with the schedule
`steps`. -/
def coinsOf (steps : List (WStep B)) (bs : List B) : List B :=
  coinsFrom ⟨steps, none, false, 0⟩ bs

/-- The blocks of the `coin` rounds of a concatenation: those of the first part, then those of
the second read from the state the first part leaves. -/
theorem coinsFrom_append (s : WState B) (bs t : List B) :
    coinsFrom s (bs ++ t) = coinsFrom s bs ++ coinsFrom (bs.foldl WState.step s) t := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append, coinsFrom, ih, List.foldl_cons, List.append_assoc]

/-- `coinsFrom_append` from the start of a stage: the second part is read from the state
`wrun steps bs`. Gives `coinsOf_snoc` and `coinsOf_take_prefix`. -/
theorem coinsOf_append (steps : List (WStep B)) (bs t : List B) :
    coinsOf steps (bs ++ t) = coinsOf steps bs ++ coinsFrom (wrun steps bs) t :=
  coinsFrom_append _ bs t

/-- One more block: it is a block of a `coin` round if one is due. -/
theorem coinsOf_snoc (steps : List (WStep B)) (bs : List B) (b : B) :
    coinsOf steps (bs ++ [b]) =
      coinsOf steps bs ++ if coinDue (wrun steps bs) then [b] else [] := by
  rw [coinsOf_append]
  simp [coinsFrom]

/-- No blocks read, no blocks of `coin` rounds. Stated to rewrite with in the base cases of the
weave lemmas. -/
theorem coinsOf_nil (steps : List (WStep B)) : coinsOf steps [] = [] := rfl

/-- The blocks of the `coin` rounds of the first blocks are first blocks of those of all. -/
theorem coinsOf_take_prefix (steps : List (WStep B)) (bs : List B) (i : ℕ) :
    coinsOf steps (bs.take i) <+: coinsOf steps bs := by
  conv_rhs => rw [← List.take_append_drop i bs, coinsOf_append]
  exact List.prefix_append _ _

/-- The state after one more block. -/
theorem wrun_snoc (steps : List (WStep B)) (bs : List B) (b : B) :
    wrun steps (bs ++ [b]) = (wrun steps bs).step b := by
  simp [wrun, List.foldl_append]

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

/-- The steps left of a run are the last steps of its schedule. -/
theorem wrun_todo_suffix (steps : List (WStep B)) (bs : List B) :
    (wrun steps bs).todo <:+ steps := by
  induction bs using List.reverseRecOn with
  | nil => exact List.suffix_refl _
  | append_singleton bs b ih =>
    rw [wrun_snoc]
    exact ((wrun steps bs).todo_step_suffix b).trans ih

/-- **A `coin` step that was begun and not left has not given its block.** If the stage was at
a gate after the blocks `bs` and no block of the game was read in the blocks `t` after them,
then `t` is empty and the stage is at the gate, or the stage is inside the step. -/
theorem inCoin_of_gateDue {steps : List (WStep B)} {bs : List B}
    (hg : gateDue (wrun steps bs) = true) : ∀ t : List B,
      coinsOf steps (bs ++ t) = coinsOf steps bs → t ≠ [] → inCoin (wrun steps (bs ++ t)) = true
  := by
  intro t
  induction t using List.reverseRecOn with
  | nil => exact fun _ h => absurd rfl h
  | append_singleton t b ih =>
    intro hco _
    rw [← List.append_assoc, coinsOf_snoc] at hco
    have hpre := coinsOf_take_prefix steps (bs ++ t) bs.length
    rw [List.take_left' rfl] at hpre
    -- No block of the game among `t`, and none at `b`.
    have hlen : (coinsOf steps (bs ++ t)).length ≤ (coinsOf steps bs).length := by
      have := congrArg List.length hco
      rw [List.length_append] at this
      omega
    have ht : coinsOf steps (bs ++ t) = coinsOf steps bs :=
      (List.IsPrefix.eq_of_length_le hpre hlen).symm
    have hb : coinDue (wrun steps (bs ++ t)) = false := by
      by_contra hc
      rw [Bool.not_eq_false] at hc
      rw [ht, hc] at hco
      simpa using congrArg List.length hco
    rw [← List.append_assoc, wrun_snoc]
    by_cases hte : t = []
    · subst hte
      rw [List.append_nil] at hb ⊢
      -- At the gate with a lead block due: the block opens the step.
      have hs := stopped_of_gateDue hg
      have hn := search_of_gateDue hg
      rcases hw : wrun steps bs with ⟨todo, search, dead, len⟩
      rw [hw] at hg hb hs hn
      cases hn
      rcases todo with _ | ⟨st, rest⟩
      · simp [gateDue] at hg
      · rcases st with lead | ⟨lead, ok, cap⟩
        · have hl : lead ≠ 0 := by
            rintro rfl
            simp [coinDue, hs] at hb
          simp only [WState.step, hs, Bool.false_eq_true, ↓reduceIte, hl]
          simp [inCoin, WState.stopped]
        · simp [gateDue] at hg
    · have hin := ih ht hte
      -- Inside the step with a lead block due: the stage stays inside.
      have hsome := search_of_inCoin hin
      rcases hw : wrun steps (bs ++ t) with ⟨todo, search, dead, len⟩
      rw [hw] at hin hb hsome
      have hs : (WState.mk todo search dead len).stopped = false := by
        simpa [inCoin] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hin).1).1
      rcases search with _ | ⟨p, k⟩
      · simp at hsome
      · rcases todo with _ | ⟨st, rest⟩
        · simp [inCoin] at hin
        · rcases st with lead | ⟨lead, ok, cap⟩
          · have hk : k + 1 < lead := by
              by_contra hk
              simp [coinDue, hs] at hb
              omega
            simp only [WState.step, hs, Bool.false_eq_true, ↓reduceIte, hk]
            simp [inCoin, WState.stopped]
          · simp [inCoin] at hin

end Coins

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

/-! ## The consumed blocks of a stage, for any due rounds -/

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

/-! ## The gate of a `coin` step as due rounds -/

section Gate

variable {B : Type}

/-- The gates of the `coin` steps, as due rounds: where the stages of the statements named
without `At` send and read their stop rule. -/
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

end Gate

/-! ## The consumed blocks of a stage with searches -/

section Weave

variable {B : Type}

/-- The blocks that a stage consumes after the blocks `pre`, from the blocks `c` for its `coin`
rounds and the tape `u` for its searches and its lead blocks. It ends when the schedule
stopped; before a block of the game, and at the gate of a `coin` step, when `c` is used up;
and before any other block when `u` is used up. -/
def weaveFrom (steps : List (WStep B)) : List B → List B → List B → List B
  | _, [], [] => []
  | pre, x :: c, [] =>
    if coinDue (wrun steps pre) then x :: weaveFrom steps (pre ++ [x]) c [] else []
  | pre, [], y :: u =>
    if coinDue (wrun steps pre) || gateDue (wrun steps pre) then []
    else if (wrun steps pre).stopped then [] else y :: weaveFrom steps (pre ++ [y]) [] u
  | pre, x :: c, y :: u =>
    if coinDue (wrun steps pre) then x :: weaveFrom steps (pre ++ [x]) c (y :: u)
    else if (wrun steps pre).stopped then []
    else y :: weaveFrom steps (pre ++ [y]) (x :: c) u
termination_by _ c u => c.length + u.length

/-- The blocks that a stage with the schedule `steps` consumes, from the blocks `c` of its
`coin` rounds and the tape `u` of its searches and lead blocks. -/
def weave (steps : List (WStep B)) (c u : List B) : List B := weaveFrom steps [] c u

variable {steps : List (WStep B)}

/-- Before a block of the game the stage takes the next block of `c`. -/
theorem weaveFrom_coin {pre : List B} (h : coinDue (wrun steps pre) = true) (x : B)
    (c u : List B) :
    weaveFrom steps pre (x :: c) u = x :: weaveFrom steps (pre ++ [x]) c u := by
  cases u <;> (rw [weaveFrom]; simp only [h, ↓reduceIte])

/-- Before a block of the game with `c` used up the stage ends. -/
theorem weaveFrom_coin_nil {pre : List B} (h : coinDue (wrun steps pre) = true) (u : List B) :
    weaveFrom steps pre [] u = [] := by
  cases u with
  | nil => rw [weaveFrom]
  | cons y u =>
    rw [weaveFrom]
    simp only [h, Bool.true_or, ↓reduceIte]

/-- At the gate of a `coin` step with `c` used up the stage ends. -/
theorem weaveFrom_gate_nil {pre : List B} (h : gateDue (wrun steps pre) = true) (u : List B) :
    weaveFrom steps pre [] u = [] := by
  cases u with
  | nil => rw [weaveFrom]
  | cons y u =>
    rw [weaveFrom]
    simp only [h, Bool.or_true, ↓reduceIte]

/-- A stage whose schedule stopped consumes nothing more. -/
theorem weaveFrom_stopped {pre : List B} (h : (wrun steps pre).stopped = true) (c u : List B) :
    weaveFrom steps pre c u = [] := by
  have hc : ¬coinDue (wrun steps pre) = true := fun hc => by
    rw [stopped_of_coinDue hc] at h
    cases h
  cases c <;> cases u <;> rw [weaveFrom] <;> simp [hc, h]

/-- In a search, and at a lead block that is not at a gate, the stage takes the next block of
`u`. -/
theorem weaveFrom_search {pre : List B} (h : coinDue (wrun steps pre) = false)
    (hg : gateDue (wrun steps pre) = false) (hs : (wrun steps pre).stopped = false)
    (c : List B) (y : B) (u : List B) :
    weaveFrom steps pre c (y :: u) = y :: weaveFrom steps (pre ++ [y]) c u := by
  cases c <;> (rw [weaveFrom]; simp [h, hg, hs])

/-- At a lead block, with a block of `c` left, the stage takes the next block of `u`. -/
theorem weaveFrom_lead {pre : List B} (h : coinDue (wrun steps pre) = false)
    (hs : (wrun steps pre).stopped = false) (x : B) (c : List B) (y : B) (u : List B) :
    weaveFrom steps pre (x :: c) (y :: u) = y :: weaveFrom steps (pre ++ [y]) (x :: c) u := by
  rw [weaveFrom]
  simp [h, hs]

/-- Before a block that is not of the game, with `u` used up, the stage ends. -/
theorem weaveFrom_search_nil {pre : List B} (h : coinDue (wrun steps pre) = false)
    (c : List B) : weaveFrom steps pre c [] = [] := by
  cases c with
  | nil => rw [weaveFrom]
  | cons x c =>
    rw [weaveFrom]
    simp [h]

/-- At the gates, `weaveFromAt` is `weaveFrom`. -/
theorem weaveFromAt_gateAt (steps : List (WStep B)) (pre c u : List B) :
    weaveFromAt (gateAt steps) steps pre c u = weaveFrom steps pre c u := by
  have key : ∀ (m : ℕ) (pre c u : List B), c.length + u.length = m →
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
  exact key _ pre c u rfl

/-- At the gates, `weaveAt` is `weave`. -/
theorem weaveAt_gateAt (steps : List (WStep B)) (c u : List B) :
    weaveAt (gateAt steps) steps c u = weave steps c u :=
  weaveFromAt_gateAt steps [] c u

/-- **What the consumed blocks are.** The stage consumed first blocks `c₁` of `c` and first
blocks `u₁` of `u`. The blocks of its `coin` rounds are `c₁`. If it ended at the gate of a
`coin` step, and that step has no lead block or `u` is not used up, then `c` is used up. -/
theorem coinsOf_weaveFrom : ∀ (m : ℕ) (pre c u : List B), c.length + u.length = m →
    ∃ c₁ c₂ u₁ u₂, c = c₁ ++ c₂ ∧ u = u₁ ++ u₂ ∧
      (weaveFrom steps pre c u).length = c₁.length + u₁.length ∧
      coinsOf steps (pre ++ weaveFrom steps pre c u) = coinsOf steps pre ++ c₁ ∧
      (gateDue (wrun steps (pre ++ weaveFrom steps pre c u)) = true →
        coinDue (wrun steps (pre ++ weaveFrom steps pre c u)) = true ∨ u₂ ≠ [] → c₂ = []) := by
  intro m pre c u h
  have h' := coinsOf_weaveFromAt (gateAt_laws steps) m pre c u h
  simp only [weaveFromAt_gateAt] at h'
  exact h'

/-- The stage ended in order: no search is at its cap and no step is open, and the stage is at
the gate of a `coin` step or its schedule is complete after `n` blocks of `coin` rounds. At
the gate of a step with lead blocks the stage has read fewer than `K` blocks that are not of
the game: a stage that ran out of such blocks there has not ended in order. -/
def stageOk (steps : List (WStep B)) (n K : ℕ) (bs : List B) : Bool :=
  !(wrun steps bs).dead && (wrun steps bs).search.isNone &&
    ((gateDue (wrun steps bs) &&
        (coinDue (wrun steps bs) || decide (bs.length < K + (coinsOf steps bs).length))) ||
      ((wrun steps bs).todo.isEmpty && decide ((coinsOf steps bs).length = n)))

/-- A stage that ended in order is not dead: no search is at its cap. `forget_openViewOf_weave`
and `ShadowFreeWork` read this off `stageOk`. -/
theorem dead_of_stageOk {n K : ℕ} {bs : List B} (h : stageOk steps n K bs = true) :
    (wrun steps bs).dead = false := by
  simp only [stageOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1

/-- A stage that ended in order has no open search. The first step of `inCoin_of_stageOk`. -/
theorem search_of_stageOk {n K : ℕ} {bs : List B} (h : stageOk steps n K bs = true) :
    (wrun steps bs).search = none := by
  simp only [stageOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact h.1.2

/-- A stage that ended in order is not inside a `coin` step. -/
theorem inCoin_of_stageOk {n K : ℕ} {bs : List B} (h : stageOk steps n K bs = true) :
    inCoin (wrun steps bs) = false := by
  simp [inCoin, search_of_stageOk h]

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

/-- **A stage that ended in order read all of `c`.** If `stageOk` holds of the blocks that a
stage consumed from at most `n` blocks `c` for its `coin` rounds and a tape `u` of at least
`K` blocks, the blocks of its `coin` rounds are `c`. -/
theorem coinsOf_weave_of_stageOk {n K : ℕ} {c u : List B} (hc : c.length ≤ n)
    (hu : K ≤ u.length) (h : stageOk steps n K (weave steps c u) = true) :
    coinsOf steps (weave steps c u) = c := by
  rw [← stageOkAt_gateAt, ← weaveAt_gateAt] at h
  rw [← weaveAt_gateAt]
  exact coinsOf_weaveAt_of_stageOk (gateAt_laws steps) hc hu h

end Weave

/-! ## The stop rule of a stage with searches -/

section Stop

variable {B : Type}

/-- The stop rule of a stage with searches, for `n` blocks of `coin` rounds at most, `K` other
blocks at most, and the stop rule `stop₀` of the `coin` rounds. At the gate of a `coin` step
the stage stops if `stop₀` holds of the blocks of the `coin` rounds or `n` of them were read.
Before a block that is not of the game it stops if the schedule stopped or `K` such blocks
were read. It stops after `n + K` blocks. -/
def stopWith (steps : List (WStep B)) (n K : ℕ) (stop₀ : List B → Bool) (bs : List B) : Bool :=
  (if coinDue (wrun steps bs) then decide (n ≤ (coinsOf steps bs).length)
    else (wrun steps bs).stopped || decide (K + (coinsOf steps bs).length ≤ bs.length)) ||
    (gateDue (wrun steps bs) &&
      (stop₀ (coinsOf steps bs) || decide (n ≤ (coinsOf steps bs).length))) ||
    decide (n + K ≤ bs.length)

/-- The rule that takes the tape of the `coin` rounds when a `coin` round is due. -/
def coinPick (steps : List (WStep B)) (bs : List B) : Bool := coinDue (wrun steps bs)

/-- A rule that holds of the blocks so far lets no round run. -/
theorem haltLen_of_halt {halt : List B → Bool} {bs : List B} (h : halt bs = true)
    (tail : List B) : haltLen halt bs tail = 0 := by
  cases tail with
  | nil => rfl
  | cons b tail =>
    rw [haltLen]
    simp only [h, ↓reduceIte]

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

/-- At the gates, `stopWithAt` is `stopWith`. -/
theorem stopWithAt_gateAt (steps : List (WStep B)) (n K : ℕ) (stop₀ : List B → Bool) :
    stopWithAt (gateAt steps) steps n K stop₀ = stopWith steps n K stop₀ :=
  rfl

/-- A round runs only where the schedule has not stopped, and before `n + K` blocks. -/
theorem stopWith_running {steps : List (WStep B)} {n K : ℕ} {stop₀ : List B → Bool}
    {bs : List B} (h : stopWith steps n K stop₀ bs = false) :
    (wrun steps bs).stopped = false ∧ bs.length < n + K :=
  stopWithAt_running (due := gateAt steps) h

/-- The consumed blocks of a merged tape, after the blocks `pre`: `weaveFrom` of what `stop₀`
consumes of the first tape, and of the second. `t` and `u` are what is left of tapes of `n`
and `K` blocks. Inside a `coin` step the stop rule `stop₀` did not hold at the gate of the
step and a block of the first tape is left. -/
theorem take_haltLen_merge (steps : List (WStep B)) (n K : ℕ) (stop₀ : List B → Bool) :
    ∀ (m : ℕ) (pre t u : List B), t.length + u.length = m →
      (coinsOf steps pre).length + t.length = n →
      pre.length + u.length = K + (coinsOf steps pre).length →
      (inCoin (wrun steps pre) = true → stop₀ (coinsOf steps pre) = false ∧ t ≠ []) →
      (mergeTapes (coinPick steps) pre t u).take
          (haltLen (stopWith steps n K stop₀) pre (mergeTapes (coinPick steps) pre t u)) =
        weaveFrom steps pre (t.take (haltLen stop₀ (coinsOf steps pre) t)) u := by
  intro m pre t u h hn hK hin
  have h' := take_haltLen_mergeAt (gateAt_laws steps) n K stop₀ m pre t u h hn hK
    (by rw [pendOf_gateAt]; exact hin)
  rwa [stopWithAt_gateAt, weaveFromAt_gateAt] at h'

/-- **The consumed blocks of a merged tape.** The blocks that a stage with the stop rule
`stopWith` consumes from the tape merged from `t`, of `n` blocks, and `u`, of `K` blocks, are
`weave` of the blocks that `stop₀` consumes from `t`, and of `u`. -/
theorem cutTape_merge_eq_weave (steps : List (WStep B)) {n K : ℕ} (stop₀ : List B → Bool)
    (t : Fin n → B) (u : Fin K → B) :
    cutTape (stopWith steps n K stop₀)
        (mergeTapes (coinPick steps) [] (List.ofFn t) (List.ofFn u)) =
      weave steps (cutTape stop₀ (List.ofFn t)) (List.ofFn u) :=
  take_haltLen_merge steps n K stop₀ _ [] (List.ofFn t) (List.ofFn u) rfl (by simp [coinsOf_nil])
    (by simp [coinsOf_nil]) (fun h => by simp [inCoin, wrun] at h)

end Stop

end PQZcash.Hinoki.ZK
