module

public import PQZcash.Hinoki.ZK.FiatShamirWork
public import PQZcash.Hinoki.ZK.Work

@[expose] public section

/-!
# Schedules with proofs of work, and the seeds of their searches

A stage of the hashed transcript with proofs of work has a schedule, a list of steps (`WStep`): a
`coin` samples, and `work ok cap` is a search for a nonce that asks until an answer passes `ok` or
`cap` answers failed. A step first reads `lead` blocks that are not blocks of the game: the
digest and the root of a squeeze. `wrun` is the state of the schedule after some blocks.

* `overflowBound` and `WState.expect_pot_step_le`: what one more block does to the expected
  probability that a search reaches its cap.
* `SeedsFresh` and `seedsFresh_prob_le`: the seeds of the searches are derived from uniform blocks.
  They are distinct and outside a fixed set, up to a term that counts every block as a possible
  seed.
* `chainInputs_clean`: if the seeds are fresh in this sense, the inputs of a chain are distinct, and
  every input in the fixed set holds the root.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

/-! ## Seeds that are new -/

section Seeds

variable {B D : Type}

/-- Every block of the list has a seed that does not `hit`, is not in `acc`, and is not the seed
of an earlier block. -/
def SeedsFresh (dg : B → D) (hit : D → Prop) : List D → List B → Prop
  | _, [] => True
  | acc, b :: l => ¬hit (dg b) ∧ dg b ∉ acc ∧ SeedsFresh dg hit (dg b :: acc) l

/-- What `SeedsFresh` gives: the seeds are distinct, and none hits or is in `acc`. -/
theorem SeedsFresh.spec {dg : B → D} {hit : D → Prop} :
    ∀ {l : List B} {acc : List D}, SeedsFresh dg hit acc l →
      (l.map dg).Nodup ∧ ∀ b ∈ l, ¬hit (dg b) ∧ dg b ∉ acc
  | [], _, _ => ⟨List.nodup_nil, fun _ hb => absurd hb List.not_mem_nil⟩
  | b :: l, acc, h => by
    obtain ⟨h₁, h₂, h₃⟩ := h
    obtain ⟨hnd, hall⟩ := SeedsFresh.spec h₃
    refine ⟨?_, fun x hx => ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, hnd⟩
      obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hmem
      exact (hall x hx).2 (hxe ▸ List.mem_cons_self)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨h₁, h₂⟩
      · exact ⟨(hall x hx).1, fun hmem => (hall x hx).2 (List.mem_cons_of_mem _ hmem)⟩

variable [Fintype B] [Nonempty B]

/-- The seed of a uniform block is in a list with probability at most its length times `δ`. -/
theorem seed_mem_prob_le (dg : B → D) {δ : ℝ≥0∞}
    (hδ : ∀ d, (uniform B).toOuterMeasure {b | dg b = d} ≤ δ) (acc : List D) :
    (uniform B).toOuterMeasure {b | dg b ∈ acc} ≤ acc.length * δ := by
  induction acc with
  | nil => simp
  | cons d acc ih =>
    have hsub : {b : B | dg b ∈ d :: acc} ⊆ {b | dg b = d} ∪ {b | dg b ∈ acc} := fun b hb => by
      rcases List.mem_cons.mp hb with h | h
      · exact Or.inl h
      · exact Or.inr h
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact add_le_add ih (hδ d)

/-- The seeds of a uniform tape are new with high probability. If `dg` of a uniform block equals
a fixed seed with probability at most `δ` and hits with probability at most `η`, then
`SeedsFresh` fails for `N` uniform blocks with probability at most
`N * (η + (acc.length + N) * δ)`. -/
theorem seedsFresh_prob_le (dg : B → D) (hit : D → Prop) {δ η : ℝ≥0∞}
    (hδ : ∀ d, (uniform B).toOuterMeasure {b | dg b = d} ≤ δ)
    (hη : (uniform B).toOuterMeasure {b | hit (dg b)} ≤ η) :
    ∀ (N : ℕ) (acc : List D),
      (uniform (Fin N → B)).toOuterMeasure {b | ¬SeedsFresh dg hit acc (List.ofFn b)} ≤
        N * (η + (acc.length + N) * δ)
  | 0, acc => by
    refine le_of_eq_of_le ?_ zero_le
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro b _ hb
    exact hb (by rw [List.ofFn_zero]; trivial)
  | N + 1, acc => by
    classical
    rw [uniform_fin_succ, ← expect_indicator, expect_bind]
    simp only [expect_map]
    have hpt : ∀ (a : B) (f : Fin N → B),
        ({b | ¬SeedsFresh dg hit acc (List.ofFn b)} : Set (Fin (N + 1) → B)).indicator
          (fun _ => (1 : ℝ≥0∞)) (Fin.cons a f) ≤
        ({b | hit (dg b)} : Set B).indicator (fun _ => 1) a +
          ({b | dg b ∈ acc} : Set B).indicator (fun _ => 1) a +
          ({b | ¬SeedsFresh dg hit (dg a :: acc) (List.ofFn b)} : Set (Fin N → B)).indicator
            (fun _ => 1) f := by
      intro a f
      by_cases h₁ : hit (dg a)
      · rw [Set.indicator_of_mem (show a ∈ {b | hit (dg b)} from h₁)]
        exact (indicator_one_le_one _ _).trans (le_add_right le_self_add)
      by_cases h₂ : dg a ∈ acc
      · rw [Set.indicator_of_mem (show a ∈ {b | dg b ∈ acc} from h₂)]
        exact (indicator_one_le_one _ _).trans (le_add_right le_add_self)
      refine le_trans ?_ le_add_self
      refine indicator_one_le_indicator_one fun hmem hfr => hmem ?_
      rw [List.ofFn_succ]
      simpa only [Fin.cons_zero, Fin.cons_succ] using
        (show SeedsFresh dg hit acc (a :: List.ofFn f) from ⟨h₁, h₂, hfr⟩)
    refine (expect_mono fun a _ => expect_mono fun f _ => hpt a f).trans ?_
    simp only [expect_add, expect_const, expect_indicator]
    have hih : ∀ a : B, (uniform (Fin N → B)).toOuterMeasure
        {b | ¬SeedsFresh dg hit (dg a :: acc) (List.ofFn b)} ≤
        N * (η + (acc.length + N + 1) * δ) := fun a => by
      refine (seedsFresh_prob_le dg hit hδ hη N (dg a :: acc)).trans (le_of_eq ?_)
      rw [List.length_cons, Nat.cast_succ]
      ring
    refine (add_le_add (add_le_add hη (seed_mem_prob_le dg hδ acc))
      ((expect_mono fun a _ => hih a).trans_eq (expect_const _ _))).trans ?_
    have hle : (acc.length : ℝ≥0∞) * δ ≤ (acc.length + N + 1) * δ :=
      mul_le_mul_left (le_add_right le_self_add) _
    calc η + acc.length * δ + N * (η + (acc.length + N + 1) * δ)
        ≤ η + (acc.length + N + 1) * δ + N * (η + (acc.length + N + 1) * δ) :=
          add_le_add (add_le_add le_rfl hle) le_rfl
      _ = ((N + 1 : ℕ) : ℝ≥0∞) * (η + (acc.length + ((N + 1 : ℕ) : ℝ≥0∞)) * δ) := by
          rw [Nat.cast_succ]
          ring

end Seeds

/-! ## The inputs of one chain -/

section Chain

variable {T R : Type*} {B D Kx : Type}

/-- The inputs of a chain are the inputs of the prefixes of its blocks. -/
theorem chainInputs_eq_map (next : List B → T) : ∀ bs tail : List B,
    chainInputs next bs tail = (List.range tail.length).map fun i => next (bs ++ tail.take i)
  | _, [] => rfl
  | bs, b :: tail => by
    rw [chainInputs, chainInputs_eq_map next (bs ++ [b]) tail, List.length_cons,
      List.range_succ_eq_map, List.map_cons, List.map_map]
    simp [Function.comp_def]

/-- No round of the consumed blocks of a chain ran after the stop rule held. -/
theorem haltLen_running (halt : List B → Bool) : ∀ (bs tail : List B) (i : ℕ),
    i < haltLen halt bs tail → halt (bs ++ tail.take i) = false
  | _, [], i, h => absurd h (Nat.not_lt_zero i)
  | bs, b :: tail, i, h => by
    rw [haltLen] at h
    by_cases hh : halt bs = true
    · simp [hh] at h
    · rw [Bool.not_eq_true] at hh
      simp only [hh, Bool.false_eq_true, ↓reduceIte] at h
      cases i with
      | zero => simpa using hh
      | succ i =>
        have := haltLen_running halt (bs ++ [b]) tail i (by omega)
        simpa using this

/-- In a list whose images under `f` are distinct, two positions with equal images are equal. -/
theorem index_eq_of_nodup_map {f : B → D} {l : List B} (hnd : (l.map f).Nodup) {p p' : ℕ}
    {x x' : B} (hp : l[p]? = some x) (hp' : l[p']? = some x') (he : f x = f x') : p = p' := by
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp hp
  obtain ⟨h', rfl⟩ := List.getElem?_eq_some_iff.mp hp'
  have h₁ : p < (l.map f).length := by simpa using h
  have h₂ : p' < (l.map f).length := by simpa using h'
  refine (hnd.getElem_inj_iff (hi := h₁) (hj := h₂)).mp ?_
  simpa using he

/-- **The inputs of one chain are in order.** Let every round of the chain on the blocks `b` be a
main round or a round of a search (`seed`). If the seeds of the blocks are distinct and no input of
a search with one of these seeds is in `hitK`, the inputs of the chain are distinct, and every input
in `hitK` holds the root `r`. -/
theorem chainInputs_clean {rootOf : T → R} {dg : B → D} {winp : D → Kx → T}
    {kval : Kx → Prop} {next : List B → T} {seed : List B → Option (ℕ × Kx)} {r : R}
    {b : List B} {hitK : T → Prop}
    (hinjd : ∀ d d' k k', winp d k = winp d' k' → d = d')
    (hinjk : ∀ d k k', kval k → kval k' → winp d k = winp d k' → k = k')
    (hmain : ∀ i < b.length, seed (b.take i) = none →
      rootOf (next (b.take i)) = r ∧ ∀ d k, next (b.take i) ≠ winp d k)
    (hwork : ∀ i < b.length, ∀ p k, seed (b.take i) = some (p, k) →
      ∃ x, b[p]? = some x ∧ kval k ∧ next (b.take i) = winp (dg x) k)
    (hsep : ∀ i j, i < j → j < b.length →
      (seed (b.take i) = none → seed (b.take j) = none →
        next (b.take i) ≠ next (b.take j)) ∧
      (seed (b.take i) ≠ none → seed (b.take i) ≠ seed (b.take j)))
    (hnd : (b.map dg).Nodup) (hfresh : ∀ x ∈ b, ∀ k, ¬hitK (winp (dg x) k)) :
    (chainInputs next [] b).Nodup ∧ ∀ t ∈ chainInputs next [] b, hitK t → rootOf t = r := by
  have hlt : ∀ i j, i < j → j < b.length → next (b.take i) ≠ next (b.take j) := by
    intro i j hij hj he
    cases hi' : seed (b.take i) with
    | none =>
      cases hj' : seed (b.take j) with
      | none => exact (hsep i j hij hj).1 hi' hj' he
      | some pk =>
        obtain ⟨x, -, -, hx⟩ := hwork j hj pk.1 pk.2 hj'
        exact (hmain i (hij.trans hj) hi').2 _ _ (he.trans hx)
    | some pk =>
      cases hj' : seed (b.take j) with
      | none =>
        obtain ⟨x, -, -, hx⟩ := hwork i (hij.trans hj) pk.1 pk.2 hi'
        exact (hmain j hj hj').2 _ _ (he.symm.trans hx)
      | some pk' =>
        obtain ⟨x, hp, hv, hx⟩ := hwork i (hij.trans hj) pk.1 pk.2 hi'
        obtain ⟨x', hp', hv', hx'⟩ := hwork j hj pk'.1 pk'.2 hj'
        have hww := hx.symm.trans (he.trans hx')
        have hd := hinjd _ _ _ _ hww
        rw [← hd] at hww
        have hk := hinjk _ _ _ hv hv' hww
        have hpp := index_eq_of_nodup_map hnd hp hp' hd
        refine (hsep i j hij hj).2 (by rw [hi']; simp) ?_
        rw [hi', hj']
        exact congrArg some (Prod.ext hpp hk)
  constructor
  · rw [chainInputs_eq_map]
    simp only [List.nil_append]
    refine List.Nodup.map_on (fun i hi j hj he => ?_) List.nodup_range
    rw [List.mem_range] at hi hj
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd he (hlt i j h hj)
    · exact h
    · exact absurd he.symm (hlt j i h hi)
  · intro t ht hK
    obtain ⟨i, hi, rfl⟩ := mem_chainInputs ht
    rw [List.nil_append] at hK ⊢
    cases hs : seed (b.take i) with
    | none => exact (hmain i hi hs).1
    | some pk =>
      obtain ⟨x, hp, -, hx⟩ := hwork i hi pk.1 pk.2 hs
      rw [hx] at hK
      exact absurd hK (hfresh x (List.mem_of_getElem? hp) _)

end Chain

/-! ## The shape of a schedule with searches -/

section Shape

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ : ι}
  {Salt Row V Tr₁ Tr₂ R₁ R₂ Out : Type} {m₁ m₂ : ℕ}
  {F : FSFormat₂ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂} {Ω D Kx : Type}

/-- The blocks `b` are consumed by a chain with the stop rule `stop`: the rule held before none
of their rounds. -/
def Running {B : Type} (stop : List B → Bool) (b : List B) : Prop :=
  ∀ i < b.length, stop (b.take i) = false

/-- The blocks that a chain consumes from a tape are `Running`. -/
theorem running_cutTape {B : Type} (stop : List B → Bool) (tape : List B) :
    Running stop (cutTape stop tape) := by
  intro i hi
  rw [cutTape, List.length_take] at hi
  have h := haltLen_running stop [] tape i (lt_of_lt_of_le hi (Nat.min_le_left _ _))
  rw [cutTape, List.take_take, Nat.min_eq_left (by omega)]
  simpa using h

end Shape

/-! ## The searches of a schedule and the probability of an overflow -/

section Machine

variable {B : Type}

/-- One step of the schedule of a stage. A step first reads `lead` blocks that are not blocks
of the game: for a squeeze of the Rust, the digest of the state and the root of the stream.
Then a `coin` step reads one block, a block of the game, and a `work` step is a search for a
nonce with the test `ok` and at most `cap` nonces, which reads one block as its seed and then
the answers. `coin 0` is a round with one block, and `work 0 ok cap` a search on one seed
block. -/
inductive WStep (B : Type) where
  | coin (lead : ℕ) : WStep B
  | work (lead : ℕ) (ok : B → Bool) (cap : ℕ) : WStep B

/-- Where a stage is after some blocks: the steps that are left, with the current one first;
inside a step, the position of its first block and the number of its blocks read so far, less
one; whether a search reached its cap; and the number of blocks so far. `search` is `none`
before the first block of a step. -/
structure WState (B : Type) where
  todo : List (WStep B)
  search : Option (ℕ × ℕ)
  dead : Bool
  len : ℕ

/-- The stage reads no more blocks: its schedule is complete, or a search reached its cap. -/
def WState.stopped (s : WState B) : Bool := s.dead || s.todo.isEmpty

/-- The state after one more block. A `coin` step ends with its block after the lead blocks. A
search reads its lead blocks and its seed, ends at the first accepted answer, and the stage is
dead after `cap` rejected ones. With `search = some (p, k)` the block has the number `k + 1`
in its step: a lead block or the last block of a `coin` step if `k + 1 ≤ lead`, and in a
search the seed if `k + 1 = lead` and the answer to the nonce `k - lead` if `lead ≤ k`. -/
def WState.step (s : WState B) (b : B) : WState B :=
  if s.stopped then { s with len := s.len + 1 } else
    match s.todo, s.search with
    | [], _ => { s with len := s.len + 1 }
    | .coin lead :: rest, none =>
      if lead = 0 then ⟨rest, none, false, s.len + 1⟩
      else ⟨.coin lead :: rest, some (s.len, 0), false, s.len + 1⟩
    | .coin lead :: rest, some (p, k) =>
      if k + 1 < lead then ⟨.coin lead :: rest, some (p, k + 1), false, s.len + 1⟩
      else ⟨rest, none, false, s.len + 1⟩
    | .work lead ok cap :: rest, none =>
      if cap = 0 then ⟨.work lead ok cap :: rest, none, true, s.len + 1⟩
      else ⟨.work lead ok cap :: rest, some (s.len, 0), false, s.len + 1⟩
    | .work lead ok cap :: rest, some (p, k) =>
      if k < lead then ⟨.work lead ok cap :: rest, some (p, k + 1), false, s.len + 1⟩
      else if ok b then ⟨rest, none, false, s.len + 1⟩
      else if k - lead + 1 < cap then ⟨.work lead ok cap :: rest, some (p, k + 1), false, s.len + 1⟩
      else ⟨.work lead ok cap :: rest, some (p, k), true, s.len + 1⟩

/-- The state of a stage with the schedule `steps` after the blocks `bs`. -/
def wrun (steps : List (WStep B)) (bs : List B) : WState B :=
  bs.foldl WState.step ⟨steps, none, false, 0⟩

/-- A stage that stopped stays stopped. -/
theorem WState.stopped_step {s : WState B} (h : s.stopped = true) (b : B) :
    (s.step b).stopped = true := by
  simp only [WState.step, h, ↓reduceIte]
  exact h

/-- Inside a step, the blocks so far are those before the step and the blocks of the step that
were read. So the position of the first block of the step and their number determine the
round. -/
theorem WState.search_len_step {s : WState B}
    (hs : s.stopped = false → ∀ p k, s.search = some (p, k) → p + k + 1 = s.len) (b : B) :
    (s.step b).stopped = false → ∀ p k, (s.step b).search = some (p, k) →
      p + k + 1 = (s.step b).len := by
  intro hst p k hpk
  by_cases h : s.stopped = true
  · rw [WState.stopped_step h] at hst
    exact absurd hst (by simp)
  rw [Bool.not_eq_true] at h
  have hs' := hs h
  simp only [WState.step, h, Bool.false_eq_true, ↓reduceIte] at hpk hst ⊢
  rcases s with ⟨todo, search, dead, len⟩
  cases todo with
  | nil => simp [WState.stopped] at h
  | cons st rest =>
    cases st with
    | coin lead =>
      cases search with
      | none =>
        by_cases hl : lead = 0
        · simp [hl] at hpk
        · simp only [hl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpk ⊢
          omega
      | some pk =>
        obtain ⟨p', k'⟩ := pk
        have := hs' p' k' rfl
        simp only at this hpk hst ⊢
        split_ifs at hpk hst ⊢
        all_goals first
          | (simp at hpk; done)
          | (simp only [Option.some.injEq, Prod.mk.injEq] at hpk ⊢; omega)
    | work lead ok cap =>
      cases search with
      | none =>
        by_cases hc : cap = 0
        · simp [hc] at hpk
        · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpk ⊢
          omega
      | some pk =>
        obtain ⟨p', k'⟩ := pk
        have := hs' p' k' rfl
        simp only at this hpk hst ⊢
        split_ifs at hpk hst ⊢
        all_goals first
          | (simp [WState.stopped] at hst; done)
          | (simp at hpk; done)
          | (simp only [Option.some.injEq, Prod.mk.injEq] at hpk ⊢; omega)

/-- The invariant of `search_len_step` along a run. -/
theorem wrun_search_len (steps : List (WStep B)) (bs : List B) :
    (wrun steps bs).stopped = false → ∀ p k, (wrun steps bs).search = some (p, k) →
      p + k + 1 = (wrun steps bs).len := by
  induction bs using List.reverseRecOn with
  | nil =>
    intro _ p k h
    simp [wrun] at h
  | append_singleton bs b ih =>
    rw [wrun, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact WState.search_len_step ih b

variable [Fintype B] [Nonempty B]

/-- The sum over the searches of a schedule of the probability that `cap` uniform answers are
all rejected. -/
noncomputable def overflowBound : List (WStep B) → ℝ≥0∞
  | [] => 0
  | .coin _ :: rest => overflowBound rest
  | .work _ ok cap :: rest => workReject ok ^ cap + overflowBound rest

/-- A bound on the probability that the stage ends dead, from a state. In a search, `k - lead`
answers were rejected. -/
noncomputable def WState.pot (s : WState B) : ℝ≥0∞ :=
  if s.dead then 1 else
    match s.todo, s.search with
    | .work lead ok cap :: rest, some (_, k) =>
      workReject ok ^ (cap - (k - lead)) + overflowBound rest
    | todo, _ => overflowBound todo

/-- A uniform answer is rejected with probability at most `1`. -/
theorem workReject_le_one (ok : B → Bool) : workReject ok ≤ 1 :=
  le_of_le_of_eq le_add_self (workAccept_add_workReject ok)

/-- One uniform block does not raise the bound on average. -/
theorem WState.expect_pot_step_le (s : WState B) :
    expect (uniform B) (fun b => (s.step b).pot) ≤ s.pot := by
  by_cases h : s.stopped = true
  · refine le_of_eq ?_
    simp only [WState.step, h, ↓reduceIte, WState.pot, expect_const]
  rw [Bool.not_eq_true] at h
  rcases s with ⟨todo, search, dead, len⟩
  obtain rfl : dead = false := by
    cases dead
    · rfl
    · simp [WState.stopped] at h
  cases todo with
  | nil => simp [WState.stopped] at h
  | cons st rest =>
    cases st with
    | coin lead =>
      refine le_of_eq ?_
      cases search with
      | none =>
        by_cases hl : lead = 0 <;>
          simp [WState.step, WState.stopped, WState.pot, overflowBound, hl]
      | some pk =>
        obtain ⟨p, k⟩ := pk
        by_cases hl : k + 1 < lead <;>
          simp [WState.step, WState.stopped, WState.pot, overflowBound, hl]
    | work lead ok cap =>
      cases search with
      | none =>
        by_cases hc : cap = 0
        · simp [WState.step, WState.stopped, WState.pot, overflowBound, hc]
        · refine le_of_eq ?_
          simp [WState.step, WState.stopped, WState.pot, overflowBound, hc]
      | some pk =>
        obtain ⟨p, k⟩ := pk
        by_cases hkl : k < lead
        · -- A lead block or the seed: no answer was rejected before or after it.
          refine le_of_eq ?_
          have h₁ : k - lead = 0 := by omega
          have h₂ : k + 1 - lead = 0 := by omega
          simp [WState.step, WState.stopped, WState.pot, hkl, h₁, h₂]
        have ha : workAccept ok ≤ 1 := le_of_le_of_eq le_self_add (workAccept_add_workReject ok)
        by_cases hk : k - lead + 1 < cap
        · have hstep : ∀ b,
              (WState.step ⟨.work lead ok cap :: rest, some (p, k), false, len⟩ b).pot =
              if ok b then overflowBound rest
              else workReject ok ^ (cap - (k - lead + 1)) + overflowBound rest := fun b => by
            simp only [WState.step, WState.stopped, Bool.false_or, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, hk, hkl]
            split_ifs
            · simp [WState.pot]
            · simp only [WState.pot, Bool.false_eq_true, ↓reduceIte]
              rw [show k + 1 - lead = k - lead + 1 by omega]
          simp only [hstep, expect_ite_bool]
          change workAccept ok * _ + workReject ok * _ ≤ _
          refine le_of_eq ?_
          have hpow : workReject ok ^ (cap - (k - lead)) =
              workReject ok * workReject ok ^ (cap - (k - lead + 1)) := by
            rw [← pow_succ', show cap - (k - lead) = cap - (k - lead + 1) + 1 by omega]
          simp only [WState.pot, Bool.false_eq_true, ↓reduceIte, hpow]
          rw [mul_add, ← add_assoc, add_right_comm (workAccept ok * overflowBound rest),
            ← add_mul, workAccept_add_workReject, one_mul, add_comm]
        · have hstep : ∀ b,
              (WState.step ⟨.work lead ok cap :: rest, some (p, k), false, len⟩ b).pot =
              if ok b then overflowBound rest else 1 := fun b => by
            simp only [WState.step, WState.stopped, Bool.false_or, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, hk, hkl]
            split_ifs <;> simp [WState.pot]
          simp only [hstep, expect_ite_bool, mul_one]
          change workAccept ok * _ + workReject ok ≤ _
          have hr : workReject ok ≤ workReject ok ^ (cap - (k - lead)) := by
            have hck : cap - (k - lead) = 0 ∨ cap - (k - lead) = 1 := by omega
            rcases hck with h0 | h1
            · rw [h0, pow_zero]
              exact workReject_le_one ok
            · rw [h1, pow_one]
          simp only [WState.pot, Bool.false_eq_true, ↓reduceIte]
          rw [add_comm]
          exact add_le_add hr (mul_le_of_le_one_left zero_le ha)

end Machine

end PQZcash.Hinoki.ZK
