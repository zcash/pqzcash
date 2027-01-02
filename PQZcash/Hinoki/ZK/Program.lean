module

public import PQZcash.Hinoki.ZK.Uniform

@[expose] public section

/-!
# A random oracle that the challenger can program

In a simulation proof for the random-oracle model, the simulator answers some oracle queries
itself. It chooses an answer first and later decides at which input that answer sits. This file
adds that power to the lazy random oracles of `PQZcash/Oracle/Random.lean`. It has no protocol
content.

## The design

`runRandom` keeps a cache of queries and answers, the log. A new query gets a uniform answer and a
repeated one the cached answer. `ProgComp` is a computation type with two more steps than
`MultiOracleComp`:

* `draw`: draw private coins, uniform on a finite type;
* `program`: install a chosen answer at an input. If the input is already in the cache, the run
  fails. It never overwrites.

`ProgComp.run` interprets a computation on the same log as `runRandom`, and returns `none` for a
failed run. Observers and adversaries stay in `MultiOracleComp`, so they cannot program, and
`ProgComp.lift` embeds them. The cache is kept as the log of `runRandom` and not as a function, so
that a count of the entries of the log bounds the inputs an observer has asked
(`exists_append_of_mem_support`), and the bounds of `Random.lean` apply to every lifted part.

## What is proved

* `ProgComp.run_lift`: without `draw` and `program`, `run` is `runRandom`, with the same joint law
  of the result and the log.
* `twoPhase` is the experiment with an observer in two phases. `pre` queries the oracles, then
  the challenger runs and publishes its output, then `post` sees the output and what `pre`
  remembered, and returns a result. All three share one cache, which the observer never sees.
* `expect_runRandom_le_of_hidden` and `expect_runRandom_ge_of_hidden` compare two runs of one
  computation whose caches differ by some hidden entries. The runs agree until the computation
  asks a hidden input. See `§ Hidden entries` below.

## Expectations

The comparison of two runs is stated with expectations (`expect`) of functions into `[0, ∞]`. An
expectation of the continuation is again such a function, so the statements compose along a game
with several phases. `expect_indicator` turns the expectation of an indicator into a probability.
-/

namespace PQZcash.Oracle

open PQZcash.Hinoki.ZK
open scoped ENNReal

universe u uι ud ur

/-! ## Expectations -/

section Expect

variable {α β : Type*}

/-- The expectation of `f` under the law `p`. -/
noncomputable def expect (p : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ := ∑' a, p a * f a

/-- The expectation under a point mass is the value at the point. -/
@[simp] theorem expect_pure (a : α) (f : α → ℝ≥0∞) : expect (PMF.pure a) f = f a := by
  classical
  rw [expect, tsum_eq_single a fun a' ha => by rw [PMF.pure_apply_of_ne _ _ ha, zero_mul],
    PMF.pure_apply_self, one_mul]

/-- The expectation after two steps is the expectation, over the first step, of the expectation
over the second. -/
theorem expect_bind (p : PMF α) (k : α → PMF β) (f : β → ℝ≥0∞) :
    expect (p.bind k) f = expect p fun a => expect (k a) f := by
  simp only [expect, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

/-- The expectation under an image law reads the function through the map. -/
theorem expect_map (p : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    expect (p.map g) f = expect p fun a => f (g a) := by
  rw [← PMF.bind_pure_comp, expect_bind]
  simp only [Function.comp_apply, expect_pure]

/-- A function that is smaller on the support has a smaller expectation. -/
theorem expect_mono {p : PMF α} {f g : α → ℝ≥0∞} (h : ∀ a ∈ p.support, f a ≤ g a) :
    expect p f ≤ expect p g := by
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ p.support
  · exact mul_le_mul' le_rfl (h a ha)
  · rw [(p.apply_eq_zero_iff a).mpr ha, zero_mul, zero_mul]

/-- Two functions that agree on the support have the same expectation. -/
theorem expect_congr {p : PMF α} {f g : α → ℝ≥0∞} (h : ∀ a ∈ p.support, f a = g a) :
    expect p f = expect p g :=
  le_antisymm (expect_mono fun a ha => (h a ha).le) (expect_mono fun a ha => (h a ha).ge)

/-- The expectation of a constant is the constant. -/
@[simp] theorem expect_const (p : PMF α) (c : ℝ≥0∞) : expect p (fun _ => c) = c := by
  rw [expect, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

/-- The expectation of the indicator of an event is its probability. -/
theorem expect_indicator (p : PMF α) (s : Set α) :
    expect p (s.indicator fun _ => 1) = p.toOuterMeasure s := by
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ s <;> simp [ha]

/-- The indicator of an event is at most `1`. -/
theorem indicator_one_le_one (S : Set α) (a : α) : S.indicator (fun _ => (1 : ℝ≥0∞)) a ≤ 1 := by
  by_cases h : a ∈ S <;> simp [h]

/-- An indicator is below another when the first event implies the second. -/
theorem indicator_one_le_indicator_one {S : Set α} {S' : Set β} {a : α} {b : β}
    (h : a ∈ S → b ∈ S') :
    S.indicator (fun _ => (1 : ℝ≥0∞)) a ≤ S'.indicator (fun _ => 1) b := by
  by_cases ha : a ∈ S
  · simp [ha, h ha]
  · simp [ha]

/-- The expectation of a sum is the sum of the expectations. -/
theorem expect_add (p : PMF α) (f g : α → ℝ≥0∞) :
    expect p (fun a => f a + g a) = expect p f + expect p g := by
  simp only [expect, mul_add]
  exact ENNReal.tsum_add

/-- Two expectations may be taken in either order. -/
theorem expect_comm {p : PMF α} {q : PMF β} (F : α → β → ℝ≥0∞) :
    (expect p fun a => expect q (F a)) = expect q fun b => expect p fun a => F a b := by
  simp only [expect, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => mul_left_comm _ _ _

/-- A bound that holds after every first step holds for the two steps together. -/
theorem toOuterMeasure_bind_le {p : PMF α} {k : α → PMF β} {s : Set β} {c : ℝ≥0∞}
    (h : ∀ a ∈ p.support, (k a).toOuterMeasure s ≤ c) : (p.bind k).toOuterMeasure s ≤ c := by
  rw [← expect_indicator, expect_bind]
  refine (expect_mono fun a ha => ?_).trans_eq (expect_const p c)
  rw [expect_indicator]
  exact h a ha

/-- The expectation of a function with values at most `1` is at most `1`. -/
theorem expect_le_one {p : PMF α} {f : α → ℝ≥0∞} (h : ∀ a ∈ p.support, f a ≤ 1) :
    expect p f ≤ 1 :=
  (expect_mono h).trans_eq (expect_const p 1)

/-- The expectation of a function with values at least `1` is at least `1`. -/
theorem one_le_expect {p : PMF α} {f : α → ℝ≥0∞} (h : ∀ a ∈ p.support, 1 ≤ f a) :
    1 ≤ expect p f :=
  (expect_const p 1).ge.trans (expect_mono h)

/-- The expectation of a function that vanishes on the support is `0`. -/
theorem expect_eq_zero {p : PMF α} {f : α → ℝ≥0∞} (h : ∀ a ∈ p.support, f a = 0) :
    expect p f = 0 :=
  (expect_congr h).trans (expect_const p 0)

end Expect

/-! ## Facts about `runRandom` -/

namespace MultiOracleComp

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, ur} ι} [DecidableEq ι]
  [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]
  {α β : Type u}

/-- Two computations in sequence run one after the other, on the same cache. -/
theorem runRandom_bind (A : MultiOracleComp spec α) (f : α → MultiOracleComp spec β)
    (log : spec.Log) :
    (A >>= f).runRandom log = (A.runRandom log).bind fun y => (f y.1).runRandom y.2 := by
  induction A generalizing log with
  | pure a =>
    change (f a).runRandom log = _
    rw [runRandom, PMF.pure_bind]
  | query i t k ih =>
    change runRandom (.query i t fun r => k r >>= f) log = _
    rw [runRandom, runRandom]
    split
    · exact ih _ _
    · rw [PMF.bind_bind]
      exact congrArg _ (funext fun r => ih r _)

/-- A run only adds to the cache: the final log is the initial one with new entries in front. -/
theorem exists_append_of_mem_support' {A : MultiOracleComp spec α} {log log' : spec.Log} {a : α}
    (h : (a, log') ∈ (A.runRandom log).support) : ∃ new : spec.Log, log' = new ++ log := by
  induction A generalizing log with
  | pure b =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)
    exact ⟨[], rfl⟩
  | query i t k ih =>
    rw [runRandom] at h
    split at h
    · exact ih _ h
    · obtain ⟨r, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      obtain ⟨new, rfl⟩ := ih r h
      exact ⟨new ++ [⟨⟨i, t⟩, r⟩], by simp⟩

/-- **A run within a budget adds at most that many entries.** The final log is the initial one
with new entries in front, at most `q i` of them for oracle `i`. A repeated query adds none. -/
theorem exists_append_of_mem_support {A : MultiOracleComp spec α} {q : ι → ℕ}
    (hq : A.QueryBound q) {log log' : spec.Log} {a : α}
    (h : (a, log') ∈ (A.runRandom log).support) :
    ∃ new : spec.Log, log' = new ++ log ∧ ∀ i, new.count i ≤ q i := by
  induction hq generalizing log with
  | pure b q =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)
    exact ⟨[], rfl, fun i => Nat.zero_le _⟩
  | @query i t k q _ ih =>
    have hle (n : ℕ) (j : ι) (hn : n ≤ q j + if i = j then 1 else 0) :
        n ≤ Function.update q i (q i + 1) j := by
      rcases eq_or_ne i j with rfl | hj
      · simpa using hn
      · simpa [Function.update_of_ne hj.symm, hj] using hn
    rw [runRandom] at h
    split at h
    · obtain ⟨new, rfl, hnew⟩ := ih _ h
      exact ⟨new, rfl, fun j => hle _ j ((hnew j).trans (Nat.le_add_right _ _))⟩
    · obtain ⟨r, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      obtain ⟨new, rfl, hnew⟩ := ih r h
      refine ⟨new ++ [⟨⟨i, t⟩, r⟩], by simp, fun j => hle _ j ?_⟩
      have hcount : OracleSpec.Log.count (new ++ [⟨⟨i, t⟩, r⟩]) j =
          OracleSpec.Log.count new j + if i = j then 1 else 0 := by
        simp [OracleSpec.Log.count, List.countP_append, List.countP_cons]
      rw [hcount]
      exact Nat.add_le_add_right (hnew j) _

end MultiOracleComp

/-! ## Computations that draw coins and program the oracle -/

/-- A computation of the challenger, who is the prover or the simulator. It may query the oracles
as an observer does, draw private coins uniformly from a finite type, and program an oracle:
install the answer `r` at the input `t`. The coins live in the universe of the answers. -/
inductive ProgComp {ι : Type uι} (spec : OracleSpec.{uι, ud, ur} ι) (α : Type u) :
    Type (max u uι ud (ur + 1)) where
  /-- Return a result. -/
  | pure (a : α)
  /-- Ask oracle `i` at `t` and continue with the answer. -/
  | query (i : ι) (t : spec.domain i) (k : spec.range i → ProgComp spec α)
  /-- Draw a uniform element of `γ` and continue with it. -/
  | draw (γ : Type ur) [Fintype γ] [Nonempty γ] (k : γ → ProgComp spec α)
  /-- Install the answer `r` of oracle `i` at `t`, which must be new to the cache, and continue. -/
  | program (i : ι) (t : spec.domain i) (r : spec.range i) (k : ProgComp spec α)

namespace ProgComp

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, ur} ι} {α β γ : Type u}

/-- Run one computation, then the one that its result selects. -/
def bind : ProgComp spec α → (α → ProgComp spec β) → ProgComp spec β
  | .pure a, f => f a
  | .query i t k, f => .query i t fun r => (k r).bind f
  | @draw _ _ _ γ _ _ k, f => .draw γ fun c => (k c).bind f
  | .program i t r k, f => .program i t r (k.bind f)

instance : Monad (ProgComp spec) where
  pure := .pure
  bind := .bind

/-- A computation without coins or programming, as a computation of the challenger. -/
def lift : MultiOracleComp spec α → ProgComp spec α
  | .pure a => .pure a
  | .query i t k => .query i t fun r => lift (k r)

/-- Lifting commutes with sequencing. -/
theorem lift_bind (A : MultiOracleComp spec α) (f : α → MultiOracleComp spec β) :
    lift (A >>= f) = lift A >>= fun a => lift (f a) := by
  induction A with
  | pure a => rfl
  | query i t k ih => exact congrArg (ProgComp.query i t) (funext ih)

/-- Sequencing is associative. -/
theorem bind_assoc (A : ProgComp spec α) (f : α → ProgComp spec β) (g : β → ProgComp spec γ) :
    A >>= f >>= g = A >>= fun a => f a >>= g := by
  induction A with
  | pure a => rfl
  | query i t k ih => exact congrArg (ProgComp.query i t) (funext ih)
  | draw δ k ih => exact congrArg (ProgComp.draw δ) (funext ih)
  | program i t r k ih => exact congrArg (ProgComp.program i t r) ih

/-- Program every entry of a list, first entry first, then continue with `k`. -/
def programAll : spec.Log → ProgComp spec α → ProgComp spec α
  | [], k => k
  | ⟨⟨i, t⟩, r⟩ :: entries, k => .program i t r (programAll entries k)

/-- A continuation after programming a list moves inside. -/
theorem programAll_bind (entries : spec.Log) (k : ProgComp spec α) (f : α → ProgComp spec β) :
    programAll entries k >>= f = programAll entries (k >>= f) := by
  induction entries with
  | nil => rfl
  | cons e entries ih => exact congrArg (ProgComp.program e.1.1 e.1.2 e.2) ih

/-! ### Running on a cache -/

section Run

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

/-- Run a computation of the challenger on a cache of earlier queries. A query is answered as in
`runRandom`. Coins are uniform. Programming an input that the cache already holds fails, and the
run returns `none`. Otherwise the entry is added to the cache, where later queries find it. -/
noncomputable def run : ProgComp spec α → spec.Log → PMF (Option (α × spec.Log))
  | .pure a, log => PMF.pure (some (a, log))
  | .query i t k, log =>
    match log.dlookup ⟨i, t⟩ with
    | some r => (k r).run log
    | none => (uniform (spec.range i)).bind fun r => (k r).run (⟨⟨i, t⟩, r⟩ :: log)
  | @draw _ _ _ γ _ _ k, log => (uniform γ).bind fun c => (k c).run log
  | .program i t r k, log =>
    match log.dlookup ⟨i, t⟩ with
    | some _ => PMF.pure none
    | none => k.run (⟨⟨i, t⟩, r⟩ :: log)

/-- Continue a run that may have failed: a failure stays a failure, and a result with its cache
goes to `f`. -/
noncomputable def andThen {δ : Type*} (f : α → spec.Log → PMF (Option δ)) :
    Option (α × spec.Log) → PMF (Option δ)
  | none => PMF.pure none
  | some y => f y.1 y.2

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] in
/-- A failure stays a failure. -/
@[simp] theorem andThen_none {δ : Type*} (f : α → spec.Log → PMF (Option δ)) :
    andThen f none = PMF.pure none := rfl

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] in
/-- A result with its cache goes to the continuation. -/
@[simp] theorem andThen_some {δ : Type*} (f : α → spec.Log → PMF (Option δ))
    (y : α × spec.Log) : andThen f (some y) = f y.1 y.2 := rfl

/-- Two computations in sequence run one after the other on the same cache, and a failure of the
first ends the run. -/
theorem run_bind (A : ProgComp spec α) (f : α → ProgComp spec β) (log : spec.Log) :
    (A >>= f).run log = (A.run log).bind (andThen fun a log' => (f a).run log') := by
  induction A generalizing log with
  | pure a =>
    change (f a).run log = _
    rw [run, PMF.pure_bind, andThen_some]
  | query i t k ih =>
    change run (.query i t fun r => k r >>= f) log = _
    rw [run, run]
    split
    · exact ih _ _
    · rw [PMF.bind_bind]
      exact congrArg _ (funext fun r => ih r _)
  | draw δ k ih =>
    change run (.draw δ fun c => k c >>= f) log = _
    rw [run, run, PMF.bind_bind]
    exact congrArg _ (funext fun c => ih c _)
  | program i t r k ih =>
    change run (.program i t r (k >>= f)) log = _
    rw [run, run]
    split
    · rw [PMF.pure_bind, andThen_none]
    · exact ih _

/-- **Without coins and programming, `run` is `runRandom`.** A lifted computation never fails, and
its result and final cache have the joint law that `runRandom` gives. -/
theorem run_lift (A : MultiOracleComp spec α) (log : spec.Log) :
    (lift A).run log = (A.runRandom log).map some := by
  induction A generalizing log with
  | pure a => rw [lift, run, MultiOracleComp.runRandom, PMF.pure_map]
  | query i t k ih =>
    rw [lift, run, MultiOracleComp.runRandom]
    cases List.dlookup (⟨i, t⟩ : spec.Query) log with
    | some r => exact ih _ _
    | none =>
      dsimp only
      rw [PMF.map_bind]
      exact congrArg _ (funext fun r => ih r _)

/-- A lifted computation followed by another: the second runs on the cache that `runRandom`
left. -/
theorem run_lift_bind (A : MultiOracleComp spec α) (f : α → ProgComp spec β) (log : spec.Log) :
    (lift A >>= f).run log = (A.runRandom log).bind fun y => (f y.1).run y.2 := by
  rw [run_bind, run_lift, PMF.bind_map]
  rfl

/-- The law of the result of a run that starts with an empty cache. The final cache is dropped,
and `none` is a failed run. -/
noncomputable def outcome (A : ProgComp spec α) : PMF (Option α) :=
  (A.run []).map (Option.map Prod.fst)

/-- Install every entry of a list in a cache, first entry first. The result is `none` if an input
is already present when its turn comes. -/
def installAll : spec.Log → spec.Log → Option spec.Log
  | [], log => some log
  | e :: entries, log =>
    match log.dlookup e.1 with
    | some _ => none
    | none => installAll entries (e :: log)

/-- Programming a list of entries installs them, or fails. -/
theorem run_programAll (entries : spec.Log) (k : ProgComp spec α) (log : spec.Log) :
    (programAll entries k).run log =
      match installAll entries log with
      | none => PMF.pure none
      | some log' => k.run log' := by
  induction entries generalizing log with
  | nil => rfl
  | cons e entries ih =>
    obtain ⟨⟨i, t⟩, r⟩ := e
    rw [programAll, run, installAll]
    dsimp only
    cases List.dlookup (⟨i, t⟩ : spec.Query) log with
    | some _ => rfl
    | none => exact ih _

omit [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] in
/-- Installing succeeds when the inputs are distinct and new to the cache. The entries are then
in front of the cache, last entry first. -/
theorem installAll_of_fresh {entries log : spec.Log} (hnodup : entries.NodupKeys)
    (hfresh : ∀ x ∈ entries.keys, x ∉ log.keys) :
    installAll entries log = some (entries.reverse ++ log) := by
  induction entries generalizing log with
  | nil => rfl
  | cons e entries ih =>
    obtain ⟨hnot, hnodup⟩ := List.nodupKeys_cons.mp hnodup
    rw [installAll, List.dlookup_eq_none.mpr (hfresh _ (by simp))]
    rw [ih hnodup fun x hx hmem => ?_]
    · simp
    · rcases List.mem_cons.mp (by simpa using hmem) with rfl | hmem
      · exact hnot hx
      · exact hfresh x (by simp [hx]) hmem

omit [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] in
/-- Installing succeeds only when the inputs are distinct and new to the cache. -/
theorem fresh_of_installAll {entries log log' : spec.Log} (h : installAll entries log = some log') :
    entries.NodupKeys ∧ (∀ x ∈ entries.keys, x ∉ log.keys) ∧ log' = entries.reverse ++ log := by
  induction entries generalizing log with
  | nil => exact ⟨List.nodupKeys_nil, by simp, by simpa [installAll] using h.symm⟩
  | cons e entries ih =>
    rw [installAll] at h
    split at h
    · cases h
    · rename_i hnone
      have hnew := List.dlookup_eq_none.mp hnone
      obtain ⟨hnodup, hfresh, rfl⟩ := ih h
      refine ⟨List.nodupKeys_cons.mpr ⟨fun hmem => hfresh _ hmem (by simp), hnodup⟩, ?_, by simp⟩
      intro x hx
      rcases List.mem_cons.mp (by simpa using hx) with rfl | hx
      · exact hnew
      · exact fun hmem => hfresh x hx (by simp [hmem])

end Run

end ProgComp

/-! ## Asking a tuple of inputs -/

/-- The cache entries of oracle `i` with input `x j` and answer `d j`, for the positions `j` in
the list `J`, in that order. -/
def entriesAt {ι : Type uι} {spec : OracleSpec.{uι, ud, ur} ι} (i : ι) {m : ℕ}
    (J : List (Fin m)) (x : Fin m → spec.domain i) (d : Fin m → spec.range i) : spec.Log :=
  J.map fun j => ⟨⟨i, x j⟩, d j⟩

namespace MultiOracleComp

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, ur} ι}

/-- Ask oracle `i` at each of `m` inputs, input `0` first, and return the answers. -/
def askAll (i : ι) : (m : ℕ) → (Fin m → spec.domain i) →
    MultiOracleComp spec (Fin m → spec.range i)
  | 0, _ => .pure Fin.elim0
  | m + 1, x => .query i (x 0) fun r =>
    askAll i m (fun j => x j.succ) >>= fun rs => .pure (Fin.cons r rs)

/-- Asking `m` inputs makes `m` queries to that oracle and none to the others. -/
theorem askAll_queryBound [DecidableEq ι] (i : ι) (m : ℕ) (x : Fin m → spec.domain i) :
    (askAll i m x).QueryBound (Function.update (fun _ => 0) i m) := by
  induction m with
  | zero => exact .pure _ _
  | succ m ih =>
    have h := QueryBound.query (t := x 0) fun r : spec.range i =>
      ((ih fun j => x j.succ).bind fun rs =>
        QueryBound.pure (Fin.cons r rs : Fin (m + 1) → spec.range i) fun _ => 0).mono
          fun j => (Nat.add_zero _).le
    rwa [Function.update_self, Function.update_idem] at h

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

/-- **Distinct fresh inputs get independent uniform answers.** Asking `m` distinct inputs that
are not in the cache returns a uniform tuple `d`, and adds the entries `x j ↦ d j` to the cache,
input `0` innermost. -/
theorem runRandom_askAll (i : ι) (m : ℕ) (x : Fin m → spec.domain i) (log : spec.Log)
    (hinj : Function.Injective x) (hfresh : ∀ j, log.dlookup (⟨i, x j⟩ : spec.Query) = none) :
    (askAll i m x).runRandom log =
      (uniform (Fin m → spec.range i)).map fun d =>
        (d, entriesAt i (List.finRange m).reverse x d ++ log) := by
  induction m generalizing log with
  | zero =>
    have hconst : (fun d : Fin 0 → spec.range i =>
        (d, entriesAt i (List.finRange 0).reverse x d ++ log)) =
          Function.const _ (Fin.elim0, log) :=
      funext fun d => by rw [Subsingleton.elim d Fin.elim0]; rfl
    rw [hconst, PMF.map_const]
    rfl
  | succ m ih =>
    have hfresh' (r : spec.range i) (j : Fin m) :
        List.dlookup (⟨i, x j.succ⟩ : spec.Query) (⟨⟨i, x 0⟩, r⟩ :: log) = none := by
      rw [List.dlookup_cons_ne _ _ fun h =>
        Fin.succ_ne_zero j (hinj (eq_of_heq (Sigma.mk.inj h).2))]
      exact hfresh _
    rw [askAll, runRandom, hfresh 0]
    dsimp only
    rw [uniform_fin_succ, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    rw [runRandom_bind, ih _ _ (fun a b hab => Fin.succ_injective _ (hinj hab)) (hfresh' r),
      PMF.bind_map, PMF.map_comp]
    refine congrArg _ (funext fun d => ?_)
    simp [runRandom, entriesAt, List.finRange_succ, Function.comp_def]

end MultiOracleComp

/-! ## The experiment with an observer in two phases -/

section TwoPhase

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, ur} ι} {Aux Out β : Type u}

/-- The experiment with an observer in two phases, as one computation. `pre` queries the oracles
and returns what the observer remembers. The challenger `chal` then runs and returns its public
output. `post` sees that output and what `pre` remembered, queries the oracles again, and returns
the observer's result. -/
def twoPhaseComp (pre : MultiOracleComp spec Aux) (chal : ProgComp spec Out)
    (post : Out → Aux → MultiOracleComp spec β) : ProgComp spec β :=
  ProgComp.lift pre >>= fun aux => chal >>= fun out => ProgComp.lift (post out aux)

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

/-- **The two-phase experiment.** Run `twoPhaseComp` on an empty cache, and keep the observer's
result. The cache is shared by the three parts and is not part of the result. `none` means that
the challenger failed to program an input. -/
noncomputable def twoPhase (pre : MultiOracleComp spec Aux) (chal : ProgComp spec Out)
    (post : Out → Aux → MultiOracleComp spec β) : PMF (Option β) :=
  (twoPhaseComp pre chal post).outcome

/-- The two-phase experiment, phase by phase: the three parts run one after the other on the
cache that the part before left. -/
theorem twoPhase_eq (pre : MultiOracleComp spec Aux) (chal : ProgComp spec Out)
    (post : Out → Aux → MultiOracleComp spec β) :
    twoPhase pre chal post =
      (pre.runRandom []).bind fun y => (chal.run y.2).bind
        (ProgComp.andThen fun out log => ((post out y.1).runRandom log).map fun z => some z.1) := by
  rw [twoPhase, ProgComp.outcome, twoPhaseComp, ProgComp.run_lift_bind, PMF.map_bind]
  refine congrArg _ (funext fun y => ?_)
  rw [ProgComp.run_bind, PMF.map_bind]
  refine congrArg _ (funext fun z => ?_)
  rcases z with _ | z
  · rw [ProgComp.andThen_none, ProgComp.andThen_none, PMF.pure_map]
    rfl
  · rw [ProgComp.andThen_some, ProgComp.andThen_some, ProgComp.run_lift, PMF.map_comp]
    rfl

end TwoPhase

/-! ## Hidden entries

Two games often differ only in when an oracle entry is fixed. In one game the entry is in the
cache from the start. In the other it is installed later, or never. An observer who does not ask
that input cannot tell the games apart.

Let `h` be a list of hidden entries. `HiddenIn h l r` says that the cache `l` is the cache `r`
with the entries of `h` added, as lookup tables. `Unasked h r` says that `r` holds none of the
hidden inputs. One computation run on `l` and on `r` gets the same answers until it asks a hidden
input, and from then on the cache `r` is not `Unasked`. The two theorems state this for
expectations: one bounds the run on `l` from above and one from below, by the run on `r`. -/

section Hidden

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, ur} ι} [DecidableEq ι]
  [∀ i, DecidableEq (spec.domain i)]

/-- The cache `l` is the cache `r` with the hidden entries `h` added: every lookup in `l` finds
the entry of `h`, if there is one, and otherwise what `r` has. -/
def HiddenIn (h l r : spec.Log) : Prop :=
  ∀ x, l.dlookup x = (h.dlookup x).or (r.dlookup x)

/-- The cache `r` holds none of the inputs of the hidden entries `h`. -/
def Unasked (h r : spec.Log) : Prop :=
  ∀ x ∈ h.keys, x ∉ r.keys

/-- Adding the hidden entries in front of a cache gives a cache that they are hidden in. -/
theorem hiddenIn_append (h r : spec.Log) : HiddenIn h (h ++ r) r :=
  fun x => List.dlookup_append h r x

/-- A new entry at an input that is not hidden keeps the relation of the two caches. -/
theorem HiddenIn.cons {h l r : spec.Log} (hrel : HiddenIn h l r) {x : spec.Query}
    (hx : x ∉ h.keys) (u : spec.range x.1) : HiddenIn h (⟨x, u⟩ :: l) (⟨x, u⟩ :: r) := by
  intro y
  rcases eq_or_ne y x with rfl | hy
  · rw [List.dlookup_cons_eq, List.dlookup_cons_eq, List.dlookup_eq_none.mpr hx]
    rfl
  · rw [List.dlookup_cons_ne _ _ hy, List.dlookup_cons_ne _ _ hy]
    exact hrel y

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] in
/-- A new entry at an input that is not hidden keeps the hidden inputs unasked. -/
theorem Unasked.cons {h r : spec.Log} (hclean : Unasked h r) {x : spec.Query} (hx : x ∉ h.keys)
    (u : spec.range x.1) : Unasked h (⟨x, u⟩ :: r) := by
  intro y hy hmem
  rcases List.mem_cons.mp (by simpa using hmem) with rfl | hmem
  · exact hx hy
  · exact hclean y hy hmem

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] in
/-- Once a hidden input is in the cache it stays there. -/
theorem not_unasked_append {h r : spec.Log} (hclean : ¬Unasked h r) (new : spec.Log) :
    ¬Unasked h (new ++ r) :=
  fun h' => hclean fun x hx hmem => h' x hx (by simp [hmem])

variable [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] {α : Type u}

open MultiOracleComp in
/-- **Identical until a hidden input is asked, upper bound.** Run `A` on a cache `l` and on a
cache `r` that lacks the hidden entries `h`. Let `f` score the outcomes on `l`, with values at
most `1`, and `g` those on `r`. Suppose `f ≤ g` on outcomes whose caches are still related, and
`g ≥ 1` once a hidden input has been asked. Then the expectation of `f` is at most that of
`g`. -/
theorem expect_runRandom_le_of_hidden {h : spec.Log} {f g : α × spec.Log → ℝ≥0∞}
    (hf : ∀ y, f y ≤ 1)
    (hfg : ∀ a l r, HiddenIn h l r → Unasked h r → f (a, l) ≤ g (a, r))
    (hg : ∀ a r, ¬Unasked h r → 1 ≤ g (a, r))
    (A : MultiOracleComp spec α) {l r : spec.Log} (hrel : HiddenIn h l r)
    (hclean : Unasked h r) :
    expect (A.runRandom l) f ≤ expect (A.runRandom r) g := by
  induction A generalizing l r with
  | pure a => simpa [runRandom] using hfg a l r hrel hclean
  | query i t k ih =>
    by_cases hx : (⟨i, t⟩ : spec.Query) ∈ h.keys
    · -- A hidden input: the run on `r` adds it to its cache, and `g` is at least `1` from then on.
      have hnone : r.dlookup (⟨i, t⟩ : spec.Query) = none :=
        List.dlookup_eq_none.mpr (hclean _ hx)
      refine (expect_le_one fun y _ => hf y).trans ?_
      simp only [runRandom, hnone, expect_bind]
      refine one_le_expect fun u _ => one_le_expect fun y hy => ?_
      obtain ⟨a, r'⟩ := y
      obtain ⟨new, rfl⟩ := exists_append_of_mem_support' hy
      exact hg _ _ (not_unasked_append (fun h' => h' _ hx (by simp)) new)
    · have hsame : l.dlookup (⟨i, t⟩ : spec.Query) = r.dlookup ⟨i, t⟩ := by
        rw [hrel, List.dlookup_eq_none.mpr hx]
        rfl
      rw [runRandom, runRandom, hsame]
      cases r.dlookup (⟨i, t⟩ : spec.Query) with
      | some a => exact ih a hrel hclean
      | none =>
        dsimp only
        rw [expect_bind, expect_bind]
        exact expect_mono fun u _ => ih u (hrel.cons hx u) (hclean.cons hx u)

open MultiOracleComp in
/-- **Identical until a hidden input is asked, lower bound.** As
`expect_runRandom_le_of_hidden`, in the other direction. Suppose `g ≤ f` on outcomes whose caches
are still related, and `g = 0` once a hidden input has been asked. Then the expectation of `g` on
the cache without the hidden entries is at most that of `f` on the cache with them. -/
theorem expect_runRandom_ge_of_hidden {h : spec.Log} {f g : α × spec.Log → ℝ≥0∞}
    (hgf : ∀ a l r, HiddenIn h l r → Unasked h r → g (a, r) ≤ f (a, l))
    (hg : ∀ a r, ¬Unasked h r → g (a, r) = 0)
    (A : MultiOracleComp spec α) {l r : spec.Log} (hrel : HiddenIn h l r)
    (hclean : Unasked h r) :
    expect (A.runRandom r) g ≤ expect (A.runRandom l) f := by
  induction A generalizing l r with
  | pure a => simpa [runRandom] using hgf a l r hrel hclean
  | query i t k ih =>
    by_cases hx : (⟨i, t⟩ : spec.Query) ∈ h.keys
    · -- A hidden input: the run on `r` adds it to its cache, and `g` vanishes from then on.
      have hnone : r.dlookup (⟨i, t⟩ : spec.Query) = none :=
        List.dlookup_eq_none.mpr (hclean _ hx)
      refine le_of_eq_of_le ?_ zero_le
      simp only [runRandom, hnone, expect_bind]
      refine expect_eq_zero fun u _ => expect_eq_zero fun y hy => ?_
      obtain ⟨a, r'⟩ := y
      obtain ⟨new, rfl⟩ := exists_append_of_mem_support' hy
      exact hg _ _ (not_unasked_append (fun h' => h' _ hx (by simp)) new)
    · have hsame : l.dlookup (⟨i, t⟩ : spec.Query) = r.dlookup ⟨i, t⟩ := by
        rw [hrel, List.dlookup_eq_none.mpr hx]
        rfl
      rw [runRandom, runRandom, hsame]
      cases r.dlookup (⟨i, t⟩ : spec.Query) with
      | some a => exact ih a hrel hclean
      | none =>
        dsimp only
        rw [expect_bind, expect_bind]
        exact expect_mono fun u _ => ih u (hrel.cons hx u) (hclean.cons hx u)

end Hidden

end PQZcash.Oracle
