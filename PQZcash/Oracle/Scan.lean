module

public import PQZcash.Oracle.Random

@[expose] public section

/-!
# Breaks of a log, found by a scan

A reduction that ends in a bad answer or in two answers that agree can name them: the entry of
the log whose answer was bad when it was given, or the two entries. This file has those as data,
and the scans that find them, as functions that are computed.

* `Log.HitAt bad log`: an entry of the log, the log before it and the log after it, with the
  proof that its answer is in the set of bad answers to its query after the log before it.
  `Log.hits_iff_nonempty_hitAt`: `Log.Hits bad log` holds exactly when there is one.
* `Log.findHit bad test htest log`: the newest such entry, for a `Bool` test of the bad answers
  that `htest` proves to be membership. It finds one exactly when `Log.Hits bad log` holds
  (`Log.isSome_findHit_iff`).
* `Log.findClassHit cs log`: the first of a list of such classes that the log hits, with its
  entry (`Log.isSome_findClassHit_iff`).
* `Log.CollisionAt log i f`: two entries of oracle `i` with different queries whose answers agree
  under `f`. `Log.findProjCollision log i f` finds one exactly when `Log.HasProjCollision` holds
  (`Log.isSome_findProjCollision_iff`), and `Log.findCollision` the same for `Log.HasCollision`.
-/

namespace PQZcash.Oracle

variable {ι : Type*} {spec : OracleSpec ι}

namespace OracleSpec.Log

/-! ## A bad answer, as data -/

/-- **A bad answer of a log, as data**: an entry of the log, with the log before it and after
it, whose answer is in the set of bad answers to its query after the log before it. -/
structure HitAt (bad : (log : spec.Log) → (x : spec.Query) → Set (spec.range x.1))
    (log : spec.Log) where
  /-- The entries after the bad one (the log holds the newest entry first). -/
  after : spec.Log
  /-- The entry whose answer was bad. -/
  entry : Σ x : spec.Query, spec.range x.1
  /-- The log before the entry. -/
  before : spec.Log
  /-- The log is the three. -/
  split : log = after ++ entry :: before
  /-- The answer was bad when it was given. -/
  mem : entry.2 ∈ bad before entry.1

/-- A bad answer as data is a bad answer of the log. -/
theorem HitAt.hits {bad : (log : spec.Log) → (x : spec.Query) → Set (spec.range x.1)}
    {log : spec.Log} (h : HitAt bad log) : log.Hits bad := by
  obtain ⟨after, entry, before, rfl, hmem⟩ := h
  induction after with
  | nil => exact .inl hmem
  | cons e after ih => exact .inr ih

/-- **The scan for a bad answer**: the newest entry of the log whose answer the test takes, as
a bad answer of the log, given that the test takes only bad answers. -/
def findHit (bad : (log : spec.Log) → (x : spec.Query) → Set (spec.range x.1))
    (test : spec.Log → (x : spec.Query) → spec.range x.1 → Bool)
    (htest : ∀ log x r, test log x r = true → r ∈ bad log x) :
    (log : spec.Log) → Option (HitAt bad log)
  | [] => none
  | e :: log =>
    if h : test log e.1 e.2 = true then some ⟨[], e, log, rfl, htest _ _ _ h⟩
    else (findHit bad test htest log).map fun w =>
      ⟨e :: w.after, w.entry, w.before, congrArg (e :: ·) w.split, w.mem⟩

/-- **The scan finds a bad answer exactly when the log has one**, for a test that takes the bad
answers and only them. -/
theorem isSome_findHit_iff {bad : (log : spec.Log) → (x : spec.Query) → Set (spec.range x.1)}
    {test : spec.Log → (x : spec.Query) → spec.range x.1 → Bool}
    (htest : ∀ log x r, test log x r = true ↔ r ∈ bad log x) :
    ∀ log : spec.Log, (findHit bad test (fun l x r => (htest l x r).mp) log).isSome
      ↔ log.Hits bad
  | [] => by simp [findHit, Hits]
  | e :: log => by
    rw [findHit]
    by_cases h : test log e.1 e.2 = true
    · simp only [h, ↓reduceDIte, Option.isSome_some, true_iff]
      exact .inl ((htest _ _ _).mp h)
    · simp only [h, Bool.false_eq_true, ↓reduceDIte, Option.isSome_map]
      rw [isSome_findHit_iff htest log]
      constructor
      · exact .inr
      · rintro (hbad | hhits)
        · exact absurd ((htest _ _ _).mpr hbad) h
        · exact hhits

/-- A log has a bad answer exactly when there is one as data. -/
theorem hits_iff_nonempty_hitAt
    {bad : (log : spec.Log) → (x : spec.Query) → Set (spec.range x.1)} {log : spec.Log} :
    log.Hits bad ↔ Nonempty (HitAt bad log) := by
  classical
  refine ⟨fun h => ?_, fun ⟨w⟩ => w.hits⟩
  have hdec : ∀ l x r, decide (r ∈ bad l x) = true ↔ r ∈ bad l x := fun _ _ _ => decide_eq_true_iff
  obtain ⟨w, -⟩ := Option.isSome_iff_exists.mp ((isSome_findHit_iff hdec log).mpr h)
  exact ⟨w⟩

/-! ## The first class of a list that a log hits -/

/-- **A class of bad answers with a test**: the sets of bad answers, and a `Bool` test that takes
exactly the bad answers. -/
structure TestedClass (spec : OracleSpec ι) where
  /-- The bad answers to a query after a log. -/
  bad : (log : spec.Log) → (x : spec.Query) → Set (spec.range x.1)
  /-- The test of a bad answer. -/
  test : spec.Log → (x : spec.Query) → spec.range x.1 → Bool
  /-- The test takes exactly the bad answers. -/
  test_iff : ∀ log x r, test log x r = true ↔ r ∈ bad log x

/-- **The scan of a list of classes**: the first class of the list that the log hits, by its
place in the list, with the bad answer as data. -/
def findClassHit (cs : List (TestedClass spec)) (log : spec.Log) :
    Option (Σ k : Fin cs.length, HitAt (cs.get k).bad log) :=
  (List.finRange cs.length).findSome? fun k =>
    (findHit (cs.get k).bad (cs.get k).test (fun l x r => ((cs.get k).test_iff l x r).mp) log).map
      fun w => ⟨k, w⟩

/-- **The scan of a list of classes finds a class exactly when the log hits one of them.** -/
theorem isSome_findClassHit_iff (cs : List (TestedClass spec)) (log : spec.Log) :
    (findClassHit cs log).isSome ↔ ∃ c ∈ cs, log.Hits c.bad := by
  rw [findClassHit, List.isSome_findSome?, List.any_eq_true]
  constructor
  · rintro ⟨k, -, hk⟩
    rw [Option.isSome_map, isSome_findHit_iff (cs.get k).test_iff] at hk
    exact ⟨cs.get k, List.get_mem cs k, hk⟩
  · rintro ⟨c, hc, hhits⟩
    obtain ⟨k, rfl⟩ := List.get_of_mem hc
    refine ⟨k, List.mem_finRange k, ?_⟩
    rw [Option.isSome_map, isSome_findHit_iff (cs.get k).test_iff]
    exact hhits

/-! ## Two answers that agree, as data -/

/-- The queries to oracle `i` in a log, with their answers. -/
def entriesOf [DecidableEq ι] (log : spec.Log) (i : ι) : List (spec.domain i × spec.range i) :=
  log.filterMap fun e => if h : e.1.1 = i then some (h ▸ e.1.2, h ▸ e.2) else none

/-- A query with its answer is among `entriesOf` exactly if it is in the log. -/
theorem mem_entriesOf [DecidableEq ι] {log : spec.Log} {i : ι} {t : spec.domain i}
    {r : spec.range i} :
    (t, r) ∈ entriesOf log i ↔ (⟨⟨i, t⟩, r⟩ : Σ x : spec.Query, spec.range x.1) ∈ log := by
  simp only [entriesOf, List.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨j, t'⟩, r'⟩, he, h⟩
    by_cases hj : j = i
    · subst hj
      simp only [↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact he
    · simp [hj] at h
  · intro h
    exact ⟨_, h, by simp⟩

/-- **Two answers of an oracle that agree under a function, as data**: two entries of oracle
`i` in the log, of different queries, whose answers have the same image under `f`. -/
structure CollisionAt (log : spec.Log) (i : ι) {β : Type*} (f : spec.range i → β) where
  /-- The first query. -/
  x : spec.domain i
  /-- The second query. -/
  y : spec.domain i
  /-- The answer to the first. -/
  r : spec.range i
  /-- The answer to the second. -/
  r' : spec.range i
  /-- The queries differ. -/
  ne : x ≠ y
  /-- The answers agree under `f`. -/
  eq : f r = f r'
  /-- The first entry is in the log. -/
  mem_x : (⟨⟨i, x⟩, r⟩ : Σ x : spec.Query, spec.range x.1) ∈ log
  /-- The second entry is in the log. -/
  mem_y : (⟨⟨i, y⟩, r'⟩ : Σ x : spec.Query, spec.range x.1) ∈ log

/-- Two answers that agree as data are two answers of the log that agree. -/
theorem CollisionAt.hasProjCollision {log : spec.Log} {i : ι} {β : Type*}
    {f : spec.range i → β} (c : CollisionAt log i f) : log.HasProjCollision i f :=
  ⟨c.x, c.y, c.r, c.r', c.ne, c.eq, c.mem_x, c.mem_y⟩

/-- **The scan for two answers that agree**: the first pair, in the order of the log, of entries
of oracle `i` with different queries whose answers agree under `f`. -/
def findProjCollision [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] (log : spec.Log)
    (i : ι) {β : Type*} [DecidableEq β] (f : spec.range i → β) : Option (CollisionAt log i f) :=
  match h : ((entriesOf log i).flatMap fun a => (entriesOf log i).map fun b => (a, b)).find?
      fun ab => decide (ab.1.1 ≠ ab.2.1 ∧ f ab.1.2 = f ab.2.2) with
  | some ab =>
    have hmem := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    have hab : ab.1 ∈ entriesOf log i ∧ ab.2 ∈ entriesOf log i := by
      obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp hmem
      obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hb
      exact ⟨ha, hb'⟩
    have hdec : ab.1.1 ≠ ab.2.1 ∧ f ab.1.2 = f ab.2.2 := of_decide_eq_true hp
    some ⟨ab.1.1, ab.2.1, ab.1.2, ab.2.2, hdec.1, hdec.2, mem_entriesOf.mp hab.1,
      mem_entriesOf.mp hab.2⟩
  | none => none

/-- **The scan finds two answers that agree exactly when the log has them.** -/
theorem isSome_findProjCollision_iff [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]
    (log : spec.Log) (i : ι) {β : Type*} [DecidableEq β] (f : spec.range i → β) :
    (findProjCollision log i f).isSome ↔ log.HasProjCollision i f := by
  constructor
  · intro h
    obtain ⟨c, -⟩ := Option.isSome_iff_exists.mp h
    exact c.hasProjCollision
  · rintro ⟨x, y, r, r', hne, heq, hx, hy⟩
    unfold findProjCollision
    split
    · rfl
    · rename_i hnone
      have := List.find?_eq_none.mp hnone ((x, r), (y, r'))
        (List.mem_flatMap.mpr ⟨(x, r), mem_entriesOf.mpr hx,
          List.mem_map.mpr ⟨(y, r'), mem_entriesOf.mpr hy, rfl⟩⟩)
      exact absurd (decide_eq_true ⟨hne, heq⟩) this

/-- A collision is a collision under the identity. -/
theorem hasCollision_iff_hasProjCollision (log : spec.Log) (i : ι) :
    log.HasCollision i ↔ log.HasProjCollision i id := by
  constructor
  · rintro ⟨x, y, r, hne, hx, hy⟩
    exact ⟨x, y, r, r, hne, rfl, hx, hy⟩
  · rintro ⟨x, y, r, r', hne, heq, hx, hy⟩
    exact ⟨x, y, r, hne, hx, (show r' = r from heq.symm) ▸ hy⟩

/-- **The scan for two answers that are the same**: `findProjCollision` under the identity. -/
def findCollision [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]
    [∀ i, DecidableEq (spec.range i)] (log : spec.Log) (i : ι) :
    Option (CollisionAt log i id) :=
  findProjCollision log i id

/-- The scan finds two answers that are the same exactly when the log has a collision. -/
theorem isSome_findCollision_iff [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]
    [∀ i, DecidableEq (spec.range i)] (log : spec.Log) (i : ι) :
    (findCollision log i).isSome ↔ log.HasCollision i := by
  rw [findCollision, isSome_findProjCollision_iff, hasCollision_iff_hasProjCollision]

end OracleSpec.Log

end PQZcash.Oracle
