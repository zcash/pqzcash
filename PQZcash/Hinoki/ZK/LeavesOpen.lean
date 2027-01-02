module

public import PQZcash.Hinoki.ZK.LeavesTrees

@[expose] public section

/-!
# Hiding of salted leaves when some are opened early

An attempt of the prover commits twice, as in `LeavesTrees.lean`. Here it also opens twice. The
first opening reveals the salts of some positions before the attempt is over, and the attempt
goes on with oracle queries that may contain these salts. The second opening is at the end. This
file proves the hiding of the salted leaves for such attempts and for a loop of them on one
cache.

## The model

* `honestCont₃` is one honest attempt on a cache. It hashes the first columns, runs `mid₁`, hashes
  the second columns, runs `mid₂`, which chooses the positions `I₁` of the first opening, runs
  `mid₃` on the salts of `I₁`, which chooses the positions `I₂`, and runs the last phase `post`
  on the salts of `I₁ ∪ I₂`. Both sets are results of oracle computations, so the opened
  positions are adaptive, and `I₂` may depend on the salts of `I₁`.
* `delayedCont₃` is the attempt with delayed leaves. It draws the digests of each commitment
  where the honest attempt hashes its columns. It draws the salts at the first opening and programs
  the leaf oracle at the salted columns of `I₁`. It runs `mid₃`, programs the leaf oracle at the
  salted columns of `I₂ \ I₁`, and runs `post`. Its trace is an `OpenTrace`.
* `honestLoop₃` and `delayedLoop₃` are the loops of `c` such attempts. An attempt may fail in
  each of its three stages. An attempt that fails in the third stage has opened `I₁`: in the
  delayed loop its programmed leaves stay in the cache.

## The results

`delayedLeaves₃_cache_error_bound`: from a cache with `c₁` entries of the leaf oracle, the two
attempts are within `((m₁ + m₂) * (c₁ + qa ℓ + qb ℓ + qc ℓ + q₃ ℓ) + C(m₁ + m₂, 2)) / |Salt|`.
This is the bound of `LeavesTrees.lean` with the queries `qc` of the stage between the openings
added.

`honestLoop₃_twoPhase_error_bound`: in the two-phase experiment the two loops are within

  `(c * m * (q₁ ℓ + q₃ ℓ) + C(c * m, 2) + C(c, 2) * (m * m)) / |Salt|`, with `m = m₁ + m₂`,

if the stages of an attempt do not ask the leaf oracle. The first two terms count the salted columns
of both trees of all attempts, as `honestLoop_twoPhase_error_bound` of `LeavesRetry.lean` does for
one tree. The third counts each salted column of an attempt against each leaf that an earlier
attempt opened before it failed.

## The proof

* `expect_honestTail_le` and `expect_delayedTail₃_le` are the couplings from the first opening
  on. They use the coupling of `Program.lean` for hidden entries twice: for `mid₃` with the
  leaves outside `I₁` hidden, and for `post` with the leaves outside `I₁ ∪ I₂` hidden.
  `expect_honestCont₃_le` and `expect_delayedCont₃_le` add the two couplings of `LeavesTrees.lean`
  before the first opening.
* The bad event `OpenTrace.Bad` is bounded in two parts (`openTail_bad_prob_le`). Up to the end
  of `mid₃` the run is `delayedTail` of `Trees.lean` with `mid₃` as its last phase, so
  `delayedTail_bad_prob_le` applies. For `post`, `coord_prob_le` averages over the salt of one
  position: if the position is in `I₁` or `I₂` there is nothing to bound, and otherwise neither
  `mid₃` nor `post` reads its salt (`toOuterMeasure_lateSalts_congr`).
* `honestLoop₃_cache_error_bound` is the induction over the attempts. The cache of the later
  attempts has up to `m₁ + m₂` more leaf entries after a failure
  (`count_of_delayedTry₃_none`).

## What is not covered

* Stages that ask the leaf oracle, more than two commitments, and more than two openings.
* A bound that uses the size of `I₁`. The third term has `m * m` where `m * |I₁|` would do.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

/-! ## From the first opening on -/

section Tail

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {ℓ : ι} {Salt Row : Type} {m : ℕ}
  [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [Fintype Salt] [Nonempty Salt]
  (enc : Salt → Row → spec.domain ℓ) {Aux₂ Aux' β : Type}

/-- The closed positions are listed once. -/
theorem nodup_hiddenList (I : Finset (Fin m)) : (hiddenList I).Nodup :=
  (List.nodup_finRange m).filter _

/-- The positions that a first opening `I₁` leaves closed are those that a second opening `I₂`
leaves closed, and the positions that the second opening adds. -/
theorem hiddenList_perm_union (I₁ I₂ : Finset (Fin m)) :
    (hiddenList I₁).Perm (hiddenList (I₁ ∪ I₂) ++ openedList (I₂ \ I₁)) := by
  refine (List.perm_ext_iff_of_nodup (nodup_hiddenList I₁) ?_).mpr fun j => ?_
  · refine List.Nodup.append (nodup_hiddenList _)
      (List.nodup_reverse.mpr ((List.nodup_finRange m).filter _)) fun j hj hj' => ?_
    exact mem_hiddenList.mp hj
      (Finset.mem_union_right _ (Finset.mem_sdiff.mp (mem_openedList.mp hj')).1)
  · rw [List.mem_append, mem_hiddenList, mem_hiddenList, mem_openedList, Finset.mem_union,
      Finset.mem_sdiff]
    constructor
    · intro h
      by_cases h₂ : j ∈ I₂
      · exact Or.inr ⟨h₂, h⟩
      · exact Or.inl fun hh => hh.elim h h₂
    · rintro (h | h)
      · exact fun hh => h (Or.inl hh)
      · exact h.2

omit [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)] [Fintype Salt]
  [Nonempty Salt] in
/-- The delayed opening of the positions `I` succeeds if their leaf inputs are distinct and not
in the cache. It adds their entries. `installAll_openedEntries` of `Trees.lean` asks for all
leaf inputs to be fresh, which fails at a second opening. -/
theorem installAll_openedEntries_of_fresh {rows : Fin m → Row} {s : Fin m → Salt}
    {d : Fin m → spec.range ℓ} (hinj : Function.Injective (leafInputs enc rows s))
    {r : spec.Log} (I : Finset (Fin m))
    (hfresh : ∀ j ∈ I, (⟨ℓ, leafInputs enc rows s j⟩ : spec.Query) ∉ r.keys) :
    ProgComp.installAll (openedEntries enc I (fun j _ => rows j) s d) r =
      some (entriesAt ℓ (openedList I) (leafInputs enc rows s) d ++ r) := by
  rw [openedEntries_eq, ProgComp.installAll_of_fresh
    (nodupKeys_entriesAt hinj ((List.nodup_finRange m).filter _)) fun y hy => ?_]
  · rw [openedList, entriesAt, entriesAt, List.map_reverse]
  · obtain ⟨j, hj, rfl⟩ := mem_keys_entriesAt.mp hy
    exact hfresh j (by simpa using hj)

/-- What a run with two openings leaves for the analysis: the columns, the salts, the positions
`opened₁` of the first opening, the cache when it starts, and the rest of the run in `tail`. The
tail is `none` if the first opening failed to program an input. Otherwise it has the result of
the stage between the openings, with the positions of the second opening first, the cache after
that stage, and the observer's result with the final cache, or `none` if the second opening
failed. -/
structure OpenTrace (spec : OracleSpec.{uι, ud, 0} ι) (Salt Row : Type) (m : ℕ) (Aux' β : Type)
    where
  /-- The columns of both commitments. -/
  rows : Fin m → Row
  /-- The salts. -/
  salts : Fin m → Salt
  /-- The positions of the first opening. -/
  opened₁ : Finset (Fin m)
  /-- The cache when the first opening starts. -/
  midLog : spec.Log
  /-- The run from the first opening on. -/
  tail : Option (((Finset (Fin m) × Aux') × spec.Log) × Option (β × spec.Log))

/-- The observer's result in a trace, or `none` if an opening failed. -/
def OpenTrace.result (tr : OpenTrace spec Salt Row m Aux' β) : Option β :=
  (tr.tail.bind Prod.snd).map Prod.fst

/-- The bad event of a run with two openings. Two leaf inputs coincide, or a leaf input was in
the cache when the first opening started, or the input of a position outside the first opening is
in the cache when the second opening starts, or the input of a position that stayed closed is in
the final cache. `openTail_bad_prob_le` bounds its probability. -/
def OpenTrace.Bad (enc : Salt → Row → spec.domain ℓ) (tr : OpenTrace spec Salt Row m Aux' β) :
    Prop :=
  ¬Function.Injective (leafInputs enc tr.rows tr.salts) ∨
    (∃ j, (⟨ℓ, leafInputs enc tr.rows tr.salts j⟩ : spec.Query) ∈ tr.midLog.keys) ∨
    ∃ y ∈ tr.tail,
      (∃ j ∉ tr.opened₁, (⟨ℓ, leafInputs enc tr.rows tr.salts j⟩ : spec.Query) ∈ y.1.2.keys) ∨
      ∃ v ∈ y.2, ∃ j ∉ tr.opened₁ ∪ y.1.1.1,
        (⟨ℓ, leafInputs enc tr.rows tr.salts j⟩ : spec.Query) ∈ v.2.keys

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [Fintype Salt] [Nonempty Salt] in
/-- A run is bad if, before the first opening, two leaf inputs coincide or one is in the
cache. -/
theorem OpenTrace.bad_of_start {rows : Fin m → Row} {s : Fin m → Salt} {l₁ : spec.Log}
    (hbad : ¬(Function.Injective (leafInputs enc rows s) ∧
      ∀ j, (⟨ℓ, leafInputs enc rows s j⟩ : spec.Query) ∉ l₁.keys))
    (I : Finset (Fin m)) (new : spec.Log)
    (t : Option (((Finset (Fin m) × Aux') × spec.Log) × Option (β × spec.Log))) :
    OpenTrace.Bad enc (⟨rows, s, I, new ++ l₁, t⟩ : OpenTrace spec Salt Row m Aux' β) := by
  by_cases hinj : Function.Injective (leafInputs enc rows s)
  · obtain ⟨j, hj⟩ := not_forall.mp (not_and.mp hbad hinj)
    exact Or.inr (Or.inl ⟨j, by simp [not_not.mp hj]⟩)
  · exact Or.inl hinj

/-- The honest attempt from the first opening on, from the cache `l` and for the salts `s`: run
`mid₃` on the salts of `I₁`, then the last phase on the salts of both openings. -/
noncomputable def honestTail
    (mid₃ : (Fin m → Option Salt) → Aux₂ → MultiOracleComp spec (Finset (Fin m) × Aux'))
    (post : (Fin m → Option Salt) → Aux' → MultiOracleComp spec β) (I₁ : Finset (Fin m))
    (aux₂ : Aux₂) (l : spec.Log) (s : Fin m → Salt) : PMF (Option β) :=
  ((mid₃ (reveal I₁ s) aux₂).runRandom l).bind fun u =>
    ((post (reveal (I₁ ∪ u.1.1) s) u.1.2).runRandom u.2).map fun v => some v.1

/-- The attempt with delayed leaves from the first opening on, from the cache `l₂` and for the
salts `s`: install the leaves of `I₁`, run `mid₃`, install the leaves of the second opening that
are not installed yet, and run the last phase. Each half is `delayedTail` of `Trees.lean`. -/
noncomputable def openTail
    (mid₃ : (Fin m → Option Salt) → Aux₂ → MultiOracleComp spec (Finset (Fin m) × Aux'))
    (post : (Fin m → Option Salt) → Aux' → MultiOracleComp spec β) (rows : Fin m → Row)
    (d : Fin m → spec.range ℓ) (I₁ : Finset (Fin m)) (aux₂ : Aux₂) (l₂ : spec.Log)
    (s : Fin m → Salt) :
    PMF (Option (((Finset (Fin m) × Aux') × spec.Log) × Option (β × spec.Log))) :=
  (delayedTail enc mid₃ rows d I₁ aux₂ l₂ s).bind fun o =>
    match o with
    | none => PMF.pure none
    | some u =>
      (delayedTail enc (fun _ => post (reveal (I₁ ∪ u.1.1) s)) rows d (u.1.1 \ I₁) u.1.2 u.2
        s).map fun res => some (u, res)

variable {mid₃ : (Fin m → Option Salt) → Aux₂ → MultiOracleComp spec (Finset (Fin m) × Aux')}
  {post : (Fin m → Option Salt) → Aux' → MultiOracleComp spec β}

omit [Fintype Salt] [Nonempty Salt] in
/-- **From the first opening on, the honest attempt is below the delayed attempt, up to the bad
event.** The two caches differ by the leaf entries at the positions `J`, which the honest cache
has. The positions `I₁` are among them and their inputs are distinct. A score `φ ≤ 1` of the
honest result has expectation at most that of a score `ψ` of the trace, if `ψ` is at least `φ`
of the result in the trace and at least `1` on bad traces. The two couplings are stepped through
in the body. -/
theorem expect_honestTail_le {φ : Option β → ℝ≥0∞}
    {ψ : OpenTrace spec Salt Row m Aux' β → ℝ≥0∞} (hφ : ∀ o, φ o ≤ 1)
    (hφψ : ∀ tr : OpenTrace spec Salt Row m Aux' β, φ tr.result ≤ ψ tr)
    (hψ : ∀ tr : OpenTrace spec Salt Row m Aux' β, tr.Bad enc → 1 ≤ ψ tr)
    {rows : Fin m → Row} {s : Fin m → Salt} {d : Fin m → spec.range ℓ}
    (hinj : Function.Injective (leafInputs enc rows s)) {J : List (Fin m)} (hJ : J.Nodup)
    (hall : ∀ j, j ∈ J) (I₁ : Finset (Fin m)) (aux₂ : Aux₂) {l₃ r₃ : spec.Log}
    (hrel : HiddenIn (entriesAt ℓ J (leafInputs enc rows s) d) l₃ r₃)
    (hclean : Unasked (entriesAt ℓ J (leafInputs enc rows s) d) r₃) :
    expect (honestTail mid₃ post I₁ aux₂ l₃ s) φ ≤
      expect (openTail enc mid₃ post rows d I₁ aux₂ r₃ s) fun t => ψ ⟨rows, s, I₁, r₃, t⟩ := by
  have hperm : J.Perm (hiddenList I₁ ++ openedList I₁) :=
    ((List.perm_ext_iff_of_nodup hJ (List.nodup_reverse.mpr (List.nodup_finRange _))).mpr
      fun j => by simp [hall]).trans (finRange_perm_hidden_opened I₁)
  rw [honestTail, openTail, delayedTail, installAll_openedEntries_of_fresh enc hinj I₁
    fun j _ => unasked_entriesAt.mp hclean j (hall j)]
  dsimp only
  rw [expect_bind, expect_bind, expect_map]
  -- The stage between the openings: the leaves outside `I₁` are hidden.
  refine expect_runRandom_le_of_hidden
    (h := entriesAt ℓ (hiddenList I₁) (leafInputs enc rows s) d)
    (fun u => ?_) (fun u l₄ r₄ hrel₄ hclean₄ => ?_) (fun u r₄ hr => ?_) _
    (hiddenIn_entriesAt_split hinj hJ hperm hrel) (unasked_entriesAt_split hinj hJ hperm hclean)
  · rw [expect_map]
    exact expect_le_one fun v _ => hφ _
  · -- The second opening succeeds, and the leaves outside `I₁ ∪ I₂` stay hidden.
    dsimp only
    rw [expect_map, expect_map, delayedTail, installAll_openedEntries_of_fresh enc hinj
      (u.1 \ I₁) fun j hj => unasked_entriesAt.mp hclean₄ j
        (mem_hiddenList.mpr (Finset.mem_sdiff.mp hj).2)]
    dsimp only
    rw [expect_map]
    refine expect_runRandom_le_of_hidden
      (h := entriesAt ℓ (hiddenList (I₁ ∪ u.1)) (leafInputs enc rows s) d)
      (fun v => hφ _) (fun b l r _ _ => hφψ ⟨rows, s, I₁, r₃, some ((u, r₄), some (b, r))⟩)
      (fun b r hr => hψ _ ?_) _
      (hiddenIn_entriesAt_split hinj (nodup_hiddenList I₁) (hiddenList_perm_union I₁ u.1) hrel₄)
      (unasked_entriesAt_split hinj (nodup_hiddenList I₁) (hiddenList_perm_union I₁ u.1) hclean₄)
    obtain ⟨j, hj₁, hj₂, hmem⟩ : ∃ j ∉ I₁, j ∉ u.1 ∧
        (⟨ℓ, leafInputs enc rows s j⟩ : spec.Query) ∈ r.keys := by
      simpa [unasked_entriesAt] using hr
    exact Or.inr (Or.inr ⟨_, rfl, Or.inr ⟨(b, r), rfl, j,
      fun h => (Finset.mem_union.mp h).elim hj₁ hj₂, hmem⟩⟩)
  · -- A leaf outside `I₁` was asked between the openings: every trace is bad.
    dsimp only
    rw [expect_map]
    refine one_le_expect fun res _ => hψ _ (Or.inr (Or.inr ⟨_, rfl, Or.inl ?_⟩))
    obtain ⟨j, hj, hmem⟩ : ∃ j ∈ hiddenList I₁,
        (⟨ℓ, leafInputs enc rows s j⟩ : spec.Query) ∈ r₄.keys := by
      simpa [unasked_entriesAt] using hr
    exact ⟨j, mem_hiddenList.mp hj, hmem⟩

omit [Fintype Salt] [Nonempty Salt] in
/-- **From the first opening on, the delayed attempt without the bad event is below the honest
attempt.** As `expect_honestTail_le`, in the other direction: a score `ψ` of the trace that
vanishes on bad traces has expectation at most that of a score `φ` of the honest result, if `ψ`
is at most `φ` of the result in the trace. -/
theorem expect_delayedTail₃_le {φ : Option β → ℝ≥0∞}
    {ψ : OpenTrace spec Salt Row m Aux' β → ℝ≥0∞}
    (hψφ : ∀ tr : OpenTrace spec Salt Row m Aux' β, ψ tr ≤ φ tr.result)
    (hψ : ∀ tr : OpenTrace spec Salt Row m Aux' β, tr.Bad enc → ψ tr = 0)
    {rows : Fin m → Row} {s : Fin m → Salt} {d : Fin m → spec.range ℓ}
    (hinj : Function.Injective (leafInputs enc rows s)) {J : List (Fin m)} (hJ : J.Nodup)
    (hall : ∀ j, j ∈ J) (I₁ : Finset (Fin m)) (aux₂ : Aux₂) {l₃ r₃ : spec.Log}
    (hrel : HiddenIn (entriesAt ℓ J (leafInputs enc rows s) d) l₃ r₃)
    (hclean : Unasked (entriesAt ℓ J (leafInputs enc rows s) d) r₃) :
    (expect (openTail enc mid₃ post rows d I₁ aux₂ r₃ s) fun t => ψ ⟨rows, s, I₁, r₃, t⟩) ≤
      expect (honestTail mid₃ post I₁ aux₂ l₃ s) φ := by
  have hperm : J.Perm (hiddenList I₁ ++ openedList I₁) :=
    ((List.perm_ext_iff_of_nodup hJ (List.nodup_reverse.mpr (List.nodup_finRange _))).mpr
      fun j => by simp [hall]).trans (finRange_perm_hidden_opened I₁)
  rw [honestTail, openTail, delayedTail, installAll_openedEntries_of_fresh enc hinj I₁
    fun j _ => unasked_entriesAt.mp hclean j (hall j)]
  dsimp only
  rw [expect_bind, expect_bind, expect_map]
  refine expect_runRandom_ge_of_hidden
    (h := entriesAt ℓ (hiddenList I₁) (leafInputs enc rows s) d)
    (fun u l₄ r₄ hrel₄ hclean₄ => ?_) (fun u r₄ hr => ?_) _
    (hiddenIn_entriesAt_split hinj hJ hperm hrel) (unasked_entriesAt_split hinj hJ hperm hclean)
  · dsimp only
    rw [expect_map, expect_map, delayedTail, installAll_openedEntries_of_fresh enc hinj
      (u.1 \ I₁) fun j hj => unasked_entriesAt.mp hclean₄ j
        (mem_hiddenList.mpr (Finset.mem_sdiff.mp hj).2)]
    dsimp only
    rw [expect_map]
    refine expect_runRandom_ge_of_hidden
      (h := entriesAt ℓ (hiddenList (I₁ ∪ u.1)) (leafInputs enc rows s) d)
      (fun b l r _ _ => hψφ ⟨rows, s, I₁, r₃, some ((u, r₄), some (b, r))⟩)
      (fun b r hr => hψ _ ?_) _
      (hiddenIn_entriesAt_split hinj (nodup_hiddenList I₁) (hiddenList_perm_union I₁ u.1) hrel₄)
      (unasked_entriesAt_split hinj (nodup_hiddenList I₁) (hiddenList_perm_union I₁ u.1) hclean₄)
    obtain ⟨j, hj₁, hj₂, hmem⟩ : ∃ j ∉ I₁, j ∉ u.1 ∧
        (⟨ℓ, leafInputs enc rows s j⟩ : spec.Query) ∈ r.keys := by
      simpa [unasked_entriesAt] using hr
    exact Or.inr (Or.inr ⟨_, rfl, Or.inr ⟨(b, r), rfl, j,
      fun h => (Finset.mem_union.mp h).elim hj₁ hj₂, hmem⟩⟩)
  · dsimp only
    rw [expect_map]
    refine expect_eq_zero fun res _ => hψ _ (Or.inr (Or.inr ⟨_, rfl, Or.inl ?_⟩))
    obtain ⟨j, hj, hmem⟩ : ∃ j ∈ hiddenList I₁,
        (⟨ℓ, leafInputs enc rows s j⟩ : spec.Query) ∈ r₄.keys := by
      simpa [unasked_entriesAt] using hr
    exact ⟨j, mem_hiddenList.mp hj, hmem⟩

/-! ### The probability of the bad event -/

omit [Fintype Salt] [Nonempty Salt] in
/-- Up to the end of the stage between the openings, the run is `delayedTail` with that stage as
its last phase. -/
theorem openTail_map_fst (rows : Fin m → Row) (d : Fin m → spec.range ℓ) (I₁ : Finset (Fin m))
    (aux₂ : Aux₂) (l₂ : spec.Log) (s : Fin m → Salt) :
    (openTail enc mid₃ post rows d I₁ aux₂ l₂ s).map (Option.map Prod.fst) =
      delayedTail enc mid₃ rows d I₁ aux₂ l₂ s := by
  rw [openTail, PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure (delayedTail enc mid₃ rows d I₁ aux₂ l₂ s)]
  refine congrArg _ (funext fun o => ?_)
  cases o with
  | none => simp [PMF.pure_map]
  | some u =>
    simp only [PMF.map_comp]
    change PMF.map (Function.const _ (some u)) _ = _
    exact PMF.map_const _ _

/-- The salts that make position `j` bad in the last phase, for the other salts `s` and the
tail `t` of the run: if `j` is in neither opening, those whose salted column enters the cache
after the second opening without being a leaf that it installs. -/
def lateSalts (enc : Salt → Row → spec.domain ℓ) (rows : Fin m → Row) (d : Fin m → spec.range ℓ)
    (I₁ : Finset (Fin m)) (j : Fin m) (s : Fin m → Salt)
    (t : Option (((Finset (Fin m) × Aux') × spec.Log) × Option (β × spec.Log))) : Set Salt :=
  {a | ∃ y ∈ t, j ∉ I₁ ∪ y.1.1.1 ∧ ∃ v ∈ y.2,
    (⟨ℓ, enc a (rows j)⟩ : spec.Query) ∈ v.2.keys ∧
    (⟨ℓ, enc a (rows j)⟩ : spec.Query) ∉
      (entriesAt ℓ (openedList (y.1.1.1 \ I₁)) (leafInputs enc rows s) d).keys ∧
    (⟨ℓ, enc a (rows j)⟩ : spec.Query) ∉ y.1.2.keys}

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [Fintype Salt] [Nonempty Salt] in
/-- A bad run is bad up to the end of the stage between the openings, as a trace of
`Trees.lean`, or the salt of some position is one of its `lateSalts`. -/
theorem OpenTrace.bad_cases {rows : Fin m → Row} {d : Fin m → spec.range ℓ}
    {I₁ : Finset (Fin m)} {l₂ : spec.Log} {s : Fin m → Salt}
    {t : Option (((Finset (Fin m) × Aux') × spec.Log) × Option (β × spec.Log))}
    (h : OpenTrace.Bad enc (⟨rows, s, I₁, l₂, t⟩ : OpenTrace spec Salt Row m Aux' β)) :
    DelayedTrace.Bad enc (⟨rows, s, I₁, l₂, t.map Prod.fst⟩ :
        DelayedTrace spec Salt Row m (Finset (Fin m) × Aux')) ∨
      ∃ j, s j ∈ lateSalts enc rows d I₁ j s t := by
  rcases h with h | h | ⟨y, hy, ⟨j, hj, hmem⟩ | ⟨v, hv, j, hj, hmem⟩⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr ⟨y.1, Option.mem_map_of_mem Prod.fst hy, j, hj, hmem⟩))
  · by_cases h₁ : (⟨ℓ, leafInputs enc rows s j⟩ : spec.Query) ∈ y.1.2.keys
    · exact Or.inl (Or.inr (Or.inr ⟨y.1, Option.mem_map_of_mem Prod.fst hy, j,
        fun hh => hj (Finset.mem_union_left _ hh), h₁⟩))
    by_cases h₂ : (⟨ℓ, leafInputs enc rows s j⟩ : spec.Query) ∈
        (entriesAt ℓ (openedList (y.1.1.1 \ I₁)) (leafInputs enc rows s) d).keys
    · -- The input of a closed position equals that of an opened one: two inputs coincide.
      obtain ⟨i, hi, heq⟩ := mem_keys_entriesAt.mp h₂
      refine Or.inl (Or.inl fun hinj => hj ?_)
      have hij : i = j := hinj (eq_of_heq (Sigma.mk.inj heq).2)
      exact hij ▸ Finset.mem_union_right _ (Finset.mem_sdiff.mp (mem_openedList.mp hi)).1
    · exact Or.inr ⟨j, y, hy, hj, v, hv, hmem, h₂, h₁⟩

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [Fintype Salt] [Nonempty Salt] in
/-- The entries at positions other than `j` do not read the salt of `j`. -/
theorem entriesAt_leafInputs_congr (rows : Fin m → Row) (d : Fin m → spec.range ℓ)
    {J : List (Fin m)} {j : Fin m} (hj : j ∉ J) {s s' : Fin m → Salt}
    (hs : ∀ i, i ≠ j → s i = s' i) :
    entriesAt ℓ J (leafInputs enc rows s) d = entriesAt ℓ J (leafInputs enc rows s') d :=
  List.map_congr_left fun i hi => by
    rw [leafInputs, leafInputs, hs i fun h => hj (h ▸ hi)]

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [Fintype Salt] [Nonempty Salt] in
/-- An opening of positions other than `j` does not reveal the salt of `j`. -/
theorem reveal_congr {I : Finset (Fin m)} {j : Fin m} (hj : j ∉ I) {s s' : Fin m → Salt}
    (hs : ∀ i, i ≠ j → s i = s' i) : reveal I s = reveal I s' := by
  funext i
  by_cases hi : i ∈ I
  · simp [reveal, hi, hs i fun h => hj (h ▸ hi)]
  · simp [reveal, hi]

omit [Fintype Salt] [Nonempty Salt] in
/-- The end of a run that opens positions other than `j` does not read the salt of `j`. -/
theorem delayedTail_congr_salts {γ A : Type}
    (P : (Fin m → Option Salt) → A → MultiOracleComp spec γ) (rows : Fin m → Row)
    (d : Fin m → spec.range ℓ) {I : Finset (Fin m)} (a : A) (l₂ : spec.Log) {j : Fin m}
    (hj : j ∉ I) {s s' : Fin m → Salt} (hs : ∀ i, i ≠ j → s i = s' i) :
    delayedTail enc P rows d I a l₂ s = delayedTail enc P rows d I a l₂ s' := by
  rw [delayedTail, delayedTail, openedEntries_eq, openedEntries_eq,
    entriesAt_leafInputs_congr enc rows d (by simpa using hj) hs, reveal_congr hj hs]

omit [Fintype Salt] [Nonempty Salt] in
/-- The chance that a value is one of the `lateSalts` of position `j` does not depend on the
salt of `j`. If `j` is in the first opening there are none. Otherwise the stage between the
openings does not read the salt, and for each of its results either `j` is in the second opening
and there are none, or the last phase does not read the salt. -/
theorem toOuterMeasure_lateSalts_congr (rows : Fin m → Row) (d : Fin m → spec.range ℓ)
    (I₁ : Finset (Fin m)) (aux₂ : Aux₂) (l₂ : spec.Log) (j : Fin m) {s s' : Fin m → Salt}
    (hs : ∀ i, i ≠ j → s i = s' i) (a : Salt) :
    (openTail enc mid₃ post rows d I₁ aux₂ l₂ s).toOuterMeasure
        {t | a ∈ lateSalts enc rows d I₁ j s t} =
      (openTail enc mid₃ post rows d I₁ aux₂ l₂ s').toOuterMeasure
        {t | a ∈ lateSalts enc rows d I₁ j s' t} := by
  by_cases hj : j ∈ I₁
  · have hset (t' : Fin m → Salt) :
        {t : Option (((Finset (Fin m) × Aux') × spec.Log) × Option (β × spec.Log)) |
          a ∈ lateSalts enc rows d I₁ j t' t} = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ⟨y, _, hy, _⟩ => hy (Finset.mem_union_left _ hj)
    rw [hset, hset, measure_empty, measure_empty]
  · rw [← expect_indicator, ← expect_indicator, openTail, openTail,
      delayedTail_congr_salts enc mid₃ rows d aux₂ l₂ hj hs, expect_bind, expect_bind]
    refine expect_congr fun o _ => ?_
    cases o with
    | none => simp [lateSalts]
    | some u =>
      dsimp only
      rw [expect_map, expect_map]
      by_cases hj₂ : j ∈ u.1.1
      · have hzero (t' : Fin m → Salt) (res : Option (β × spec.Log)) :
            ({t | a ∈ lateSalts enc rows d I₁ j t' t} : Set _).indicator
              (fun _ => (1 : ℝ≥0∞)) (some (u, res)) = 0 :=
          Set.indicator_of_notMem (fun h => by
            obtain ⟨y, hy, hjy, -⟩ := h
            obtain rfl := Option.some.inj hy
            exact hjy (Finset.mem_union_right _ hj₂)) _
        simp only [hzero, expect_const]
      · have hj' : j ∉ I₁ ∪ u.1.1 := fun h => (Finset.mem_union.mp h).elim hj hj₂
        have hjd : j ∉ u.1.1 \ I₁ := fun h => hj₂ (Finset.mem_sdiff.mp h).1
        rw [reveal_congr hj' hs,
          delayedTail_congr_salts enc _ rows d u.1.2 u.2 hjd hs]
        refine expect_congr fun res _ => ?_
        have hiff : some (u, res) ∈ {t | a ∈ lateSalts enc rows d I₁ j s t} ↔
            some (u, res) ∈ {t | a ∈ lateSalts enc rows d I₁ j s' t} := by
          simp only [lateSalts, Set.mem_ofPred_eq, Option.mem_def, Option.some.injEq,
            exists_eq_left', entriesAt_leafInputs_congr enc rows d
              (J := openedList (u.1.1 \ I₁)) (fun h => hjd (mem_openedList.mp h)) hs]
        by_cases hmem : some (u, res) ∈ {t | a ∈ lateSalts enc rows d I₁ j s t}
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.mp hmem)]
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem fun h => hmem (hiff.mpr h)]

omit [Nonempty Salt] in
/-- Each position has at most one of the `lateSalts` for each query of the last phase to the
leaf oracle. -/
theorem ncard_lateSalts_le (henc : ∀ row, Function.Injective fun a => enc a row) {q₃ : ι → ℕ}
    (hpost : ∀ salts aux', (post salts aux').QueryBound q₃) (rows : Fin m → Row)
    (d : Fin m → spec.range ℓ) (I₁ : Finset (Fin m)) (aux₂ : Aux₂) (l₂ : spec.Log) (j : Fin m)
    (s : Fin m → Salt)
    {t : Option (((Finset (Fin m) × Aux') × spec.Log) × Option (β × spec.Log))}
    (ht : t ∈ (openTail enc mid₃ post rows d I₁ aux₂ l₂ s).support) :
    (lateSalts enc rows d I₁ j s t).ncard ≤ q₃ ℓ := by
  classical
  -- The entries that the last phase adds.
  obtain ⟨newLog, hcount, hnew⟩ : ∃ newLog : spec.Log, newLog.count ℓ ≤ q₃ ℓ ∧
      ∀ a ∈ lateSalts enc rows d I₁ j s t,
        (⟨ℓ, enc a (rows j)⟩ : spec.Query) ∈ newLog.keys := by
    rw [openTail] at ht
    obtain ⟨o, -, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    cases o with
    | none =>
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp ht
      exact ⟨[], Nat.zero_le _, fun a ⟨y, hy, _⟩ => by cases hy⟩
    | some u =>
      obtain ⟨res, hres, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
      rw [delayedTail] at hres
      split at hres
      · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hres
        refine ⟨[], Nat.zero_le _, fun a ⟨y, hy, _, v, hv, _⟩ => ?_⟩
        obtain rfl := Option.some.inj hy
        cases hv
      · rename_i l' hinstall
        obtain ⟨-, -, rfl⟩ := ProgComp.fresh_of_installAll hinstall
        obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hres
        obtain ⟨newLog, hv₂, hcount⟩ := exists_append_of_mem_support (hpost _ _) hv
        refine ⟨newLog, hcount ℓ, ?_⟩
        rintro a ⟨y, hy, -, v', hv', hmem, hopened, hold⟩
        obtain rfl := Option.some.inj hy
        obtain rfl : v = v' := Option.some.inj hv'
        rw [hv₂, openedEntries_eq, List.keys_append, List.keys_append, List.mem_append,
          List.mem_append] at hmem
        rcases hmem with hmem | hmem | hmem
        · exact hmem
        · refine absurd ?_ hopened
          rwa [openedList, entriesAt, List.map_reverse]
        · exact absurd hmem hold
  exact (Set.ncard_le_ncard fun a ha => hnew a ha).trans
    ((ncard_keys_le newLog ℓ (fun a => enc a (rows j)) (henc (rows j))).trans hcount)

/-- **The bad event from the first opening on.** For fixed columns, digests, positions `I₁` and
cache `l₂` with at most `c₂` entries of the leaf oracle, the salts make the run bad with
probability at most `(m * (c₂ + qc ℓ + q₃ ℓ) + C(m, 2)) / |Salt|`. Here `qc` bounds the queries
of the stage between the openings and `q₃` those of the last phase. -/
theorem openTail_bad_prob_le (henc : ∀ row, Function.Injective fun a => enc a row)
    {qc q₃ : ι → ℕ} (hmid₃ : ∀ salts aux₂, (mid₃ salts aux₂).QueryBound qc)
    (hpost : ∀ salts aux', (post salts aux').QueryBound q₃) (rows : Fin m → Row)
    (d : Fin m → spec.range ℓ) (I₁ : Finset (Fin m)) (aux₂ : Aux₂) {l₂ : spec.Log} {c₂ : ℕ}
    (hl₂ : l₂.count ℓ ≤ c₂) :
    ((uniform (Fin m → Salt)).bind fun s =>
      (openTail enc mid₃ post rows d I₁ aux₂ l₂ s).map fun t =>
        (⟨rows, s, I₁, l₂, t⟩ : OpenTrace spec Salt Row m Aux' β)).toOuterMeasure
        {tr | tr.Bad enc} ≤
      ((m * (c₂ + qc ℓ + q₃ ℓ) + m.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt := by
  -- The law of the salts with the tail of the run.
  set μ : PMF ((Fin m → Salt) ×
      Option (((Finset (Fin m) × Aux') × spec.Log) × Option (β × spec.Log))) :=
    (uniform (Fin m → Salt)).bind fun s =>
      (openTail enc mid₃ post rows d I₁ aux₂ l₂ s).map (Prod.mk s) with hμ
  have hmap : ((uniform (Fin m → Salt)).bind fun s =>
      (openTail enc mid₃ post rows d I₁ aux₂ l₂ s).map fun t =>
        (⟨rows, s, I₁, l₂, t⟩ : OpenTrace spec Salt Row m Aux' β)) =
      μ.map fun y => ⟨rows, y.1, I₁, l₂, y.2⟩ := by
    rw [hμ, PMF.map_bind]
    simp only [PMF.map_comp]
    rfl
  -- Up to the end of the stage between the openings: the bound of `Trees.lean`.
  have hA : μ.toOuterMeasure {y | DelayedTrace.Bad enc (⟨rows, y.1, I₁, l₂, y.2.map Prod.fst⟩ :
      DelayedTrace spec Salt Row m (Finset (Fin m) × Aux'))} ≤
      ((m * (c₂ + qc ℓ) + m.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt := by
    refine le_of_eq_of_le ?_ (delayedTail_bad_prob_le enc henc hmid₃ rows d I₁ aux₂ hl₂)
    have hlaw : ((uniform (Fin m → Salt)).bind fun s =>
        (delayedTail enc mid₃ rows d I₁ aux₂ l₂ s).map fun res =>
          (⟨rows, s, I₁, l₂, res⟩ : DelayedTrace spec Salt Row m (Finset (Fin m) × Aux'))) =
        μ.map fun y => ⟨rows, y.1, I₁, l₂, y.2.map Prod.fst⟩ := by
      rw [hμ, PMF.map_bind]
      simp only [PMF.map_comp, ← openTail_map_fst enc (post := post)]
      rfl
    rw [hlaw, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hmap, PMF.toOuterMeasure_map_apply]
  calc _ ≤ μ.toOuterMeasure
        ({y | DelayedTrace.Bad enc (⟨rows, y.1, I₁, l₂, y.2.map Prod.fst⟩ :
            DelayedTrace spec Salt Row m (Finset (Fin m) × Aux'))} ∪
          ⋃ j ∈ (Finset.univ : Finset (Fin m)),
            {y | y.1 j ∈ lateSalts enc rows d I₁ j y.1 y.2}) := by
        refine PMF.toOuterMeasure_mono _ ?_
        rintro y ⟨hy, -⟩
        rcases OpenTrace.bad_cases enc (d := d) hy with h | ⟨j, hj⟩
        · exact Or.inl h
        · exact Or.inr (Set.mem_biUnion (Finset.mem_univ j) hj)
    _ ≤ ((m * (c₂ + qc ℓ) + m.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt +
        ∑ _j : Fin m, ((q₃ ℓ : ℕ) : ℝ≥0∞) / Fintype.card Salt :=
      (measure_union_le _ _).trans (add_le_add hA
        ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ =>
          coord_prob_le j _ _ _
            (fun s s' hs a => toOuterMeasure_lateSalts_congr enc rows d I₁ aux₂ l₂ j hs a)
            (fun s t ht => ncard_lateSalts_le enc henc hpost rows d I₁ aux₂ l₂ j s ht))))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
        ← ENNReal.add_div]
      congr 1
      push_cast
      ring

end Tail

/-! ## One attempt with two commitments and two openings -/

section Two

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {ℓ : ι} {Salt Row : Type} {m₁ m₂ : ℕ}
  [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [Fintype Salt] [Nonempty Salt]
  (enc : Salt → Row → spec.domain ℓ) {Aux₁ Aux₂ Aux' β : Type}

/-- One honest attempt with two commitments and two openings, from the cache `l₁` and for given
salts. Hash the first columns, run `mid₁`, hash the second columns unless `mid₁` stopped the
attempt, run `mid₂`, and end as `honestTail`. After a stop nothing is opened and the last phase
runs on the state `stop`. -/
noncomputable def honestCont₃
    (mid₁ : (Fin m₁ → spec.range ℓ) → MultiOracleComp spec ((Fin m₂ → Row) × Option Aux₁))
    (mid₂ : (Fin m₁ → spec.range ℓ) → (Fin m₂ → spec.range ℓ) → Aux₁ →
      MultiOracleComp spec (Finset (Fin (m₁ + m₂)) × Aux₂))
    (mid₃ : (Fin (m₁ + m₂) → Option Salt) → Aux₂ →
      MultiOracleComp spec (Finset (Fin (m₁ + m₂)) × Aux'))
    (post : (Fin (m₁ + m₂) → Option Salt) → Aux' → MultiOracleComp spec β) (stop : Aux')
    (rows₁ : Fin m₁ → Row) (l₁ : spec.Log) (s : Fin (m₁ + m₂) → Salt) : PMF (Option β) :=
  ((askAll ℓ m₁ (leafInputs enc rows₁ fun j => s (Fin.castAdd m₂ j))).runRandom l₁).bind fun z =>
    ((mid₁ z.1).runRandom z.2).bind fun y =>
      match y.1.2 with
      | none => ((post (reveal ∅ s) stop).runRandom y.2).map fun v => some v.1
      | some a =>
        ((askAll ℓ m₂ (leafInputs enc y.1.1 fun j => s (Fin.natAdd m₁ j))).runRandom y.2).bind
          fun z₂ => ((mid₂ z.1 z₂.1 a).runRandom z₂.2).bind fun w =>
            honestTail mid₃ post w.1.1 w.1.2 w.2 s

/-- The trace of an attempt with delayed leaves that the first stage stopped: nothing is opened
and the last phase runs on the cache `l₂`. -/
noncomputable def stopTrace {m : ℕ}
    (post : (Fin m → Option Salt) → Aux' → MultiOracleComp spec β) (stop : Aux')
    (rows : Fin m → Row) (l₂ : spec.Log) (s : Fin m → Salt) :
    PMF (OpenTrace spec Salt Row m Aux' β) :=
  ((post (reveal ∅ s) stop).runRandom l₂).map fun v =>
    ⟨rows, s, ∅, l₂, some (((∅, stop), l₂), some v)⟩

omit [Fintype Salt] [Nonempty Salt] in
/-- The trace after a stop is that of `openTail` with a stage between the openings that opens
nothing more. So the bound on the bad event of `openTail` covers it. -/
theorem stopTrace_eq {m : ℕ} (post : (Fin m → Option Salt) → Aux' → MultiOracleComp spec β)
    (stop : Aux') (rows : Fin m → Row) (d : Fin m → spec.range ℓ) (l₂ : spec.Log)
    (s : Fin m → Salt) :
    stopTrace post stop rows l₂ s =
      (openTail enc (fun _ (_ : Unit) => MultiOracleComp.pure (∅, stop)) post rows d ∅ () l₂
        s).map fun t => ⟨rows, s, ∅, l₂, t⟩ := by
  have h₀ : openedEntries enc (∅ \ ∅) (fun j _ => rows j) s d = [] := by
    rw [openedEntries_eq]
    simp [entriesAt]
  simp only [stopTrace, openTail, delayedTail, openedEntries_empty, h₀, ProgComp.installAll,
    runRandom, PMF.pure_map, PMF.pure_bind, Finset.union_empty, PMF.map_comp]
  rfl

/-- The attempt with delayed leaves from the second commitment on, with its trace. After a stop
it is `stopTrace`. Otherwise draw the second digests, run `mid₂`, and end as `openTail` for all
`m₁ + m₂` columns. -/
noncomputable def delayedRest₃
    (mid₂ : (Fin m₁ → spec.range ℓ) → (Fin m₂ → spec.range ℓ) → Aux₁ →
      MultiOracleComp spec (Finset (Fin (m₁ + m₂)) × Aux₂))
    (mid₃ : (Fin (m₁ + m₂) → Option Salt) → Aux₂ →
      MultiOracleComp spec (Finset (Fin (m₁ + m₂)) × Aux'))
    (post : (Fin (m₁ + m₂) → Option Salt) → Aux' → MultiOracleComp spec β) (stop : Aux')
    (rows : Fin (m₁ + m₂) → Row) (d₁ : Fin m₁ → spec.range ℓ) (o : Option Aux₁)
    (l₂ : spec.Log) (s : Fin (m₁ + m₂) → Salt) :
    PMF (OpenTrace spec Salt Row (m₁ + m₂) Aux' β) :=
  match o with
  | none => stopTrace post stop rows l₂ s
  | some a =>
    (uniform (Fin m₂ → spec.range ℓ)).bind fun d₂ =>
      ((mid₂ d₁ d₂ a).runRandom l₂).bind fun w =>
        (openTail enc mid₃ post rows (Fin.append d₁ d₂) w.1.1 w.1.2 w.2 s).map fun t =>
          ⟨rows, s, w.1.1, w.2, t⟩

/-- One attempt with delayed leaves, two commitments and two openings, from the cache `l₁`, with
its trace. The digests of each commitment are drawn when the honest attempt would hash its
columns. -/
noncomputable def delayedCont₃
    (mid₁ : (Fin m₁ → spec.range ℓ) → MultiOracleComp spec ((Fin m₂ → Row) × Option Aux₁))
    (mid₂ : (Fin m₁ → spec.range ℓ) → (Fin m₂ → spec.range ℓ) → Aux₁ →
      MultiOracleComp spec (Finset (Fin (m₁ + m₂)) × Aux₂))
    (mid₃ : (Fin (m₁ + m₂) → Option Salt) → Aux₂ →
      MultiOracleComp spec (Finset (Fin (m₁ + m₂)) × Aux'))
    (post : (Fin (m₁ + m₂) → Option Salt) → Aux' → MultiOracleComp spec β) (stop : Aux')
    (rows₁ : Fin m₁ → Row) (l₁ : spec.Log) (s : Fin (m₁ + m₂) → Salt) :
    PMF (OpenTrace spec Salt Row (m₁ + m₂) Aux' β) :=
  (uniform (Fin m₁ → spec.range ℓ)).bind fun d₁ => ((mid₁ d₁).runRandom l₁).bind fun y =>
    delayedRest₃ enc mid₂ mid₃ post stop (Fin.append rows₁ y.1.1) d₁ y.1.2 y.2 s

variable {mid₁ : (Fin m₁ → spec.range ℓ) → MultiOracleComp spec ((Fin m₂ → Row) × Option Aux₁)}
  {mid₂ : (Fin m₁ → spec.range ℓ) → (Fin m₂ → spec.range ℓ) → Aux₁ →
    MultiOracleComp spec (Finset (Fin (m₁ + m₂)) × Aux₂)}
  {mid₃ : (Fin (m₁ + m₂) → Option Salt) → Aux₂ →
    MultiOracleComp spec (Finset (Fin (m₁ + m₂)) × Aux')}
  {post : (Fin (m₁ + m₂) → Option Salt) → Aux' → MultiOracleComp spec β}

omit [Fintype Salt] [Nonempty Salt] in
/-- Every trace of `delayedRest₃` is bad if, at the second commitment, two leaf inputs coincide
or one is in the cache. -/
theorem bad_of_mem_support_delayedRest₃ {stop : Aux'} {rows : Fin (m₁ + m₂) → Row}
    {d₁ : Fin m₁ → spec.range ℓ} {o : Option Aux₁} {l₂ : spec.Log} {s : Fin (m₁ + m₂) → Salt}
    (hbad : ¬(Function.Injective (leafInputs enc rows s) ∧
      ∀ j, (⟨ℓ, leafInputs enc rows s j⟩ : spec.Query) ∉ l₂.keys))
    {tr : OpenTrace spec Salt Row (m₁ + m₂) Aux' β}
    (h : tr ∈ (delayedRest₃ enc mid₂ mid₃ post stop rows d₁ o l₂ s).support) : tr.Bad enc := by
  cases o with
  | none =>
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    exact OpenTrace.bad_of_start enc hbad ∅ [] _
  | some a =>
    rw [delayedRest₃] at h
    obtain ⟨d₂, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    obtain ⟨w, hw, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    obtain ⟨t, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    obtain ⟨new, hnew⟩ := exists_append_of_mem_support' hw
    rw [hnew]
    exact OpenTrace.bad_of_start enc hbad _ new t

omit [Fintype Salt] [Nonempty Salt] in
/-- **The honest attempt is below the delayed attempt, up to the bad event.** A score `φ ≤ 1` of the
result of `honestCont₃` has expectation at most that of a score `ψ` of the trace of `delayedCont₃`,
if `ψ` is at least `φ` of the result in the trace and at least `1` on bad traces. The statement is
for a fixed cache and fixed salts. The proof goes stage by stage before the first opening. From
there it is `expect_honestTail_le`. -/
theorem expect_honestCont₃_le {φ : Option β → ℝ≥0∞}
    {ψ : OpenTrace spec Salt Row (m₁ + m₂) Aux' β → ℝ≥0∞} (hφ : ∀ o, φ o ≤ 1)
    (hφψ : ∀ tr : OpenTrace spec Salt Row (m₁ + m₂) Aux' β, φ tr.result ≤ ψ tr)
    (hψ : ∀ tr : OpenTrace spec Salt Row (m₁ + m₂) Aux' β, tr.Bad enc → 1 ≤ ψ tr)
    (stop : Aux') (rows₁ : Fin m₁ → Row) (l₁ : spec.Log) (s : Fin (m₁ + m₂) → Salt) :
    expect (honestCont₃ enc mid₁ mid₂ mid₃ post stop rows₁ l₁ s) φ ≤
      expect (delayedCont₃ enc mid₁ mid₂ mid₃ post stop rows₁ l₁ s) ψ := by
  by_cases hgood : Function.Injective (leafInputs enc rows₁ fun j => s (Fin.castAdd m₂ j)) ∧
      ∀ j, (⟨ℓ, leafInputs enc rows₁ (fun j => s (Fin.castAdd m₂ j)) j⟩ : spec.Query) ∉ l₁.keys
  · -- The first leaf inputs are distinct and fresh: their hashes are a uniform tuple `d₁`.
    obtain ⟨hinj₁, hfresh₁⟩ := hgood
    rw [honestCont₃, delayedCont₃, runRandom_askAll ℓ m₁ _ l₁ hinj₁ fun j =>
      List.dlookup_eq_none.mpr (hfresh₁ j), PMF.bind_map, expect_bind, expect_bind]
    refine expect_mono fun d₁ _ => ?_
    rw [Function.comp_apply, expect_bind, expect_bind]
    -- The first stage: the first leaf entries are hidden from the delayed attempt.
    refine expect_runRandom_le_of_hidden
      (h := entriesAt ℓ (List.finRange m₁).reverse
        (leafInputs enc rows₁ fun j => s (Fin.castAdd m₂ j)) d₁)
      (fun y => expect_le_one fun o _ => hφ o) (fun a l₂ r₂ hrel hclean => ?_)
      (fun a r₂ hr => ?_) (mid₁ d₁) (hiddenIn_append _ _)
      (unasked_entriesAt.mpr fun j _ => hfresh₁ j)
    · obtain ⟨rows₂, o⟩ := a
      cases o with
      | none =>
        -- A stop: the last phase runs with the first leaf entries hidden.
        dsimp only
        rw [delayedRest₃, stopTrace, expect_map, expect_map]
        refine expect_runRandom_le_of_hidden (fun v => hφ _)
          (fun b l r _ _ => hφψ ⟨_, s, ∅, r₂, some (((∅, stop), r₂), some (b, r))⟩)
          (fun b r hr => hψ _ ?_) _ hrel hclean
        obtain ⟨j, -, hmem⟩ : ∃ j ∈ (List.finRange m₁).reverse,
            (⟨ℓ, leafInputs enc rows₁ (fun j => s (Fin.castAdd m₂ j)) j⟩ : spec.Query) ∈
              r.keys := by
          simpa [unasked_entriesAt] using hr
        refine Or.inr (Or.inr ⟨_, rfl, Or.inr ⟨(b, r), rfl, Fin.castAdd m₂ j, by simp, ?_⟩⟩)
        rw [leafInputs_append_left]
        exact hmem
      | some a₁ =>
        dsimp only
        by_cases hgood₂ : Function.Injective (leafInputs enc (Fin.append rows₁ rows₂) s) ∧
            ∀ j, (⟨ℓ, leafInputs enc (Fin.append rows₁ rows₂) s j⟩ : spec.Query) ∉ r₂.keys
        · -- The second leaf inputs are distinct and fresh in the honest cache.
          obtain ⟨hinj, hfresh⟩ := hgood₂
          obtain ⟨hinj₂, hfresh₂⟩ := second_fresh enc hinj hfresh hrel
          rw [runRandom_askAll ℓ m₂ _ l₂ hinj₂ hfresh₂, PMF.bind_map, expect_bind, delayedRest₃,
            expect_bind]
          refine expect_mono fun d₂ _ => ?_
          rw [Function.comp_apply, expect_bind, expect_bind]
          have hboth := entriesAt_bothList ℓ (leafInputs enc rows₁ fun j => s (Fin.castAdd m₂ j))
            (leafInputs enc rows₂ fun j => s (Fin.natAdd m₁ j)) d₁ d₂
          rw [← leafInputs_append] at hboth
          -- The second stage: all leaf entries are hidden.
          refine expect_runRandom_le_of_hidden
            (h := entriesAt ℓ (bothList m₁ m₂) (leafInputs enc (Fin.append rows₁ rows₂) s)
              (Fin.append d₁ d₂))
            (fun w => expect_le_one fun o _ => hφ o) (fun w l₃ r₃ hrel₃ hclean₃ => ?_)
            (fun w r₃ hr => ?_) (mid₂ d₁ d₂ a₁)
            (hboth ▸ hrel.append_left _) (unasked_entriesAt.mpr fun j _ => hfresh j)
          · -- From the first opening on.
            dsimp only
            rw [expect_map]
            exact expect_honestTail_le enc hφ hφψ hψ hinj nodup_bothList mem_bothList w.1 w.2
              hrel₃ hclean₃
          · rw [expect_map]
            refine one_le_expect fun t _ => hψ _ (Or.inr (Or.inl ?_))
            obtain ⟨j, -, hmem⟩ : ∃ j ∈ bothList m₁ m₂,
                (⟨ℓ, leafInputs enc (Fin.append rows₁ rows₂) s j⟩ : spec.Query) ∈ r₃.keys := by
              simpa [unasked_entriesAt] using hr
            exact ⟨j, hmem⟩
        · -- Two leaf inputs coincide, or one was asked: every trace is bad.
          exact (expect_le_one fun o _ => hφ o).trans (one_le_expect fun tr htr =>
            hψ tr (bad_of_mem_support_delayedRest₃ enc hgood₂ htr))
    · -- A first leaf input was asked in the first stage: every trace is bad.
      refine one_le_expect fun tr htr => hψ tr (bad_of_mem_support_delayedRest₃ enc ?_ htr)
      rintro ⟨-, hfresh⟩
      obtain ⟨j, -, hmem⟩ : ∃ j ∈ (List.finRange m₁).reverse,
          (⟨ℓ, leafInputs enc rows₁ (fun j => s (Fin.castAdd m₂ j)) j⟩ : spec.Query) ∈
            r₂.keys := by
        simpa [unasked_entriesAt] using hr
      refine hfresh (Fin.castAdd m₂ j) ?_
      rw [leafInputs_append_left]
      exact hmem
  · -- A bad start: every trace of the delayed attempt is bad.
    refine (expect_le_one fun o _ => hφ o).trans ?_
    rw [delayedCont₃, expect_bind]
    refine one_le_expect fun d₁ _ => ?_
    rw [expect_bind]
    refine one_le_expect fun y hy => one_le_expect fun tr htr =>
      hψ tr (bad_of_mem_support_delayedRest₃ enc ?_ htr)
    obtain ⟨new, hnew⟩ := exists_append_of_mem_support' hy
    rw [hnew]
    exact not_good_append enc hgood _ new

omit [Fintype Salt] [Nonempty Salt] in
/-- **The delayed attempt without the bad event is below the honest attempt.** A score `ψ` of
the trace of `delayedCont₃` that vanishes on bad traces has expectation at most that of a score
`φ` of the result of `honestCont₃`, if `ψ` is at most `φ` of the result in the trace. -/
theorem expect_delayedCont₃_le {φ : Option β → ℝ≥0∞}
    {ψ : OpenTrace spec Salt Row (m₁ + m₂) Aux' β → ℝ≥0∞}
    (hψφ : ∀ tr : OpenTrace spec Salt Row (m₁ + m₂) Aux' β, ψ tr ≤ φ tr.result)
    (hψ : ∀ tr : OpenTrace spec Salt Row (m₁ + m₂) Aux' β, tr.Bad enc → ψ tr = 0)
    (stop : Aux') (rows₁ : Fin m₁ → Row) (l₁ : spec.Log) (s : Fin (m₁ + m₂) → Salt) :
    expect (delayedCont₃ enc mid₁ mid₂ mid₃ post stop rows₁ l₁ s) ψ ≤
      expect (honestCont₃ enc mid₁ mid₂ mid₃ post stop rows₁ l₁ s) φ := by
  by_cases hgood : Function.Injective (leafInputs enc rows₁ fun j => s (Fin.castAdd m₂ j)) ∧
      ∀ j, (⟨ℓ, leafInputs enc rows₁ (fun j => s (Fin.castAdd m₂ j)) j⟩ : spec.Query) ∉ l₁.keys
  · obtain ⟨hinj₁, hfresh₁⟩ := hgood
    rw [honestCont₃, delayedCont₃, runRandom_askAll ℓ m₁ _ l₁ hinj₁ fun j =>
      List.dlookup_eq_none.mpr (hfresh₁ j), PMF.bind_map, expect_bind, expect_bind]
    refine expect_mono fun d₁ _ => ?_
    rw [Function.comp_apply, expect_bind, expect_bind]
    refine expect_runRandom_ge_of_hidden
      (h := entriesAt ℓ (List.finRange m₁).reverse
        (leafInputs enc rows₁ fun j => s (Fin.castAdd m₂ j)) d₁)
      (fun a l₂ r₂ hrel hclean => ?_) (fun a r₂ hr => ?_) (mid₁ d₁) (hiddenIn_append _ _)
      (unasked_entriesAt.mpr fun j _ => hfresh₁ j)
    · obtain ⟨rows₂, o⟩ := a
      cases o with
      | none =>
        dsimp only
        rw [delayedRest₃, stopTrace, expect_map, expect_map]
        refine expect_runRandom_ge_of_hidden
          (fun b l r _ _ => hψφ ⟨_, s, ∅, r₂, some (((∅, stop), r₂), some (b, r))⟩)
          (fun b r hr => hψ _ ?_) _ hrel hclean
        obtain ⟨j, -, hmem⟩ : ∃ j ∈ (List.finRange m₁).reverse,
            (⟨ℓ, leafInputs enc rows₁ (fun j => s (Fin.castAdd m₂ j)) j⟩ : spec.Query) ∈
              r.keys := by
          simpa [unasked_entriesAt] using hr
        refine Or.inr (Or.inr ⟨_, rfl, Or.inr ⟨(b, r), rfl, Fin.castAdd m₂ j, by simp, ?_⟩⟩)
        rw [leafInputs_append_left]
        exact hmem
      | some a₁ =>
        dsimp only
        by_cases hgood₂ : Function.Injective (leafInputs enc (Fin.append rows₁ rows₂) s) ∧
            ∀ j, (⟨ℓ, leafInputs enc (Fin.append rows₁ rows₂) s j⟩ : spec.Query) ∉ r₂.keys
        · obtain ⟨hinj, hfresh⟩ := hgood₂
          obtain ⟨hinj₂, hfresh₂⟩ := second_fresh enc hinj hfresh hrel
          rw [runRandom_askAll ℓ m₂ _ l₂ hinj₂ hfresh₂, PMF.bind_map, expect_bind, delayedRest₃,
            expect_bind]
          refine expect_mono fun d₂ _ => ?_
          rw [Function.comp_apply, expect_bind, expect_bind]
          have hboth := entriesAt_bothList ℓ (leafInputs enc rows₁ fun j => s (Fin.castAdd m₂ j))
            (leafInputs enc rows₂ fun j => s (Fin.natAdd m₁ j)) d₁ d₂
          rw [← leafInputs_append] at hboth
          refine expect_runRandom_ge_of_hidden
            (h := entriesAt ℓ (bothList m₁ m₂) (leafInputs enc (Fin.append rows₁ rows₂) s)
              (Fin.append d₁ d₂))
            (fun w l₃ r₃ hrel₃ hclean₃ => ?_) (fun w r₃ hr => ?_) (mid₂ d₁ d₂ a₁)
            (hboth ▸ hrel.append_left _) (unasked_entriesAt.mpr fun j _ => hfresh j)
          · dsimp only
            rw [expect_map]
            exact expect_delayedTail₃_le enc hψφ hψ hinj nodup_bothList mem_bothList w.1 w.2
              hrel₃ hclean₃
          · rw [expect_map]
            refine expect_eq_zero fun t _ => hψ _ (Or.inr (Or.inl ?_))
            obtain ⟨j, -, hmem⟩ : ∃ j ∈ bothList m₁ m₂,
                (⟨ℓ, leafInputs enc (Fin.append rows₁ rows₂) s j⟩ : spec.Query) ∈ r₃.keys := by
              simpa [unasked_entriesAt] using hr
            exact ⟨j, hmem⟩
        · exact le_of_eq_of_le (expect_eq_zero fun tr htr =>
            hψ tr (bad_of_mem_support_delayedRest₃ enc hgood₂ htr)) zero_le
    · refine expect_eq_zero fun tr htr => hψ tr (bad_of_mem_support_delayedRest₃ enc ?_ htr)
      rintro ⟨-, hfresh⟩
      obtain ⟨j, -, hmem⟩ : ∃ j ∈ (List.finRange m₁).reverse,
          (⟨ℓ, leafInputs enc rows₁ (fun j => s (Fin.castAdd m₂ j)) j⟩ : spec.Query) ∈
            r₂.keys := by
        simpa [unasked_entriesAt] using hr
      refine hfresh (Fin.castAdd m₂ j) ?_
      rw [leafInputs_append_left]
      exact hmem
  · refine le_of_eq_of_le ?_ zero_le
    rw [delayedCont₃, expect_bind]
    refine expect_eq_zero fun d₁ _ => ?_
    rw [expect_bind]
    refine expect_eq_zero fun y hy => expect_eq_zero fun tr htr =>
      hψ tr (bad_of_mem_support_delayedRest₃ enc ?_ htr)
    obtain ⟨new, hnew⟩ := exists_append_of_mem_support' hy
    rw [hnew]
    exact not_good_append enc hgood _ new

/-- The bad event of the delayed attempt from a cache `l₁` with at most `c₁` entries of the leaf
oracle: its probability is at most
`((m₁ + m₂) * (c₁ + qa ℓ + qb ℓ + qc ℓ + q₃ ℓ) + C(m₁ + m₂, 2)) / |Salt|`. -/
theorem delayedCont₃_bad_prob_le (henc : ∀ row, Function.Injective fun a => enc a row)
    {qa qb qc q₃ : ι → ℕ} (hmid₁ : ∀ d, (mid₁ d).QueryBound qa)
    (hmid₂ : ∀ d₁ d₂ a, (mid₂ d₁ d₂ a).QueryBound qb)
    (hmid₃ : ∀ salts a, (mid₃ salts a).QueryBound qc)
    (hpost : ∀ salts aux', (post salts aux').QueryBound q₃) (stop : Aux')
    (rows₁ : Fin m₁ → Row) {l₁ : spec.Log} {c₁ : ℕ} (hl₁ : l₁.count ℓ ≤ c₁) :
    ((uniform (Fin (m₁ + m₂) → Salt)).bind fun s =>
        delayedCont₃ enc mid₁ mid₂ mid₃ post stop rows₁ l₁ s).toOuterMeasure
        {tr | tr.Bad enc} ≤
      (((m₁ + m₂) * (c₁ + qa ℓ + qb ℓ + qc ℓ + q₃ ℓ) + (m₁ + m₂).choose 2 : ℕ) : ℝ≥0∞) /
        Fintype.card Salt := by
  have hcomm : ((uniform (Fin (m₁ + m₂) → Salt)).bind fun s =>
      delayedCont₃ enc mid₁ mid₂ mid₃ post stop rows₁ l₁ s) =
      (uniform (Fin m₁ → spec.range ℓ)).bind fun d₁ => ((mid₁ d₁).runRandom l₁).bind fun y =>
        (uniform (Fin (m₁ + m₂) → Salt)).bind fun s =>
          delayedRest₃ enc mid₂ mid₃ post stop (Fin.append rows₁ y.1.1) d₁ y.1.2 y.2 s := by
    simp only [delayedCont₃]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun d₁ => ?_)
    exact PMF.bind_comm _ _ _
  have hmono : ∀ {x y : ℕ}, x ≤ y →
      (((m₁ + m₂) * x + (m₁ + m₂).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt ≤
        (((m₁ + m₂) * y + (m₁ + m₂).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt := by
    intro x y hxy
    gcongr
  rw [hcomm]
  refine toOuterMeasure_bind_le fun d₁ _ => toOuterMeasure_bind_le fun y hy => ?_
  obtain ⟨new₁, hnew₁, hc₁⟩ := exists_append_of_mem_support (hmid₁ d₁) hy
  have hl₂ : y.2.count ℓ ≤ c₁ + qa ℓ := by
    rw [hnew₁, count_append]
    have := hc₁ ℓ
    omega
  rcases y with ⟨⟨rows₂, _ | a⟩, L₂⟩
  · -- A stop: the trace is that of `openTail` with nothing opened.
    simp only [delayedRest₃, stopTrace_eq enc post stop _ (fun _ => Classical.arbitrary _)]
    refine (openTail_bad_prob_le enc henc (qc := fun _ => 0) (fun _ _ => .pure _ _) hpost _ _ ∅
      () hl₂).trans (hmono (by omega))
  · have hcomm₂ : ((uniform (Fin (m₁ + m₂) → Salt)).bind fun s =>
        delayedRest₃ enc mid₂ mid₃ post stop (Fin.append rows₁ rows₂) d₁ (some a) L₂ s) =
        (uniform (Fin m₂ → spec.range ℓ)).bind fun d₂ =>
          ((mid₂ d₁ d₂ a).runRandom L₂).bind fun w =>
            (uniform (Fin (m₁ + m₂) → Salt)).bind fun s =>
              (openTail enc mid₃ post (Fin.append rows₁ rows₂) (Fin.append d₁ d₂) w.1.1 w.1.2
                w.2 s).map fun t =>
                (⟨Fin.append rows₁ rows₂, s, w.1.1, w.2, t⟩ :
                  OpenTrace spec Salt Row (m₁ + m₂) Aux' β) := by
      simp only [delayedRest₃]
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun d₂ => ?_)
      exact PMF.bind_comm _ _ _
    dsimp only
    rw [hcomm₂]
    refine toOuterMeasure_bind_le fun d₂ _ => toOuterMeasure_bind_le fun w hw => ?_
    obtain ⟨new₂, hnew₂, hc₂⟩ := exists_append_of_mem_support (hmid₂ d₁ d₂ a) hw
    have hl₃ : w.2.count ℓ ≤ c₁ + qa ℓ + qb ℓ := by
      rw [hnew₂, count_append]
      have := hc₂ ℓ
      have hl₂' : L₂.count ℓ ≤ c₁ + qa ℓ := hl₂
      omega
    refine (openTail_bad_prob_le enc henc hmid₃ hpost _ _ w.1.1 w.1.2 hl₃).trans
      (le_of_eq ?_)
    congr 3

/-- **From honest leaves to delayed leaves with an early opening, from any cache.** The honest
attempt with uniform salts and the result of the delayed attempt are within
`((m₁ + m₂) * (c₁ + qa ℓ + qb ℓ + qc ℓ + q₃ ℓ) + C(m₁ + m₂, 2)) / |Salt|`. Here `c₁` bounds the
entries of the leaf oracle in the cache `l₁`, `qa`, `qb` and `qc` the queries of the three
stages, and `q₃` those of the last phase. -/
theorem delayedLeaves₃_cache_error_bound (henc : ∀ row, Function.Injective fun a => enc a row)
    {qa qb qc q₃ : ι → ℕ} (hmid₁ : ∀ d, (mid₁ d).QueryBound qa)
    (hmid₂ : ∀ d₁ d₂ a, (mid₂ d₁ d₂ a).QueryBound qb)
    (hmid₃ : ∀ salts a, (mid₃ salts a).QueryBound qc)
    (hpost : ∀ salts aux', (post salts aux').QueryBound q₃) (stop : Aux')
    (rows₁ : Fin m₁ → Row) {l₁ : spec.Log} {c₁ : ℕ} (hl₁ : l₁.count ℓ ≤ c₁) :
    EventClose
      ((uniform (Fin (m₁ + m₂) → Salt)).bind fun s =>
        honestCont₃ enc mid₁ mid₂ mid₃ post stop rows₁ l₁ s)
      (((uniform (Fin (m₁ + m₂) → Salt)).bind fun s =>
        delayedCont₃ enc mid₁ mid₂ mid₃ post stop rows₁ l₁ s).map OpenTrace.result)
      ((((m₁ + m₂) * (c₁ + qa ℓ + qb ℓ + qc ℓ + q₃ ℓ) + (m₁ + m₂).choose 2 : ℕ) : ℝ≥0∞) /
        Fintype.card Salt) := by
  intro T
  have hbad := delayedCont₃_bad_prob_le enc henc hmid₁ hmid₂ hmid₃ hpost stop rows₁ hl₁
  have h₁ : ((uniform (Fin (m₁ + m₂) → Salt)).bind fun s =>
        honestCont₃ enc mid₁ mid₂ mid₃ post stop rows₁ l₁ s).toOuterMeasure T ≤
      ((uniform (Fin (m₁ + m₂) → Salt)).bind fun s =>
        delayedCont₃ enc mid₁ mid₂ mid₃ post stop rows₁ l₁ s).toOuterMeasure
          {tr | tr.result ∈ T ∨ tr.Bad enc} := by
    rw [← expect_indicator, ← expect_indicator, expect_bind, expect_bind]
    refine expect_mono fun s _ => ?_
    exact expect_honestCont₃_le enc (indicator_one_le_one T)
      (fun tr => indicator_one_le_indicator_one Or.inl)
      (fun tr htr => by rw [Set.indicator_of_mem (Or.inr htr)]) _ _ _ _
  have h₂ : ((uniform (Fin (m₁ + m₂) → Salt)).bind fun s =>
        delayedCont₃ enc mid₁ mid₂ mid₃ post stop rows₁ l₁ s).toOuterMeasure
          {tr | tr.result ∈ T ∧ ¬tr.Bad enc} ≤
      ((uniform (Fin (m₁ + m₂) → Salt)).bind fun s =>
        honestCont₃ enc mid₁ mid₂ mid₃ post stop rows₁ l₁ s).toOuterMeasure T := by
    rw [← expect_indicator, ← expect_indicator, expect_bind, expect_bind]
    refine expect_mono fun s _ => ?_
    exact expect_delayedCont₃_le enc (fun tr => indicator_one_le_indicator_one And.left)
      (fun tr htr => Set.indicator_of_notMem (fun h => h.2 htr) _) _ _ _ _
  rw [PMF.toOuterMeasure_map_apply]
  constructor
  · calc _ ≤ _ := h₁
      _ ≤ ((uniform (Fin (m₁ + m₂) → Salt)).bind fun s =>
            delayedCont₃ enc mid₁ mid₂ mid₃ post stop rows₁ l₁ s).toOuterMeasure
              (OpenTrace.result ⁻¹' T) +
          ((uniform (Fin (m₁ + m₂) → Salt)).bind fun s =>
            delayedCont₃ enc mid₁ mid₂ mid₃ post stop rows₁ l₁ s).toOuterMeasure
              {tr | tr.Bad enc} :=
        measure_union_le _ _
      _ ≤ _ := add_le_add le_rfl hbad
  · calc _ ≤ ((uniform (Fin (m₁ + m₂) → Salt)).bind fun s =>
          delayedCont₃ enc mid₁ mid₂ mid₃ post stop rows₁ l₁ s).toOuterMeasure
            ({tr | tr.result ∈ T ∧ ¬tr.Bad enc} ∪ {tr | tr.Bad enc}) := by
          refine measure_mono fun tr htr => ?_
          by_cases hb : tr.Bad enc
          · exact Or.inr hb
          · exact Or.inl ⟨htr, hb⟩
      _ ≤ _ := measure_union_le _ _
      _ ≤ _ := add_le_add h₂ hbad

end Two

/-! ## The loop of attempts -/

section Loop

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {ℓ : ι} {Salt Row Mid Mid₂ Msg : Type}
  {m₁ m₂ : ℕ}

/-- The third stage of an attempt, after the first opening. It reads the salts that the first
opening revealed and the state of the second stage. It returns the positions of the second
opening with a message, or `none` for a public failure. -/
abbrev Choose₃ (spec : OracleSpec.{uι, ud, 0} ι) (Salt Mid₂ Msg : Type) (m : ℕ) : Type _ :=
  (Fin m → Option Salt) → Mid₂ → MultiOracleComp spec (Option (Finset (Fin m) × Msg))

variable (enc : Salt → Row → spec.domain ℓ)

/-- One honest attempt with two commitments and an early opening, for given salts. Hash the
first columns, run `ch₁₀`, hash the second columns, run `ch₂₀`, which chooses the positions of the
first opening, and run `ch₃₀` on their salts. A success publishes the digests, the positions of
both openings, the message and their salts. `none` is a failure in one of the three stages. -/
def honestTry₃ (rows₁ : Fin m₁ → Row) (ch₁₀ : Choose₁ spec ℓ Row Mid m₁ m₂)
    (ch₂₀ : Choose₂ spec ℓ Mid Mid₂ m₁ m₂) (ch₃₀ : Choose₃ spec Salt Mid₂ Msg (m₁ + m₂))
    (s : Fin (m₁ + m₂) → Salt) :
    MultiOracleComp spec (Option (LeafOut spec ℓ Salt Msg (m₁ + m₂))) :=
  askAll ℓ m₁ (leafInputs enc rows₁ fun j => s (Fin.castAdd m₂ j)) >>= fun d₁ =>
    ch₁₀ d₁ >>= fun y =>
      match y.2 with
      | none => .pure none
      | some a =>
        askAll ℓ m₂ (leafInputs enc y.1 fun j => s (Fin.natAdd m₁ j)) >>= fun d₂ =>
          ch₂₀ d₂ a >>= fun r =>
            match r with
            | none => .pure none
            | some Ia =>
              ch₃₀ (reveal Ia.1 s) Ia.2 >>= fun r₃ =>
                .pure (r₃.map fun Im =>
                  (Fin.append d₁ d₂, Ia.1 ∪ Im.1, Im.2, reveal (Ia.1 ∪ Im.1) s))

/-- **The honest loop with an early opening**, for given salts. Attempt `k` is `honestTry₃` with
the salts `S k`. The first attempt that does not fail is published. A failed attempt publishes
nothing, and its queries stay in the cache. `none` is exhaustion. -/
def honestLoop₃ : (c : ℕ) → (Fin c → Fin m₁ → Row) → (Fin c → Choose₁ spec ℓ Row Mid m₁ m₂) →
    (Fin c → Choose₂ spec ℓ Mid Mid₂ m₁ m₂) → (Fin c → Choose₃ spec Salt Mid₂ Msg (m₁ + m₂)) →
    (Fin c → Fin (m₁ + m₂) → Salt) →
    MultiOracleComp spec (Option (LeafOut spec ℓ Salt Msg (m₁ + m₂)))
  | 0, _, _, _, _, _ => .pure none
  | c + 1, rows, ch₁, ch₂, ch₃, S =>
    honestTry₃ enc (rows 0) (ch₁ 0) (ch₂ 0) (ch₃ 0) (S 0) >>= fun o =>
      match o with
      | some out => .pure (some out)
      | none => honestLoop₃ c (fun k => rows k.succ) (fun k => ch₁ k.succ)
          (fun k => ch₂ k.succ) (fun k => ch₃ k.succ) fun k => S k.succ

variable [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

/-- One attempt with delayed leaves and an early opening. It draws the digests of each
commitment where the honest attempt hashes its columns. At the first opening it draws the salts and
programs the leaf oracle at the salted columns of the first opening. It runs `ch₃₀` on their salts
and programs the leaf oracle at the salted columns that the second opening adds. After a failure
it returns `none`. A failure in the third stage leaves the leaves of the first opening
programmed. -/
def delayedTry₃ (rows₁ : Fin m₁ → Row) (ch₁₀ : Choose₁ spec ℓ Row Mid m₁ m₂)
    (ch₂₀ : Choose₂ spec ℓ Mid Mid₂ m₁ m₂) (ch₃₀ : Choose₃ spec Salt Mid₂ Msg (m₁ + m₂)) :
    ProgComp spec (Option (LeafOut spec ℓ Salt Msg (m₁ + m₂))) :=
  .draw (Fin m₁ → spec.range ℓ) fun d₁ => ProgComp.lift (ch₁₀ d₁) >>= fun y =>
    match y.2 with
    | none => .pure none
    | some a =>
      .draw (Fin m₂ → spec.range ℓ) fun d₂ => ProgComp.lift (ch₂₀ d₂ a) >>= fun r =>
        match r with
        | none => .pure none
        | some Ia =>
          .draw (Fin (m₁ + m₂) → Salt) fun s =>
            ProgComp.programAll
              (openedEntries enc Ia.1 (fun j _ => Fin.append rows₁ y.1 j) s (Fin.append d₁ d₂))
              (ProgComp.lift (ch₃₀ (reveal Ia.1 s) Ia.2) >>= fun r₃ =>
                match r₃ with
                | none => .pure none
                | some Im =>
                  ProgComp.programAll
                    (openedEntries enc (Im.1 \ Ia.1) (fun j _ => Fin.append rows₁ y.1 j) s
                      (Fin.append d₁ d₂))
                    (.pure (some (Fin.append d₁ d₂, Ia.1 ∪ Im.1, Im.2,
                      reveal (Ia.1 ∪ Im.1) s))))

/-- **The loop with delayed leaves and an early opening**: `retryLoop` over `delayedTry₃`, which
stops at the first attempt that returns a proof. -/
def delayedLoop₃ (c : ℕ) (rows : Fin c → Fin m₁ → Row)
    (ch₁ : Fin c → Choose₁ spec ℓ Row Mid m₁ m₂) (ch₂ : Fin c → Choose₂ spec ℓ Mid Mid₂ m₁ m₂)
    (ch₃ : Fin c → Choose₃ spec Salt Mid₂ Msg (m₁ + m₂)) :
    ProgComp spec (Option (LeafOut spec ℓ Salt Msg (m₁ + m₂))) :=
  retryLoop Option.isSome c (fun k => delayedTry₃ enc (rows k) (ch₁ k) (ch₂ k) (ch₃ k)) >>=
    fun r => ProgComp.pure r.join

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] {β : Type}

omit [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [∀ i, DecidableEq (spec.domain i)] in
/-- An honest attempt asks the leaf oracle `m₁ + m₂` times at most, and what its three stages
ask. -/
theorem honestTry₃_queryBound {qa qb qc : ι → ℕ} {ch₁₀ : Choose₁ spec ℓ Row Mid m₁ m₂}
    {ch₂₀ : Choose₂ spec ℓ Mid Mid₂ m₁ m₂} {ch₃₀ : Choose₃ spec Salt Mid₂ Msg (m₁ + m₂)}
    (h₁ : ∀ d, (ch₁₀ d).QueryBound qa) (h₂ : ∀ d a, (ch₂₀ d a).QueryBound qb)
    (h₃ : ∀ salts a, (ch₃₀ salts a).QueryBound qc) (rows₁ : Fin m₁ → Row)
    (s : Fin (m₁ + m₂) → Salt) :
    (honestTry₃ enc rows₁ ch₁₀ ch₂₀ ch₃₀ s).QueryBound
      fun j => Function.update (fun _ => 0) ℓ (m₁ + m₂) j + (qa j + (qb j + qc j)) := by
  have hupd : ∀ j, Function.update (fun _ => 0) ℓ (m₁ + m₂) j =
      Function.update (fun _ => 0) ℓ m₁ j + Function.update (fun _ => 0) ℓ m₂ j := by
    intro j
    by_cases hj : j = ℓ <;> simp [hj]
  rw [honestTry₃]
  refine ((askAll_queryBound ℓ m₁ _).bind fun d₁ => (h₁ d₁).bind fun y => ?_).mono
    (q := fun j => Function.update (fun _ => 0) ℓ m₁ j + (qa j +
      (Function.update (fun _ => 0) ℓ m₂ j + (qb j + (qc j + 0))))) fun j => ?_
  · rcases y with ⟨rows₂, _ | a⟩
    · exact .pure _ _
    · refine (askAll_queryBound ℓ m₂ _).bind fun d₂ => (h₂ d₂ a).bind fun r => ?_
      cases r with
      | none => exact .pure _ _
      | some Ia => exact (h₃ _ _).bind fun _ => .pure _ _
  · rw [hupd j]
    omega

omit [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [∀ i, DecidableEq (spec.domain i)] in
/-- The honest loop asks what its attempts ask. -/
theorem honestLoop₃_queryBound {qa qb qc : ι → ℕ} :
    ∀ (c : ℕ) (rows : Fin c → Fin m₁ → Row) (ch₁ : Fin c → Choose₁ spec ℓ Row Mid m₁ m₂)
      (ch₂ : Fin c → Choose₂ spec ℓ Mid Mid₂ m₁ m₂)
      (ch₃ : Fin c → Choose₃ spec Salt Mid₂ Msg (m₁ + m₂)) (S : Fin c → Fin (m₁ + m₂) → Salt),
      (∀ k d, (ch₁ k d).QueryBound qa) → (∀ k d a, (ch₂ k d a).QueryBound qb) →
      (∀ k salts a, (ch₃ k salts a).QueryBound qc) →
      (honestLoop₃ enc c rows ch₁ ch₂ ch₃ S).QueryBound
        fun j => c * (Function.update (fun _ => 0) ℓ (m₁ + m₂) j + (qa j + (qb j + qc j)))
  | 0, _, _, _, _, _, _, _, _ => .pure _ _
  | c + 1, rows, ch₁, ch₂, ch₃, S, h₁, h₂, h₃ => by
    have ih := honestLoop₃_queryBound c (fun k => rows k.succ) (fun k => ch₁ k.succ)
      (fun k => ch₂ k.succ) (fun k => ch₃ k.succ) (fun k => S k.succ) (fun k d => h₁ k.succ d)
      (fun k d a => h₂ k.succ d a) fun k salts a => h₃ k.succ salts a
    rw [honestLoop₃]
    refine ((honestTry₃_queryBound enc (h₁ 0) (h₂ 0) (h₃ 0) (rows 0) (S 0)).bind
      (q₂ := fun j => c * (Function.update (fun _ => 0) ℓ (m₁ + m₂) j + (qa j + (qb j + qc j))))
      fun o => ?_).mono fun j => ?_
    · cases o with
      | some out => exact .pure _ _
      | none => exact ih
    · rw [Nat.succ_mul]
      omega

/-- The end of the honest game from the cache `L`: the loop, then the last phase `post`. -/
noncomputable def honestEnd₃ (c : ℕ) (rows : Fin c → Fin m₁ → Row)
    (ch₁ : Fin c → Choose₁ spec ℓ Row Mid m₁ m₂) (ch₂ : Fin c → Choose₂ spec ℓ Mid Mid₂ m₁ m₂)
    (ch₃ : Fin c → Choose₃ spec Salt Mid₂ Msg (m₁ + m₂))
    (post : Option (LeafOut spec ℓ Salt Msg (m₁ + m₂)) → MultiOracleComp spec β)
    (S : Fin c → Fin (m₁ + m₂) → Salt) (L : spec.Log) : PMF (Option β) :=
  ((honestLoop₃ enc c rows ch₁ ch₂ ch₃ S >>= post).runRandom L).map fun z => some z.1

/-- The end of the game with delayed leaves from the cache `L`. `none` is a failed
programming. -/
noncomputable def delayedEnd₃ (c : ℕ) (rows : Fin c → Fin m₁ → Row)
    (ch₁ : Fin c → Choose₁ spec ℓ Row Mid m₁ m₂) (ch₂ : Fin c → Choose₂ spec ℓ Mid Mid₂ m₁ m₂)
    (ch₃ : Fin c → Choose₃ spec Salt Mid₂ Msg (m₁ + m₂))
    (post : Option (LeafOut spec ℓ Salt Msg (m₁ + m₂)) → MultiOracleComp spec β) (L : spec.Log) :
    PMF (Option β) :=
  ((delayedLoop₃ enc c rows ch₁ ch₂ ch₃ >>= fun o => ProgComp.lift (post o)).run L).map
    (Option.map Prod.fst)

/-- The third stage of one attempt, in the shape of `honestCont₃`: nothing after a failure of
the second stage, and otherwise `ch₃₀`, with the positions of a success and none after a
failure. The state carries the digests and the positions of both openings. -/
def tryMid₃ (ch₃₀ : Choose₃ spec Salt Mid₂ Msg (m₁ + m₂)) (salts : Fin (m₁ + m₂) → Option Salt)
    (x : Option ((Fin (m₁ + m₂) → spec.range ℓ) × Finset (Fin (m₁ + m₂)) × Mid₂)) :
    MultiOracleComp spec (Finset (Fin (m₁ + m₂)) ×
      Option ((Fin (m₁ + m₂) → spec.range ℓ) × Finset (Fin (m₁ + m₂)) × Msg)) :=
  match x with
  | none => .pure (∅, none)
  | some x =>
    ch₃₀ salts x.2.2 >>= fun r =>
      .pure ((r.map Prod.fst).getD ∅, r.map fun Im => (x.1, x.2.1 ∪ Im.1, Im.2))

/-- What follows one attempt with delayed leaves: the last phase on the proof of a success, and
`R` after a failure. -/
def afterTry (post : Option (LeafOut spec ℓ Salt Msg (m₁ + m₂)) → MultiOracleComp spec β)
    (R : ProgComp spec β) (o : Option (LeafOut spec ℓ Salt Msg (m₁ + m₂))) : ProgComp spec β :=
  match o with
  | some out => ProgComp.lift (post (some out))
  | none => R

omit [Fintype Salt] [Nonempty Salt] in
/-- The honest game with `c + 1` attempts is `honestCont₃` for the first attempt, with the later
attempts in its last phase. -/
theorem honestEnd₃_succ (c : ℕ) (rows : Fin (c + 1) → Fin m₁ → Row)
    (ch₁ : Fin (c + 1) → Choose₁ spec ℓ Row Mid m₁ m₂)
    (ch₂ : Fin (c + 1) → Choose₂ spec ℓ Mid Mid₂ m₁ m₂)
    (ch₃ : Fin (c + 1) → Choose₃ spec Salt Mid₂ Msg (m₁ + m₂))
    (post : Option (LeafOut spec ℓ Salt Msg (m₁ + m₂)) → MultiOracleComp spec β)
    (S : Fin (c + 1) → Fin (m₁ + m₂) → Salt) (L : spec.Log) :
    honestEnd₃ enc (c + 1) rows ch₁ ch₂ ch₃ post S L =
      honestCont₃ enc (ch₁ 0) (tryMid₂ (ch₂ 0)) (tryMid₃ (ch₃ 0))
        (tryPost₂ post (honestLoop₃ enc c (fun k => rows k.succ) (fun k => ch₁ k.succ)
          (fun k => ch₂ k.succ) (fun k => ch₃ k.succ) (fun k => S k.succ) >>= post)) none
        (rows 0) L (S 0) := by
  rw [honestEnd₃, honestLoop₃, honestTry₃, honestCont₃]
  simp only [runRandom_bind, PMF.map_bind, PMF.bind_bind]
  refine congrArg _ (funext fun z => congrArg _ (funext fun y => ?_))
  rcases y with ⟨⟨rows₂, _ | a⟩, L₂⟩
  · simp [tryPost₂, runRandom, runRandom_bind, PMF.map_bind]
  · simp only [runRandom_bind, tryMid₂, PMF.bind_bind]
    refine congrArg _ (funext fun z₂ => congrArg _ (funext fun w => ?_))
    rcases w with ⟨_ | Ia, L₃⟩
    · simp [tryPost₂, tryMid₃, honestTail, runRandom, runRandom_bind, PMF.map_bind]
    · simp only [runRandom, PMF.pure_bind, honestTail, tryMid₃, runRandom_bind, PMF.bind_bind,
        Option.map_some, Option.getD_some]
      refine congrArg _ (funext fun u => ?_)
      rcases u with ⟨_ | Im, L₄⟩
      · simp [tryPost₂, runRandom_bind, PMF.map_bind]
      · simp [tryPost₂, runRandom]

/-- The game with delayed leaves and `c + 1` attempts is the first attempt, with the game of the
later attempts after a failure. -/
theorem delayedEnd₃_succ (c : ℕ) (rows : Fin (c + 1) → Fin m₁ → Row)
    (ch₁ : Fin (c + 1) → Choose₁ spec ℓ Row Mid m₁ m₂)
    (ch₂ : Fin (c + 1) → Choose₂ spec ℓ Mid Mid₂ m₁ m₂)
    (ch₃ : Fin (c + 1) → Choose₃ spec Salt Mid₂ Msg (m₁ + m₂))
    (post : Option (LeafOut spec ℓ Salt Msg (m₁ + m₂)) → MultiOracleComp spec β) (L : spec.Log) :
    delayedEnd₃ enc (c + 1) rows ch₁ ch₂ ch₃ post L =
      ((delayedTry₃ enc (rows 0) (ch₁ 0) (ch₂ 0) (ch₃ 0) >>=
        afterTry post (delayedLoop₃ enc c (fun k => rows k.succ) (fun k => ch₁ k.succ)
          (fun k => ch₂ k.succ) (fun k => ch₃ k.succ) >>= fun o => ProgComp.lift (post o))).run
        L).map (Option.map Prod.fst) := by
  rw [delayedEnd₃, delayedLoop₃, retryLoop, ProgComp.bind_assoc, ProgComp.bind_assoc]
  refine congrArg (fun A : ProgComp spec β => (A.run L).map (Option.map Prod.fst))
    (congrArg _ (funext fun o => ?_))
  cases o with
  | none => exact (ProgComp.bind_assoc _ _ _).symm
  | some out => rfl

/-- A failed attempt with delayed leaves adds at most `m₁ + m₂` entries of the leaf oracle to
the cache, if its stages do not ask the leaf oracle: the leaves of the first opening, when the
third stage fails. -/
theorem count_of_delayedTry₃_none {qa qb qc : ι → ℕ} {ch₁₀ : Choose₁ spec ℓ Row Mid m₁ m₂}
    {ch₂₀ : Choose₂ spec ℓ Mid Mid₂ m₁ m₂} {ch₃₀ : Choose₃ spec Salt Mid₂ Msg (m₁ + m₂)}
    (h₁ : ∀ d, (ch₁₀ d).QueryBound qa) (hqa : qa ℓ = 0)
    (h₂ : ∀ d a, (ch₂₀ d a).QueryBound qb) (hqb : qb ℓ = 0)
    (h₃ : ∀ salts a, (ch₃₀ salts a).QueryBound qc) (hqc : qc ℓ = 0) (rows₁ : Fin m₁ → Row)
    {L L' : spec.Log}
    (h : some (none, L') ∈ ((delayedTry₃ enc rows₁ ch₁₀ ch₂₀ ch₃₀).run L).support) :
    L'.count ℓ ≤ L.count ℓ + (m₁ + m₂) := by
  have hpure : ∀ {L₀ : spec.Log} {x : Option (LeafOut spec ℓ Salt Msg (m₁ + m₂))},
      some (none, L') ∈ ((ProgComp.pure x : ProgComp spec _).run L₀).support →
        x = none ∧ L' = L₀ := by
    intro L₀ x hx
    rw [ProgComp.run] at hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((PMF.mem_support_pure_iff _ _).mp hx))
    exact ⟨rfl, rfl⟩
  rw [delayedTry₃, ProgComp.run] at h
  obtain ⟨d₁, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  rw [ProgComp.run_lift_bind] at h
  obtain ⟨y, hy, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨new₁, hnew₁, hc₁⟩ := exists_append_of_mem_support (h₁ d₁) hy
  have hy₂ : y.2.count ℓ ≤ L.count ℓ := by
    rw [hnew₁, count_append]
    have := hc₁ ℓ
    omega
  rcases y with ⟨⟨rows₂, _ | a⟩, L₂⟩
  · obtain ⟨-, rfl⟩ := hpure h
    exact hy₂.trans (Nat.le_add_right _ _)
  · dsimp only at h
    rw [ProgComp.run] at h
    obtain ⟨d₂, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    rw [ProgComp.run_lift_bind] at h
    obtain ⟨w, hw, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    obtain ⟨new₂, hnew₂, hc₂⟩ := exists_append_of_mem_support (h₂ d₂ a) hw
    have hw₂ : w.2.count ℓ ≤ L.count ℓ := by
      rw [hnew₂, count_append]
      have := hc₂ ℓ
      have hy₂' : L₂.count ℓ ≤ L.count ℓ := hy₂
      omega
    rcases w with ⟨_ | Ia, L₃⟩
    · obtain ⟨-, rfl⟩ := hpure h
      exact hw₂.trans (Nat.le_add_right _ _)
    · dsimp only at h
      rw [ProgComp.run] at h
      obtain ⟨s, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      rw [ProgComp.run_programAll] at h
      split at h
      · cases (PMF.mem_support_pure_iff _ _).mp h
      · rename_i L₄ hinstall
        obtain ⟨-, -, rfl⟩ := ProgComp.fresh_of_installAll hinstall
        rw [ProgComp.run_lift_bind] at h
        obtain ⟨u, hu, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
        obtain ⟨new₃, hnew₃, hc₃⟩ := exists_append_of_mem_support (h₃ _ _) hu
        rcases u with ⟨_ | Im, L₅⟩
        · have hL₅ : L₅.count ℓ ≤ L.count ℓ + (m₁ + m₂) := by
            have hnew₃' : L₅ = new₃ ++ _ := hnew₃
            rw [hnew₃', count_append, count_append, count_reverse]
            have := hc₃ ℓ
            have := count_openedEntries_le enc Ia.1 (fun j _ => Fin.append rows₁ rows₂ j) s
              (Fin.append d₁ d₂) ℓ
            have hw₂' : L₃.count ℓ ≤ L.count ℓ := hw₂
            simp only [↓reduceIte] at this
            omega
          obtain ⟨-, rfl⟩ := hpure h
          exact hL₅
        · dsimp only at h
          rw [ProgComp.run_programAll] at h
          split at h
          · cases (PMF.mem_support_pure_iff _ _).mp h
          · exact absurd (hpure h).1 (by simp)

omit [Fintype Salt] [Nonempty Salt] in
/-- Two games that run the same attempt and then differ only after its failure are within `ε`,
if what follows a failure is within `ε` on every cache that a failed attempt can leave. The
first game takes what follows a failure from a mixture of computations without programming. -/
theorem afterTry_eventClose {Ω : Type}
    (A : ProgComp spec (Option (LeafOut spec ℓ Salt Msg (m₁ + m₂))))
    (post : Option (LeafOut spec ℓ Salt Msg (m₁ + m₂)) → MultiOracleComp spec β) (ν : PMF Ω)
    (rest : Ω → MultiOracleComp spec β) (R : ProgComp spec β) (L : spec.Log) {ε : ℝ≥0∞}
    (h : ∀ L', some (none, L') ∈ (A.run L).support →
      EventClose (ν.bind fun ω => ((rest ω).runRandom L').map fun v => some v.1)
        ((R.run L').map (Option.map Prod.fst)) ε) :
    EventClose
      (ν.bind fun ω =>
        ((A >>= afterTry post (ProgComp.lift (rest ω))).run L).map (Option.map Prod.fst))
      (((A >>= afterTry post R).run L).map (Option.map Prod.fst)) ε := by
  simp only [ProgComp.run_bind, PMF.map_bind]
  rw [PMF.bind_comm]
  refine eventClose_bind_const _ fun r hr => ?_
  rcases r with _ | ⟨_ | out, L'⟩
  · simp only [ProgComp.andThen_none, PMF.bind_const]
    exact (EventClose.refl _).mono zero_le
  · simp only [ProgComp.andThen_some, afterTry, ProgComp.run_lift, PMF.map_comp]
    exact h L' hr
  · simp only [ProgComp.andThen_some, afterTry, PMF.bind_const]
    exact (EventClose.refl _).mono zero_le

omit [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] in
/-- Opening no position installs nothing. -/
theorem installAll_openedEntries_of_empty {m : ℕ} {I : Finset (Fin m)} (hI : I = ∅)
    (o : (j : Fin m) → j ∈ I → Row) (s : Fin m → Salt) (d : Fin m → spec.range ℓ)
    (L : spec.Log) : ProgComp.installAll (openedEntries enc I o s d) L = some L := by
  subst hI
  rw [openedEntries_empty]
  rfl

omit [Fintype Salt] [Nonempty Salt] in
/-- With no first opening and a stage between the openings that opens nothing, the run from the
first opening on is the last phase on the same cache. -/
theorem openTail_of_pure {m : ℕ} {Aux₂ Aux' : Type}
    {mid₃ : (Fin m → Option Salt) → Aux₂ → MultiOracleComp spec (Finset (Fin m) × Aux')}
    (post : (Fin m → Option Salt) → Aux' → MultiOracleComp spec β) (rows : Fin m → Row)
    (d : Fin m → spec.range ℓ) (aux₂ : Aux₂) (l₂ : spec.Log) (s : Fin m → Salt) (stop : Aux')
    (hmid : mid₃ (reveal ∅ s) aux₂ = MultiOracleComp.pure (∅, stop)) :
    openTail enc mid₃ post rows d ∅ aux₂ l₂ s =
      ((post (reveal ∅ s) stop).runRandom l₂).map fun v => some (((∅, stop), l₂), some v) := by
  rw [openTail, delayedTail, installAll_openedEntries_of_empty enc rfl]
  dsimp only
  rw [hmid, runRandom, PMF.pure_map, PMF.pure_bind]
  dsimp only
  rw [delayedTail, installAll_openedEntries_of_empty enc (Finset.sdiff_self _)]
  simp only [Finset.union_empty, PMF.map_comp]
  rfl

/-- The delayed attempt of `delayedCont₃`, for the first attempt with `rest` after a failure, is
`delayedTry₃` followed by `afterTry`. The salts are drawn at the first opening, and they are not
used when the attempt fails before it. -/
theorem delayedCont₃_tryPost (rows₁ : Fin m₁ → Row) (ch₁₀ : Choose₁ spec ℓ Row Mid m₁ m₂)
    (ch₂₀ : Choose₂ spec ℓ Mid Mid₂ m₁ m₂) (ch₃₀ : Choose₃ spec Salt Mid₂ Msg (m₁ + m₂))
    (post : Option (LeafOut spec ℓ Salt Msg (m₁ + m₂)) → MultiOracleComp spec β)
    (rest : MultiOracleComp spec β) (L : spec.Log) :
    ((uniform (Fin (m₁ + m₂) → Salt)).bind fun s =>
        delayedCont₃ enc ch₁₀ (tryMid₂ ch₂₀) (tryMid₃ ch₃₀) (tryPost₂ post rest) none rows₁ L
          s).map OpenTrace.result =
      ((delayedTry₃ enc rows₁ ch₁₀ ch₂₀ ch₃₀ >>= afterTry post (ProgComp.lift rest)).run L).map
        (Option.map Prod.fst) := by
  have hrest : ∀ L₀ : spec.Log, ((ProgComp.lift rest).run L₀).map (Option.map Prod.fst) =
      (rest.runRandom L₀).map fun v => some v.1 := by
    intro L₀
    rw [ProgComp.run_lift, PMF.map_comp]
    rfl
  simp only [delayedCont₃, PMF.map_bind]
  rw [delayedTry₃]
  change _ = PMF.map _ (ProgComp.run (.draw (Fin m₁ → spec.range ℓ) fun d₁ =>
    (ProgComp.lift (ch₁₀ d₁) >>= _) >>= _) L)
  rw [ProgComp.run, PMF.map_bind, PMF.bind_comm]
  refine congrArg _ (funext fun d₁ => ?_)
  rw [PMF.bind_comm, ProgComp.bind_assoc, ProgComp.run_lift_bind, PMF.map_bind]
  refine congrArg _ (funext fun y => ?_)
  rcases y with ⟨⟨rows₂, _ | a⟩, L₂⟩
  · change _ = PMF.map _ (ProgComp.run (ProgComp.lift rest) L₂)
    rw [hrest]
    simp only [delayedRest₃, stopTrace, tryPost₂, PMF.map_comp]
    exact PMF.bind_const _ (PMF.map (fun v => some v.1) (rest.runRandom L₂))
  · change _ = PMF.map _ (ProgComp.run (.draw (Fin m₂ → spec.range ℓ) fun d₂ =>
      (ProgComp.lift (ch₂₀ d₂ a) >>= _) >>= _) L₂)
    rw [ProgComp.run, PMF.map_bind]
    simp only [delayedRest₃, PMF.map_bind, tryMid₂, runRandom_bind, PMF.bind_bind]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun d₂ => ?_)
    rw [PMF.bind_comm, ProgComp.bind_assoc, ProgComp.run_lift_bind, PMF.map_bind]
    refine congrArg _ (funext fun w => ?_)
    rcases w with ⟨_ | Ia, L₃⟩
    · change _ = PMF.map _ (ProgComp.run (ProgComp.lift rest) L₃)
      rw [hrest]
      have hop (s : Fin (m₁ + m₂) → Salt) := openTail_of_pure enc (mid₃ := tryMid₃ ch₃₀)
        (tryPost₂ post rest) (Fin.append rows₁ rows₂) (Fin.append d₁ d₂) none L₃ s none rfl
      simp only [runRandom, PMF.pure_bind, Option.map_none, Option.getD_none, PMF.map_comp, hop,
        tryPost₂]
      exact PMF.bind_const _ (PMF.map (fun v => some v.1) (rest.runRandom L₃))
    · change _ = PMF.map _ (ProgComp.run (.draw (Fin (m₁ + m₂) → Salt) fun s =>
        ProgComp.programAll _ _ >>= _) L₃)
      rw [ProgComp.run, PMF.map_bind]
      simp only [runRandom, PMF.pure_bind, Option.map_some, Option.getD_some, PMF.map_comp]
      refine congrArg _ (funext fun s => ?_)
      rw [ProgComp.programAll_bind, ProgComp.run_programAll, openTail, delayedTail]
      cases ProgComp.installAll (openedEntries enc Ia.1 (fun j _ => Fin.append rows₁ rows₂ j) s
        (Fin.append d₁ d₂)) L₃ with
      | none => simp [PMF.pure_map, OpenTrace.result]
      | some L₄ =>
        dsimp only
        rw [ProgComp.bind_assoc, ProgComp.run_lift_bind, PMF.map_bind]
        simp only [tryMid₃, runRandom_bind, PMF.map_bind, PMF.bind_map, PMF.bind_bind, runRandom,
          PMF.pure_bind, Function.comp_def]
        refine congrArg _ (funext fun u => ?_)
        rcases u with ⟨_ | Im, L₅⟩
        · change _ = PMF.map _ (ProgComp.run (ProgComp.lift rest) L₅)
          rw [hrest]
          simp only [Option.map_none, Option.getD_none, delayedTail,
            installAll_openedEntries_of_empty enc (Finset.empty_sdiff _), PMF.map_comp, tryPost₂]
          rfl
        · change _ = PMF.map _ (ProgComp.run (ProgComp.programAll _ _ >>= _) L₅)
          rw [ProgComp.programAll_bind, ProgComp.run_programAll]
          simp only [Option.map_some, Option.getD_some, delayedTail]
          cases ProgComp.installAll (openedEntries enc (Im.1 \ Ia.1)
            (fun j _ => Fin.append rows₁ rows₂ j) s (Fin.append d₁ d₂)) L₅ with
          | none => simp [PMF.pure_map, OpenTrace.result]
          | some L₆ =>
            change _ = PMF.map _ (ProgComp.run (ProgComp.lift (post _)) L₆)
            rw [ProgComp.run_lift]
            simp only [PMF.map_comp, tryPost₂]
            rfl

/-- **Leaf hiding across attempts with an early opening, from any cache.** On a cache with at
most `a` entries of the leaf oracle, the honest loop with uniform salts and the loop with delayed
leaves, each followed by `post`, are within

`(c * m * (a + q₃ ℓ) + C(c * m, 2) + C(c, 2) * (m * m)) / |Salt|`, with `m = m₁ + m₂`.

The stages must not ask the leaf oracle. The induction is over the attempts, with
`delayedLeaves₃_cache_error_bound` for the first attempt. The later attempts start from a cache with
up to `m` more leaf entries, those that a failed first attempt programmed at its first opening. This
gives the third term. -/
theorem honestLoop₃_cache_error_bound (henc : ∀ row, Function.Injective fun a => enc a row)
    {qa qb qc q₃ : ι → ℕ} (hqa : qa ℓ = 0) (hqb : qb ℓ = 0) (hqc : qc ℓ = 0) :
    ∀ (c : ℕ) (rows : Fin c → Fin m₁ → Row) (ch₁ : Fin c → Choose₁ spec ℓ Row Mid m₁ m₂)
      (ch₂ : Fin c → Choose₂ spec ℓ Mid Mid₂ m₁ m₂)
      (ch₃ : Fin c → Choose₃ spec Salt Mid₂ Msg (m₁ + m₂))
      (post : Option (LeafOut spec ℓ Salt Msg (m₁ + m₂)) → MultiOracleComp spec β),
      (∀ k d, (ch₁ k d).QueryBound qa) → (∀ k d a, (ch₂ k d a).QueryBound qb) →
      (∀ k salts a, (ch₃ k salts a).QueryBound qc) →
      (∀ o, (post o).QueryBound q₃) → ∀ (L : spec.Log) (a : ℕ), L.count ℓ ≤ a →
        EventClose
          ((uniform (Fin c → Fin (m₁ + m₂) → Salt)).bind fun S =>
            honestEnd₃ enc c rows ch₁ ch₂ ch₃ post S L)
          (delayedEnd₃ enc c rows ch₁ ch₂ ch₃ post L)
          (((c * (m₁ + m₂) * (a + q₃ ℓ) + (c * (m₁ + m₂)).choose 2 +
            c.choose 2 * ((m₁ + m₂) * (m₁ + m₂)) : ℕ) : ℝ≥0∞) / Fintype.card Salt)
  | 0, rows, ch₁, ch₂, ch₃, post, _, _, _, _, L, a, _ => by
    have h₁ (S : Fin 0 → Fin (m₁ + m₂) → Salt) : honestEnd₃ enc 0 rows ch₁ ch₂ ch₃ post S L =
        ((post none).runRandom L).map fun z => some z.1 := rfl
    have h₂ : delayedEnd₃ enc 0 rows ch₁ ch₂ ch₃ post L =
        ((post none).runRandom L).map fun z => some z.1 := by
      change PMF.map _ (ProgComp.run (ProgComp.lift (post none)) L) = _
      rw [ProgComp.run_lift, PMF.map_comp]
      rfl
    simp only [h₁, h₂, PMF.bind_const]
    exact (EventClose.refl _).mono zero_le
  | c + 1, rows, ch₁, ch₂, ch₃, post, hch₁, hch₂, hch₃, hpost, L, a, hL => by
    have hmid₂ : ∀ (d₁ : Fin m₁ → spec.range ℓ) (d₂ : Fin m₂ → spec.range ℓ) (x : Mid),
        (tryMid₂ (ch₂ 0) d₁ d₂ x).QueryBound fun j => qb j + 0 :=
      fun d₁ d₂ x => (hch₂ 0 d₂ x).bind fun _ => .pure _ _
    have hmid₃ : ∀ (salts : Fin (m₁ + m₂) → Option Salt)
        (x : Option ((Fin (m₁ + m₂) → spec.range ℓ) × Finset (Fin (m₁ + m₂)) × Mid₂)),
        (tryMid₃ (ch₃ 0) salts x).QueryBound fun j => qc j + 0 := by
      rintro salts (_ | x)
      · exact .pure _ _
      · exact (hch₃ 0 _ _).bind fun _ => .pure _ _
    -- The last phase after the first attempt: `post`, or the later honest attempts and `post`.
    have hpost' (S' : Fin c → Fin (m₁ + m₂) → Salt) : ∀ salts a',
        (tryPost₂ post (honestLoop₃ enc c (fun k => rows k.succ) (fun k => ch₁ k.succ)
          (fun k => ch₂ k.succ) (fun k => ch₃ k.succ) S' >>= post) salts a').QueryBound
          fun j => c * (Function.update (fun _ => 0) ℓ (m₁ + m₂) j + (qa j + (qb j + qc j))) +
            q₃ j := by
      rintro salts (_ | x)
      · exact (honestLoop₃_queryBound enc c _ _ _ _ S' (fun k d => hch₁ k.succ d)
          (fun k d a => hch₂ k.succ d a) fun k salts a => hch₃ k.succ salts a).bind hpost
      · exact (hpost _).mono fun j => Nat.le_add_left _ _
    -- The first attempt, for fixed salts of the later attempts.
    have hfirst (S' : Fin c → Fin (m₁ + m₂) → Salt) :=
      delayedLeaves₃_cache_error_bound enc henc (hch₁ 0) hmid₂ hmid₃ (hpost' S') none (rows 0)
        hL
    simp only [delayedCont₃_tryPost] at hfirst
    -- The later attempts, by induction.
    have hlater := honestLoop₃_cache_error_bound henc hqa hqb hqc c (fun k => rows k.succ)
      (fun k => ch₁ k.succ) (fun k => ch₂ k.succ) (fun k => ch₃ k.succ) post
      (fun k d => hch₁ k.succ d) (fun k d a => hch₂ k.succ d a)
      (fun k salts a => hch₃ k.succ salts a) hpost
    have hsplit : ((uniform (Fin (c + 1) → Fin (m₁ + m₂) → Salt)).bind fun S =>
        honestEnd₃ enc (c + 1) rows ch₁ ch₂ ch₃ post S L) =
        (uniform (Fin c → Fin (m₁ + m₂) → Salt)).bind fun S' =>
          (uniform (Fin (m₁ + m₂) → Salt)).bind fun s =>
            honestCont₃ enc (ch₁ 0) (tryMid₂ (ch₂ 0)) (tryMid₃ (ch₃ 0))
              (tryPost₂ post (honestLoop₃ enc c (fun k => rows k.succ) (fun k => ch₁ k.succ)
                (fun k => ch₂ k.succ) (fun k => ch₃ k.succ) S' >>= post)) none (rows 0) L s := by
      simp only [honestEnd₃_succ]
      rw [uniform_fin_succ, PMF.bind_bind, PMF.bind_comm]
      simp only [PMF.bind_map, Function.comp_def, Fin.cons_zero, Fin.cons_succ]
    rw [hsplit, delayedEnd₃_succ]
    have hstep := (eventClose_bind_const (uniform (Fin c → Fin (m₁ + m₂) → Salt))
      fun S' _ => hfirst S').trans
      (afterTry_eventClose (delayedTry₃ enc (rows 0) (ch₁ 0) (ch₂ 0) (ch₃ 0)) post
        (uniform (Fin c → Fin (m₁ + m₂) → Salt))
        (fun S' => honestLoop₃ enc c (fun k => rows k.succ) (fun k => ch₁ k.succ)
          (fun k => ch₂ k.succ) (fun k => ch₃ k.succ) S' >>= post) _ L
        fun L' hL' => hlater L' (a + (m₁ + m₂))
          ((count_of_delayedTry₃_none enc (hch₁ 0) hqa (hch₂ 0) hqb (hch₃ 0) hqc (rows 0)
            hL').trans (Nat.add_le_add_right hL _)))
    refine hstep.mono (le_of_eq ?_)
    rw [← ENNReal.add_div, ← Nat.cast_add]
    congr 2
    have hc : (c + 1).choose 2 = c + c.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    rw [hqa, hqb, hqc, Function.update_self, Nat.succ_mul c (m₁ + m₂),
      choose_two_add (c * (m₁ + m₂)) (m₁ + m₂), hc]
    ring

/-- **Leaf hiding across attempts with an early opening.** In the two-phase experiment, the
honest loop of `c` attempts with uniform salts and the loop with delayed leaves are within

`(c * m * (q₁ ℓ + q₃ ℓ) + C(c * m, 2) + C(c, 2) * (m * m)) / |Salt|`, with `m = m₁ + m₂`.

The first term counts every query of the observer against each hidden salt, the second every
pair of salted columns, also across attempts and commitments, and the third each salted column of
an attempt against each leaf that an earlier attempt opened before it failed. The three stages
must not ask the leaf oracle. The positions of both openings are results of the stages, and the
third stage reads the salts of the first opening. -/
theorem honestLoop₃_twoPhase_error_bound {Aux : Type}
    (henc : ∀ row, Function.Injective fun a => enc a row) {q₁ qa qb qc q₃ : ι → ℕ}
    (hqa : qa ℓ = 0) (hqb : qb ℓ = 0) (hqc : qc ℓ = 0) (c : ℕ) (rows : Fin c → Fin m₁ → Row)
    (ch₁ : Fin c → Choose₁ spec ℓ Row Mid m₁ m₂) (ch₂ : Fin c → Choose₂ spec ℓ Mid Mid₂ m₁ m₂)
    (ch₃ : Fin c → Choose₃ spec Salt Mid₂ Msg (m₁ + m₂))
    (hch₁ : ∀ k d, (ch₁ k d).QueryBound qa) (hch₂ : ∀ k d a, (ch₂ k d a).QueryBound qb)
    (hch₃ : ∀ k salts a, (ch₃ k salts a).QueryBound qc)
    {pre : MultiOracleComp spec Aux}
    {post : Option (LeafOut spec ℓ Salt Msg (m₁ + m₂)) → Aux → MultiOracleComp spec β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      ((uniform (Fin c → Fin (m₁ + m₂) → Salt)).bind fun S =>
        twoPhase pre (ProgComp.lift (honestLoop₃ enc c rows ch₁ ch₂ ch₃ S)) post)
      (twoPhase pre (delayedLoop₃ enc c rows ch₁ ch₂ ch₃) post)
      (((c * (m₁ + m₂) * (q₁ ℓ + q₃ ℓ) + (c * (m₁ + m₂)).choose 2 +
        c.choose 2 * ((m₁ + m₂) * (m₁ + m₂)) : ℕ) : ℝ≥0∞) / Fintype.card Salt) := by
  have hH (S : Fin c → Fin (m₁ + m₂) → Salt) :
      twoPhase pre (ProgComp.lift (honestLoop₃ enc c rows ch₁ ch₂ ch₃ S)) post =
        (pre.runRandom []).bind fun y =>
          honestEnd₃ enc c rows ch₁ ch₂ ch₃ (fun o => post o y.1) S y.2 := by
    rw [twoPhase_eq_end]
    refine congrArg _ (funext fun y => ?_)
    rw [honestEnd₃, ← ProgComp.lift_bind, ProgComp.run_lift, PMF.map_comp]
    rfl
  have hD : twoPhase pre (delayedLoop₃ enc c rows ch₁ ch₂ ch₃) post =
      (pre.runRandom []).bind fun y =>
        delayedEnd₃ enc c rows ch₁ ch₂ ch₃ (fun o => post o y.1) y.2 :=
    twoPhase_eq_end _ _ _
  simp only [hH]
  rw [hD, PMF.bind_comm]
  refine eventClose_bind_const _ fun y hy => ?_
  obtain ⟨new, hnew, hc⟩ := exists_append_of_mem_support hpre hy
  refine honestLoop₃_cache_error_bound enc henc hqa hqb hqc c rows ch₁ ch₂ ch₃ _ hch₁ hch₂ hch₃
    (fun o => hpost o y.1) y.2 (q₁ ℓ) ?_
  rw [hnew, List.append_nil]
  exact hc ℓ

end Loop

end PQZcash.Hinoki.ZK
