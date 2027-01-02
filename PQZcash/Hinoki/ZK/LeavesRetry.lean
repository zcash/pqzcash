module

public import PQZcash.Hinoki.ZK.FiatShamirRetry

@[expose] public section

/-!
# Hiding of salted leaves across attempts

`Trees.lean` hides the salted leaves of one commitment between two phases of an observer that
only queries. A prover that retries commits several times on one cache. This file proves the
hiding for the whole loop of attempts, with the bound of `Trees.lean` for all `c * m` leaves.
It is the step that `FiatShamirRetry.lean` leaves open as `hleaves`.

## The model

* An attempt has two stages. It hashes its `m` salted columns, and then runs `choose` on the leaf
  digests. `choose` returns the opened positions with a message, or `none`. `none` is a public
  failure: the attempt opens nothing, and the loop goes on to the next attempt. So a discarded
  attempt reveals no salt.
* `honestLoop` is the loop of honest attempts for given salts. It only queries. `delayedLoop` is
  the loop with delayed leaves. An attempt draws its leaf digests, and programs the leaf oracle
  at the opened salted columns after `choose` has succeeded. A failed attempt with delayed leaves
  programs nothing and reads no column.
* `choose k` is any computation that does not ask the leaf oracle. It may stop early, so this
  file covers an attempt that fails in the middle of its rounds.
* The salts of all attempts are uniform and independent. They are coins of the prover and are
  fixed before the first phase. Salts of attempts that never run are not used.

## The result

`honestLoop_twoPhase_error_bound`: in the two-phase experiment, the honest loop and the loop with
delayed leaves are within

  `(c * m * (q₁ ℓ + q₃ ℓ) + C(c * m, 2)) / |Salt|`.

The count is: every query of the observer to the leaf oracle against each of the `c * m` hidden
salts, and every pair of salted columns, also across attempts.

## The proof

* `delayedLeaves_cache_error_bound` compares the two games of `Trees.lean` from any cache, with
  the number of leaf entries of that cache in place of the first budget. It joins the
  two couplings of `Trees.lean`, which are stated for a cache, with a bound on the bad event for
  a cache (`delayedCont_bad_prob_le`).
* `honestLoop_cache_error_bound` is an induction over the attempts. The first attempt is one such
  game on the current cache. Its last phase is the rest of the honest loop, with the salts of the
  later attempts fixed, and then the observer. That phase only queries, as the lemma needs. This
  is why the leaves are delayed from the first attempt on. Once the first attempt has delayed
  leaves, it leaves no leaf entry if it fails, and it ends the loop if it succeeds. So the
  hypothesis of the induction applies to the cache after a failure, with the same count of leaf
  entries. `choose_two_add` adds the two bounds.
* `delayedLoop_eq_retryLoop` writes the loop with delayed leaves as `retryLoop` over
  `delayedTry`, for `FiatShamirTry.lean`.

## What is not covered

* An attempt with two commitments, where the columns of the second depend on challenges. With
  delayed leaves the opening of the first tree is programming, and it comes after the second
  commitment. The lemma for a cache needs a last phase that only queries. What is missing is the
  coupling of `Trees.lean` with programming in the last phase.
* A `choose` that asks the leaf oracle.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

/-- A mixture of pairs of laws that are each within `ε` is within `ε`. -/
theorem eventClose_bind_const {Ω β : Type*} (μ : PMF Ω) {f g : Ω → PMF β} {ε : ℝ≥0∞}
    (h : ∀ ω ∈ μ.support, EventClose (f ω) (g ω) ε) : EventClose (μ.bind f) (μ.bind g) ε := by
  have h' := eventClose_bind μ (fun _ => ε) h
  rwa [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul] at h'

/-- The pairs among `x + y` things: those among `x`, those among `y`, and the mixed ones. -/
theorem choose_two_add (x y : ℕ) : (x + y).choose 2 = x.choose 2 + y.choose 2 + x * y := by
  induction y with
  | zero => simp
  | succ y ih =>
    have h₁ : (x + y + 1).choose 2 = (x + y) + (x + y).choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    have h₂ : (y + 1).choose 2 = y + y.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    rw [← Nat.add_assoc, h₁, h₂, ih, Nat.mul_succ]
    omega

section Cache

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {ℓ : ι} {Salt Row : Type} {m : ℕ}
  [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [Fintype Salt] [Nonempty Salt]
  (enc : Salt → Row → spec.domain ℓ) {Aux Aux' β : Type}
  {mid : (Fin m → spec.range ℓ) → Aux → MultiOracleComp spec (Finset (Fin m) × Aux')}
  {post : (Fin m → Option Salt) → Aux' → MultiOracleComp spec β}

/-- The bad event of game S from a fixed cache `l₁` with at most `c₁` entries of the leaf oracle:
its probability is at most `(m * (c₁ + q₂ ℓ + q₃ ℓ) + C(m, 2)) / |Salt|`. -/
theorem delayedCont_bad_prob_le (henc : ∀ row, Function.Injective fun a => enc a row)
    {q₂ q₃ : ι → ℕ} (hmid : ∀ d aux, (mid d aux).QueryBound q₂)
    (hpost : ∀ salts aux', (post salts aux').QueryBound q₃) (rows : Fin m → Row) (aux : Aux)
    {l₁ : spec.Log} {c₁ : ℕ} (hl₁ : l₁.count ℓ ≤ c₁) :
    ((uniform (Fin m → Salt)).bind fun s =>
        delayedCont enc mid post rows aux l₁ s).toOuterMeasure {tr | tr.Bad enc} ≤
      ((m * (c₁ + q₂ ℓ + q₃ ℓ) + m.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt := by
  have hcomm : ((uniform (Fin m → Salt)).bind fun s => delayedCont enc mid post rows aux l₁ s) =
      (uniform (Fin m → spec.range ℓ)).bind fun d => ((mid d aux).runRandom l₁).bind fun w =>
        (uniform (Fin m → Salt)).bind fun s =>
          (delayedTail enc post rows d w.1.1 w.1.2 w.2 s).map fun res =>
            (⟨rows, s, w.1.1, w.2, res⟩ : DelayedTrace spec Salt Row m β) := by
    simp only [delayedCont]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun d => ?_)
    exact PMF.bind_comm _ _ _
  rw [hcomm]
  refine toOuterMeasure_bind_le fun d _ => toOuterMeasure_bind_le fun w hw => ?_
  obtain ⟨new, hnew, hc⟩ := exists_append_of_mem_support (hmid d aux) hw
  have hl₂ : w.2.count ℓ ≤ c₁ + q₂ ℓ := by
    rw [hnew, count_append]
    have := hc ℓ
    omega
  exact delayedTail_bad_prob_le enc henc hpost rows d w.1.1 w.1.2 hl₂

/-- **From honest leaves to delayed leaves, from any cache.** The hiding of `Trees.lean` for a
commitment that starts on a fixed cache `l₁`, with fixed columns. The cache may come from any
history, with programming or not. It has at most `c₁` entries of the leaf oracle, and they count
as the queries of a first phase did. -/
theorem delayedLeaves_cache_error_bound (henc : ∀ row, Function.Injective fun a => enc a row)
    {q₂ q₃ : ι → ℕ} (hmid : ∀ d aux, (mid d aux).QueryBound q₂)
    (hpost : ∀ salts aux', (post salts aux').QueryBound q₃) (rows : Fin m → Row) (aux : Aux)
    {l₁ : spec.Log} {c₁ : ℕ} (hl₁ : l₁.count ℓ ≤ c₁) :
    EventClose ((uniform (Fin m → Salt)).bind fun s => honestCont enc mid post rows aux l₁ s)
      (((uniform (Fin m → Salt)).bind fun s => delayedCont enc mid post rows aux l₁ s).map
        fun tr => tr.result.map Prod.fst)
      (((m * (c₁ + q₂ ℓ + q₃ ℓ) + m.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt) := by
  intro T
  have hbad := delayedCont_bad_prob_le enc henc hmid hpost rows aux hl₁
  have h₁ : ((uniform (Fin m → Salt)).bind fun s =>
        honestCont enc mid post rows aux l₁ s).toOuterMeasure T ≤
      ((uniform (Fin m → Salt)).bind fun s =>
        delayedCont enc mid post rows aux l₁ s).toOuterMeasure
          {tr | tr.result.map Prod.fst ∈ T ∨ tr.Bad enc} := by
    rw [← expect_indicator, ← expect_indicator, expect_bind, expect_bind]
    refine expect_mono fun s _ => ?_
    exact expect_honestCont_le enc (indicator_one_le_one T)
      (fun tr => indicator_one_le_indicator_one Or.inl)
      (fun tr htr => by rw [Set.indicator_of_mem (Or.inr htr)]) _ _ _ _
  have h₂ : ((uniform (Fin m → Salt)).bind fun s =>
        delayedCont enc mid post rows aux l₁ s).toOuterMeasure
          {tr | tr.result.map Prod.fst ∈ T ∧ ¬tr.Bad enc} ≤
      ((uniform (Fin m → Salt)).bind fun s =>
        honestCont enc mid post rows aux l₁ s).toOuterMeasure T := by
    rw [← expect_indicator, ← expect_indicator, expect_bind, expect_bind]
    refine expect_mono fun s _ => ?_
    exact expect_delayedCont_le enc (fun tr => indicator_one_le_indicator_one And.left)
      (fun tr htr => Set.indicator_of_notMem (fun h => h.2 htr) _) _ _ _ _
  rw [PMF.toOuterMeasure_map_apply]
  constructor
  · calc _ ≤ _ := h₁
      _ ≤ ((uniform (Fin m → Salt)).bind fun s =>
            delayedCont enc mid post rows aux l₁ s).toOuterMeasure
              ((fun tr => tr.result.map Prod.fst) ⁻¹' T) +
          ((uniform (Fin m → Salt)).bind fun s =>
            delayedCont enc mid post rows aux l₁ s).toOuterMeasure {tr | tr.Bad enc} :=
        measure_union_le _ _
      _ ≤ _ := add_le_add le_rfl hbad
  · calc _ ≤ ((uniform (Fin m → Salt)).bind fun s =>
          delayedCont enc mid post rows aux l₁ s).toOuterMeasure
            ({tr | tr.result.map Prod.fst ∈ T ∧ ¬tr.Bad enc} ∪ {tr | tr.Bad enc}) := by
          refine measure_mono fun tr htr => ?_
          by_cases hb : tr.Bad enc
          · exact Or.inr hb
          · exact Or.inl ⟨htr, hb⟩
      _ ≤ _ := measure_union_le _ _
      _ ≤ _ := add_le_add h₂ hbad

end Cache

section Loop

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {ℓ : ι} {Salt Row Msg : Type} {m : ℕ}

/-- What a successful attempt publishes at the level of the leaves: the leaf digests, the opened
positions, a message, and the salts of the opened positions. -/
abbrev LeafOut (spec : OracleSpec.{uι, ud, 0} ι) (ℓ : ι) (Salt Msg : Type) (m : ℕ) : Type :=
  (Fin m → spec.range ℓ) × Finset (Fin m) × Msg × (Fin m → Option Salt)

/-- The rest of an attempt after its leaves are hashed. `none` is a public failure: the attempt
is discarded and nothing of it is opened. -/
abbrev Choose (spec : OracleSpec.{uι, ud, 0} ι) (ℓ : ι) (Msg : Type) (m : ℕ) : Type _ :=
  (Fin m → spec.range ℓ) → MultiOracleComp spec (Option (Finset (Fin m) × Msg))

variable (enc : Salt → Row → spec.domain ℓ)

/-- **The honest loop**, for given salts. Attempt `k` hashes its columns with the salts `S k` and
runs `choose k` on the digests. The first attempt that does not fail publishes its digests, its
positions, its message and the salts of the opened positions. A failed attempt publishes nothing,
and its queries stay in the cache. `none` is exhaustion. -/
def honestLoop : (c : ℕ) → (Fin c → Fin m → Row) → (Fin c → Choose spec ℓ Msg m) →
    (Fin c → Fin m → Salt) → MultiOracleComp spec (Option (LeafOut spec ℓ Salt Msg m))
  | 0, _, _, _ => .pure none
  | c + 1, rows, choose, S =>
    askAll ℓ m (leafInputs enc (rows 0) (S 0)) >>= fun d => choose 0 d >>= fun r =>
      match r with
      | some Im => .pure (some (d, Im.1, Im.2, reveal Im.1 (S 0)))
      | none => honestLoop c (fun k => rows k.succ) (fun k => choose k.succ) fun k => S k.succ

variable [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

/-- **The loop with delayed leaves.** Attempt `k` draws its digests and runs `choose k` on them.
Only the attempt that does not fail draws salts and programs the leaf oracle, at its opened
salted columns. A failed attempt asks and programs no leaf. -/
def delayedLoop : (c : ℕ) → (Fin c → Fin m → Row) → (Fin c → Choose spec ℓ Msg m) →
    ProgComp spec (Option (LeafOut spec ℓ Salt Msg m))
  | 0, _, _ => .pure none
  | c + 1, rows, choose =>
    .draw (Fin m → spec.range ℓ) fun d => ProgComp.lift (choose 0 d) >>= fun r =>
      match r with
      | some Im => delayedOpen enc d Im.1 (fun j _ => rows 0 j) >>= fun salts =>
          .pure (some (d, Im.1, Im.2, salts))
      | none => delayedLoop c (fun k => rows k.succ) fun k => choose k.succ

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] {β : Type}

omit [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [∀ i, DecidableEq (spec.domain i)] in
/-- The honest loop asks the leaf oracle `m` times for each attempt, and what `choose` asks. -/
theorem honestLoop_queryBound {q₂ : ι → ℕ} :
    ∀ (c : ℕ) (rows : Fin c → Fin m → Row) (choose : Fin c → Choose spec ℓ Msg m)
      (S : Fin c → Fin m → Salt), (∀ k d, (choose k d).QueryBound q₂) →
      (honestLoop enc c rows choose S).QueryBound
        fun j => c * (Function.update (fun _ => 0) ℓ m j + q₂ j)
  | 0, _, _, _, _ => .pure _ _
  | c + 1, rows, choose, S, h => by
    have hrest : ∀ (d : Fin m → spec.range ℓ) (r : Option (Finset (Fin m) × Msg)),
        (match r with
          | some Im => (MultiOracleComp.pure (some (d, Im.1, Im.2, reveal Im.1 (S 0))) :
              MultiOracleComp spec (Option (LeafOut spec ℓ Salt Msg m)))
          | none => honestLoop enc c (fun k => rows k.succ) (fun k => choose k.succ)
              fun k => S k.succ).QueryBound
          fun j => c * (Function.update (fun _ => 0) ℓ m j + q₂ j) := by
      intro d r
      cases r with
      | some Im => exact .pure _ _
      | none => exact honestLoop_queryBound c _ _ _ fun k d => h k.succ d
    refine ((askAll_queryBound ℓ m _).bind fun d => (h 0 d).bind fun r => hrest d r).mono
      fun j => ?_
    rw [Nat.succ_mul]
    omega

/-- The end of the honest game from the cache `L`: the loop, then the last phase `post`. -/
noncomputable def honestEnd (c : ℕ) (rows : Fin c → Fin m → Row)
    (choose : Fin c → Choose spec ℓ Msg m)
    (post : Option (LeafOut spec ℓ Salt Msg m) → MultiOracleComp spec β)
    (S : Fin c → Fin m → Salt) (L : spec.Log) : PMF (Option β) :=
  ((honestLoop enc c rows choose S >>= post).runRandom L).map fun z => some z.1

/-- The end of the game with delayed leaves from the cache `L`. `none` is a failed
programming. -/
noncomputable def delayedEnd (c : ℕ) (rows : Fin c → Fin m → Row)
    (choose : Fin c → Choose spec ℓ Msg m)
    (post : Option (LeafOut spec ℓ Salt Msg m) → MultiOracleComp spec β) (L : spec.Log) :
    PMF (Option β) :=
  ((delayedLoop enc c rows choose >>= fun o => ProgComp.lift (post o)).run L).map
    (Option.map Prod.fst)

/-- The middle phase of one attempt, in the shape of `Trees.lean`: run `choose`, open the
positions of a success and nothing after a failure, and keep the digests and the result. -/
def tryMid (choose₀ : Choose spec ℓ Msg m) (d : Fin m → spec.range ℓ) (_ : Unit) :
    MultiOracleComp spec
      (Finset (Fin m) × ((Fin m → spec.range ℓ) × Option (Finset (Fin m) × Msg))) :=
  choose₀ d >>= fun r => .pure ((r.map Prod.fst).getD ∅, (d, r))

/-- The last phase after one attempt: `post` on the proof of a success, and `rest` after a
failure. `rest` is the later attempts with the last phase. -/
def tryPost (post : Option (LeafOut spec ℓ Salt Msg m) → MultiOracleComp spec β)
    (rest : MultiOracleComp spec β) (salts : Fin m → Option Salt)
    (a : (Fin m → spec.range ℓ) × Option (Finset (Fin m) × Msg)) : MultiOracleComp spec β :=
  match a.2 with
  | some Im => post (some (a.1, Im.1, Im.2, salts))
  | none => rest

/-- The end of the game after a successful attempt with delayed leaves: draw the salts, install
the opened leaves or fail, and run the last phase. -/
noncomputable def openEnd (rows₀ : Fin m → Row)
    (post : Option (LeafOut spec ℓ Salt Msg m) → MultiOracleComp spec β)
    (d : Fin m → spec.range ℓ) (Im : Finset (Fin m) × Msg) (L₂ : spec.Log) : PMF (Option β) :=
  (uniform (Fin m → Salt)).bind fun s =>
    (ProgComp.installAll (openedEntries enc Im.1 (fun j _ => rows₀ j) s d) L₂).elim
      (PMF.pure none) fun L₃ =>
        ((post (some (d, Im.1, Im.2, reveal Im.1 s))).runRandom L₃).map fun v => some v.1

/-- One attempt with delayed leaves from the cache `L`, followed by `openEnd` after a success
and by the kernel `X` after a failure. -/
noncomputable def tryEnd (rows₀ : Fin m → Row) (choose₀ : Choose spec ℓ Msg m)
    (post : Option (LeafOut spec ℓ Salt Msg m) → MultiOracleComp spec β)
    (X : spec.Log → PMF (Option β)) (L : spec.Log) : PMF (Option β) :=
  (uniform (Fin m → spec.range ℓ)).bind fun d => ((choose₀ d).runRandom L).bind fun w =>
    match w.1 with
    | some Im => openEnd enc rows₀ post d Im w.2
    | none => X w.2

omit [Fintype Salt] [Nonempty Salt] in
/-- The honest game with `c + 1` attempts is the honest game of `Trees.lean` for the first
attempt, with the later attempts in its last phase. -/
theorem honestEnd_succ (c : ℕ) (rows : Fin (c + 1) → Fin m → Row)
    (choose : Fin (c + 1) → Choose spec ℓ Msg m)
    (post : Option (LeafOut spec ℓ Salt Msg m) → MultiOracleComp spec β)
    (S : Fin (c + 1) → Fin m → Salt) (L : spec.Log) :
    honestEnd enc (c + 1) rows choose post S L =
      honestCont enc (tryMid (choose 0))
        (tryPost post (honestLoop enc c (fun k => rows k.succ) (fun k => choose k.succ)
          (fun k => S k.succ) >>= post)) (rows 0) () L (S 0) := by
  rw [honestEnd, honestLoop, honestCont]
  simp only [runRandom_bind, tryMid, PMF.map_bind, PMF.bind_bind]
  refine congrArg _ (funext fun z => congrArg _ (funext fun w => ?_))
  rcases w with ⟨_ | Im, L₂⟩
  · simp [tryPost, runRandom, runRandom_bind, PMF.map_bind]
  · simp [tryPost, runRandom]

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [Fintype Salt] [Nonempty Salt] in
/-- Nothing is opened at no position. -/
theorem openedEntries_empty (o : (j : Fin m) → j ∈ (∅ : Finset (Fin m)) → Row)
    (s : Fin m → Salt) (d : Fin m → spec.range ℓ) : openedEntries enc ∅ o s d = [] := by
  simp [openedEntries]

/-- The game of `Trees.lean` with delayed leaves, for the first attempt with `rest` after a
failure, is `tryEnd` with the run of `rest`. After a failure nothing is opened, so the salts are
not used. -/
theorem delayedCont_tryPost (rows₀ : Fin m → Row) (choose₀ : Choose spec ℓ Msg m)
    (post : Option (LeafOut spec ℓ Salt Msg m) → MultiOracleComp spec β)
    (rest : MultiOracleComp spec β) (L : spec.Log) :
    ((uniform (Fin m → Salt)).bind fun s =>
        delayedCont enc (tryMid choose₀) (tryPost post rest) rows₀ () L s).map
        (fun tr => tr.result.map Prod.fst) =
      tryEnd enc rows₀ choose₀ post (fun L₂ => (rest.runRandom L₂).map fun v => some v.1) L := by
  simp only [delayedCont, tryEnd, PMF.map_bind, PMF.map_comp, tryMid, runRandom_bind,
    PMF.bind_bind]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun d => ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun w => ?_)
  rcases w with ⟨_ | Im, L₂⟩
  · simp [runRandom, delayedTail, tryPost, openedEntries_empty, ProgComp.installAll,
      PMF.map_comp, Function.comp_def]
  · simp only [runRandom, PMF.pure_bind, Option.map_some, Option.getD_some, delayedTail, openEnd]
    refine congrArg _ (funext fun s => ?_)
    cases ProgComp.installAll (openedEntries enc Im.1 (fun j _ => rows₀ j) s d) L₂ with
    | none => simp [PMF.pure_map]
    | some L₃ => simp [tryPost, PMF.map_comp, Function.comp_def]

/-- The game with delayed leaves and `c + 1` attempts is `tryEnd` for the first attempt, with the
game of the later attempts after a failure. -/
theorem delayedEnd_succ (c : ℕ) (rows : Fin (c + 1) → Fin m → Row)
    (choose : Fin (c + 1) → Choose spec ℓ Msg m)
    (post : Option (LeafOut spec ℓ Salt Msg m) → MultiOracleComp spec β) (L : spec.Log) :
    delayedEnd enc (c + 1) rows choose post L =
      tryEnd enc (rows 0) (choose 0) post
        (delayedEnd enc c (fun k => rows k.succ) (fun k => choose k.succ) post) L := by
  rw [delayedEnd, delayedLoop, tryEnd]
  change PMF.map _ (ProgComp.run (.draw (Fin m → spec.range ℓ) fun d =>
    (ProgComp.lift (choose 0 d) >>= _) >>= _) L) = _
  rw [ProgComp.run, PMF.map_bind]
  refine congrArg _ (funext fun d => ?_)
  rw [ProgComp.bind_assoc, ProgComp.run_lift_bind, PMF.map_bind]
  refine congrArg _ (funext fun w => ?_)
  rcases w with ⟨_ | Im, L₂⟩
  · rfl
  · change PMF.map _ (ProgComp.run ((delayedOpen enc d Im.1 (fun j _ => rows 0 j) >>= _) >>= _)
      L₂) = openEnd enc (rows 0) post d Im L₂
    rw [ProgComp.bind_assoc, run_delayedOpen_bind, PMF.map_bind, openEnd]
    refine congrArg _ (funext fun s => ?_)
    cases ProgComp.installAll (openedEntries enc Im.1 (fun j _ => rows 0 j) s d) L₂ with
    | none => simp [PMF.pure_map]
    | some L₃ =>
      change PMF.map _ (ProgComp.run (ProgComp.lift (post _)) L₃) = _
      rw [ProgComp.run_lift, PMF.map_comp]
      rfl

/-- A mixture of the kernels after a failure may be taken after the attempt. -/
theorem tryEnd_bind {Ω : Type} (ν : PMF Ω) (rows₀ : Fin m → Row) (choose₀ : Choose spec ℓ Msg m)
    (post : Option (LeafOut spec ℓ Salt Msg m) → MultiOracleComp spec β)
    (X : Ω → spec.Log → PMF (Option β)) (L : spec.Log) :
    (ν.bind fun a => tryEnd enc rows₀ choose₀ post (X a) L) =
      tryEnd enc rows₀ choose₀ post (fun L₂ => ν.bind fun a => X a L₂) L := by
  simp only [tryEnd]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun d => ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun w => ?_)
  rcases w with ⟨_ | Im, L₂⟩
  · rfl
  · exact PMF.bind_const _ _

/-- Two kernels after a failure that are within `ε` on every cache with at most `a` leaf entries
give games within `ε`, if `choose₀` does not ask the leaf oracle. -/
theorem tryEnd_eventClose (rows₀ : Fin m → Row) {choose₀ : Choose spec ℓ Msg m} {q₂ : ι → ℕ}
    (hchoose : ∀ d, (choose₀ d).QueryBound q₂) (hq₂ : q₂ ℓ = 0)
    (post : Option (LeafOut spec ℓ Salt Msg m) → MultiOracleComp spec β)
    {X₁ X₂ : spec.Log → PMF (Option β)} {ε : ℝ≥0∞} {a : ℕ}
    (h : ∀ L₂ : spec.Log, L₂.count ℓ ≤ a → EventClose (X₁ L₂) (X₂ L₂) ε) {L : spec.Log}
    (hL : L.count ℓ ≤ a) :
    EventClose (tryEnd enc rows₀ choose₀ post X₁ L) (tryEnd enc rows₀ choose₀ post X₂ L) ε := by
  refine eventClose_bind_const _ fun d _ => eventClose_bind_const _ fun w hw => ?_
  obtain ⟨new, hnew, hc⟩ := exists_append_of_mem_support (hchoose d) hw
  rcases w with ⟨_ | Im, L₂⟩
  · refine h L₂ ?_
    have hnew' : L₂ = new ++ L := hnew
    rw [hnew', count_append]
    have := hc ℓ
    omega
  · exact (EventClose.refl _).mono zero_le

/-- **Leaf hiding across attempts, from any cache.** On a cache with at most `a` entries of the
leaf oracle, the honest loop with uniform salts and the loop with delayed leaves, each followed
by `post`, are within `(c * m * (a + q₃ ℓ) + C(c * m, 2)) / |Salt|`. `choose` must not ask the
leaf oracle. Attempt by attempt: the first attempt is the game of `Trees.lean` on this cache
with the later honest attempts in its last phase, and the later attempts start on a cache that
a failed delayed attempt left, which has no new leaf entry. -/
theorem honestLoop_cache_error_bound (henc : ∀ row, Function.Injective fun a => enc a row)
    {q₂ q₃ : ι → ℕ} (hq₂ : q₂ ℓ = 0) :
    ∀ (c : ℕ) (rows : Fin c → Fin m → Row) (choose : Fin c → Choose spec ℓ Msg m)
      (post : Option (LeafOut spec ℓ Salt Msg m) → MultiOracleComp spec β),
      (∀ k d, (choose k d).QueryBound q₂) → (∀ o, (post o).QueryBound q₃) →
      ∀ (L : spec.Log) (a : ℕ), L.count ℓ ≤ a →
        EventClose
          ((uniform (Fin c → Fin m → Salt)).bind fun S => honestEnd enc c rows choose post S L)
          (delayedEnd enc c rows choose post L)
          (((c * m * (a + q₃ ℓ) + (c * m).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt)
  | 0, rows, choose, post, _, _, L, a, _ => by
    have h₁ (S : Fin 0 → Fin m → Salt) : honestEnd enc 0 rows choose post S L =
        ((post none).runRandom L).map fun z => some z.1 := rfl
    have h₂ : delayedEnd enc 0 rows choose post L =
        ((post none).runRandom L).map fun z => some z.1 := by
      change PMF.map _ (ProgComp.run (ProgComp.lift (post none)) L) = _
      rw [ProgComp.run_lift, PMF.map_comp]
      rfl
    simp only [h₁, h₂, PMF.bind_const]
    exact (EventClose.refl _).mono zero_le
  | c + 1, rows, choose, post, hchoose, hpost, L, a, hL => by
    -- The last phase after the first attempt: `post`, or the later honest attempts and `post`.
    have hmid : ∀ (d : Fin m → spec.range ℓ) (u : Unit),
        (tryMid (choose 0) d u).QueryBound fun j => q₂ j + 0 :=
      fun d _ => (hchoose 0 d).bind fun _ => .pure _ _
    have hpost' (S' : Fin c → Fin m → Salt) : ∀ salts a',
        (tryPost post (honestLoop enc c (fun k => rows k.succ) (fun k => choose k.succ) S' >>=
          post) salts a').QueryBound
          fun j => c * (Function.update (fun _ => 0) ℓ m j + q₂ j) + q₃ j := by
      rintro salts ⟨d, _ | Im⟩
      · exact (honestLoop_queryBound enc c _ _ S' fun k d => hchoose k.succ d).bind hpost
      · exact (hpost _).mono fun j => Nat.le_add_left _ _
    -- The first attempt, for fixed salts of the later attempts.
    have hfirst (S' : Fin c → Fin m → Salt) :=
      delayedLeaves_cache_error_bound enc henc hmid (hpost' S') (rows 0) () hL
    simp only [delayedCont_tryPost] at hfirst
    -- The later attempts, by induction.
    have hlater := honestLoop_cache_error_bound henc hq₂ c (fun k => rows k.succ)
      (fun k => choose k.succ) post (fun k d => hchoose k.succ d) hpost
    have hsplit : ((uniform (Fin (c + 1) → Fin m → Salt)).bind fun S =>
        honestEnd enc (c + 1) rows choose post S L) =
        (uniform (Fin c → Fin m → Salt)).bind fun S' => (uniform (Fin m → Salt)).bind fun s =>
          honestCont enc (tryMid (choose 0))
            (tryPost post (honestLoop enc c (fun k => rows k.succ) (fun k => choose k.succ) S' >>=
              post)) (rows 0) () L s := by
      simp only [honestEnd_succ]
      rw [uniform_fin_succ, PMF.bind_bind, PMF.bind_comm]
      simp only [PMF.bind_map, Function.comp_def, Fin.cons_zero, Fin.cons_succ]
    rw [hsplit, delayedEnd_succ]
    have hstep := (eventClose_bind_const (uniform (Fin c → Fin m → Salt))
      fun S' _ => hfirst S').trans
      (by
        rw [tryEnd_bind]
        exact tryEnd_eventClose enc (rows 0) (hchoose 0) hq₂ post
          (fun L₂ hL₂ => hlater L₂ a hL₂) hL)
    refine hstep.mono (le_of_eq ?_)
    rw [← ENNReal.add_div, ← Nat.cast_add]
    congr 2
    rw [hq₂, Function.update_self, Nat.succ_mul c m, choose_two_add (c * m) m]
    ring

/-- One attempt with delayed leaves, as a challenger of its own: after a failure it returns
`none` and programs nothing. -/
def delayedTry (rows₀ : Fin m → Row) (choose₀ : Choose spec ℓ Msg m) :
    ProgComp spec (Option (LeafOut spec ℓ Salt Msg m)) :=
  .draw (Fin m → spec.range ℓ) fun d => ProgComp.lift (choose₀ d) >>= fun r =>
    match r with
    | some Im => delayedOpen enc d Im.1 (fun j _ => rows₀ j) >>= fun salts =>
        .pure (some (d, Im.1, Im.2, salts))
    | none => .pure none

omit [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] in
/-- The loop with delayed leaves is `retryLoop` over `delayedTry`, which stops at the first
attempt that returns a proof. -/
theorem delayedLoop_eq_retryLoop :
    ∀ (c : ℕ) (rows : Fin c → Fin m → Row) (choose : Fin c → Choose spec ℓ Msg m),
      delayedLoop enc c rows choose =
        retryLoop Option.isSome c (fun k => delayedTry enc (rows k) (choose k)) >>= fun r =>
          ProgComp.pure r.join
  | 0, _, _ => rfl
  | c + 1, rows, choose => by
    rw [delayedLoop, retryLoop, delayedTry]
    change _ = ProgComp.draw (Fin m → spec.range ℓ) fun d =>
      ((ProgComp.lift (choose 0 d) >>= _) >>= _) >>= _
    refine congrArg _ (funext fun d => ?_)
    rw [ProgComp.bind_assoc, ProgComp.bind_assoc]
    refine congrArg _ (funext fun r => ?_)
    cases r with
    | none => exact delayedLoop_eq_retryLoop c _ _
    | some Im =>
      refine Eq.trans ?_ (ProgComp.bind_assoc (delayedOpen enc d Im.1 fun j _ => rows 0 j)
        (fun salts => ProgComp.pure (some (d, Im.1, Im.2, salts))) _).symm
      rfl

/-- The two-phase experiment, as the first phase followed by a kernel on its cache. -/
theorem twoPhase_eq_end {Aux Out : Type} (pre : MultiOracleComp spec Aux)
    (chal : ProgComp spec Out) (post : Out → Aux → MultiOracleComp spec β) :
    twoPhase pre chal post = (pre.runRandom []).bind fun y =>
      ((chal >>= fun o => ProgComp.lift (post o y.1)).run y.2).map (Option.map Prod.fst) := by
  rw [twoPhase, ProgComp.outcome, twoPhaseComp, ProgComp.run_lift_bind, PMF.map_bind]

/-- **Leaf hiding across attempts.** In the two-phase experiment, the honest loop of `c` attempts
with uniform salts and the loop with delayed leaves are within

`(c * m * (q₁ ℓ + q₃ ℓ) + C(c * m, 2)) / |Salt|`,

the bound of `Trees.lean` for `c * m` leaves: every query of the observer against each of the
`c * m` hidden salts, and every pair of salted columns, also across attempts. `choose` must not ask
the leaf oracle. A failed attempt opens nothing in either game. -/
theorem honestLoop_twoPhase_error_bound {Aux : Type}
    (henc : ∀ row, Function.Injective fun a => enc a row) {q₁ q₂ q₃ : ι → ℕ} (hq₂ : q₂ ℓ = 0)
    (c : ℕ) (rows : Fin c → Fin m → Row) (choose : Fin c → Choose spec ℓ Msg m)
    (hchoose : ∀ k d, (choose k d).QueryBound q₂) {pre : MultiOracleComp spec Aux}
    {post : Option (LeafOut spec ℓ Salt Msg m) → Aux → MultiOracleComp spec β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      ((uniform (Fin c → Fin m → Salt)).bind fun S =>
        twoPhase pre (ProgComp.lift (honestLoop enc c rows choose S)) post)
      (twoPhase pre (delayedLoop enc c rows choose) post)
      (((c * m * (q₁ ℓ + q₃ ℓ) + (c * m).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card Salt) := by
  have hH (S : Fin c → Fin m → Salt) :
      twoPhase pre (ProgComp.lift (honestLoop enc c rows choose S)) post =
        (pre.runRandom []).bind fun y =>
          honestEnd enc c rows choose (fun o => post o y.1) S y.2 := by
    rw [twoPhase_eq_end]
    refine congrArg _ (funext fun y => ?_)
    rw [honestEnd, ← ProgComp.lift_bind, ProgComp.run_lift, PMF.map_comp]
    rfl
  have hD : twoPhase pre (delayedLoop enc c rows choose) post =
      (pre.runRandom []).bind fun y => delayedEnd enc c rows choose (fun o => post o y.1) y.2 :=
    twoPhase_eq_end _ _ _
  simp only [hH]
  rw [hD, PMF.bind_comm]
  refine eventClose_bind_const _ fun y hy => ?_
  obtain ⟨new, hnew, hc⟩ := exists_append_of_mem_support hpre hy
  refine honestLoop_cache_error_bound enc henc hq₂ c rows choose _ hchoose
    (fun o => hpost o y.1) y.2 (q₁ ℓ) ?_
  rw [hnew, List.append_nil]
  exact hc ℓ

end Loop

end PQZcash.Hinoki.ZK
