module

public import PQZcash.Hinoki.ZK.LeavesOpen

@[expose] public section

/-!
# Stages that ask the leaf oracle, and leaves without salts

Hinoki commits to the columns of level 0 with leaves that have no salt, and to the columns of
level 1 with salted leaves. The leaves without a salt cannot be hidden by delaying them: the input
of a leaf is the column itself, so an observer who knows the column knows the input. They are
handled differently. They are hashed by the first stage of the attempt, as ordinary queries to
the leaf oracle, and the salted leaves of the other tree are delayed as in `LeavesOpen.lean`,
with an empty first batch of salted columns (`m₁ = 0` there).

This file has the two facts that this needs at the level of the leaves.

* The loop theorems of `LeavesOpen.lean` ask that the stages of an attempt do not query the leaf
  oracle. `count_of_delayedTry₃_none_le`, `honestLoop₃_cache_error_bound_of_asks` and
  `honestLoop₃_twoPhase_error_bound_of_asks` drop that condition. The stages' leaf queries add
  the term `c * c * m * (qa ℓ + qb ℓ + qc ℓ) / |Salt|`: each salted column against each leaf entry
  that the stages of an attempt leave in the cache.
* `plainLeaves_fail_prob_le`: hashing the columns of a state drawn from a law `μ` as fresh leaves
  fails, because two columns have one input or a column's input is already in the cache, with
  probability at most `m * k * δv + C(m, 2) * δp`. Here `k` bounds the leaf entries of the cache,
  `δv` the chance that a column's input is a given value, and `δp` the chance that two columns have
  one input. The cache must not depend on the state. When the leaf queries are programmed
  (`programQueries`), this is the chance that programming them fails.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

/-! ## Stages that ask the leaf oracle -/

section Loop

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {ℓ : ι} {Salt Row Mid Mid₂ Msg : Type}
  {m₁ m₂ : ℕ} (enc : Salt → Row → spec.domain ℓ)
  [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]
  [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] {β : Type}

/-- A failed attempt with delayed leaves adds at most `qa ℓ + qb ℓ + qc ℓ + (m₁ + m₂)` entries of
the leaf oracle to the cache: what its stages ask, and the leaves of the first opening when the
third stage fails. -/
theorem count_of_delayedTry₃_none_le {qa qb qc : ι → ℕ} {ch₁₀ : Choose₁ spec ℓ Row Mid m₁ m₂}
    {ch₂₀ : Choose₂ spec ℓ Mid Mid₂ m₁ m₂} {ch₃₀ : Choose₃ spec Salt Mid₂ Msg (m₁ + m₂)}
    (h₁ : ∀ d, (ch₁₀ d).QueryBound qa) (h₂ : ∀ d a, (ch₂₀ d a).QueryBound qb)
    (h₃ : ∀ salts a, (ch₃₀ salts a).QueryBound qc) (rows₁ : Fin m₁ → Row) {L L' : spec.Log}
    (h : some (none, L') ∈ ((delayedTry₃ enc rows₁ ch₁₀ ch₂₀ ch₃₀).run L).support) :
    L'.count ℓ ≤ L.count ℓ + (qa ℓ + qb ℓ + qc ℓ) + (m₁ + m₂) := by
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
  have hy₂ : y.2.count ℓ ≤ L.count ℓ + qa ℓ := by
    rw [hnew₁, count_append]
    have := hc₁ ℓ
    omega
  rcases y with ⟨⟨rows₂, _ | a⟩, L₂⟩
  · obtain ⟨-, rfl⟩ := hpure h
    exact hy₂.trans (by omega)
  · dsimp only at h
    rw [ProgComp.run] at h
    obtain ⟨d₂, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    rw [ProgComp.run_lift_bind] at h
    obtain ⟨w, hw, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    obtain ⟨new₂, hnew₂, hc₂⟩ := exists_append_of_mem_support (h₂ d₂ a) hw
    have hw₂ : w.2.count ℓ ≤ L.count ℓ + qa ℓ + qb ℓ := by
      rw [hnew₂, count_append]
      have := hc₂ ℓ
      have hy₂' : L₂.count ℓ ≤ L.count ℓ + qa ℓ := hy₂
      omega
    rcases w with ⟨_ | Ia, L₃⟩
    · obtain ⟨-, rfl⟩ := hpure h
      exact hw₂.trans (by omega)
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
        · have hL₅ : L₅.count ℓ ≤ L.count ℓ + (qa ℓ + qb ℓ + qc ℓ) + (m₁ + m₂) := by
            have hnew₃' : L₅ = new₃ ++ _ := hnew₃
            rw [hnew₃', count_append, count_append, count_reverse]
            have := hc₃ ℓ
            have := count_openedEntries_le enc Ia.1 (fun j _ => Fin.append rows₁ rows₂ j) s
              (Fin.append d₁ d₂) ℓ
            have hw₂' : L₃.count ℓ ≤ L.count ℓ + qa ℓ + qb ℓ := hw₂
            simp only [↓reduceIte] at this
            omega
          obtain ⟨-, rfl⟩ := hpure h
          exact hL₅
        · dsimp only at h
          rw [ProgComp.run_programAll] at h
          split at h
          · cases (PMF.mem_support_pure_iff _ _).mp h
          · exact absurd (hpure h).1 (by simp)

/-- **Leaf hiding across attempts whose stages ask the leaf oracle, from any cache.** On a cache
with at most `a` entries of the leaf oracle, the honest loop with uniform salts and the loop with
delayed leaves, each followed by `post`, are within

`(c * m * (a + q₃ ℓ) + C(c * m, 2) + C(c, 2) * (m * m) + c * c * m * e) / |Salt|`,

with `m = m₁ + m₂` and `e = qa ℓ + qb ℓ + qc ℓ` the leaf queries of the stages of one attempt.
This is `honestLoop₃_cache_error_bound` without its condition that the stages do not ask the leaf
oracle; with `e = 0` the bounds agree. It exists for the attempts whose first stage hashes leaves
without salts as ordinary queries. The proof is the same induction. -/
theorem honestLoop₃_cache_error_bound_of_asks
    (henc : ∀ row, Function.Injective fun a => enc a row) {qa qb qc q₃ : ι → ℕ} :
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
            c.choose 2 * ((m₁ + m₂) * (m₁ + m₂)) +
            c * c * (m₁ + m₂) * (qa ℓ + qb ℓ + qc ℓ) : ℕ) : ℝ≥0∞) / Fintype.card Salt)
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
    have hlater := honestLoop₃_cache_error_bound_of_asks henc c (fun k => rows k.succ)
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
        fun L' hL' => hlater L' (a + (qa ℓ + qb ℓ + qc ℓ) + (m₁ + m₂))
          ((count_of_delayedTry₃_none_le enc (hch₁ 0) (hch₂ 0) (hch₃ 0) (rows 0)
            hL').trans (by omega)))
    refine hstep.mono (le_of_eq ?_)
    rw [← ENNReal.add_div, ← Nat.cast_add]
    congr 2
    have hc : (c + 1).choose 2 = c + c.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    rw [Function.update_self, Nat.succ_mul c (m₁ + m₂),
      choose_two_add (c * (m₁ + m₂)) (m₁ + m₂), hc]
    ring

/-- **Leaf hiding across attempts whose stages ask the leaf oracle.** In the two-phase
experiment, the honest loop of `c` attempts with uniform salts and the loop with delayed leaves
are within

`(c * m * (q₁ ℓ + q₃ ℓ) + C(c * m, 2) + C(c, 2) * (m * m) + c * c * m * e) / |Salt|`,

with `m = m₁ + m₂` and `e = qa ℓ + qb ℓ + qc ℓ`. This is `honestLoop₃_twoPhase_error_bound`
without its condition that the stages do not ask the leaf oracle. It is the step for an attempt
whose first stage hashes the leaves of a tree without salts: that tree's leaves are queries of the
stage, and only the salted columns of the other tree are delayed. -/
theorem honestLoop₃_twoPhase_error_bound_of_asks {Aux : Type}
    (henc : ∀ row, Function.Injective fun a => enc a row) {q₁ qa qb qc q₃ : ι → ℕ} (c : ℕ)
    (rows : Fin c → Fin m₁ → Row)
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
        c.choose 2 * ((m₁ + m₂) * (m₁ + m₂)) +
        c * c * (m₁ + m₂) * (qa ℓ + qb ℓ + qc ℓ) : ℕ) : ℝ≥0∞) / Fintype.card Salt) := by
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
  refine honestLoop₃_cache_error_bound_of_asks enc henc c rows ch₁ ch₂ ch₃ _ hch₁ hch₂ hch₃
    (fun o => hpost o y.1) y.2 (q₁ ℓ) ?_
  rw [hnew, List.append_nil]
  exact hc ℓ

end Loop

/-! ## Leaves without salts -/

section Plain

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {ℓ : ι} {Ω : Type} {m : ℕ}
  [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]

omit [∀ i, DecidableEq (spec.domain i)] in
/-- The input of one leaf without a salt is in a fixed cache with probability at most the
number of leaf entries of the cache times `δv`, the chance that the input is a given value. -/
theorem plainLeaf_mem_keys_prob_le (μ : PMF Ω) (x : Ω → spec.domain ℓ) {δv : ℝ≥0∞}
    (hv : ∀ y, μ.toOuterMeasure {ω | x ω = y} ≤ δv) (L : spec.Log) :
    μ.toOuterMeasure {ω | (⟨ℓ, x ω⟩ : spec.Query) ∈ L.keys} ≤ L.count ℓ * δv := by
  induction L with
  | nil => simp
  | cons e L ih =>
    obtain ⟨⟨i, y⟩, r⟩ := e
    have hcount : OracleSpec.Log.count (⟨⟨i, y⟩, r⟩ :: L) ℓ =
        OracleSpec.Log.count L ℓ + if i = ℓ then 1 else 0 := by
      simp [OracleSpec.Log.count, List.countP_cons]
    have hsplit : {ω | (⟨ℓ, x ω⟩ : spec.Query) ∈ (⟨⟨i, y⟩, r⟩ :: L : spec.Log).keys} ⊆
        {ω | (⟨ℓ, x ω⟩ : spec.Query) = ⟨i, y⟩} ∪ {ω | (⟨ℓ, x ω⟩ : spec.Query) ∈ L.keys} := by
      intro ω hω
      simpa [List.keys] using hω
    refine (measure_mono hsplit).trans ((measure_union_le _ _).trans ?_)
    rw [hcount]
    by_cases hi : i = ℓ
    · subst hi
      have heq : {ω | (⟨i, x ω⟩ : spec.Query) = ⟨i, y⟩} = {ω | x ω = y} := by
        ext ω
        simp
      rw [heq]
      simp only [↓reduceIte, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rw [add_comm (_ * δv)]
      exact add_le_add (hv y) ih
    · have hempty : {ω | (⟨ℓ, x ω⟩ : spec.Query) = ⟨i, y⟩} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω h => hi (Sigma.mk.inj h).1.symm
      rw [hempty, measure_empty, zero_add]
      simpa [hi] using ih

/-- **Fresh leaves without salts, on average over the state.** Let `x ω` be the inputs of the
leaves of a tree without salts for the state `ω`, drawn from `μ`. The inputs fail to be distinct
and new to a fixed cache `L` with probability at most `m * k * δv + C(m, 2) * δp`, where `k`
bounds the leaf entries of `L`, `δv` the chance that one input is a given value, and `δp` the
chance that two inputs at different positions agree. This is the bad event of hashing such
leaves: on its complement the answers are uniform and independent (`runRandom_askAll`), and
programming them succeeds (`installAll_of_fresh`). Without a salt the bound cannot hold for a
fixed state: the cache may hold the column. -/
theorem plainLeaves_fail_prob_le (μ : PMF Ω) (x : Ω → Fin m → spec.domain ℓ) {δv δp : ℝ≥0∞}
    (hv : ∀ j y, μ.toOuterMeasure {ω | x ω j = y} ≤ δv)
    (hp : ∀ i j, i ≠ j → μ.toOuterMeasure {ω | x ω i = x ω j} ≤ δp) (L : spec.Log) {k : ℕ}
    (hL : L.count ℓ ≤ k) :
    μ.toOuterMeasure {ω | ¬(Function.Injective (x ω) ∧
      ∀ j, (⟨ℓ, x ω j⟩ : spec.Query) ∉ L.keys)} ≤ m * k * δv + m.choose 2 * δp := by
  classical
  -- Two positions with one input, or one input in the cache.
  have hsub : {ω | ¬(Function.Injective (x ω) ∧ ∀ j, (⟨ℓ, x ω j⟩ : spec.Query) ∉ L.keys)} ⊆
      (⋃ j ∈ (Finset.univ : Finset (Fin m)),
        {ω | (⟨ℓ, x ω j⟩ : spec.Query) ∈ L.keys}) ∪
      ⋃ s ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin m)),
        {ω | ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ x ω i = x ω j} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_and_or, not_forall, not_not] at hω
    rcases hω with hinj | ⟨j, hj⟩
    · obtain ⟨i, j, hij, hne⟩ : ∃ i j, x ω i = x ω j ∧ i ≠ j := by
        by_contra h
        push Not at h
        exact hinj h
      refine Or.inr (Set.mem_biUnion (x := {i, j}) ?_ ⟨i, by simp, j, by simp, hne, hij⟩)
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩
    · exact Or.inl (Set.mem_biUnion (Finset.mem_univ j) hj)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ j : Fin m, μ.toOuterMeasure {ω | (⟨ℓ, x ω j⟩ : spec.Query) ∈ L.keys}
        ≤ ∑ _j : Fin m, (k : ℝ≥0∞) * δv := Finset.sum_le_sum fun j _ =>
          (plainLeaf_mem_keys_prob_le μ (fun ω => x ω j) (hv j) L).trans
            (mul_le_mul_left (by exact_mod_cast hL) _)
      _ = m * k * δv := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  · refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ s ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin m)),
          μ.toOuterMeasure {ω | ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ x ω i = x ω j}
        ≤ ∑ _s ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin m)), δp :=
          Finset.sum_le_sum fun s hs => by
            obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
            refine (measure_mono fun ω hω => ?_).trans (hp i j hij)
            obtain ⟨a, ha, b, hb, hab, heq⟩ := hω
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd rfl hab
            · exact heq
            · exact heq.symm
            · exact absurd rfl hab
      _ = m.choose 2 * δp := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

end Plain

end PQZcash.Hinoki.ZK
