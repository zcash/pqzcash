module

public import PQZcash.Hinoki.Soundness.Composition.Limits.Soundness

@[expose] public section

/-!
# The verifier as a reduction, and the chance of a break apart

The soundness theorems bound the chance that the verifier accepts a statement that does not hold
of the extractor's message. Inside them is a reduction against fixed functions: if the verifier
accepts, the statement holds of the extractor's message, or the log of the run holds a break.
This file states the two apart, for the model's verifier at a limit on the reads of a scale.

* `classesOf scales A P hdomain` and `pairsOf scales A P hdomain` are the classes and the events
  of two answers of the soundness theorems: those of the ties of the five stages that are built
  (`tiedOf`, as in `verify_soundness_tied_extract_prob_le`).
* `Tied.relation_or_breaks`: against any functions, if the model's verifier accepts what the
  adversary output, the statement holds of the extractor's message, read from the log of the
  game that asks for the binding points first, *or* that log has a break: an answer in the set
  that one of the classes fixes for its query from the log before it, or one of the events of
  two answers. No chance is in it and no bound on the queries.
* `Tied.breaks_or_limit_prob_le`: the chance, in that game, that its log has a break or a limit
  met (`Limits.LimitMet`), is at most the verifier's error with the chance of the limits. It
  needs the bound on the queries and nothing about the run.
* `limitMet_logOf`: a limit met in the log of the game is met in the log of the game that asks
  for the binding points first. The second holds every query of the first, with its answer.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Fields
open CompElliptic.Fields.Pasta (Fp)
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Limits (LimitMet limitError)
open scoped ENNReal NNRat

variable {scales : ℕ} {key : Key} {A : Adversary}

/-! ## The classes and the events of the soundness theorems -/

/-- **The ties of the soundness theorems**: those of the five stages that are built, together
(`Tied.ofStages`), as `verify_soundness_tied_extract_prob_le` puts them in. -/
noncomputable def tiedOf (scales : ℕ) (A : Adversary) (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) : Tied scales key A P :=
  Tied.ofStages P (pallasStageTies P hdomain) (bitSumcheckTies P hdomain)
    (BitzTie.bitzStageTies P hdomain) (RingSwitchTie.sixthTies P hdomain)
    (Opening.openingStageTies P) (bitSumcheckTies_stage P hdomain)
    (BitzTie.bitzStageTies_charged P hdomain) (RingSwitchTie.sixthTies_stage P hdomain)

/-- **The classes of the soundness theorems**: the ways of the ties of the five stages. -/
noncomputable def classesOf (scales : ℕ) (A : Adversary) (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) : List Way :=
  (tiedOf scales A P hdomain).ways

/-- **The events of two answers of the soundness theorems**: the eight of `pairEvents` and
those that the ties add. -/
noncomputable def pairsOf (scales : ℕ) (A : Adversary) (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) : List (blake3.Log → Prop) :=
  pairEvents ++ (tiedOf scales A P hdomain).extra

/-! ## The reduction against fixed functions -/

/-- **The reduction, from the ties.** Take a key that passes the check of its conditions, with
every index of its relation in range, and the ties of the five stages. Against any functions, if
the model's verifier accepts what the adversary output, *either* the statement holds of the
extractor's message (`Beep.Join.messageOfBytes`), read from the log of the game that asks for the
binding points first, *or* that log has a break: an answer in the set that one of the classes
fixes for its query from the log before it, or one of the events of two answers.

`htest` is used by the step of the fifth stage, the BitZ reduction against fixed functions
(`bitSumcheckClaim_or_wrong`): a prime that the test takes is a prime. -/
theorem Tied.relation_or_breaks (P : KeyParts key) (T : Tied scales key A P)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (htest : Bitz.BasesSuffice) {O : blake3.Tables} (haccepts : Accepts scales key A O) :
    relationOf key P (A.runTables O).1
        (Beep.Join.messageOfBytes scales key (logOf scales key A O) (A.runTables O).2)
      ∨ Breaks T.ways (pairEvents ++ T.extra) (logOf scales key A O) := by
  by_cases hbreaks : Breaks T.ways (pairEvents ++ T.extra) (logOf scales key A O)
  · exact .inr hbreaks
  refine .inl ?_
  have hpacked : packedHolds scales key A O
      (Beep.Join.messageOfBytes scales key (logOf scales key A O) (A.runTables O).2) :=
    fun s hrun => by
      by_contra hwrong
      exact hbreaks (T.opening O s hrun hwrong)
  have hbitz : bitzHolds scales key A P O
      (Beep.Join.messageOfBytes scales key (logOf scales key A O) (A.runTables O).2) :=
    fun s hrun => by
      rcases bitzHolds_or_wrong hrun.reductions P.layout_eq P.setup_eq
          (hpacked s hrun) with h | hwrong
      · exact h
      · exact absurd (T.ringSwitch O s hrun hwrong) hbreaks
  have hbits : bitSumcheckHolds scales key A P O
      (Beep.Join.messageOfBytes scales key (logOf scales key A O) (A.runTables O).2) :=
    fun s hrun => by
      obtain ⟨hclaim, hbinary⟩ := hbitz s hrun
      rcases bitSumcheckClaim_or_wrong htest hrun.reductions P.layout_eq hclaim with h | hwrong
      · exact ⟨h, hbinary⟩
      · exact absurd (T.bitz O s hrun hwrong) hbreaks
  have hpallas : pallasHolds scales key A P O
      (Beep.Join.messageOfBytes scales key (logOf scales key A O) (A.runTables O).2) :=
    fun s hrun => by
      obtain ⟨hfourth, hbinary⟩ := hbits s hrun
      rcases pallasClaim_or_wrong hrun.reductions P.layout_eq
          ((Key.of_soundnessConditions hkey).2.2 P.layout P.layout_eq) _ hfourth with
        h | hwrong
      · exact ⟨h, hbinary⟩
      · exact absurd (T.bitSumcheck O s hrun hwrong) hbreaks
  obtain ⟨s, -, -, hrun, -⟩ := stages_of_verify haccepts
  obtain ⟨hclaim, hbinary⟩ := hpallas s hrun
  rcases equationsHold_or_pallasWrong hrun.pallas (Key.of_soundnessConditions hkey).1 hrange
      (Key.of_soundnessConditions hkey).2.1 _ _
      (fun i hi => Bitz.Join.slotValues_of_le key.relation _ hi) hclaim with heq | hwrong
  · exact ⟨heq, hbinary⟩
  · exact absurd (T.pallas O s hrun hwrong) hbreaks

/-! ## A limit met in the log of the game is met in the log that asks more -/

/-- A test that passes in a log passes in any log, answered by the same functions, that holds
its queries. -/
theorem Passed.of_keys {Start : Type} {C : Start → Blake3Comp Bool} {Ok : Start → Prop}
    {log log' : blake3.Log} {O : blake3.Tables} (h : Passed C Ok log)
    (hlog : ∀ e ∈ log, O e.1.1 e.1.2 = e.2) (hkeys : ∀ x ∈ log.keys, x ∈ log'.keys)
    (hlog' : ∀ e ∈ log', O e.1.1 e.1.2 = e.2) : Passed C Ok log' := by
  obtain ⟨O1, hO1, s, hok, hne, hqueries, hpass⟩ := h
  have hagree : ∀ x ∈ (C s).queries O1, O x.1 x.2 = O1 x.1 x.2 := by
    intro x hx
    obtain ⟨r, hr⟩ := List.mem_keys.mp (hqueries x hx)
    exact (hlog _ hr).trans (hO1 _ hr).symm
  obtain ⟨hrun, hsame⟩ := run_eq_of_agree (C s) O O1 hagree
  refine ⟨O, hlog', s, hok, hsame ▸ hne, fun x hx => hkeys x (hqueries x (hsame ▸ hx)), ?_⟩
  rw [hrun]
  exact hpass

/-- A limit met in a log is met in any log, answered by the same functions, that holds its
queries. -/
theorem limitMet_of_keys {log log' : blake3.Log} {O : blake3.Tables} (h : LimitMet key log)
    (hlog : ∀ e ∈ log, O e.1.1 e.1.2 = e.2) (hkeys : ∀ x ∈ log.keys, x ∈ log'.keys)
    (hlog' : ∀ e ∈ log', O e.1.1 e.1.2 = e.2) : LimitMet key log' := by
  rcases h with h | h | ⟨policy, hpolicy, h | h⟩
  · exact .inl (Passed.of_keys h hlog hkeys hlog')
  · exact .inr (.inl (Passed.of_keys h hlog hkeys hlog'))
  · exact .inr (.inr ⟨policy, hpolicy, .inl (Passed.of_keys h hlog hkeys hlog')⟩)
  · exact .inr (.inr ⟨policy, hpolicy, .inr (Passed.of_keys h hlog hkeys hlog')⟩)

/-- **A limit met in the log of the game is met in the log of the game that asks for the binding
points first.** That log holds every query of the game, with its answer. -/
theorem limitMet_logOf {O : blake3.Tables}
    (h : LimitMet key ((game scales key A).logFrom O [])) : LimitMet key (logOf scales key A O) := by
  have hnil : ∀ e ∈ ([] : blake3.Log), O e.1.1 e.1.2 = e.2 := fun _ he => by cases he
  refine limitMet_of_keys h ((game scales key A).logFrom_spec O hnil).2.2 (fun x hx => ?_)
    ((pointsFirst scales key A).logFrom_spec O hnil).2.2
  obtain ⟨r, hr⟩ := List.mem_keys.mp hx
  rw [logFrom_eq_record] at hr
  rcases mem_of_mem_record O hr with hq | hq
  · exact List.mem_keys_of_mem (mem_logFrom _ O (mem_queries_pointsFirst key A O hq))
  · cases hq

/-! ## The chance of a break -/

/-- **The chance of a break, from the ties.** In the game that asks for the binding points
first, the log has a break, *or* a limit met, with probability at most the verifier's error for
the key with the events of two queries of the ties, and the chance of the limits for the
budget. It needs the bound on the queries of the game, and nothing about what the verifier
decides. -/
theorem Tied.breaks_or_limit_prob_le {P : KeyParts key} (T : Tied scales key A P)
    {q : Blake3Oracle → ℕ} (hq : (game scales key A).QueryBound q) :
    ((pointsFirst scales key A).runRandom []).toOuterMeasure
        {y | Breaks T.ways (pairEvents ++ T.extra) y.2 ∨ LimitMet key y.2}
      ≤ bound (verifierError key (∑ i, q i) ((∑ i, q i) + 2 * q .transcript)
          (pairs + T.extra.length)
        + ((∑ i, q i) + 2 * q .transcript : ℕ) * limitError key) := by
  have hpf := queryBound_pointsFirst hq
  have hpairs := toOuterMeasure_exists_mem_le ((pointsFirst scales key A).runRandom [])
    (pairEvents ++ T.extra) (fun B => {y | B y.2})
    (fun _ => bound (pairError ((∑ i, q i) + 2 * q .transcript))) fun B hB => by
      rcases List.mem_append.mp hB with hB | hB
      · exact pairEvents_le hpf (le_of_eq (sum_pointsFirst_budget q)) B hB
      · have h := T.extra_le B hB hpf
        rwa [sum_pointsFirst_budget] at h
  have hlimit := Limits.limitMet_prob_le key hpf
  rw [sum_pointsFirst_budget] at hlimit
  have hsplit : {y : Outcome (List (List Fp)) (List UInt8) × blake3.Log |
      Breaks T.ways (pairEvents ++ T.extra) y.2 ∨ LimitMet key y.2}
      = ({y | ∃ w ∈ T.ways, w.Bad y.2} ∪ {y | ∃ B ∈ pairEvents ++ T.extra, y ∈ {y | B y.2}})
        ∪ {y | LimitMet key y.2} := by
    ext y
    simp only [Breaks, Set.mem_ofPred_eq, Set.mem_union]
  rw [hsplit, ← verifierError_zero_add, bound_add, bound_add]
  refine (MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ hlimit)
  refine (MeasureTheory.measure_union_le _ _).trans (add_le_add (T.le hq) (hpairs.trans ?_))
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul, bound_mul, bound_natCast,
    List.length_append, length_pairEvents]
  rfl

end PQZcash.Hinoki.Composition
