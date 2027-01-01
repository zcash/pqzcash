module

public import PQZcash.Hinoki.Soundness.Beep.Analysis
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Parse
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Points
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Policy
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Positions
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.SecondRoot

@[expose] public section

/-!
# The tie of the positions of a level's queries, for the game

`openingTies` (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Stage.lean`) takes the
class and the tie of the positions of each level's queries as an `UntiedTies`. This file
builds it, for a key's parts and an adversary, with no hypothesis.

* `untied_bad`: for an accepted stage and a computation `G` that asks the stage's queries and
  in whose log the binding points come first, if the positions of a level's queries are in
  their set for the words that the whole log gives the two roots (`Untied`), the log is bad in
  the class of a level's positions (`queriesWay`), *or* it has an event of two queries
  (`PairBad`).
* `untiedTies P` is the structure: the class is `queriesWay` with the verifier's bound on the
  samples, `Beep.bounds.samples`, its term is the round's, with the proof of work of the
  queries, and its chance is bounded by `queriesWay_le`.

## How the tie goes

`queries_bad` asks for the set at the log before each query that touches the opening's
transcript, and `Untied` has the set of the whole log. The two sets are the same when the log
before the query gives each root the word that the whole log gives it, and holds the binding
points. If it gives a root another word, the extraction is unstable from that query, which is
an event of two queries (`pairBad_of_unstable`, `pairBad_of_unstable_own`), as in
`opening_or_bad`. A work that was asked before its digest, and two digests that agree in their
first 32 bytes, are among the eight events of `pairEvents`. So the tie adds no event.

## What is proved, and what is not

Proved: `untiedTies`, for every key's parts and every adversary. It uses what
`openingTiesOf` uses: that the key's policy is within the ranges
(`Beep.Analysis.ranges_of_policy?`), `reads_parse`, `secondRootAt` and
`pointsFirst_logOf`. Of the policy's numbers it uses `work_le_of_policy?` and
`positions_dvd_of_policy?`. Nothing is left as a hypothesis.
-/

namespace PQZcash.Hinoki.Composition.Opening

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open RingSwitch (PackedClaim)
open Beep (Policy Round Tier Messages RoundByRound bindingPoints committedWord header)
open Beep.Join (setsOf pointsOf pointsOf_eq extendedOf extendedOf_eq)

variable {scales : ℕ}

/-- **The positions of a level's queries, for an accepted stage and the log of a computation.**
Take a key whose policy has the round-by-round soundness, an accepted run of its opening on a
claim, and a computation `G` that asks the queries of the stage, in whose log the binding
points come first. Suppose that the transcript at the station of each level's queries fixes
what the exchange read before, and that the opening's second root is at `offset`. If the
positions of a level's queries are in their set, for the words that the log of `G` gives the
two roots, then the log is bad in the class of a level's positions, *or* it has an event of two
queries. -/
theorem untied_bad {α : Type} {key : Key} {policy : Policy}
    (hpolicy : key.policy? = some policy)
    {parse : Round → List Transcript.Entry → Messages}
    (hreads : ∀ tier, Reads policy (.queries tier) (parse (.queries tier))) {offset : ℕ}
    (hoffset : SecondRootAt policy offset) (G : Blake3Comp α) (O : blake3.Tables)
    {claim : PackedClaim} {stream : List UInt8} {output : Beep.Output}
    (hrun : (key.beepOpeningWithin (SamplingLimits.reading scales).opening claim stream).runTables
        O = some (.ok output))
    (hqueries : ∀ x ∈ (key.beepOpeningWithin (SamplingLimits.reading scales).opening claim
        stream).queries O, x ∈ G.queries O)
    (hfirst : PointsFirst scales O policy claim (G.logFrom O []))
    (huntied : Untied
      (setsOf (committedWord (G.logFrom O []) claim.root (Beep.Johnson.firstCode policy))
        claim.root claim.bindingValues claim.target (extendedOf scales policy claim)
        output.binding.points)
      (committedWord (G.logFrom O []) output.messages.folded.root
        (Beep.Johnson.secondCode policy)) output.messages) :
    (∃ tier, (queriesWay (Reading.ofLog policy) tier
        (fun history => parse (.queries tier) history.dropLast) Beep.bounds.samples).Bad
          (G.logFrom O []))
      ∨ PairBad offset (G.logFrom O []) := by
  have hL : ∀ e ∈ G.logFrom O [], O e.1.1 e.1.2 = e.2 :=
    (G.logFrom_spec O (log := []) fun _ he => by cases he).2.2
  have hkeys : ∀ x ∈ (key.beepOpeningWithin (SamplingLimits.reading scales).opening claim
      stream).queries O, x ∈ (G.logFrom O []).keys :=
    fun x hx => List.mem_keys_of_mem (G.mem_logFrom O (hqueries x hx))
  obtain ⟨extended, hextend, hbinding, hexchange⟩ :=
    Beep.Join.exchange_of_beepOpeningWithin (bounds := (SamplingLimits.reading scales).opening)
        hpolicy hrun
  rw [SamplingLimits.reading_scales] at hextend
  have hbp : output.binding.points = ((bindingPoints policy claim).runTables O).points := by
    rw [hbinding]
  have hpointsLength : output.binding.points.length = 2 := by
    rw [hbp]
    exact Beep.Join.length_points_bindingPoints O policy claim
  have hasked : ∀ x ∈ Hinoki.Step.asked (Beep.exchange (· * ·) Beep.bounds.samples policy
      policy.firstSecurity policy.secondSecurity claim extended.toList output.binding.points) O
      { Beep.start stream with
        transcript := (Transcript.new .opening).absorbAll (header policy claim extended.toList) },
      x ∈ G.queries O := fun x hx =>
    hqueries x (Beep.Join.mem_queries_beepOpening_of_asked hpolicy hextend (by
      rw [← hbp]
      exact hx))
  unfold PointsFirst at hfirst
  rw [extendedOf_eq hextend] at hfirst huntied
  obtain ⟨tier, htier⟩ := huntied
  -- The words of the two roots, at a cut at a query that touches the opening's transcript.
  by_cases hstable : ∀ after entry before, G.logFrom O [] = after ++ entry :: before →
      Touches policy claim extended.toList before entry.1 →
      committedWord before claim.root (Beep.Johnson.firstCode policy)
        = committedWord (G.logFrom O []) claim.root (Beep.Johnson.firstCode policy)
  · by_cases hstable' : ∀ after entry before, G.logFrom O [] = after ++ entry :: before →
        Touches policy claim extended.toList before entry.1 →
        HoldsSecond offset output.messages.folded.root before entry →
        committedWord before output.messages.folded.root (Beep.Johnson.secondCode policy)
          = committedWord (G.logFrom O []) output.messages.folded.root
            (Beep.Johnson.secondCode policy)
    · have hset : ∀ after entry before, G.logFrom O [] = after ++ entry :: before →
          Touches policy claim extended.toList before entry.1 →
          HoldsSecond offset output.messages.folded.root before entry →
          ∀ opened ∈ output.messages.rows tier, opened.position
            ∈ positionsSet (Reading.ofLog policy) tier before
              (fixedOf claim extended.toList (output.messages.before (.queries tier))) := by
        intro after entry before hlog htouch hholds opened hopened
        have hbefore : ∀ e ∈ before, O e.1.1 e.1.2 = e.2 := fun e he =>
          hL e (hlog ▸ List.mem_append_right _ (List.mem_cons_of_mem _ he))
        have hpts : pointsOf policy before claim.root claim.mixerSeed
            = output.binding.points := by
          rw [hbp]
          exact pointsOf_eq hbefore policy claim (hfirst after entry before hlog htouch)
        have hroot : (output.messages.before (.queries tier)).folded.root
            = output.messages.folded.root := root_before output.messages rfl
        change opened.position ∈ (setsOf
            (committedWord before claim.root (Beep.Johnson.firstCode policy)) claim.root
            claim.bindingValues claim.target extended.toList
            (pointsOf policy before claim.root claim.mixerSeed)).positions tier
          ⟨output.messages.before (.queries tier),
            some (committedWord before (output.messages.before (.queries tier)).folded.root
              (Beep.Johnson.secondCode policy))⟩
        rw [hstable after entry before hlog htouch, hpts, hroot,
          hstable' after entry before hlog htouch hholds]
        exact htier opened hopened
      rcases queries_bad (Reading.ofLog policy) tier (hreads tier) hoffset G O rfl rfl rfl
          rfl (Beep.Join.length_toList_of_extend hextend) hpointsLength hexchange hasked hset
        with hbad | hguess | hcollision
      · exact .inl ⟨tier, hbad⟩
      · exact .inr (.inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hguess⟩)
      · exact .inr (.inl ⟨_, List.mem_cons_self, hcollision⟩)
    · have hcut : ∃ after entry before, G.logFrom O [] = after ++ entry :: before
          ∧ Touches policy claim extended.toList before entry.1
          ∧ HoldsSecond offset output.messages.folded.root before entry
          ∧ committedWord before output.messages.folded.root (Beep.Johnson.secondCode policy)
            ≠ committedWord (G.logFrom O []) output.messages.folded.root
              (Beep.Johnson.secondCode policy) := by
        by_contra hnone
        exact hstable' fun after entry before hlog htouch hholds =>
          by_contra fun hne => hnone ⟨after, entry, before, hlog, htouch, hholds, hne⟩
      obtain ⟨after, entry, before, hlog, htouch, hholds, hne⟩ := hcut
      have hL' : ∀ e ∈ after ++ entry :: before, O e.1.1 e.1.2 = e.2 := hlog ▸ hL
      rw [hlog] at hne ⊢
      exact .inr (pairBad_of_unstable_own (holds_of_touches htouch).1 hholds hL'
        ((word_eq_or_unstable hL' _ _).resolve_left hne))
  · have hcut : ∃ after entry before, G.logFrom O [] = after ++ entry :: before
        ∧ Touches policy claim extended.toList before entry.1
        ∧ committedWord before claim.root (Beep.Johnson.firstCode policy)
          ≠ committedWord (G.logFrom O []) claim.root (Beep.Johnson.firstCode policy) := by
      by_contra hnone
      exact hstable fun after entry before hlog htouch =>
        by_contra fun hne => hnone ⟨after, entry, before, hlog, htouch, hne⟩
    obtain ⟨after, entry, before, hlog, htouch, hne⟩ := hcut
    have hL' : ∀ e ∈ after ++ entry :: before, O e.1.1 e.1.2 = e.2 := hlog ▸ hL
    rw [hlog] at hne ⊢
    obtain ⟨he, hroot⟩ := holds_of_touches htouch
    exact .inr (pairBad_of_unstable he hroot hL'
      ((word_eq_or_unstable hL' claim.root _).resolve_left hne))

/-- **The tie of the positions of a level's queries, for a key's parts and an adversary**, with
no hypothesis. The class of a level is `queriesWay`, for the reading of the opening's step and
the verifier's bound on the samples. Its term is the round's, with the proof of work of the
queries. -/
def untiedTies {key : Key} {A : Adversary} (P : KeyParts key) :
    UntiedTies scales key A P.policy
      (secondRootOffset P.policy) where
  way tier := queriesWay (Reading.ofLog P.policy) tier
    (fun history => parse P.policy (.queries tier) history.dropLast) Beep.bounds.samples
  term_eq _ := rfl
  le tier _ hq := queriesWay_le (Beep.Analysis.ranges_of_policy? P.policy_eq) _ tier _ _
    (work_le_of_policy? P.policy_eq (.queries tier))
    (positions_dvd_of_policy? P.policy_eq tier) hq
  bad O s hrun huntied :=
    untied_bad P.policy_eq
      (fun tier => reads_parse P.policy (.queries tier)) (secondRootAt P.policy)
      (pointsFirst scales key A) O hrun.opened
      (fun x hx => mem_queries_pointsFirst key A O (mem_queries_game key A O (by
        rw [hrun.queries_verify]
        exact List.mem_append_right _ hx)))
      (pointsFirst_logOf A P.policy_eq O s.switched.packed) huntied

end PQZcash.Hinoki.Composition.Opening
