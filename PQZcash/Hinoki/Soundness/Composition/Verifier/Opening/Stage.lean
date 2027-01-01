module

public import PQZcash.Hinoki.Soundness.Composition.Verifier
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Point

@[expose] public section

/-!
# The ties of the opening, as the verifier's theorem takes them

The composition's theorem for `Key.verify` takes the ties of each stage as a `StageTies`
(`PQZcash/Hinoki/Soundness/Composition/Verifier.lean`). This file builds the opening's, `StageTies
scales key A P.counts.opening (openingWrongOf scales key A)`, from the opening's lemma for the log
of a run (`opening_or_bad`), under the hypotheses that are named below.

## What is built

`openingTies` has one class for each round of `Beep.rounds`, in order, with the round's term
(`terms_opening`, `wayOf`):

* for the binding points, `bindingWay`;
* for a round that has a tie (`HasTie`), `tiedWay`: the first batch, the challenge and the
  batch of each fold of each level, the points that bind the second level, and the batch
  between the levels;
* for the points of a fold, `pointsWay`: the tails of the blocks of the batch before them;
* for the positions of a level's queries, the class that `UntiedTies` gives.

It adds one event of two queries to the eight of `pairEvents`: a Merkle hash that is a root
which an earlier query of the opening's own transcripts holds (`ownRootOf`), the proof's root
in a query of the witness binding or the opening's second root.

## What it takes

* The key's policy within the ranges of the analysis (`Beep.Analysis.Ranges`).
* A proof of work of 64 bits at most for every round, and one point that binds the second
  level: two conditions on the policy's numbers.
* `Reads`, for every round: the transcript at a round's station fixes what the exchange read
  before.
* `SecondRootAt`: the number of bytes of the opening's messages before its second root.
* `PointsFirst`, for the log of the game that asks for the binding points first and every
  claim.
* `UntiedTies`: for the positions of each level's queries, a class with the round's term, the
  bound on its chance, and the tie. The positions are sampled until enough are distinct, a
  number of samples that the answers decide, so their class is not one of blocks.

## What is proved, and what is not

Proved: the structure, from these hypotheses. None of them is proved here. All are proved in
other files, `UntiedTies` in
`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Untied.lean`, and
`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Final.lean` gives the structure with
no hypothesis.
-/

namespace PQZcash.Hinoki.Composition.Opening

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open RingSwitch (PackedClaim)
open Beep (Policy Round Tier Part Messages RoundByRound rounds committedWord)
open Beep.Join (setsOf extendedOf)

variable {scales : ℕ}

/-- The terms of the opening's classes are the terms of its rounds, in order. -/
theorem terms_opening (c : Counts) :
    Class.terms c.opening = (rounds c.policy).map (roundTerm c.policy) := by
  unfold Counts.opening Class.terms
  induction rounds c.policy with
  | nil => rfl
  | cons round rest ih =>
    rw [List.map_cons, List.flatMap_cons, ih]
    rfl

/-- The positions of each level's queries are among the rounds. -/
theorem queries_mem_rounds (p : Policy) (tier : Tier) : Round.queries tier ∈ rounds p := by
  cases tier <;> simp [rounds]

/-- **The tie of the positions of a level's queries, as the opening's ties take it**, for a
key, an adversary and a policy with the hypothesis of the opening: for the positions of each
level's queries, a class with the round's term, the bound on its chance in the game that asks
for the binding points first, and the tie. The tie says that the positions of a level's
queries in their set, for the words that the log of that game gives the two roots, make the log
bad in the class of a level's queries, or are an event of two queries. -/
structure UntiedTies (scales : ℕ) (key : Key) (A : Adversary) (p : Policy)
    (offset : ℕ) where
  /-- The class of the positions of a level's queries. -/
  way : Tier → Way
  /-- The class has the round's term. -/
  term_eq : ∀ tier, (way tier).term = roundTerm p (.queries tier)
  /-- The chance of the class is at most the number of queries times its term. -/
  le : ∀ tier, ∀ {q : Blake3Oracle → ℕ}, (pointsFirst scales key A).QueryBound q →
    ((pointsFirst scales key A).runRandom []).toOuterMeasure {y | (way tier).Bad y.2}
      ≤ bound ((∑ i, q i : ℕ) * (way tier).term.error)
  /-- The positions of a level's queries in their set make the run go wrong. -/
  bad : ∀ (O : blake3.Tables) (s : Stages), s.Run O key scales (A.runTables O).1 (A.runTables O).2 →
    Untied (setsOf
        (committedWord (logOf scales key A O) s.switched.packed.root (Beep.Johnson.firstCode p))
        s.switched.packed.root s.switched.packed.bindingValues s.switched.packed.target
        (extendedOf scales p s.switched.packed) s.opened.binding.points)
      (committedWord (logOf scales key A O) s.opened.messages.folded.root (Beep.Johnson.secondCode
          p))
      s.opened.messages →
    (∃ tier, (way tier).Bad (logOf scales key A O)) ∨ PairBad offset (logOf scales key A O)

/-- **The class of a round of the opening**: that of the binding points, that of the points of
a fold, the one that is given for the positions of a level's queries, or that of a round with
a tie. -/
noncomputable def wayOf (p : Policy)
    (parse : Round → List Transcript.Entry → Messages) (untied : Tier → Way) : Round → Way
  | .binding => bindingWay p (Reading.ofLog p)
  | .fold tier index .points => pointsWay (Reading.ofLog p) parse tier index
  | .queries tier => untied tier
  | round => tiedWay (Reading.ofLog p) parse round

/-- The class of a round that has a tie. -/
theorem wayOf_of_hasTie {p : Policy}
    (parse : Round → List Transcript.Entry → Messages) (untied : Tier → Way) {round : Round}
    (htied : HasTie round) :
    wayOf p parse untied round = tiedWay (Reading.ofLog p) parse round := by
  cases round with
  | binding => exact absurd htied (by rintro (h | h) <;> first | exact h | cases h)
  | queries tier => exact absurd htied (by rintro (h | h) <;> first | exact h | cases h)
  | batch => rfl
  | join => rfl
  | pin => rfl
  | fold tier index part =>
    cases part with
    | points => exact absurd htied (by rintro (h | h) <;> first | exact h | cases h)
    | challenge => rfl
    | batch => rfl

/-- **The ties of the opening**, for a key's parts and an adversary, from the hypotheses of the
module's head: a class with its term for each round, the event of the opening's own roots,
and, for the stages of an accepted run, that the packed claim holds of the committed message
of the run or the log of the game that asks for the binding points first went wrong. -/
noncomputable def openingTies {key : Key} {A : Adversary} (P : KeyParts key)
    (hr : Beep.Analysis.Ranges P.policy)
    (hbits : ∀ round ∈ rounds P.policy, round.work P.policy ≤ 64)
    (hpin : 0 < Round.length P.policy .pin)
    {parse : Round → List Transcript.Entry → Messages}
    (hreads : ∀ round, Reads P.policy round (parse round)) {offset : ℕ}
    (hoffset : SecondRootAt P.policy offset)
    (hfirst : ∀ O claim, PointsFirst scales O P.policy claim (logOf scales key A O))
    (untied : UntiedTies scales key A P.policy offset) :
    StageTies scales key A P.counts.opening (openingWrongOf scales key A) where
  ways := (rounds P.policy).map (wayOf P.policy parse untied.way)
  terms_eq := by
    rw [List.map_map, terms_opening]
    refine List.map_congr_left fun round _ => ?_
    change (wayOf P.policy parse untied.way round).term = roundTerm P.policy round
    cases round with
    | binding => rfl
    | queries tier => exact untied.term_eq tier
    | batch => exact term_tiedWay _ parse _
    | join => exact term_tiedWay _ parse _
    | pin => exact term_tiedWay _ parse _
    | fold tier index part =>
      cases part with
      | points => rfl
      | challenge => exact term_tiedWay _ parse _
      | batch => exact term_tiedWay _ parse _
  le := by
    intro w hw q hq
    obtain ⟨round, hround, rfl⟩ := List.mem_map.mp hw
    have htied : ∀ {round : Round}, round ∈ rounds P.policy → HasTie round →
        ((pointsFirst scales key A).runRandom []).toOuterMeasure
            {y | (wayOf P.policy parse untied.way round).Bad y.2}
          ≤ bound ((∑ i, q i : ℕ) * (wayOf P.policy parse untied.way round).term.error) := by
      intro round hround htied
      rw [wayOf_of_hasTie parse untied.way htied, term_tiedWay]
      exact tiedWay_le hr _ parse htied (hbits round hround) hq
    cases round with
    | binding => exact bindingWay_le hr.roundByRound P.policy_eq _ hq
    | queries tier => exact untied.le tier hq
    | batch => exact htied hround (.inl trivial)
    | join => exact htied hround (.inl trivial)
    | pin => exact htied hround (.inr rfl)
    | fold tier index part =>
      cases part with
      | points => exact pointsWay_le hr _ parse tier index hq
      | challenge => exact htied hround (.inl trivial)
      | batch => exact htied hround (.inl trivial)
  extra := [DigestGuess (ownRootOf offset)]
  extra_le := by
    intro B hB q hq
    rw [List.mem_singleton.mp hB]
    exact ownRoot_prob_le offset hq (le_refl _)
  bad := by
    intro O s hrun hwrong
    have hbad : PairBad offset (logOf scales key A O) → Breaks
        ((rounds P.policy).map (wayOf P.policy parse untied.way))
        (pairEvents ++ [DigestGuess (ownRootOf offset)]) (logOf scales key A O) := by
      rintro (⟨B, hB, h⟩ | h)
      · exact .inr ⟨B, List.mem_append_left _ hB, h⟩
      · exact .inr ⟨_, List.mem_append_right _ List.mem_cons_self, h⟩
    obtain ⟨hroot, hseed, hvalues⟩ := Key.packed_of_ringSwitchUsing hrun.switched
    rcases opening_or_bad P.policy_eq hpin hreads hoffset (pointsFirst scales key A) O
        hrun.opened
        (fun x hx => mem_queries_pointsFirst key A O (mem_queries_game key A O (by
          rw [hrun.queries_verify]
          exact List.mem_append_right _ hx)))
        (hfirst O s.switched.packed) with hholds | hwent
    · refine absurd ?_ hwrong
      rw [messageOfRun, Beep.Join.messageOfBytes_eq P.policy_eq hrun.decodes, ← hroot, ← hseed,
        ← hvalues]
      exact hholds
    · rcases hwent with hbinding | ⟨round, hround, htied, hround'⟩ | hpairBad
        | ⟨tier, index, hround, hpoints⟩ | huntied
      · exact .inl ⟨_, List.mem_map.mpr ⟨.binding, by simp [rounds], rfl⟩, hbinding⟩
      · refine .inl ⟨_, List.mem_map.mpr ⟨round, hround, rfl⟩, ?_⟩
        rw [wayOf_of_hasTie parse untied.way htied]
        exact hround'
      · exact hbad hpairBad
      · exact .inl ⟨_, List.mem_map.mpr ⟨.fold tier index .points, hround, rfl⟩, hpoints⟩
      · rcases untied.bad O s hrun huntied with ⟨tier, htier⟩ | hpairBad
        · exact .inl ⟨_, List.mem_map.mpr ⟨.queries tier, queries_mem_rounds P.policy tier, rfl⟩,
            htier⟩
        · exact hbad hpairBad

end PQZcash.Hinoki.Composition.Opening
