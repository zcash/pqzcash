module

public import PQZcash.Hinoki.Soundness.Composition.Find.JoinList
public import PQZcash.Hinoki.Soundness.Composition.Find.Blocks
public import PQZcash.Hinoki.Soundness.Composition.Find.Work
public import PQZcash.Hinoki.Soundness.Composition.Find.WorkTest
public import PQZcash.Hinoki.Soundness.Composition.Find.StageEvents
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Final
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.ClassTest

@[expose] public section

/-!
# The finders of the opening's classes and event

The ties of the opening (`Opening.openingStageTies`) have a class for each round of the opening
and one event. This file gives each class its finder, from the finders of the hits
(`blockFinder`, `workFinder`, `workTestFinder`) and the computed twins of the classes' tests
(`bindingAcceptTest`, `roundAcceptOf`, `tailAcceptOf`, `queriesAcceptOf`), and the stage its two
finders: `Opening.waysFinder P` for its classes, numbered in the order of the rounds, and
`Opening.extraFinder P` for its event.

The twins stand in the data, and the tests that are specifications only in the properties, which
the lemmas that the twins are the tests turn into each other (`Finder.ofIff`).
-/

namespace PQZcash.Hinoki.Composition.Opening

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.OracleSpec
open Beep (Policy Round Tier Messages)

/-- Whether a round is behind a proof of work is decided. -/
instance BehindWork.decidable : (round : Round) → Decidable (BehindWork round)
  | .batch | .join | .fold _ _ .challenge | .fold _ _ .batch => isTrue trivial
  | .binding | .pin | .queries _ | .fold _ _ .points => isFalse id

/-- **The finder of the binding points' class**: the search for the block, with the computed test
of the binding set. -/
def bindingFinder (p : Policy) : Finder (bindingWay p (Reading.ofLog p)).Bad :=
  (blockFinder (bindingAcceptTest p (Reading.ofLog p)) 2).ofIff fun log => by
    have h : bindingAcceptTest p (Reading.ofLog p) = bindingAccept p (Reading.ofLog p) :=
      funext fun _ => funext fun _ => funext fun _ => bindingAcceptTest_eq _ _ _ _ _
    rw [h]
    rfl

/-- **The finder of the class of a round with a tie**: behind a proof of work, the search for
the work and the block; with none, the search for the block; each with the computed test of the
round's set. -/
def tiedFinder {p : Policy} (read : Reading p) (parse : Round → List Transcript.Entry → Messages)
    (round : Round) : Finder (tiedWay read parse round).Bad :=
  if h : BehindWork round then
    (workFinder (roundAcceptOf read round fun history => parse round history.dropLast)
      (round.work p) (round.length p)).withoutHalfCollision.ofIff fun log => by
      have heq : (roundAcceptOf read round fun history => parse round history.dropLast)
          = roundAccept read round fun history => parse round history.dropLast :=
        funext fun _ => funext fun _ => funext fun _ => roundAcceptOf_eq _ _ _ _ _ _
      simp only [tiedWay, h, ↓reduceIte, heq]
      rfl
  else
    (blockFinder (roundAcceptOf read round (parse round)) (round.length p)).ofIff fun log => by
      have heq : roundAcceptOf read round (parse round) = roundAccept read round (parse round) :=
        funext fun _ => funext fun _ => funext fun _ => roundAcceptOf_eq _ _ _ _ _ _
      simp only [tiedWay, h, ↓reduceIte, heq]
      rfl

/-- **The finder of the class of a fold's points**: the search for the block of the batch before
them, with the computed test of the tail. -/
def pointsFinder {p : Policy} (read : Reading p) (parse : Round → List Transcript.Entry → Messages)
    (tier : Tier) (index : ℕ) : Finder (pointsWay read parse tier index).Bad :=
  (blockFinder (tailAcceptOf read (.fold tier index .points) (parse (.fold tier index .points))
      ((batchBefore tier index).length p))
    ((batchBefore tier index).length p + (Round.fold tier index .points).length p)).ofIff
    fun log => by
      have heq : tailAcceptOf read (.fold tier index .points) (parse (.fold tier index .points))
          ((batchBefore tier index).length p)
          = tailAccept read (.fold tier index .points) (parse (.fold tier index .points))
            ((batchBefore tier index).length p) :=
        funext fun _ => funext fun _ => funext fun _ => tailAcceptOf_eq _ _ _ _ _ _ _
      rw [heq]
      rfl

/-- **The finder of the class of a level's queries**: the search for the work and the test of
the positions, with the computed test of the level's set. -/
def queriesFinder {p : Policy} (read : Reading p) (tier : Tier)
    (parse : List Transcript.Entry → Messages) (attempts : ℕ) :
    Finder (queriesWay read tier parse attempts).Bad :=
  (workTestFinder (fun before s => positionsTest (queriesAcceptOf read tier parse before s)
      (tier.positions p) (tier.queries p) attempts [] s) p.queryWork
      attempts).withoutHalfCollision.ofIff
    fun log => by
      have heq : queriesAcceptOf read tier parse = queriesAccept read tier parse :=
        funext fun _ => funext fun _ => funext fun _ => queriesAcceptOf_eq _ _ _ _ _ _
      rw [heq]
      rfl

/-- **The finder of the class of a round of the opening**, for a key's parts: that of the binding
points, of a fold's points, of a level's queries, or of a round with a tie. -/
def roundFinder {key : Key} {scales : ℕ} {A : Adversary} (P : KeyParts key) (round : Round) :
    Finder (wayOf P.policy (parse P.policy) (untiedTies (scales := scales) (A := A) P).way
      round).Bad :=
  match round with
  | .binding => bindingFinder P.policy
  | .fold tier index .points => pointsFinder (Reading.ofLog P.policy) (parse P.policy) tier index
  | .queries tier =>
    queriesFinder (Reading.ofLog P.policy) tier
      (fun history => parse P.policy (.queries tier) history.dropLast) Beep.bounds.samples
  | .batch => tiedFinder (Reading.ofLog P.policy) (parse P.policy) .batch
  | .join => tiedFinder (Reading.ofLog P.policy) (parse P.policy) .join
  | .pin => tiedFinder (Reading.ofLog P.policy) (parse P.policy) .pin
  | .fold tier index .challenge =>
    tiedFinder (Reading.ofLog P.policy) (parse P.policy) (.fold tier index .challenge)
  | .fold tier index .batch =>
    tiedFinder (Reading.ofLog P.policy) (parse P.policy) (.fold tier index .batch)

/-- **The finder of the opening's classes**: those of its rounds, in their order. -/
def waysFinder {key : Key} {scales : ℕ} {A : Adversary} (P : KeyParts key) :
    Placed fun log => ∃ w ∈ (openingStageTies (scales := scales) (A := A) P).ways, w.Bad log :=
  (Placed.ofNames (roundFinder (scales := scales) (A := A) P) (Beep.rounds P.policy)).ofIff
    fun log => exists_mem_map_bad
      (wayOf P.policy (parse P.policy) (untiedTies (scales := scales) (A := A) P).way)
      (Beep.rounds P.policy) log

/-- **The finder of the opening's event**: a Merkle hash that is a root of the opening's own
transcripts. -/
def extraFinder {key : Key} {scales : ℕ} {A : Adversary} (P : KeyParts key) :
    Placed fun log => ∃ B ∈ (openingStageTies (scales := scales) (A := A) P).extra, B log :=
  ((Placed.one (ownRootGuessFinder (secondRootOffset P.policy))).or
    (Placed.empty not_exists_mem_nil_event)).ofIff fun log =>
      exists_mem_cons_event _ _ log

end PQZcash.Hinoki.Composition.Opening
