module

public import PQZcash.Hinoki.Soundness.Beep.Analysis
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Parse
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Points
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Policy
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.SecondRoot
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Untied

@[expose] public section

/-!
# The ties of the opening, with what is proved taken out of their hypotheses

`openingTies` (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Stage.lean`) builds the
opening's `StageTies` from named hypotheses. This file gives the same structure with none:
`openingStageTies P`, for a key's parts and an adversary.

`openingTiesOf` takes no hypothesis on the policy, on the game or on the transcript:

* the policy is within the ranges of the analysis (`Beep.Analysis.ranges_of_policy?`), so its
  explicit sets are no larger than the errors allow and the round-by-round soundness holds;
* every round's proof of work has 64 bits at most (`work_le_of_policy?`);
* there is a point that binds the second level (`pin_pos_of_policy?`);
* the binding points come first in the log of the game that asks for them
  (`pointsFirst_logOf`);
* what the exchange read before a round is read back from the history at the round's station,
  for every round (`reads_parse`);
* the opening's second root is at `secondRootOffset` (`secondRootAt`).

It takes `UntiedTies`, for the positions of the queries of the two levels: a class with the
term of the round `queries`, the bound on its chance, and the tie. `untiedTies`
(`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Untied.lean`) is that structure, and
`openingStageTies` is `openingTiesOf` of it.

## The class of the positions

The positions are sampled until enough of them are distinct, a number of samples that the
answers decide. Their class is the verifier's own sampling, as a test behind the proof of work
of the queries (`PQZcash/Hinoki/Soundness/Composition/Positions.lean`): it passes with the
chance that `Tier.queries` distinct positions all fall in a set of `Tier.agreement` positions
at most, times `2 ^ -queryWork`. That is the term of the round in `Counts.opening`, with its
proof of work.

So every round of `Beep.rounds` has its class in `openingStageTies`, with the round's term,
and the structure adds one event of two queries to the eight of `pairEvents`
(`length_extra_openingStageTies`): the one of `openingTies`. The class of the positions adds
none.

## What is proved, and what is not

Proved: the structure, with no hypothesis. The verifier's theorem takes it
(`verify_soundness_tied_prob_le`,
`PQZcash/Hinoki/Soundness/Composition/Verifier/Tied.lean`).
-/

namespace PQZcash.Hinoki.Composition.Opening

variable {scales : ℕ}

/-- **The ties of the opening, for a key's parts and an adversary**, from the tie of the
positions of a level's queries alone. The round-by-round soundness of the key's policy, the
two conditions on its numbers, that the binding points come first in the game's log, that
what was read before a round is read back from the history at the round (`parse`), and the
place of the second root are proved. -/
noncomputable def openingTiesOf {key : Key} {A : Adversary} (P : KeyParts key)
    (untied : UntiedTies scales key A P.policy
      (secondRootOffset P.policy)) :
    StageTies scales key A P.counts.opening (openingWrongOf scales key A) :=
  openingTies P (Beep.Analysis.ranges_of_policy? P.policy_eq)
    (fun round _ => work_le_of_policy? P.policy_eq round) (pin_pos_of_policy? P.policy_eq)
    (reads_parse P.policy) (secondRootAt P.policy)
    (fun O claim => pointsFirst_logOf A P.policy_eq O claim) untied

/-- **The ties of the opening, for a key's parts and an adversary, with no hypothesis**: every
round of the opening has its class, with the round's term, and the positions of each level's
queries have the class and the tie of `untiedTies`. -/
noncomputable def openingStageTies {key : Key} {A : Adversary} (P : KeyParts key) :
    StageTies scales key A P.counts.opening (openingWrongOf scales key A) :=
  openingTiesOf P (untiedTies P)

/-- The opening's ties add one event of two queries to the eight of `pairEvents`: a Merkle
hash that is a root of the opening's own transcripts. -/
theorem length_extra_openingStageTies {key : Key} {A : Adversary} (P : KeyParts key) :
    (openingStageTies (scales := scales) (A := A) P).extra.length = 1 :=
  rfl

end PQZcash.Hinoki.Composition.Opening
