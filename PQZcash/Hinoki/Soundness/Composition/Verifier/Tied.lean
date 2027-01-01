module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Reads
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Final
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasTies
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch

@[expose] public section

/-!
# Soundness of Hinoki's verifier, with the ties of the five stages

`verify_soundness_prob_le` (`PQZcash/Hinoki/Soundness/Composition/Verifier.lean`) bounds the
chance that the verifier accepts public inputs whose statement holds of no message. It takes,
for each of the five stages, the ties of the stage's challenges to the queries of a run. This
file puts in the ties, which are built for every stage. So `verify_soundness_tied_prob_le` takes
no hypothesis about a challenge, and its hypotheses are what is not proved, by name.

## What is put in

* The third and the fourth stage: `pallasStageTies` and `bitSumcheckTies`. No hypothesis about a
  class is left, and no event of two queries is added.
* The fifth stage: `BitzTie.bitzStageTies`, which adds one event of two queries.
* The sixth stage: `RingSwitchTie.sixthTies`. No hypothesis about a class is left, and it adds
  one event of two queries.
* The opening: `Opening.openingStageTies`. No hypothesis about a class is left, and it adds one
  event of two queries.

## What is still assumed

Nothing of the challenges. Of the key and the game:

* `hdomain`, `hkey`, `hrange`: the key's domain is shorter than `2 ^ 64` bytes, the key passes
  the check of its conditions, and every index of its relation is in range. Each is a
  computation on a key.
* `htest : Bitz.BasesSuffice`: the seven bases of the test of primality are enough.
* `hq`: a bound on the queries of the game.

## With the rule of the public inputs, for a key that is read, and within larger limits

Three files state the theorem for more.
`PQZcash/Hinoki/Soundness/Composition/Verifier/Instance.lean` has the whole statement that a
proof is for: the relation here does not say that the key takes the public inputs, which the
verifier checks first.
`PQZcash/Hinoki/Soundness/Composition/Verifier/ReadKey.lean` is for a key that is read from its
bytes: reading gives `hdomain`, `hrange` and two of the three conditions of `hkey`.
`PQZcash/Hinoki/Soundness/Composition/Limits/Soundness.lean` adds the chance that a run meets
one of the verifier's limits on a sample, where `Key.verify` refuses and the Rust samples on,
and states the theorem for the verifier within any larger limits.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

variable {scales : ℕ}

variable {key : Key} {A : Adversary}

/-- The fifth stage's ties add one event of two queries. -/
theorem length_extra_bitzStageTies (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) :
    (BitzTie.bitzStageTies (scales := scales) (A := A) P hdomain).extra.length = 1 :=
  rfl

/-- The sixth stage's ties add one event of two queries. -/
theorem length_extra_sixthTies (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) :
    (RingSwitchTie.sixthTies (scales := scales) (A := A) P hdomain).extra.length = 1 :=
  rfl

/-- **Soundness with the extractor's message: `verify_soundness_tied_extract_prob_le`**, the form of
`verify_soundness_tied_prob_le` with the message given: the extractor's, read from the log of the
game and the proof's bytes (`Beep.Join.messageOfBytes`). The bound and the hypotheses are those of
`verify_soundness_tied_prob_le`. -/
theorem verify_soundness_tied_extract_prob_le (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (htest : Bitz.BasesSuffice) {q : Blake3Oracle → ℕ} (hq : (game scales key A).QueryBound q) :
    ((game scales key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ ¬relationOf key P y.1.statement
          (Beep.Join.messageOfBytes scales key y.2 y.1.proof)}
      ≤ bound (verifierError key (∑ i, q i) ((∑ i, q i) + 2 * q .transcript) (pairs + 3)) := by
  have h := verify_soundness_tied_pallas_extract_prob_le P hdomain (BitzTie.bitzStageTies P hdomain)
    (RingSwitchTie.sixthTies P hdomain) (Opening.openingStageTies P)
    (BitzTie.bitzStageTies_charged P hdomain) (RingSwitchTie.sixthTies_stage P hdomain) hkey hrange
    htest hq
  rw [length_extra_bitzStageTies, length_extra_sixthTies,
    Opening.length_extra_openingStageTies] at h
  exact h

/-- **Soundness of Hinoki's verifier, with the ties of the five stages.** As
`verify_soundness_prob_le`, with the ties that are built in the place of its five hypotheses about
them. The adversary gets the verifier to accept public inputs for which the statement holds of no
message with probability at most the verifier's error for the key (`verifierError`), with eleven
events of two queries: the classes of the fourth, the fifth and the sixth stage count the
`∑ i, q i` queries of the game, a query for one of the three stages, and the classes of the third
stage and of the opening and the events of two queries count the budget
`∑ i, q i + 2 * q .transcript`.

No hypothesis is about a challenge. Those that are left are what is not proved: computations on the
key, the test of primality and the bound on the queries. The module docstring names them. It follows
from `verify_soundness_tied_extract_prob_le`, whose event contains this one. -/
theorem verify_soundness_tied_prob_le (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (htest : Bitz.BasesSuffice) {q : Blake3Oracle → ℕ} (hq : (game scales key A).QueryBound q) :
    ((game scales key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ ¬∃ message, relationOf key P y.1.statement message}
      ≤ bound (verifierError key (∑ i, q i) ((∑ i, q i) + 2 * q .transcript) (pairs + 3)) :=
  (PMF.toOuterMeasure_mono _ fun _ hy => And.intro hy.1.1 fun h => hy.1.2 ⟨_, h⟩).trans
    (by apply verify_soundness_tied_extract_prob_le <;> assumption)

end PQZcash.Hinoki.Composition
