module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Tied
public import PQZcash.Oracle.Compare

@[expose] public section

/-!
# The verifier's theorem, with the rule of the public inputs

`relationOf` (`PQZcash/Hinoki/Soundness/Composition/Verifier.lean`) says of public inputs that
the equations of the compiled circuit and its binary circuit hold of them and a message. It does
not say that the public inputs are ones that the key takes: as many columns as the key has, of
the lengths that its rule allows, each cell within the bits of its bound
(`Relation.acceptsInstance`). The verifier checks that before anything else (`Key.start`), so
the statement that an accepted proof is for has both parts. `verify_soundness_tied_prob_le`
states the second alone. This file states both.

## What is proved

* `acceptsInstance_of_verify`: against any functions, a run of the verifier that accepts is on
  public inputs that the key takes. Nothing in it is about a chance.
* `verify_soundness_instance_prob_le`: `verify_soundness_tied_prob_le`, where the statement that
  fails is that the key takes the public inputs and the relation holds of them and some message.
  The bound is the same, as the first part never fails for an accepted run.

## Why the rule is not in `relationOf`

The reductions of the stages are about the equations and the binary circuit, and none reads the
rule. So the rule is beside the relation, in the statements of this file and of
`PQZcash/Hinoki/Soundness/Bound/Queries.lean`.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open CompElliptic.Fields.Pasta (Fp)

variable {scales : ℕ}

variable {key : Key} {A : Adversary}

/-- **An accepted run is on public inputs that the key takes.** Against any functions, if the
verifier accepts, the public inputs pass the check of the key's rule: the first stage refuses
the others, and an accepted run ran every stage (`stages_of_verify`). -/
theorem acceptsInstance_of_verify {O : blake3.Tables} {publicInputs : List (List Fp)}
    {bytes : List UInt8} (h : (key.verifyWithin (SamplingLimits.reading scales) publicInputs
        bytes).runTables O = true) :
    key.relation.acceptsInstance publicInputs = true := by
  obtain ⟨s, policy, extended, hrun, -⟩ := stages_of_verify h
  exact hrun.takes

/-- In the game, against any functions, an outcome that the verifier accepted has public inputs
that the key takes. -/
theorem acceptsInstance_of_game {O : blake3.Tables}
    (h : ((game scales key A).runTables O).accepted = true) :
    key.relation.acceptsInstance ((game scales key A).runTables O).statement = true := by
  rw [game, runTables_soundnessGame] at h ⊢
  exact acceptsInstance_of_verify h

/-- **Soundness with the extractor's message: `verify_soundness_instance_extract_prob_le`**, the
form of `verify_soundness_instance_prob_le` with the message given: the extractor's, read from the
log of the game and the proof's bytes (`Beep.Join.messageOfBytes`). The bound and the hypotheses are
those of `verify_soundness_instance_prob_le`. -/
theorem verify_soundness_instance_extract_prob_le (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (htest : Bitz.BasesSuffice) {q : Blake3Oracle → ℕ} (hq : (game scales key A).QueryBound q) :
    ((game scales key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ ¬(key.relation.acceptsInstance y.1.statement = true
          ∧ relationOf key P y.1.statement (Beep.Join.messageOfBytes scales key y.2 y.1.proof))}
      ≤ bound (verifierError key (∑ i, q i) ((∑ i, q i) + 2 * q .transcript) (pairs + 3)) := by
  refine (event_prob_le_of_runs (game scales key A) fun O hO => ?_).trans
    (verify_soundness_tied_extract_prob_le P hdomain hkey hrange htest hq)
  exact ⟨hO.1, fun hmessage => hO.2 ⟨acceptsInstance_of_game hO.1, hmessage⟩⟩

/-- **Soundness of Hinoki's verifier, with the rule of the public inputs.** As
`verify_soundness_tied_prob_le`, for the whole statement that a proof is for: the adversary gets
the verifier to accept public inputs that the key does not take, or for which the relation holds
of no message, with probability at most the verifier's error for the key (`verifierError`),
with eleven events of two queries.

The hypotheses are those of `verify_soundness_tied_prob_le`. It follows from
`verify_soundness_instance_extract_prob_le`, whose event contains this one. -/
theorem verify_soundness_instance_prob_le (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (htest : Bitz.BasesSuffice) {q : Blake3Oracle → ℕ} (hq : (game scales key A).QueryBound q) :
    ((game scales key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ ¬(key.relation.acceptsInstance y.1.statement = true
          ∧ ∃ message, relationOf key P y.1.statement message)}
      ≤ bound (verifierError key (∑ i, q i) ((∑ i, q i) + 2 * q .transcript) (pairs + 3)) :=
  le_trans (PMF.toOuterMeasure_mono _ (by
    rintro _ ⟨⟨h1, h2⟩, -⟩
    refine And.intro h1 ?_
    rintro ⟨hacc, hrel⟩
    exact h2 ⟨hacc, _, hrel⟩))
    (verify_soundness_instance_extract_prob_le P hdomain hkey hrange htest hq)

end PQZcash.Hinoki.Composition
