module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Tied
public import PQZcash.Hinoki.Soundness.KeyConditions.Read

@[expose] public section

/-!
# Soundness of Hinoki's verifier, for a key that is read from its bytes

`verify_soundness_tied_prob_le` (`PQZcash/Hinoki/Soundness/Composition/Verifier/Tied.lean`)
bounds the chance that the verifier accepts public inputs whose statement holds of no message.
It takes three computations on the key as hypotheses: the length of its domain, the check of
its conditions, and the range of its indices. This file states the theorem for a key that
`Capture.KeyFile.key` read from the bytes of a key file. Reading gives the first and the third,
and two of the three conditions of the second
(`PQZcash/Hinoki/Soundness/KeyConditions/Read.lean`).

## What is still assumed

* `hread`: the key is read from a key file, as `PQZcash/Hinoki/Fixtures/KeyCheck.lean` reads
  the Recovery key. With it the counts of the key's binary circuit, which its layouts are
  derived from, are those of its bytes (`Capture.KeyFile.binary_of_key`): the theorem that
  this one follows from holds as well of a key with other counts, whose layouts are not those
  of its bytes.
* `P : KeyParts key`: the key derives its layouts. A key that does not accepts nothing.
* `hslots : key.slotsCounted = true`: the bit sumcheck counts every bit of every slot. It is a
  computation on the key, which no reader checks: halo2's compiler places the slots so, and
  tests nothing of it.
* `htest : Bitz.BasesSuffice`: the seven bases of the test of primality are enough.
* `hq`: a bound on the queries of the game.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

variable {scales : ℕ}

variable {key : Key} {A : Adversary}

/-- **Soundness with the extractor's message: `verify_soundness_read_extract_prob_le`**, the form of
`verify_soundness_read_prob_le` with the message given: the extractor's, read from the log of the
game and the proof's bytes (`Beep.Join.messageOfBytes`). The bound and the hypotheses are those of
`verify_soundness_read_prob_le`. -/
theorem verify_soundness_read_extract_prob_le {file : Capture.KeyFile} (hread : file.key = .ok key)
    (P : KeyParts key) (hslots : key.slotsCounted = true) (htest : Bitz.BasesSuffice)
    {q : Blake3Oracle → ℕ} (hq : (game scales key A).QueryBound q) :
    ((game scales key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ ¬relationOf key P y.1.statement
          (Beep.Join.messageOfBytes scales key y.2 y.1.proof)}
      ≤ bound (verifierError key (∑ i, q i) ((∑ i, q i) + 2 * q .transcript) (pairs + 3)) :=
  verify_soundness_tied_extract_prob_le P (Capture.KeyFile.length_domain_of_key hread)
    ((Capture.KeyFile.soundnessConditions_eq_of_key hread).trans hslots)
    (Capture.KeyFile.inRange_of_key hread) htest hq

/-- **Soundness of Hinoki's verifier, for a key that is read from its bytes.** As
`verify_soundness_tied_prob_le`, for a key that `Capture.KeyFile.key` returned: the adversary
gets the verifier to accept public inputs for which the statement holds of no message with
probability at most the verifier's error for the key (`verifierError`), with eleven events of
two queries.

Reading gives the length of the domain, the range of the indices, and the forms and the even
equations of the conditions. Of the key, `hslots` is left: the check of the slots, which is
computed. The module docstring names the other hypotheses. It follows from
`verify_soundness_read_extract_prob_le`, whose event contains this one. -/
theorem verify_soundness_read_prob_le {file : Capture.KeyFile} (hread : file.key = .ok key)
    (P : KeyParts key) (hslots : key.slotsCounted = true) (htest : Bitz.BasesSuffice)
    {q : Blake3Oracle → ℕ} (hq : (game scales key A).QueryBound q) :
    ((game scales key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ ¬∃ message, relationOf key P y.1.statement message}
      ≤ bound (verifierError key (∑ i, q i) ((∑ i, q i) + 2 * q .transcript) (pairs + 3)) :=
  (PMF.toOuterMeasure_mono _ fun _ hy => And.intro hy.1.1 fun h => hy.1.2 ⟨_, h⟩).trans
    (by apply verify_soundness_read_extract_prob_le <;> assumption)

end PQZcash.Hinoki.Composition
