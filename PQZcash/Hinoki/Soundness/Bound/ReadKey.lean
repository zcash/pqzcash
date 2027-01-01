module

public import PQZcash.Hinoki.Soundness.Bound.Verifier
public import PQZcash.Hinoki.Soundness.KeyConditions.Read

@[expose] public section

/-!
# The verifier's soundness error at the Recovery key's numbers, for a key that is read

`verify_soundness_prob_le_of_check` (`PQZcash/Hinoki/Soundness/Bound/Verifier.lean`) bounds the
verifier's soundness error by `1 / 2 ^ (120 - bits)`, for a key with the Recovery key's numbers
and a budget of at most `2 ^ bits`. It takes three computations on the key beside the comparison
with the numbers: the length of its domain, the check of its conditions, and the range of its
indices. This file states it for a key that `Capture.KeyFile.key` read from the bytes of a key
file. Reading gives the first and the third, and two of the three conditions of the second
(`PQZcash/Hinoki/Soundness/KeyConditions/Read.lean`).

## What it rests on

Of the key: that it is read (`hread`), that it derives its layouts (`P`), that the bit sumcheck
counts every bit of every slot (`hslots`), and that it passes the comparison with the numbers
(`hcheck`). The last two are runs of a program on the key, and not theorems for the Recovery
key, which is too large to commit: `PQZcash/Hinoki/Fixtures/KeyCheck.lean` reports both. The others
are that the seven bases of the test of primality are enough, and the bound on the queries.

With `hread` the counts of the key's binary circuit, which its layouts are derived from, are
those of its bytes (`Capture.KeyFile.binary_of_key`).
-/

namespace PQZcash.Hinoki.Composition.Recovery

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

variable {scales : ℕ}

/-- **Soundness with the extractor's message: `verify_soundness_read_extract_prob_le_of_check`**,
the form of `verify_soundness_read_prob_le_of_check` with the message given: the extractor's, read
from the log of the game and the proof's bytes (`Beep.Join.messageOfBytes`). The bound and the
hypotheses are those of `verify_soundness_read_prob_le_of_check`. -/
theorem verify_soundness_read_extract_prob_le_of_check {key : Key} {A : Adversary}
    {file : Capture.KeyFile} (hread : file.key = .ok key) (hcheck : hasCounts key = true)
    (P : KeyParts key) (hslots : key.slotsCounted = true) (htest : Bitz.BasesSuffice)
    {q : Blake3Oracle → ℕ} (hq : (game scales key A).QueryBound q)
    {bits : ℕ} (hbits : bits ≤ 120) (hbudget : (∑ i, q i) + 2 * q .transcript ≤ 2 ^ bits) :
    ((game scales key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true
          ∧ ¬relationOf key P y.1.statement (Beep.Join.messageOfBytes scales key y.2 y.1.proof)}
      ≤ 1 / 2 ^ (120 - bits) :=
  verify_soundness_extract_prob_le_of_check hcheck P (Capture.KeyFile.length_domain_of_key hread)
    ((Capture.KeyFile.soundnessConditions_eq_of_key hread).trans hslots)
    (Capture.KeyFile.inRange_of_key hread) htest hq hbits hbudget

/-- **Soundness of Hinoki's verifier for a key that is read and has the Recovery key's
numbers.** As `verify_soundness_prob_le_of_check`, for a key that `Capture.KeyFile.key`
returned: with a budget of at most `2 ^ bits`, for `bits` up to 120, the adversary gets the
verifier to accept public inputs for which the statement holds of no message with probability
at most `1 / 2 ^ (120 - bits)`.

Of the key it takes that it is read, the check of the slots (`hslots`) and the comparison with
the numbers (`hcheck`). It follows from
`verify_soundness_read_extract_prob_le_of_check`, whose event contains this one. -/
theorem verify_soundness_read_prob_le_of_check {key : Key} {A : Adversary}
    {file : Capture.KeyFile} (hread : file.key = .ok key) (hcheck : hasCounts key = true)
    (P : KeyParts key) (hslots : key.slotsCounted = true) (htest : Bitz.BasesSuffice)
    {q : Blake3Oracle → ℕ} (hq : (game scales key A).QueryBound q)
    {bits : ℕ} (hbits : bits ≤ 120) (hbudget : (∑ i, q i) + 2 * q .transcript ≤ 2 ^ bits) :
    ((game scales key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ ¬∃ message, relationOf key P y.1.statement message}
      ≤ 1 / 2 ^ (120 - bits) :=
  le_trans (PMF.toOuterMeasure_mono _ (by
    rintro _ ⟨⟨h1, h2⟩, -⟩
    exact And.intro h1 fun h => h2 ⟨_, h⟩))
    (verify_soundness_read_extract_prob_le_of_check hread hcheck P hslots htest hq hbits hbudget)

end PQZcash.Hinoki.Composition.Recovery
