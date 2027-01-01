module

public import PQZcash.Hinoki.Soundness.Composition
public import PQZcash.Hinoki.Soundness.Composition.Challenges
public import PQZcash.Hinoki.Soundness.Composition.Unusable

@[expose] public section

/-!
# The limit on the samples of a challenge of the bit sumcheck

A challenge of the fp64 bit sumcheck is an element of the extension of the fp64 field, read from
16 sampled bytes. Bytes that are no element are sampled again, and the model refuses after
`BitSumcheck.sampleAttempts` samples in a row that are none (`BitSumcheck.challenge`). The Rust
samples until the bytes are an element (`Fq2::sample`).

* `notElement` says of 16 bytes that they are no element. `uniform_notElement_le`: a uniform
  answer gives such bytes with probability at most `1 / 2 ^ 57`, since all but fewer than
  `2 ^ 71` of the `2 ^ 128` strings are an element (`BitSumcheck.card_not_element_lt`).
* `ChallengeLimit n log`: the log has `n` samples in a row, from a valid state that starts a
  run, none of which is an element (`UnusableRun`).
* `challengeLimit_prob_le`: a computation ends with such a log with probability at most
  `challengeError n = (1 / 2 ^ 57) ^ n` for each of its queries. For the verifier's three samples
  that is `1 / 2 ^ 171`.

## What is proved

The bound, for every computation with a budget. That a run of the verifier which larger limits
decide otherwise leaves such a log is proved in
`PQZcash/Hinoki/Soundness/Composition/Limits/Soundness.lean`.
-/

namespace PQZcash.Hinoki.Composition.Limits

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal NNRat

/-- The bound of a power is the power of the bound. -/
theorem bound_pow (x : ℚ≥0) (n : ℕ) : bound (x ^ n) = bound x ^ n := by simp [bound]

/-- Whether sampled bytes are no element of the extension of the fp64 field. The state that
they are sampled from does not matter. -/
def notElement (_ : Transcript) (output : List UInt8) : Bool :=
  (decode? output : Option (Fq2 × List UInt8)).isNone

/-- The strings of 16 bytes that are no element are at most `2 ^ 128` less the number of
elements: each element is read from its own 16 bytes. -/
theorem ncard_notElement_le :
    {v : Vector UInt8 16 | (decode? v.toList : Option (Fq2 × List UInt8)).isNone = true}.ncard
      ≤ 2 ^ 128 - Fintype.card Fq2 := by
  -- The 16 bytes of an element, which are read as that element.
  let bytesOf : Fq2 → Vector UInt8 16 := fun c =>
    ⟨(encode c).toArray, by rw [List.size_toArray, length_encode_fq2]⟩
  have hread : ∀ c : Fq2, (decode? (bytesOf c).toList : Option (Fq2 × List UInt8))
      = some (c, []) := fun c => by
    have h := decode?_encode_fq2 c []
    rwa [List.append_nil] at h
  have hinj : Function.Injective bytesOf := fun c c' h => by
    have hc := hread c
    rw [h, hread c', Option.some.injEq, Prod.mk.injEq] at hc
    exact hc.1.symm
  have hrange : Set.range bytesOf
      ⊆ {v : Vector UInt8 16 |
        (decode? v.toList : Option (Fq2 × List UInt8)).isNone = true}ᶜ := by
    rintro _ ⟨c, rfl⟩ hnone
    rw [Set.mem_ofPred_eq, hread c] at hnone
    exact absurd hnone (by simp)
  have hcard : Fintype.card Fq2 ≤ ({v : Vector UInt8 16 |
      (decode? v.toList : Option (Fq2 × List UInt8)).isNone = true}ᶜ).ncard := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_range_of_injective hinj]
    exact Set.ncard_le_ncard hrange
  have hsum := Set.ncard_add_ncard_compl {v : Vector UInt8 16 |
    (decode? v.toList : Option (Fq2 × List UInt8)).isNone = true}
  rw [Nat.card_eq_fintype_card, card_vector_uint8, show (256 : ℕ) ^ 16 = 2 ^ 128 by norm_num]
    at hsum
  omega

/-- **The chance of bytes that are no element.** A uniform answer gives 16 bytes that are no
element of the extension of the fp64 field with probability at most `1 / 2 ^ 57`. -/
theorem uniform_notElement_le (t : Transcript) :
    (uniform Block).toOuterMeasure
        {block | notElement t (firstBytes 16 (by decide) block).toList = true}
      ≤ bound (1 / 2 ^ 57) := by
  have hle := uniform_preimage_le_div (firstBytes 16 (by decide)) (m := 256 ^ 48)
    (n := 2 ^ 71) (k := 2 ^ 128)
    (T := {v : Vector UInt8 16 |
      (decode? v.toList : Option (Fq2 × List UInt8)).isNone = true})
    (fun v _ => ncard_firstBytes_fibre_le 16 (by decide) v)
    (ncard_notElement_le.trans BitSumcheck.card_not_element_lt.le)
    (by rw [card_block]; norm_num) (by norm_num)
  refine hle.trans_eq ?_
  rw [← bound_div_natCast _ (by norm_num : (2 ^ 128 : ℕ) ≠ 0)]
  congr 1
  norm_num

/-- **The term of the limit on the samples of a challenge**, for `n` samples: the chance that
`n` uniform answers in a row give no element, `(1 / 2 ^ 57) ^ n` at most. -/
def challengeError (n : ℕ) : ℚ≥0 := (1 / 2 ^ 57) ^ n

/-- **A challenge met its limit, in a log**: the log has `n` samples of 16 bytes in a row, from
a valid state that starts a run, none of which is an element. -/
def ChallengeLimit (n : ℕ) : blake3.Log → Prop :=
  UnusableRun notElement 16 (by decide) n

/-- **The chance that a challenge meets its limit.** A computation with `q i` queries to each
oracle `i` ends with `n` samples in a row that are no element in its log with probability at
most the number of its queries times `challengeError n`. -/
theorem challengeLimit_prob_le {α : Type} (n : ℕ) {A : Blake3Comp α} {q : Blake3Oracle → ℕ}
    (hq : A.QueryBound q) :
    (A.runRandom []).toOuterMeasure {y | ChallengeLimit n y.2}
      ≤ bound ((∑ i, q i : ℕ) * challengeError n) := by
  refine (unusableRun_prob_le (by decide) uniform_notElement_le n hq).trans_eq ?_
  rw [bound_mul, bound_natCast, challengeError, bound_pow]

end PQZcash.Hinoki.Composition.Limits
