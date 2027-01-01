module

public import PQZcash.Hinoki.BitWeights
public import PQZcash.Hinoki.Step
meta import PQZcash.Hinoki.BitWeights

@[expose] public section

/-!
# The fp64 bit sumcheck

The fourth stage of Hinoki's verifier. The masked Pallas reduction leaves a weight for each
witness slot (`PQZcash/Hinoki/Pallas.lean`). The prover splits those weights and the slots'
values into digits of 20 bits, and announces 25 sums of products of digits, the bridge columns,
each masked. This stage batches the columns with 25 mixes from the transcript, follows a sumcheck
over the witness bits in the extension of the fp64 field, and leaves one claim: the value of the
witness at a point, with a weight. The stages after it open that claim.

The specification is `writeups/PIOP.md` of halo2, "Pallas gates, lookups, and the bit sumcheck".
Of this stage it gives what the transcript takes, under "Transcript and encoding":

* "The bridge column sums are 25 integers of 8 bytes each. The verifier rejects a sum of `2^b` or
  more, where `b ≤ 63` is the bit bound that the key derives for the columns. It absorbs the sums
  and samples the 25 batching weights without a work check."
* "An element of `F_{q^2}` is two 8-byte coordinates, each below `q`, with the coefficient of `u`
  second. A challenge takes 16 sampled bytes and resamples until both coordinates are below
  `q`."
* "The bit sumcheck has one round for each coordinate of a bit address in the witness grid. A
  round sends the constant and quadratic coefficients of its polynomial, then a nonce with the
  same 10-bit work check."

It does not say that each column is a message of the transcript and each coefficient another, or
what is computed with them. Those follow the Rust alone: `fp64_field.rs` under
`halo2_proofs/src/plonk/hinoki/`, and `fp64_bit_sumcheck.rs` and `sumcheck.rs` under its
`proof/reductions/`.

| Here | The Rust |
| --- | --- |
| `BitSumcheck.challenge` | `Fq2::sample` in `fp64_field.rs` |
| `BitSumcheck.exchange` | `projection` in `fp64_bit_sumcheck.rs`, then `replay` in `sumcheck.rs` |
| `BitSumcheck.evalRound`, `BitSumcheck.claimAfter` | `eval_round`, `replay` in `sumcheck.rs` |
| `BitSumcheck.terminal` | `combine_columns`, `evaluate_weights`, `terminal` |
| `Key.bitSumcheck` | `verify` in `fp64_bit_sumcheck.rs` |

The stage is in two parts. `BitSumcheck.exchange` is what goes through the transcript: it leaves
the mixes and a challenge for each round, and the challenges do not depend on what is computed
with the coefficients. `BitSumcheck.terminal` computes the claim from the proof and those
challenges, with no hash.

## One difference

The Rust samples a challenge again for as long as its 16 bytes are not an element of the
extension. A computation here is finite, so `BitSumcheck.challenge` takes a bound on the
samples, and the stage is refused if none of them is an element. The verifier's bound is
`sampleAttempts`, which is 3. So a proof for which a challenge takes a fourth sample is refused
here, where the Rust goes on.

The bound only refuses. With any larger bound the stage accepts whatever it accepted, and leaves
the same claim and the same transcript (`Key.bitSumcheckWithin_of_bitSumcheck`). Of the `2 ^ 128`
strings of 16 bytes, all but fewer than `2 ^ 71` are an element (`card_not_element_lt`). So a
run takes a fourth sample with a chance of at most `1 / 2 ^ 171` for each query
(`Composition.Limits.challengeLimit_prob_le` in
`PQZcash/Hinoki/Soundness/Composition/Limits/Challenge.lean`).

## What it leaves

`BitSumcheck.Terminal` is the claim: the point, the value that the rounds end with, the value at
the point of the weights of the witness bits, and the weights that the rounds' coefficients and
the columns have in the value. A refusal is the transcript where the stage stopped, so that a
refused run can be compared too.

## What is proved

What the terminal's weights are. The claim after a round is the value at the challenge of the
round's polynomial, which is the one with the two coefficients that the prover sent whose values
at 0 and at 1 add up to the claim before it (`evalRound_eq`, `evalRound_zero_add_one`). So the
value that the rounds end with is the first claim times the product of the challenges, plus each
coefficient with a weight (`claimAfter_eq`). The first claim is the mixed sum of the columns, so
the value, with each column times its bridge weight, is the sum of the coefficients, each times
its round weight (`claimAfter_add_bridge`). `Key.terminal_of_bitSumcheck` says this of the stage:
of the terminal of any run of `Key.bitSumcheck` that accepts, against any oracles.

The weight of the terminal is computed in coordinates, and it is the element that the field's
own arithmetic gives: the sum of the mixes, each times the value at the point of its coefficient
(`weight_terminal`).

What the claim says of a committed message is proved in
`PQZcash/Hinoki/Soundness/BitSumcheck.lean`: the sumcheck, with the masks of the columns and of
the coefficients. The chance of a challenge that hides an error is the composition's
(`Composition.bitSumcheckTies`, in
`PQZcash/Hinoki/Soundness/Composition/Verifier/BitSumcheck.lean`).

## What is checked

`PQZcash/Hinoki/Fixtures/KeyCheck.lean` runs the stage for the Recovery key on every recorded run
that got to it, after the masked Pallas reduction and with BLAKE3 for the oracles, and compares
it with the run (`Capture.bitSumcheckAgreesWith` in `PQZcash/Hinoki/Capture/Key.lean`): every
byte that the transcript hashed, and the five parts of the recorded claim. `§ Small cases` has
the kernel check the refusals that need no hash and the sampling of a challenge, against oracles
that answer with fixed bytes. `§ A small run` runs the stage on a small key when this file is
built.
-/

namespace PQZcash.Hinoki

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace BitSumcheck

/-! ## The claim, from the challenges -/

/-- **The claim after a round** (`eval_round`), for the claim before it, the two coefficients
that the prover sent, and the round's challenge. -/
def evalRound (claim constant quadratic challenge : Fq2) : Fq2 :=
  constant + challenge * (claim - constant - constant + quadratic * (challenge - 1))

/-- The claim after a round is the value at the challenge of a polynomial of degree 2 at most:
its constant and its quadratic coefficients are the two that the prover sent, and its linear one
is what is left of the claim. -/
theorem evalRound_eq (claim constant quadratic challenge : Fq2) :
    evalRound claim constant quadratic challenge
      = constant + (claim - 2 * constant - quadratic) * challenge + quadratic * challenge ^ 2 := by
  unfold evalRound
  ring

/-- The values of that polynomial at 0 and at 1 add up to the claim before the round. -/
theorem evalRound_zero_add_one (claim constant quadratic : Fq2) :
    evalRound claim constant quadratic 0 + evalRound claim constant quadratic 1 = claim := by
  unfold evalRound
  ring

/-- **The claim after the rounds** (`replay`), from the first claim and a challenge for each
round. A round without a challenge and a challenge without a round are left out. -/
def claimAfter (claim : Fq2) : List BitRound → List Fq2 → Fq2
  | round :: rounds, challenge :: point =>
    claimAfter (evalRound claim round.constant round.quadratic challenge) rounds point
  | _, _ => claim

/-- The coefficients that the rounds sent, in order: the constant and then the quadratic
coefficient of each round. -/
def coefficients : List BitRound → List Fq2
  | [] => []
  | round :: rounds => round.constant :: round.quadratic :: coefficients rounds

/-- The sum of the products of the entries of two lists, place by place. -/
def dot (left right : List Fq2) : Fq2 := (List.zipWith (· * ·) left right).sum

/-- **The weights of the rounds' coefficients in the last claim** (`round_weights` in `terminal`):
for each round, the weight of its constant and then of its quadratic coefficient. Each has the
product of the challenges of the later rounds. -/
def roundWeights : List Fq2 → List Fq2
  | [] => []
  | challenge :: point =>
    point.prod * (1 - 2 * challenge) :: point.prod * challenge * (challenge - 1)
      :: roundWeights point

/-- **The weights of the columns** (`bridge_weights` in `terminal`): each mix times the negated
product of the challenges. -/
def bridgeWeights (mixes point : List Fq2) : List Fq2 := mixes.map fun mix => 0 - point.prod * mix

/-- **The last claim is linear in the coefficients.** With a challenge for each round, the claim
after the rounds is the first claim times the product of the challenges, plus the coefficients
that the rounds sent, each times its weight. -/
theorem claimAfter_eq (claim : Fq2) (rounds : List BitRound) (point : List Fq2)
    (h : rounds.length = point.length) :
    claimAfter claim rounds point
      = claim * point.prod + dot (roundWeights point) (coefficients rounds) := by
  induction rounds generalizing claim point with
  | nil =>
    cases point with
    | nil => simp [claimAfter, roundWeights, coefficients, dot]
    | cons _ _ => exact absurd h (by simp)
  | cons round rounds ih =>
    cases point with
    | nil => exact absurd h (by simp)
    | cons challenge point =>
      have hlength : rounds.length = point.length := by simpa using h
      rw [claimAfter, ih _ _ hlength]
      simp only [roundWeights, coefficients, dot, List.zipWith_cons_cons, List.sum_cons,
        List.prod_cons, evalRound]
      ring

/-- The columns, each times its bridge weight, add up to the negated product of the challenges
times the mixed sum of the columns. -/
theorem dot_bridgeWeights (mixes point columns : List Fq2) :
    dot (bridgeWeights mixes point) columns = -(point.prod * dot mixes columns) := by
  unfold bridgeWeights
  induction mixes generalizing columns with
  | nil => simp [dot]
  | cons mix mixes ih =>
    cases columns with
    | nil => simp [dot]
    | cons column columns =>
      simp only [dot, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring

/-- **What the weights of a terminal are.** From the mixed sum of the columns as the first claim,
and with a challenge for each round, the last claim, with each column times its bridge weight, is
the sum of the coefficients that the rounds sent, each times its round weight. So the last claim
is known from what the prover announced, and the opening can check it against the pads that mask
the columns and the coefficients. -/
theorem claimAfter_add_bridge (mixes columns : List Fq2) (rounds : List BitRound)
    (point : List Fq2) (h : rounds.length = point.length) :
    claimAfter (dot mixes columns) rounds point + dot (bridgeWeights mixes point) columns
      = dot (roundWeights point) (coefficients rounds) := by
  rw [claimAfter_eq _ _ _ h, dot_bridgeWeights]
  ring

/-- The columns as elements of the extension: each integer, modulo the order of the fp64
field. -/
def columnValues (columns : List UInt64) : List Fq2 :=
  columns.map fun column => ((column.toNat : ℕ) : Fq2)

/-- What the transcript gives the stage: the mixes of the columns, and a challenge for each
round. -/
structure Challenges where
  /-- The mixes of the 25 columns. -/
  mixes : List Fq2
  /-- The challenges of the rounds, in order: the point of the claim. -/
  point : List Fq2

/-- The claim that the stage leaves (`Terminal`). -/
structure Terminal where
  /-- The claim after the last round. -/
  value : Fq2
  /-- The point: the challenges of the rounds. -/
  point : List Fq2
  /-- The value at the point of the weights of the witness bits. -/
  weight : Fq2
  /-- The weights of the rounds' coefficients in `value`. -/
  roundWeights : List Fq2
  /-- The weights of the columns: with them, `value` is the sum of the weighted coefficients. -/
  bridgeWeights : List Fq2

/-- **The claim of the stage**, from the proof and the challenges (`verify`, after `replay`), for
the weights `words` that the masked Pallas reduction left the slots of the compiled circuit `r`.
The first claim is the sum of the columns, each times its mix (`combine_columns`). The weight is
the value at the point of the weights that the mixes and the digits of `words` give the witness
bits (`evaluate_weights`, `BitWeights.weightAt`). -/
def terminal (r : Relation) (words : Array PallasBaseField) (proof : BitSumcheckProof)
    (c : Challenges) : Terminal where
  value := claimAfter (dot c.mixes (columnValues proof.columns.toList)) proof.rounds c.point
  point := c.point
  weight :=
    (BitWeights.weightAt r words (c.mixes.map .ofField) (c.point.map .ofField)).toField
  roundWeights := roundWeights c.point
  bridgeWeights := bridgeWeights c.mixes c.point

/-- **The weight of a terminal, in the extension field**: the sum of the mixes, each times the
value at the point of its coefficient (`BitWeights.weightColumns`). The weight is computed in
coordinates, and this says that it is the element that the field's own sum and product give. -/
theorem weight_terminal (r : Relation) (words : Array PallasBaseField)
    (proof : BitSumcheckProof) (c : Challenges) :
    (terminal r words proof c).weight
      = dot c.mixes
        ((BitWeights.weightColumns r words (c.point.map .ofField)).toList.map (·.toField)) := by
  show (BitWeights.weightAt r words (c.mixes.map .ofField) (c.point.map .ofField)).toField = _
  rw [BitWeights.toField_weightAt, dot, List.zipWith_map_left, List.zipWith_map_right]
  simp only [BitWeights.Coordinates.toField_ofField]

/-! ## The exchange -/

/-- A step of the stage, over the circuit transcript. It goes on with a new transcript, or it
refuses, and a refusal is the transcript where it stopped (`PQZcash/Hinoki/Step.lean`). -/
abbrev Step := Hinoki.Step Transcript

open PQZcash.Hinoki.Step (refuse)

/-- Absorb messages, one after another. -/
def absorbAll (messages : List (List UInt8)) : Step Unit := modify (·.absorbAll messages)

/-- There are `2 ^ 128` strings of 16 bytes, and the extension has fewer elements by less than
`2 ^ 71`. Each element is what one string reads as, and no other string reads as an element
(`decode?_encode_fq2` and `eq_append_of_decode?_fq2` in `PQZcash/Hinoki/Proof.lean`), so this
bounds the strings that a challenge is sampled again for. -/
theorem card_not_element_lt : 2 ^ 128 - Fintype.card Fq2 < 2 ^ 71 := by
  rw [card_Fq2]
  decide

/-- One sample of a challenge: 16 bytes, which are an element of the extension if both
coordinates are below the order of the fp64 field. If they are not one, `otherwise` goes on. -/
def sampleOr (otherwise : Step Fq2) : Step Fq2 :=
  (get >>= fun t => t.sample 16) >>= fun (bytes, sampled) =>
    set sampled >>= fun _ =>
      match (decode? bytes.toList : Option (Fq2 × List UInt8)) with
      | some (element, _) => Pure.pure element
      | none => otherwise

/-- **Sample a challenge** (`Fq2::sample`), within `attempts` samples. A sample that is not an
element is sampled again, and with no sample left the stage is refused. The Rust has no such
bound: it samples until the bytes are an element. -/
def challenge : ℕ → Step Fq2
  | 0 => refuse
  | attempts + 1 => sampleOr (challenge attempts)

/-- The number of samples that the verifier allows a challenge. -/
def sampleAttempts : ℕ := 3

/-- `count` challenges, one after another, each within `attempts` samples. -/
def challenges (attempts : ℕ) : ℕ → Step (List Fq2)
  | 0 => Pure.pure []
  | count + 1 =>
    challenge attempts >>= fun first =>
      challenges attempts count >>= fun rest => Pure.pure (first :: rest)

/-- Check a proof of work on a nonce (`check_work`). A refused proof of work leaves the transcript
with the seed that it sampled. -/
def checkWork (nonce : UInt64) : Step Unit :=
  get >>= fun t =>
    (t.checkCircuitWork nonce : Blake3Comp (Option Transcript)) >>= fun
      | some checked => set checked
      | none => (t.sample 32 : Blake3Comp _) >>= fun (_, sampled) => throw sampled

/-- **The rounds** (`replay`). A round absorbs its two coefficients, each as a message, checks the
proof of work on its nonce, and samples its challenge, within `attempts` samples. The result is
the challenges, in order. -/
def rounds (attempts : ℕ) : List BitRound → Step (List Fq2)
  | [] => Pure.pure []
  | round :: rest =>
    absorbAll [encode round.constant, encode round.quadratic] >>= fun _ =>
      checkWork round.nonce >>= fun _ =>
        challenge attempts >>= fun first =>
          rounds attempts rest >>= fun point => Pure.pure (first :: point)

/-- **What goes through the transcript** (`projection`, then `replay`), for `attempts` samples of
a challenge at most, the bound `2 ^ columnBits` on a column, and a sumcheck of `logBits` rounds.
A column that is not below the bound is refused before anything is absorbed. Then each column is
absorbed, as a message of its 8 bytes, and the 25 mixes are sampled, with no proof of work. A
proof with another number of rounds is refused there, and the rounds follow. -/
def exchange (attempts columnBits logBits : ℕ) (proof : BitSumcheckProof) : Step Challenges :=
  if proof.columns.toList.any (fun column => 2 ^ columnBits ≤ column.toNat) then refuse
  else
    absorbAll (proof.columns.toList.map encode) >>= fun _ =>
      challenges attempts 25 >>= fun mixes =>
        if proof.rounds.length ≠ logBits then refuse
        else
          rounds attempts proof.rounds >>= fun point =>
            Pure.pure { mixes := mixes, point := point }

/-- Challenges that are sampled one after another are as many as were asked for. -/
theorem length_of_challenges {O : blake3.Tables} {attempts count : ℕ} {t last : Transcript}
    {found : List Fq2} (h : (challenges attempts count).result O t = .ok (found, last)) :
    found.length = count := by
  induction count generalizing t found with
  | zero =>
    rw [challenges, Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    rfl
  | succ count ih =>
    rw [challenges] at h
    obtain ⟨first, state, -, h⟩ := Step.of_result_bind h
    obtain ⟨rest, state, hrest, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [h.2] at hrest
    rw [← h.1, List.length_cons, ih hrest]

/-- Rounds that are accepted leave a challenge each. -/
theorem length_of_rounds {O : blake3.Tables} {attempts : ℕ} {proof : List BitRound}
    {t last : Transcript} {point : List Fq2}
    (h : (rounds attempts proof).result O t = .ok (point, last)) :
    point.length = proof.length := by
  induction proof generalizing t point with
  | nil =>
    rw [rounds, Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    rfl
  | cons round rest ih =>
    rw [rounds] at h
    obtain ⟨-, state, -, h⟩ := Step.of_result_bind h
    obtain ⟨-, state, -, h⟩ := Step.of_result_bind h
    obtain ⟨first, state, -, h⟩ := Step.of_result_bind h
    obtain ⟨tail, state, htail, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [h.2] at htail
    rw [← h.1, List.length_cons, List.length_cons, ih htail]

/-- **What an accepted exchange leaves**: 25 mixes, and a challenge for each round of the
proof. -/
theorem lengths_of_exchange {O : blake3.Tables} {attempts columnBits logBits : ℕ}
    {proof : BitSumcheckProof} {t last : Transcript} {c : Challenges}
    (h : (exchange attempts columnBits logBits proof).result O t = .ok (c, last)) :
    c.mixes.length = 25 ∧ c.point.length = proof.rounds.length := by
  unfold exchange at h
  split at h
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)
  · obtain ⟨-, state, -, h⟩ := Step.of_result_bind h
    obtain ⟨mixes, state, hmixes, h⟩ := Step.of_result_bind h
    split at h
    · rw [Step.result_refuse] at h
      exact absurd h (by simp)
    · obtain ⟨point, state, hpoint, h⟩ := Step.of_result_bind h
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact ⟨length_of_challenges hmixes, length_of_rounds hpoint⟩

/-! ### More samples for a challenge

The bound on the samples of a challenge only refuses. With a larger bound, whatever was accepted
is accepted, with the same challenges and the same transcript (`exchange_mono`): the samples
that gave the challenges are the same ones, and the larger bound was not needed. -/

/-- A sample that goes on to a step that extends another extends the sample that goes on to the
other. -/
theorem sampleOr_extends {a b : Step Fq2} (h : Step.Extends a b) :
    Step.Extends (sampleOr a) (sampleOr b) := by
  unfold sampleOr
  refine Step.Extends.bind (Step.Extends.refl _) fun sampled => ?_
  obtain ⟨bytes, sampled⟩ := sampled
  refine Step.Extends.bind (Step.Extends.refl _) fun _ => ?_
  split
  · exact Step.Extends.refl _
  · exact h

/-- A challenge within one more sample extends the challenge. -/
theorem challenge_succ_extends (attempts : ℕ) :
    Step.Extends (challenge attempts) (challenge (attempts + 1)) := by
  induction attempts with
  | zero => exact Step.extends_refuse _
  | succ attempts ih => exact sampleOr_extends ih

/-- A challenge within more samples extends the challenge within fewer. -/
theorem challenge_mono {few many : ℕ} (h : few ≤ many) :
    Step.Extends (challenge few) (challenge many) := by
  induction h with
  | refl => exact Step.Extends.refl _
  | step _ ih => exact ih.trans (challenge_succ_extends _)

/-- Challenges within more samples extend the same number of challenges within fewer. -/
theorem challenges_mono {few many : ℕ} (h : few ≤ many) (count : ℕ) :
    Step.Extends (challenges few count) (challenges many count) := by
  induction count with
  | zero => exact Step.Extends.refl _
  | succ count ih =>
    unfold challenges
    exact Step.Extends.bind (challenge_mono h) fun _ =>
      Step.Extends.bind ih fun _ => Step.Extends.refl _

/-- Rounds within more samples extend the same rounds within fewer. -/
theorem rounds_mono {few many : ℕ} (h : few ≤ many) (proof : List BitRound) :
    Step.Extends (rounds few proof) (rounds many proof) := by
  induction proof with
  | nil => exact Step.Extends.refl _
  | cons round rest ih =>
    unfold rounds
    exact Step.Extends.bind (Step.Extends.refl _) fun _ =>
      Step.Extends.bind (Step.Extends.refl _) fun _ =>
        Step.Extends.bind (challenge_mono h) fun _ =>
          Step.Extends.bind ih fun _ => Step.Extends.refl _

/-- **A larger bound on the samples changes nothing that is accepted.** The exchange within more
samples of a challenge accepts whatever the exchange within fewer accepts, and leaves the same
challenges and the same transcript. -/
theorem exchange_mono {few many : ℕ} (h : few ≤ many) (columnBits logBits : ℕ)
    (proof : BitSumcheckProof) :
    Step.Extends (exchange few columnBits logBits proof)
      (exchange many columnBits logBits proof) := by
  unfold exchange
  refine Step.Extends.ite (Step.Extends.refl _) ?_
  refine Step.Extends.bind (Step.Extends.refl _) fun _ => ?_
  refine Step.Extends.bind (challenges_mono h 25) fun _ => ?_
  refine Step.Extends.ite (Step.Extends.refl _) ?_
  exact Step.Extends.bind (rounds_mono h _) fun _ => Step.Extends.refl _

/-- What the stage leaves: the claim, and the circuit transcript. -/
structure Output where
  /-- The claim. -/
  terminal : Terminal
  /-- The circuit transcript after the stage. -/
  transcript : Transcript

/-- The verifier at the end of its fourth stage, on a proof that the masked Pallas reduction
took. -/
structure Run where
  /-- The decoded proof. -/
  proof : Proof
  /-- What the masked Pallas reduction left. -/
  pallas : Pallas.Output
  /-- What the bit sumcheck left, or the transcript where it was refused. -/
  bits : Except Transcript Output

end BitSumcheck

open BitSumcheck in
/-- The fp64 bit sumcheck for a key, with `attempts` samples of a challenge at most: the
exchange, and then the claim of the challenges that it leaves. -/
def Key.bitSumcheckWithin (key : Key) (attempts : ℕ) (words : Array PallasBaseField)
    (proof : Proof) (t : Transcript) : Blake3Comp (Except Transcript BitSumcheck.Output) :=
  ((exchange attempts key.relation.columnBits key.logBits proof.bits).run t).run >>= fun result =>
    Pure.pure (result.map fun (challenges, last) =>
      { terminal := terminal key.relation words proof.bits challenges, transcript := last })

/-- **The fp64 bit sumcheck for a key** (`verify`), from the circuit transcript after the masked
Pallas reduction, for the weights `words` that the reduction left the slots. A column is bounded
by the bits that the key derives for the columns of the bridge (`Relation.columnBits`), the
sumcheck has a round for each bit of an address in the key's witness grid, and a challenge has
`BitSumcheck.sampleAttempts` samples at most. The result is what the stage leaves, or the
transcript where it was refused. -/
def Key.bitSumcheck (key : Key) (words : Array PallasBaseField) (proof : Proof)
    (t : Transcript) : Blake3Comp (Except Transcript BitSumcheck.Output) :=
  key.bitSumcheckWithin BitSumcheck.sampleAttempts words proof t

open BitSumcheck in
/-- What the stage computes, against fixed oracles: the claim of the challenges that the exchange
leaves, or the exchange's refusal. -/
theorem Key.runTables_bitSumcheckWithin (O : blake3.Tables) (key : Key) (attempts : ℕ)
    (words : Array PallasBaseField) (proof : Proof) (t : Transcript) :
    (key.bitSumcheckWithin attempts words proof t).runTables O
      = ((exchange attempts key.relation.columnBits key.logBits proof.bits).result O t).map
        fun (challenges, last) =>
          { terminal := terminal key.relation words proof.bits challenges
            transcript := last } := by
  unfold Key.bitSumcheckWithin
  rw [runTables_bind, runTables_pure]
  rfl

open BitSumcheck in
/-- The terminal of an accepted stage, for any bound on the samples of a challenge: its value,
with each column of the proof times its bridge weight, is the sum of the coefficients of the
proof's rounds, each times its round weight. -/
theorem Key.terminal_of_bitSumcheckWithin {O : blake3.Tables} {key : Key} {attempts : ℕ}
    {words : Array PallasBaseField} {proof : Proof} {t : Transcript}
    {output : BitSumcheck.Output}
    (h : (key.bitSumcheckWithin attempts words proof t).runTables O = .ok output) :
    output.terminal.value
        + dot output.terminal.bridgeWeights (columnValues proof.bits.columns.toList)
      = dot output.terminal.roundWeights (coefficients proof.bits.rounds) := by
  rw [Key.runTables_bitSumcheckWithin] at h
  cases hexchange :
      (exchange attempts key.relation.columnBits key.logBits proof.bits).result O t with
  | error stopped =>
    rw [hexchange] at h
    exact absurd h (by simp [Except.map])
  | ok left =>
    obtain ⟨challenges, last⟩ := left
    rw [hexchange] at h
    simp only [Except.map, Except.ok.injEq] at h
    rw [← h]
    exact claimAfter_add_bridge _ _ _ _ (lengths_of_exchange hexchange).2.symm

open BitSumcheck in
/-- **The terminal of an accepted stage.** If the stage accepts, against any oracles and from any
transcript, then the value of its terminal, with each column of the proof times its bridge
weight, is the sum of the coefficients of the proof's rounds, each times its round weight. -/
theorem Key.terminal_of_bitSumcheck {O : blake3.Tables} {key : Key}
    {words : Array PallasBaseField} {proof : Proof} {t : Transcript}
    {output : BitSumcheck.Output} (h : (key.bitSumcheck words proof t).runTables O = .ok output) :
    output.terminal.value
        + dot output.terminal.bridgeWeights (columnValues proof.bits.columns.toList)
      = dot output.terminal.roundWeights (coefficients proof.bits.rounds) :=
  Key.terminal_of_bitSumcheckWithin h

open BitSumcheck in
/-- With more samples for a challenge, the stage accepts whatever it accepted with fewer, and
leaves the same. -/
theorem Key.bitSumcheckWithin_mono {O : blake3.Tables} {key : Key} {few many : ℕ}
    (hle : few ≤ many) {words : Array PallasBaseField} {proof : Proof} {t : Transcript}
    {output : BitSumcheck.Output}
    (h : (key.bitSumcheckWithin few words proof t).runTables O = .ok output) :
    (key.bitSumcheckWithin many words proof t).runTables O = .ok output := by
  rw [Key.runTables_bitSumcheckWithin] at h ⊢
  cases hexchange : (exchange few key.relation.columnBits key.logBits proof.bits).result O t with
  | error stopped =>
    rw [hexchange] at h
    exact absurd h (by simp [Except.map])
  | ok left =>
    rw [exchange_mono hle _ _ _ O t left hexchange, ← h, hexchange]

/-- **The bound on the samples only refuses.** What the stage accepts, it accepts with any larger
bound on the samples of a challenge, and it leaves the same claim and the same transcript. So a
verifier that samples until the bytes are an element, as the Rust does, differs from this one
only where this one refuses for want of a sample. -/
theorem Key.bitSumcheckWithin_of_bitSumcheck {O : blake3.Tables} {key : Key} {attempts : ℕ}
    (hle : BitSumcheck.sampleAttempts ≤ attempts) {words : Array PallasBaseField} {proof : Proof}
    {t : Transcript} {output : BitSumcheck.Output}
    (h : (key.bitSumcheck words proof t).runTables O = .ok output) :
    (key.bitSumcheckWithin attempts words proof t).runTables O = .ok output :=
  Key.bitSumcheckWithin_mono hle h

/-- **The verifier through the fp64 bit sumcheck, on the bytes of a proof**: the verifier through
the masked Pallas reduction (`Key.pallasOfBytes`), and then the bit sumcheck on the weights and
from the transcript that the reduction leaves. The result is `none` if a stage before the
reduction refuses, and the state of the exchange where the reduction was refused if it was. If
not, it is the decoded proof with what the two stages leave, where the bit sumcheck may have been
refused. -/
def Key.bitSumcheckOfBytes (key : Key) (publicInputs : List (List PallasBaseField))
    (bytes : List UInt8) : Blake3Comp (Option (Except Pallas.Exchange BitSumcheck.Run)) :=
  key.pallasOfBytes publicInputs bytes >>= fun
    | some (.ok (proof, pallas)) =>
      key.bitSumcheck pallas.batch.words proof pallas.transcript >>= fun bits =>
        Pure.pure (some (.ok { proof := proof, pallas := pallas, bits := bits }))
    | some (.error exchange) => Pure.pure (some (.error exchange))
    | none => Pure.pure none

/-- What `bitSumcheckOfBytes` computes, against fixed oracles: the verifier through the masked
Pallas reduction, and then the bit sumcheck on what the reduction left. -/
theorem Key.runTables_bitSumcheckOfBytes (O : blake3.Tables) (key : Key)
    (publicInputs : List (List PallasBaseField)) (bytes : List UInt8) :
    (key.bitSumcheckOfBytes publicInputs bytes).runTables O
      = ((key.pallasOfBytes publicInputs bytes).runTables O).map fun result =>
        result.map fun (proof, pallas) =>
          { proof := proof
            pallas := pallas
            bits := (key.bitSumcheck pallas.batch.words proof pallas.transcript).runTables O } := by
  unfold Key.bitSumcheckOfBytes
  rw [runTables_bind]
  cases (key.pallasOfBytes publicInputs bytes).runTables O with
  | none => rfl
  | some result =>
    cases result with
    | error exchange => rfl
    | ok left =>
      obtain ⟨proof, pallas⟩ := left
      show ((key.bitSumcheck pallas.batch.words proof pallas.transcript >>= fun bits =>
        Pure.pure (some (Except.ok
          ({ proof := proof, pallas := pallas, bits := bits } : BitSumcheck.Run)))) :
          Blake3Comp (Option (Except Pallas.Exchange BitSumcheck.Run))).runTables O = _
      rw [runTables_bind, runTables_pure]
      rfl

namespace BitSumcheck

/-! ## Small cases

The refusals of the exchange that need no hash, and the sampling of a challenge, against oracles
that answer with fixed bytes (`Pallas.testTables`). Oracles that answer with zeros give zero for
every challenge and accept every proof of work. Oracles that answer with ones give an element for
every challenge and refuse every proof of work. Oracles that answer with bytes of 255 give no
element. The kernel checks these. -/

/-- A round with small coefficients, by its place among the rounds and its nonce. -/
def testRound (place nonce : ℕ) : BitRound where
  constant := ofCoordinates (2 * place + 1 : ℕ) (place + 2 : ℕ)
  quadratic := ofCoordinates (3 * place + 1 : ℕ) 5
  nonce := UInt64.ofNat nonce

/-- A proof's part with the columns `first`, `first + 1` and so on, and a round for each
nonce. -/
def testBits (first : ℕ) (nonces : List ℕ) : BitSumcheckProof where
  columns := Vector.ofFn fun i => UInt64.ofNat (first + i.val)
  rounds := nonces.zipIdx.map fun (nonce, place) => testRound place nonce

/-- What an exchange leaves, for a test: the number of steps of its transcript, and whether it
was refused. -/
structure TestOutcome where
  /-- The number of steps of the transcript. -/
  steps : ℕ
  /-- Whether the exchange was refused. -/
  refused : Bool
  deriving DecidableEq

/-- The exchange from an empty circuit transcript, for a bound of `2 ^ 10` on a column. -/
def testExchange (O : blake3.Tables) (logBits : ℕ) (proof : BitSumcheckProof) : TestOutcome :=
  match (exchange sampleAttempts 10 logBits proof).result O (Transcript.new .circuitProof) with
  | .ok (_, last) => { steps := last.history.length, refused := false }
  | .error stopped => { steps := stopped.history.length, refused := true }

/-- A column of `2 ^ 10` is refused before anything is absorbed. With columns up to `2 ^ 10 - 1`
and no round, the exchange absorbs the 25 columns and samples the 25 mixes. -/
example :
    testExchange (Pallas.testTables 0) 0 (testBits 1000 []) = { steps := 0, refused := true }
      ∧ testExchange (Pallas.testTables 0) 0 (testBits 999 [])
        = { steps := 50, refused := false } := by
  decide +kernel

/-- A proof with another number of rounds than the sumcheck has is refused after the mixes. -/
example :
    testExchange (Pallas.testTables 0) 2 (testBits 1 [7]) = { steps := 50, refused := true } := by
  decide +kernel

/-- Against oracles that answer with zeros, two rounds are accepted: a round is two absorbed
coefficients, the seed and the nonce of its proof of work, and its challenge. Every challenge is
zero. -/
example :
    testExchange (Pallas.testTables 0) 2 (testBits 1 [7, 8]) = { steps := 60, refused := false }
      ∧ (match (exchange sampleAttempts 10 2 (testBits 1 [7, 8])).result (Pallas.testTables 0)
          (Transcript.new .circuitProof) with
        | .ok (c, _) => c.mixes == List.replicate 25 0 && c.point == [0, 0]
        | .error _ => false) = true := by
  decide +kernel

/-- Against oracles that answer with ones, the proof of work of the first round is refused: the
transcript has the two coefficients and the sampled seed, and no nonce. -/
example :
    testExchange (Pallas.testTables 1) 1 (testBits 1 [7]) = { steps := 53, refused := true } := by
  decide +kernel

/-- Against oracles that answer with bytes of 255, no sample is an element, and the first mix is
refused after `sampleAttempts` samples. With a bound of five samples, it is refused after
five. -/
example :
    testExchange (Pallas.testTables 255) 0 (testBits 1 []) = { steps := 28, refused := true }
      ∧ (match (exchange 5 10 0 (testBits 1 [])).result (Pallas.testTables 255)
          (Transcript.new .circuitProof) with
        | .ok _ => false
        | .error stopped => stopped.history.length == 30) = true := by
  decide +kernel

/-- Oracles that answer a query of the transcript with bytes of 255 if it is shorter than
`length` bytes, and with ones if not. -/
def testTablesFrom (length : ℕ) : blake3.Tables := fun i =>
  match i with
  | .transcript => fun (_, bytes) => Vector.replicate 64 (if bytes.length < length then 255 else 1)
  | .merkleLeaf => fun _ => Vector.replicate 32 1
  | .merkleSaltedLeaf => fun _ => Vector.replicate 32 1
  | .merkleNode => fun _ => Vector.replicate 32 1
  | .bindingWeights => fun _ => Vector.replicate 64 1

/-- A sample that is not an element is sampled again. From an empty transcript, the first sample
hashes 9 bytes and the second 34. Against oracles that give bytes of 255 to the first and ones to
the second, the challenge is the element of the second, and the transcript has both samples. -/
example :
    (match (challenge sampleAttempts).result (testTablesFrom 20)
        (Transcript.new .circuitProof) with
      | .ok (element, last) =>
        encode element == List.replicate 16 1 && last.history.length == 2
      | .error _ => false) = true := by
  decide +kernel

/-- The claim after two rounds, and its weights, on small numbers: the identity of
`claimAfter_add_bridge`, with every part computed. -/
example :
    let rounds := [testRound 0 0, testRound 1 0]
    let point := [ofCoordinates 3 1, ofCoordinates 5 2]
    let mixes := [ofCoordinates 7 0, ofCoordinates 0 1]
    let columns := columnValues [11, 13]
    claimAfter (dot mixes columns) rounds point + dot (bridgeWeights mixes point) columns
        = dot (roundWeights point) (coefficients rounds)
      ∧ (roundWeights point).length = 4 ∧ dot mixes columns = ofCoordinates 77 13 := by
  decide +kernel

/-! ## A small run

The stage on a small key: the compiled circuit of `Pallas.testKey`, with a witness grid of
`2 ^ 4` bits, so that the sumcheck has four rounds. The four nonces were searched for: each is
the least one that its proof of work takes. `#guard` evaluates the run when this file is built.
It is a test and proves nothing. -/

/-- The small key of the masked Pallas reduction, with a witness grid of `2 ^ 4` bits. -/
def testKey : Key := { Pallas.testKey with logBits := 4 }

/-- The stage on the small key, from a new circuit transcript and for three weights of the
slots, with BLAKE3 for the oracles. -/
def testRun (bits : BitSumcheckProof) : Except Transcript Output :=
  (testKey.bitSumcheck #[2 ^ 200 + 3, 5, 7] { testProof with bits := bits }
    (Transcript.new .circuitProof)).runTables blake3Tables

-- The run is accepted. Its point has four coordinates, its terminal has two weights for each
-- round and one for each column, and its transcript has 70 steps: 50 for the columns and the
-- mixes, and 5 for each round.
#guard (testRun (testBits 1 [3813, 218, 103, 1314])).toOption.any fun output =>
  output.terminal.point.length = 4 ∧ output.terminal.roundWeights.length = 8
    ∧ output.terminal.bridgeWeights.length = 25 ∧ output.transcript.history.length = 70

-- With another nonce at any of its four proofs of work, it is refused.
#guard (testRun (testBits 1 [3814, 218, 103, 1314])).toOption.isNone
#guard (testRun (testBits 1 [3813, 219, 103, 1314])).toOption.isNone
#guard (testRun (testBits 1 [3813, 218, 104, 1314])).toOption.isNone
#guard (testRun (testBits 1 [3813, 218, 103, 1315])).toOption.isNone

-- A nonce is its 8 bytes: with `2 ^ 32` added to the first, it is refused. No recorded run has
-- a nonce that long, so this is the test of the upper half of a nonce.
#guard (testRun (testBits 1 [3813 + 2 ^ 32, 218, 103, 1314])).toOption.isNone

-- With a round less or a round more, it is refused: the sumcheck has four.
#guard (testRun (testBits 1 [3813, 218, 103])).toOption.isNone
#guard (testRun (testBits 1 [3813, 218, 103, 1314, 0])).toOption.isNone

-- With a column that is not below the bound of the key, which is `2 ^ 42`, it is refused.
#guard testKey.relation.columnBits = 42
#guard (testRun (testBits (2 ^ 42 - 24) [3813, 218, 103, 1314])).toOption.isNone

end BitSumcheck

end PQZcash.Hinoki
