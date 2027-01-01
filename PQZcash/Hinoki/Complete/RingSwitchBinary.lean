module

public import PQZcash.Hinoki.Complete.RingSwitchRounds
public import PQZcash.Hinoki.Soundness.BinaryGates
public import PQZcash.Hinoki.Soundness.RingSwitch.Batch

@[expose] public section

/-!
# The first part of the ring switch, for an honest prover

The first part of the sixth stage of Hinoki's verifier (`reduce` in
`PQZcash/Hinoki/RingSwitch/Claim.lean`) runs a sumcheck over the products of the binary
circuit's gates, which leaves the claim `binaryClaim` about the committed message, and batches
that claim with the claim of the BitZ reduction (`batch`). Without a binary circuit it leaves the
claim of the BitZ reduction as it is.

This file has what an honest prover sends in the sumcheck over the products (`honestBinary`),
as a function of the circuit, the committed bits and masks, and the challenges, and the
completeness of the part for what was read and sampled:

* `claimHolds_honestBinary`, the mirror of `Gates.gates_of_binaryClaim`: if the gates of the
  circuit and its bindings hold of the committed bits, then an honest prover's messages are read
  as an accepted exchange reads them (`BinaryRead`), and the claim of the binary circuit holds of
  the message, for every weight of the bound bits;
* `claimHolds_batch`, the mirror of `Packing.claims_of_batch`: if both claims hold, so does their
  batch, for every scalar.

The predicates are the soundness side's: `Gates.GatesHold` and `Gates.BindingsHold` for what the
part takes, `Gates.ClaimHolds` for what it leaves.

## The messages

* **The linear term** is the batch of the gates' outputs and forms at the point
  (`Gates.linearAt`), masked by the first word of the masks.
* **The rounds** are `honestRounds` for the left factors of the products and the right factors
  with the weights of their gates (`Gates.leftAt`, `Gates.rightAt`).
* **The two children** are those two tables folded at the challenges of the rounds, masked by the
  first two words of the triple `a`, `b`, `c` after the rounds. **The two differences of the
  sacrifice** are `a + tau a'` and `b + b'`, for the second triple `a'`, `b'`, `c'`.

The definitions follow the layer checks of the verifier (`Bitz.layerChecks`); they are not
compared here with the Rust's prover.

## The conditions

`claimHolds_honestBinary` takes of the committed masks that the two triples are triples of a
product (`Bitz.TriplesHold`): `c = a b` and `c' = a' b'`. An honest prover commits to such triples,
and the verifier's forms of the end are zero only for them. It takes of the challenges what the
verifier refuses otherwise or what its sampling gives: a point with a coordinate for each bit of
the index of a gate, a challenge for each round, a sacrifice challenge that is not zero, and four
challenges of the last block. A sacrifice challenge of zero is the one way that the part refuses
an honest prover; the verifier samples it.

## What is proved, and what is not

Completeness is perfect apart from a sacrifice challenge of zero. It is about what the part
reads and samples: nothing here is about the transcript, the proofs of work, the weights of the
bound bits that an oracle expands, or the bytes of a proof.
-/

namespace PQZcash.Hinoki.Complete.RingSwitch

open PQZcash.Fields
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing
open Finset

/-! ## The messages -/

/-- **The layer of the sumcheck over the products, as an honest prover sends it**, for the
committed bits, the words of the masks of the sumcheck, the point that batches the gates, and
the challenges: the rounds over the left and the right factors, the two children folded at the
challenges of the rounds and masked by `a` and `b`, and the differences `a + tau a'` and
`b + b'` of the sacrifice. -/
def honestLayer (c : Circuit) (bit masks : ℕ → F128) (point challenges : List F128)
    (tau join : F128) : Bitz.Layer where
  rounds := honestRounds masks (leftAt c bit) (rightAt c bit point) 1 challenges
  left := foldAll challenges (leftAt c bit) 0 + masks (1 + 2 * challenges.length)
  right := foldAll challenges (rightAt c bit point) 0 + masks (1 + 2 * challenges.length + 1)
  tau := tau
  first := masks (1 + 2 * challenges.length) + tau * masks (1 + 2 * challenges.length + 3)
  second := masks (1 + 2 * challenges.length + 1) + masks (1 + 2 * challenges.length + 4)
  join := join

/-- **What an honest prover sends in the sumcheck over the products**, with what the verifier
samples: the point, the batch of the gates' outputs and forms at the point masked by the first
word of the masks, the layer, and the four challenges of the last block. -/
def honestBinary (c : Circuit) (bit masks : ℕ → F128) (point challenges : List F128)
    (tau join : F128) (batch : List F128) : BinaryMessages where
  point := point
  linear := linearAt c bit point + masks 0
  layer := honestLayer c bit masks point challenges tau join
  batch := batch

/-! ## The linear term -/

/-- **If the gates hold, the linear term is the sum of the products**: the batch of the gates'
outputs and forms at a point is the sum of the products of the two tables of the sumcheck. -/
theorem linearAt_eq_total {c : Circuit} (hc : WellFormed c) {bit : ℕ → F128}
    (hgates : GatesHold c bit) {point : List F128} {n : ℕ} (hlength : c.gates ≤ 2 ^ point.length)
    (hproducts : c.products ≤ 2 ^ n) :
    linearAt c bit point = total (leftAt c bit) (rightAt c bit point) n := by
  have hzero : ∀ i, errorAt c bit i = 0 := fun i => by
    rw [errorAt, List.getD_eq_getElem?_getD]
    cases h : (gatesAt c bit)[i]? with
    | none => simp [Read.empty, Read.error]
    | some gate => exact hgates gate (List.mem_of_getElem? h)
  have hsum := sum_errorAt hc bit hlength hproducts
  simp only [hzero, mul_zero, sum_const_zero] at hsum
  exact CharTwo.add_eq_zero.mp hsum.symm

/-! ## The forms of the end -/

/-- **The four forms of the end are zero for an honest prover's messages**, if the linear term
is the sum of the products and the triples of the masks are triples of a product, whatever the
challenges are. -/
theorem checkValues_honestBinary (c : Circuit) (bit : ℕ → F128) {masks : ℕ → F128}
    {point challenges : List F128}
    (hlinear : linearAt c bit point
      = total (leftAt c bit) (rightAt c bit point) challenges.length)
    (htriples : Bitz.TriplesHold masks (1 + 2 * challenges.length)) (tau join : F128)
    (batch : List F128) (i : Fin 4) :
    checkValues (honestBinary c bit masks point challenges tau join batch).linear
      (honestBinary c bit masks point challenges tau join batch).layer masks i = 0 := by
  have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
  have hrounds : (honestLayer c bit masks point challenges tau join).rounds.length
      = challenges.length := length_honestRounds _ _ _ _ _
  have hlast : (lastClaim (linearAt c bit point + masks 0)
        (honestLayer c bit masks point challenges tau join).rounds).eval masks
      = foldAll challenges (leftAt c bit) 0 * foldAll challenges (rightAt c bit point) 0 := by
    have hstart : (Bitz.Affine.masked (linearAt c bit point + masks 0) 0).eval masks
        = total (leftAt c bit) (rightAt c bit point) challenges.length := by
      rw [Bitz.Affine.eval_masked, ← hlinear]
      linear_combination masks 0 * h2
    have h := eval_binaryRounds_honestRounds masks (leftAt c bit) (rightAt c bit point) _ 1
      challenges hstart
    rw [total, pow_zero, sum_range_one] at h
    exact h
  obtain ⟨hc, hc'⟩ := htriples
  simp only [honestBinary, checkValues, endChecks, hrounds, Bitz.layerChecks,
    Bitz.Affine.eval_addScaled, hlast]
  simp only [honestLayer]
  generalize 1 + 2 * challenges.length = n at hc hc' ⊢
  generalize foldAll challenges (leftAt c bit) 0 = L
  generalize foldAll challenges (rightAt c bit point) 0 = R
  fin_cases i <;> simp [Bitz.Affine.eval]
  · linear_combination hc + (L * R + L * masks (n + 1) + masks n * R
      + 2 * masks n * masks (n + 1)) * h2
  · linear_combination (masks n + tau * masks (n + 3)) * h2
  · linear_combination (masks (n + 1) + masks (n + 4)) * h2
  · linear_combination hc + tau * hc' + (masks n * masks (n + 1) + masks n * masks (n + 4)
      + tau * masks (n + 3) * masks (n + 1) + 2 * tau * masks (n + 3) * masks (n + 4)) * h2

/-! ## The claim of the binary circuit -/

/-- **The claim of the binary circuit, from its equation.** If the three differences joined,
plus the four forms of the end, each times its challenge, are the differences of the bound bits,
each times its weight, then the claim holds of the committed message. It is the converse of
`Gates.eq_of_claimHolds`, by the same steps. -/
theorem claimHolds_of_eq {setup : Setup} {c : Circuit} {m : BinaryMessages}
    {weights : Array F128} {bit mask : ℕ → F128} (gkrWords : ℕ)
    (hcircuit : setup.circuit = some c) (hc : WellFormed c)
    (hstop : c.stop ≤ 2 ^ setup.grid.logBits) (hm : BinaryRead c.gates c.products m)
    (heq : joinedGap c bit (fun k => mask (gkrWords + k)) m.point m.linear m.layer
        + ∑ i : Fin 4, m.batch.getD i 0
          * checkValues m.linear m.layer (fun k => mask (gkrWords + k)) i
      = ∑ t : Fin (boundList c).length, weights.getD t 0 * differences c bit t) :
    ClaimHolds setup
      (binaryClaim (· * ·) c gkrWords m
        (c.constant (Scale.of (· * ·) (projectionOf (· * ·) m)) (projectionOf (· * ·) m))
        weights)
      bit mask := by
  have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
  rw [ClaimHolds, sum_weightAt_binaryClaim hcircuit hc hstop]
  have hmasks := sum_append_zeros gkrWords (binarySumcheck (· * ·) m).maskWeights mask
  have hvalue := eval_binarySumcheck m hm.batch_length fun k => mask (gkrWords + k)
  have hpass := pass_eq_sum c (projectionOf (· * ·) m) (slots c bit) 1
  have hsize : (slots c bit).size = c.bits := by simp [slots]
  have hslots : ∑ slot ∈ range c.bits,
      coefficient c (projectionOf (· * ·) m) slot * (slots c bit).getD slot 0
      = ∑ slot ∈ range c.bits,
        coefficient c (projectionOf (· * ·) m) slot * bit (c.address slot) :=
    sum_congr rfl fun slot hslot => by
      rw [mem_range] at hslot
      simp [slots, Array.getD_eq_getD_getElem?, hslot]
  rw [pass_eq_flat, hsize, hslots, ← gatesAt, flat_projectionOf hc bit hm] at hpass
  have hbound : sumFrom
        (fun index bound => weights.getD index 0
          * (bit (c.address bound.slot) + bound.cell bit))
        (boundList c) 0
      + c.boundConstant weights
      = ∑ t : Fin (boundList c).length, weights.getD t 0 * differences c bit t := by
    rw [boundConstant_eq, sumFrom_eq_sum_fin, sumFrom_eq_sum_fin, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [differences, BoundBit.value, Nat.zero_add]
    ring
  simp only [binaryClaim]
  rw [hmasks]
  simp only [joinedGap, linearGap, leftGap, rightGap] at heq
  simp only [joined] at hvalue
  linear_combination heq - hpass + hvalue - hbound
    - (c.constant (Scale.of (· * ·) (projectionOf (· * ·) m)) (projectionOf (· * ·) m)
      + (binarySumcheck (· * ·) m).target
      - sumFrom
          (fun index bound => weights.getD index 0
            * (bit (c.address bound.slot) + bound.cell bit))
          (boundList c) 0) * h2

/-- **The sumcheck over the products, with an honest prover's messages.** Fix the committed
bits and masks. If the gates of the circuit hold of the bits, its bound bits agree with what they
are bound to, and the two triples of the masks after the rounds are triples of a product, then
for every point, challenges of the rounds, sacrifice challenge that is not zero, challenge that
joins, four challenges of the last block and weights of the bound bits:

* an honest prover's messages are read as an accepted exchange reads them (`BinaryRead`);
* the claim of the binary circuit (`binaryClaim`, with the constant that a pass of the verifier
  gives) holds of the committed message.

It is the mirror of `Gates.gates_of_binaryClaim`, and takes of the circuit what that lemma takes.
A sacrifice challenge of zero is refused by the verifier: completeness holds apart from it. -/
theorem claimHolds_honestBinary {setup : Setup} {c : Circuit} {bit mask : ℕ → F128}
    (gkrWords : ℕ) (hcircuit : setup.circuit = some c) (hc : WellFormed c)
    (hstop : c.stop ≤ 2 ^ setup.grid.logBits) (hgates : GatesHold c bit)
    (hbindings : BindingsHold c bit)
    (htriples : Bitz.TriplesHold (fun k => mask (gkrWords + k)) (1 + 2 * arity c.products))
    {point challenges : List F128} (hpoint : point.length = arity c.gates)
    (hchallenges : challenges.length = arity c.products) {tau : F128} (htau : tau ≠ 0)
    (join : F128) {batch : List F128} (hbatch : batch.length = 4) (weights : Array F128) :
    BinaryRead c.gates c.products
        (honestBinary c bit (fun k => mask (gkrWords + k)) point challenges tau join batch)
      ∧ ClaimHolds setup
        (binaryClaim (· * ·) c gkrWords
          (honestBinary c bit (fun k => mask (gkrWords + k)) point challenges tau join batch)
          (c.constant
            (Scale.of (· * ·) (projectionOf (· * ·)
              (honestBinary c bit (fun k => mask (gkrWords + k)) point challenges tau join batch)))
            (projectionOf (· * ·)
              (honestBinary c bit (fun k => mask (gkrWords + k)) point challenges tau join batch)))
          weights)
        bit mask := by
  have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
  generalize hmasks : (fun k => mask (gkrWords + k)) = masks at htriples
  have hrounds : (honestLayer c bit masks point challenges tau join).rounds.length
      = challenges.length := length_honestRounds _ _ _ _ _
  have hread : BinaryRead c.gates c.products
      (honestBinary c bit masks point challenges tau join batch) :=
    { point_length := hpoint
      rounds_length := by rw [honestBinary, hrounds, hchallenges]
      tau_ne_zero := htau
      batch_length := hbatch }
  refine ⟨hread, claimHolds_of_eq gkrWords hcircuit hc hstop hread ?_⟩
  rw [hmasks]
  have hlinear : linearAt c bit point
      = total (leftAt c bit) (rightAt c bit point) challenges.length :=
    linearAt_eq_total hc hgates (by rw [hpoint]; exact le_two_pow_arity c.gates)
      (by rw [hchallenges]; exact le_two_pow_arity c.products)
  have hchecks := checkValues_honestBinary c bit hlinear (by rw [hchallenges]; exact htriples)
    tau join batch
  have hdifferences : differences c bit = 0 := (bindingsHold_iff c bit).mp hbindings
  simp only [hchecks, hdifferences, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
  simp only [joinedGap, linearGap, leftGap, rightGap, honestBinary, honestLayer,
    length_honestRounds, map_challenge_honestRounds]
  linear_combination (linearAt c bit point + masks 0
    + join * (foldAll challenges (leftAt c bit) 0 + masks (1 + 2 * challenges.length))
    + join ^ 2 * (foldAll challenges (rightAt c bit point) 0
      + masks (1 + 2 * challenges.length + 1))) * h2

/-! ## The batch -/

/-- **The batch of two claims that hold holds**, for every scalar: the mirror of
`Packing.claims_of_batch`. -/
theorem claimHolds_batch {setup : Setup} {arithmetic : Bitz.SumClaim} {binary : Claim}
    {bit mask : ℕ → F128} (harithmetic : ClaimHolds setup (Claim.ofArithmetic arithmetic) bit mask)
    (hbinary : ClaimHolds setup binary bit mask) (beta : F128) :
    ClaimHolds setup (batch (· * ·) beta arithmetic binary) bit mask := by
  rw [claimHolds_iff_gap] at harithmetic hbinary ⊢
  rw [claimGap_batch, harithmetic, hbinary, mul_zero, add_zero]

end PQZcash.Hinoki.Complete.RingSwitch
