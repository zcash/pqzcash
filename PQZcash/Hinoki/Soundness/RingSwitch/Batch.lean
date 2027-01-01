module

public import Mathlib.Algebra.CharP.Two
public import PQZcash.Hinoki.Soundness.RingSwitch.Table

@[expose] public section

/-!
# The batch of the two claims

The first part of the sixth stage of Hinoki's verifier ends with a batch
(`batch` in `PQZcash/Hinoki/RingSwitch/Claim.lean`): a scalar `beta` joins the claim of the BitZ
reduction and the claim of the binary circuit into one, the first plus `beta` times the second.
This file proves the soundness of that step, for fixed committed bits and masks, in the form
that the reductions share (`PQZcash/Polynomial/Agreement.lean`).

A claim holds as `Gates.ClaimHolds` says: the witness bits with the weights that the claim gives
them, and the words of the masks with theirs, sum to the target. `claimGap` is what the two
sides differ by.

* The value of the batched claim's weights at a point is the value of the arithmetic claim's
  plus `beta` times the value of the binary claim's (`valueAt_batch`), so the same holds of the
  weight of every bit (`weightAt_batch`) and of the gap (`claimGap_batch`).
* **The batch** (`claims_of_batch`): if the batched claim holds, then *either* both claims hold,
  *or* `beta` is in `batchSet`, the scalars at which the two gaps cancel. The set is given by the
  two claims and the committed message, and has one element at most (`card_batchSet_le`).

That the scalar is sampled after the two claims are fixed, and the chance that it is in the set,
belong to the composition of the stages.
-/

namespace PQZcash.Hinoki.RingSwitch.Packing

open PQZcash.Fields
open PQZcash.Hinoki.RingSwitch.Gates
open Finset

/-! ## The value of a claim's weights -/

/-- The value of the terms of a claim, for the weights of the rows and of the columns at a point:
for each term, the value of its rows' weights times the value of its columns'. -/
def termsValue (terms : Array Bitz.SumTerm) (rows columns : Array F128) : F128 :=
  (terms.toList.map fun term =>
    dot (· * ·) rows term.rows * dot (· * ·) columns term.columns).sum

/-- The value of the weights of the binary circuit of a claim, which is zero for a claim or a
key without them. -/
def binaryValue (c : Option Circuit) (binary : Option Weights) (rows columns : Array F128)
    (linear : F128) : F128 :=
  match binary, c with
  | some weights, some c => weights.value (· * ·) c rows columns linear
  | _, _ => 0

/-- The sum that `Claim.valueFrom` folds over the terms, from a start. -/
theorem foldl_terms (terms : List Bitz.SumTerm) (rows columns : Array F128) (start : F128) :
    ((terms.map fun term => dot (· * ·) rows term.rows).zip terms).foldl
        (fun value (pair : F128 × Bitz.SumTerm) =>
          value + pair.1 * dot (· * ·) columns pair.2.columns) start
      = start + (terms.map fun term =>
          dot (· * ·) rows term.rows * dot (· * ·) columns term.columns).sum := by
  induction terms generalizing start with
  | nil => simp
  | cons term terms ih =>
    rw [List.map_cons, List.zip_cons_cons, List.foldl_cons, ih, List.map_cons, List.sum_cons]
    ring

/-- **The value of a claim's weights is that of its terms plus that of the weights of the binary
circuit.** -/
theorem value_eq (c : Option Circuit) (claim : Claim) (rows columns : Array F128) (linear : F128) :
    claim.value (· * ·) c rows columns linear
      = termsValue claim.terms rows columns + binaryValue c claim.binary rows columns linear := by
  have h := foldl_terms claim.terms.toList rows columns 0
  rw [zero_add] at h
  rw [Claim.value, Claim.valueFrom.eq_def, Claim.rowValues, ← Array.foldl_toList, Array.toList_zip,
    Array.toList_map, termsValue]
  exact congrArg (· + binaryValue c claim.binary rows columns linear) h

/-- The value of the terms of two lists of terms, one after the other. -/
theorem termsValue_append (first second : Array Bitz.SumTerm) (rows columns : Array F128) :
    termsValue (first ++ second) rows columns
      = termsValue first rows columns + termsValue second rows columns := by
  simp [termsValue]

/-- The value of terms whose weights of the columns are all times `beta`. -/
theorem termsValue_scale (terms : Array Bitz.SumTerm) (beta : F128) (rows columns : Array F128) :
    termsValue (terms.map fun term => { term with columns := term.columns.map (· * beta) }) rows
        columns
      = beta * termsValue terms rows columns := by
  rw [termsValue, termsValue, Array.toList_map, List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun term _ => ?_)
  simp only [Function.comp_apply]
  rw [dot_eq_wsum columns (term.columns.map (· * beta)), dot_eq_wsum columns term.columns]
  have hscaled : (fun i => (term.columns.map (· * beta)).getD i 0)
      = fun i => beta * term.columns.getD i 0 := by
    funext i
    rw [getD_map _ _ (zero_mul beta), mul_comm]
  rw [hscaled, wsum_smul]
  ring

/-- **The value of the batched claim's weights** is the value of the arithmetic claim's plus
`beta` times the value of the binary claim's, at every point. -/
theorem valueAt_batch (setup : Setup) (beta : F128) (arithmetic : Bitz.SumClaim) (binary : Claim)
    (rows columns : Array F128) :
    valueAt setup (batch (· * ·) beta arithmetic binary) rows columns
      = valueAt setup (Claim.ofArithmetic arithmetic) rows columns
        + beta * valueAt setup binary rows columns := by
  simp only [valueAt, value_eq]
  have hterms : (batch (· * ·) beta arithmetic binary).terms
      = arithmetic.terms
        ++ binary.terms.map fun term => { term with columns := term.columns.map (· * beta) } :=
    rfl
  have hbinary : (batch (· * ·) beta arithmetic binary).binary
      = binary.binary.map fun weights => { weights with scale := weights.scale * beta } := rfl
  rw [hterms, termsValue_append, termsValue_scale]
  -- The weights of the binary circuit ask the same of the circuit, and have one factor more.
  have hweights : binaryValue setup.circuit (batch (· * ·) beta arithmetic binary).binary rows
        columns
        ((((batch (· * ·) beta arithmetic binary).ask (setup.answers Circuit.answer) rows
          columns).map (·.value)).getD 0)
      = beta * binaryValue setup.circuit binary.binary rows columns
        (((binary.ask (setup.answers Circuit.answer) rows columns).map (·.value)).getD 0) := by
    rw [Claim.ask, Claim.ask, hbinary]
    cases binary.binary with
    | none => simp [binaryValue]
    | some weights =>
      cases setup.circuit with
      | none => simp [binaryValue]
      | some c =>
        simp only [binaryValue, Option.map_some, Option.getD_some, Weights.value]
        ring
  have hnone : binaryValue setup.circuit (Claim.ofArithmetic arithmetic).binary rows columns
      ((((Claim.ofArithmetic arithmetic).ask (setup.answers Circuit.answer) rows columns).map
        (·.value)).getD 0) = 0 := rfl
  have harithmetic : (Claim.ofArithmetic arithmetic).terms = arithmetic.terms := rfl
  rw [hweights, hnone, harithmetic]
  ring

/-- The weight that the batched claim gives a bit is the weight that the arithmetic claim gives
it plus `beta` times the weight that the binary claim gives it. -/
theorem weightAt_batch (setup : Setup) (beta : F128) (arithmetic : Bitz.SumClaim) (binary : Claim)
    (address : ℕ) :
    weightAt setup (batch (· * ·) beta arithmetic binary) address
      = weightAt setup (Claim.ofArithmetic arithmetic) address
        + beta * weightAt setup binary address :=
  valueAt_batch setup beta arithmetic binary _ _

/-! ## The gap of a claim -/

/-- **What the two sides of a claim differ by**, for the committed bits and masks: the sum of
the bits and of the words of the masks, each with its weight, plus the target. In characteristic
two it is zero exactly if the claim holds (`claimHolds_iff_gap`). -/
def claimGap (setup : Setup) (claim : Claim) (bit mask : ℕ → F128) : F128 :=
  total (weightAt setup claim) bit setup.grid.logBits + wsum claim.maskWeights mask + claim.target

/-- A claim holds exactly if its gap is zero. -/
theorem claimHolds_iff_gap (setup : Setup) (claim : Claim) (bit mask : ℕ → F128) :
    ClaimHolds setup claim bit mask ↔ claimGap setup claim bit mask = 0 := by
  rw [claimGap, CharTwo.add_eq_zero]
  rfl

/-- **The gap of the batched claim** is the gap of the arithmetic claim plus `beta` times the gap
of the binary claim. -/
theorem claimGap_batch (setup : Setup) (beta : F128) (arithmetic : Bitz.SumClaim) (binary : Claim)
    (bit mask : ℕ → F128) :
    claimGap setup (batch (· * ·) beta arithmetic binary) bit mask
      = claimGap setup (Claim.ofArithmetic arithmetic) bit mask
        + beta * claimGap setup binary bit mask := by
  have hbits : total (weightAt setup (batch (· * ·) beta arithmetic binary)) bit
        setup.grid.logBits
      = total (weightAt setup (Claim.ofArithmetic arithmetic)) bit setup.grid.logBits
        + beta * total (weightAt setup binary) bit setup.grid.logBits := by
    simp only [total]
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun address _ => by
      rw [weightAt_batch]
      ring
  -- The weights of the masks: the shorter list counts as zeros.
  have hmasks : wsum (batch (· * ·) beta arithmetic binary).maskWeights mask
      = wsum arithmetic.maskWeights mask + beta * wsum binary.maskWeights mask := by
    have hentry : ∀ k ∈ range (max arithmetic.maskWeights.size binary.maskWeights.size),
        (batch (· * ·) beta arithmetic binary).maskWeights.getD k 0 * mask k
          = arithmetic.maskWeights.getD k 0 * mask k
            + beta * (binary.maskWeights.getD k 0 * mask k) := by
      intro k hk
      rw [getD_of_lt _ (by simpa [batch] using mem_range.mp hk)]
      simp only [batch, Array.getElem_map, Array.getElem_range]
      ring
    rw [wsum, show (batch (· * ·) beta arithmetic binary).maskWeights.size
        = max arithmetic.maskWeights.size binary.maskWeights.size by simp [batch],
      sum_congr rfl hentry, sum_add_distrib, ← mul_sum,
      sum_getD_eq_wsum _ _ (le_max_left _ _), sum_getD_eq_wsum _ _ (le_max_right _ _)]
  have htarget : (batch (· * ·) beta arithmetic binary).target
      = arithmetic.target + beta * binary.target := rfl
  have harithmetic : (Claim.ofArithmetic arithmetic).maskWeights = arithmetic.maskWeights := rfl
  have hfirst : (Claim.ofArithmetic arithmetic).target = arithmetic.target := rfl
  rw [claimGap, claimGap, claimGap, hbits, hmasks, htarget, harithmetic, hfirst]
  ring

/-! ## The batch -/

/-- **The scalars at which a batch of two claims holds although one of them does not**: the gaps
of the two claims are not both zero, and the first plus the scalar times the second is. The set
is given by the two claims and the committed bits and masks. -/
noncomputable def batchSet (setup : Setup) (arithmetic : Bitz.SumClaim) (binary : Claim)
    (bit mask : ℕ → F128) : Finset F128 :=
  {beta | ¬(claimGap setup (Claim.ofArithmetic arithmetic) bit mask = 0
        ∧ claimGap setup binary bit mask = 0)
      ∧ claimGap setup (Claim.ofArithmetic arithmetic) bit mask
        + beta * claimGap setup binary bit mask = 0}

/-- **A wrong pair of claims passes the batch at one scalar at most.** -/
theorem card_batchSet_le (setup : Setup) (arithmetic : Bitz.SumClaim) (binary : Claim)
    (bit mask : ℕ → F128) : #(batchSet setup arithmetic binary bit mask) ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  rw [batchSet, mem_filter] at hx hy
  obtain ⟨-, hnot, hx⟩ := hx
  obtain ⟨-, -, hy⟩ := hy
  -- The gap of the second claim is not zero, or that of the first would be zero too.
  have hsecond : claimGap setup binary bit mask ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero, add_zero] at hx
    exact hnot ⟨hx, hzero⟩
  refine mul_right_cancel₀ hsecond ?_
  rw [← CharTwo.add_eq_zero.mp hx, ← CharTwo.add_eq_zero.mp hy]

/-- **The batch.** Fix the committed bits and masks. If the batch of the arithmetic claim and the
binary claim holds of them, then *either* both claims hold, *or* the scalar of the batch is in
`batchSet`, which has one element at most (`card_batchSet_le`). -/
theorem claims_of_batch {setup : Setup} {beta : F128} {arithmetic : Bitz.SumClaim}
    {binary : Claim} {bit mask : ℕ → F128}
    (h : ClaimHolds setup (batch (· * ·) beta arithmetic binary) bit mask) :
    (ClaimHolds setup (Claim.ofArithmetic arithmetic) bit mask ∧ ClaimHolds setup binary bit mask)
      ∨ beta ∈ batchSet setup arithmetic binary bit mask := by
  rw [claimHolds_iff_gap, claimGap_batch] at h
  by_cases hboth : claimGap setup (Claim.ofArithmetic arithmetic) bit mask = 0
      ∧ claimGap setup binary bit mask = 0
  · exact Or.inl
      ⟨(claimHolds_iff_gap _ _ _ _).mpr hboth.1, (claimHolds_iff_gap _ _ _ _).mpr hboth.2⟩
  · refine Or.inr ?_
    rw [batchSet, mem_filter]
    exact ⟨mem_univ _, hboth, h⟩

end PQZcash.Hinoki.RingSwitch.Packing
