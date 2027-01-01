module

public import Mathlib.Tactic.LinearCombination
public import PQZcash.Hinoki.Beep.Basis
public import PQZcash.Hinoki.Soundness.RingSwitch.Bits
public import PQZcash.Hinoki.Soundness.RingSwitch.Sumcheck

@[expose] public section

/-!
# The trace packing

The second part of the sixth stage of Hinoki's verifier ends with the trace packing (`pack` in
`PQZcash/Hinoki/RingSwitch/Claim.lean`). It turns what the opening's sumcheck ended with, a
claim about the value at a point of the multilinear extension of the witness's bits, into the
packed claim: one sum of the words of the committed message with weights, which BEEP opens. This
file proves that the trace packing is sound, for a fixed committed message, in the form that the
reductions share (`PQZcash/Polynomial/Agreement.lean`).

## The message

The committed message is a list of words of the field of 128 bits (`wordOf`). The first
`witnessWords` of them hold the witness: bit `address` of the witness grid is bit
`address % 128` of word `address / 128`, and the bits after those words are zero (`bitsOf`). The
words after them are the masks (`masksOf`): those of the claim that went into the opening's
sumcheck, two for each of its rounds, 128 seeds, and two blinds. `PackedHolds` says that the
packed claim holds of the message: the sum of the weights times the words is the target.

## What the trace packing checks

What the opening's sumcheck ends with (`TerminalHolds`) is one equation in the field. Its side
with the witness sums the bits of the witness, and the weight of a bit is the weight of its word
times the weight of its place in the word. A bit of a word is the trace of the word times an
element of the dual basis (`trace_dual_mul`). So bit `t` of the equation says that the trace of
a sum of the committed words, with weights that the verifier knows, is bit `t` of the claim
after the rounds.

* **The 128 values.** Value `t` is that sum for bit `t`, plus the element of trace one if bit
  `t` of the claim is set, plus `s * s + s` for seed `t`, which has the trace zero and hides the
  sum. The verifier checks that each value has the trace zero. If value `t` is what it should be
  (`laneGap` is zero), then bit `t` of the equation holds (`trace_laneGap`).
* **The batch weights.** The 128 claims that a value is what it should be are batched into one,
  each with the square of its weight. With squares, the seeds' part is the square of one sum:
  that of the seeds with the weights.
* **The blinded combination.** The prover sends that sum plus the first blind (`blindGap` is
  zero). The verifier squares what it was sent, and the second blind is to be the square of the
  first (`squareGap`).
* **The last scalar.** It batches the claim about the blinded combination with the batched
  claim about the values, so that the packed claim is one sum.

`packedHolds_iff_gap`: the packed claim holds of the message exactly if `packedGap` is zero. It
is the gaps of the 128 values with the squares of the batch weights, plus the gap of the two
blinds, plus the gap of the blinded combination, squared and times the last scalar.

## The sets

The last scalar is sampled after the blinded combination. Its set (`scalarSet`) has the scalars
for which the packed claim holds although the gap of the blinded combination is not zero.

The 128 batch weights are sampled together, after the values. Weight `t` has a set for the
weights before it (`weightSet`): the weights for which the gaps cancel, if bit `t` is the last
whose gap is not zero. The set does not depend on weight `t` or on those after it.

Each of the 129 sets has one element at most (`card_scalarSet_le`, `card_weightSet_le`).

## What is proved, and what is not

`terminal_of_packed`: if the packed claim holds of the message, then *either* what the opening's
sumcheck ended with holds of the bits and the masks of the message, *or* a batch weight or the
last scalar is in its set (`TraceHit`).

It is proved for a basis that is dual to `1, X, …, X ^ 127` under the trace (`IsDual`). That the
basis which the verifier computes (`dualBasis`) is dual is proved in
`PQZcash/Hinoki/Soundness/RingSwitch/Dual.lean`. It is proved for a point of
seven coordinates at least and a witness of no more words than the other coordinates address,
which hold for the stage of a key. That the weights are sampled independently of each other,
and the chance that a challenge is in its set, belong to the composition of the stages.
-/

namespace PQZcash.Hinoki.RingSwitch.Packing

open PQZcash.Fields
open PQZcash.Hinoki.RingSwitch.Gates
open Finset

/-! ## The committed message -/

/-- Word `k` of a message, and zero after its end. -/
def wordOf (message : List F128) (k : ℕ) : F128 := message.getD k 0

/-- **The bits of the witness in the words of a message.** Bit `address` of the witness grid is
bit `address % 128` of word `address / 128`, for the words that hold the witness, and zero after
them. -/
def bitsOf (witnessWords : ℕ) (word : ℕ → F128) (address : ℕ) : F128 :=
  if address / 128 < witnessWords then bitAt (word (address / 128)) (address % 128) else 0

/-- **The masks in the words of a message**: the words after those that hold the witness. -/
def masksOf (witnessWords : ℕ) (word : ℕ → F128) (k : ℕ) : F128 := word (witnessWords + k)

/-- **The packed claim holds of a message**: the sum of the weights times the words of the
message is the target. It is the claim that BEEP opens. -/
def PackedHolds (weights : Array F128) (target : F128) (message : List F128) : Prop :=
  Beep.dot (· * ·) weights.toList message = target

/-- The sum of the products of two lists, as a sum over a range. -/
theorem sum_zipWith (weights message : List F128) :
    (List.zipWith (· * ·) weights message).sum
      = ∑ k ∈ range weights.length, weights.getD k 0 * message.getD k 0 := by
  induction weights generalizing message with
  | nil => simp
  | cons w weights ih =>
    cases message with
    | nil => simp
    | cons x message =>
      rw [List.zipWith_cons_cons, List.sum_cons, ih, List.length_cons, sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact add_comm _ _

/-- **The sum that BEEP opens** is the sum of the words of the message with the weights. -/
theorem beepDot_eq_wsum (weights : Array F128) (message : List F128) :
    Beep.dot (· * ·) weights.toList message = wsum weights (wordOf message) := by
  rw [Beep.dot, sum_zipWith, wsum, Array.length_toList]
  exact sum_congr rfl fun k _ => by rw [getD_toList, wordOf]

/-! ## Sums over the bits of a word -/

/-- The sum of the coefficients at the set bits of a word. -/
def bitSum (c : ℕ → F128) (w : F128) : F128 := ∑ t ∈ range 128, bitAt w t * c t

/-- The sum over the bits of a sum of words is the sum of those of the words. -/
theorem bitSum_sum {ι : Type} (c : ℕ → F128) (s : Finset ι) (f : ι → F128) :
    bitSum c (∑ k ∈ s, f k) = ∑ k ∈ s, bitSum c (f k) := by
  unfold bitSum
  rw [sum_comm]
  exact sum_congr rfl fun t _ => by rw [bitAt_sum, sum_mul]

/-- The sum over the bits of a word times 0 or 1 is that of the word times it. -/
theorem bitSum_bit_mul (c : ℕ → F128) {b : F128} (hb : b = 0 ∨ b = 1) (w : F128) :
    bitSum c (b * w) = b * bitSum c w := by
  unfold bitSum
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by rw [bitAt_bit_mul hb, mul_assoc]

/-- **The sum over the bits of a product**, from the sums for the multiples of the second factor
by the basis elements: the first factor is the sum of the basis elements at its set bits. -/
theorem sum_bitAt_mul_bitSum (c : ℕ → F128) (x y : F128) :
    ∑ k ∈ range 128, bitAt x k * bitSum c (fieldOfNat (2 ^ k) * y) = bitSum c (x * y) := by
  have hproduct : x * y = ∑ k ∈ range 128, bitAt x k * (fieldOfNat (2 ^ k) * y) := by
    conv_lhs => rw [eq_sum_bits x, sum_mul]
    exact sum_congr rfl fun k _ => mul_assoc _ _ _
  rw [hproduct, bitSum_sum]
  exact sum_congr rfl fun k _ => (bitSum_bit_mul c (bitAt_eq_zero_or x k) _).symm

/-- The square of a sum is the sum of the squares, in characteristic two. -/
theorem sum_mul_self (f : ℕ → F128) (n : ℕ) :
    (∑ t ∈ range n, f t) * (∑ t ∈ range n, f t) = ∑ t ∈ range n, f t * f t := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, sum_range_succ, CharTwo.add_mul_self, ih]

/-- A fold over the pairs of two lists that adds a term for each pair is the sum of the
terms. -/
theorem list_foldl_zip (g : F128 → F128 → F128) (xs ys : List F128) (init : F128) :
    (xs.zip ys).foldl (fun sum p => sum + g p.1 p.2) init
      = init + ∑ j ∈ range (min xs.length ys.length), g (xs.getD j 0) (ys.getD j 0) := by
  induction xs generalizing ys init with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      rw [List.zip_cons_cons, List.foldl_cons, ih, List.length_cons, List.length_cons,
        Nat.succ_min_succ, sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring

/-- A fold over the pairs of two arrays that adds a term for each pair is the sum of the
terms. -/
theorem foldl_zip (g : F128 → F128 → F128) (left right : Array F128) :
    (left.zip right).foldl (fun sum p => sum + g p.1 p.2) 0
      = ∑ j ∈ range (min left.size right.size), g (left.getD j 0) (right.getD j 0) := by
  rw [← Array.foldl_toList, Array.toList_zip, list_foldl_zip, zero_add, Array.length_toList,
    Array.length_toList]
  exact sum_congr rfl fun j _ => by rw [getD_toList, getD_toList]

/-! ## The parts of the packed claim -/

/-- The squares of the batch weights, as `pack` has them. -/
def gammaOf (delta : List F128) : Array F128 := delta.toArray.map fun d => d * d

/-- **The weight of bit `j` of a word**: the weight that the first seven coordinates of the point
give the bit's place in the word, times the value of the claim's weights at the point. -/
def laneWeight (terminal : Terminal) (j : ℕ) : F128 :=
  eqAt (terminal.point.take 7) j * terminal.weight

/-- **The weight of word `i`**: the weight that the point's coordinates after the first seven
give the word's place. -/
def wordWeight (terminal : Terminal) (i : ℕ) : F128 := eqAt (terminal.point.drop 7) i

/-- The map that gives a word of the witness its weight in the packed claim, as `pack` has
it. -/
def packedMap (dual : Array F128) (terminal : Terminal) (delta : List F128) : BitLinear :=
  BitLinear.new <| (Array.range 128).map fun lane =>
    (((Bitz.eqTable (· * ·) (terminal.point.take 7)).map (· * terminal.weight)).zip dual).foldl
      (fun sum (weight, d) =>
        sum + d * ((BitLinear.new (gammaOf delta)).at (fieldOfNat (2 ^ lane) * weight))) 0

/-- The weights of the packed claim, in their four parts. -/
theorem weights_pack (dual : Array F128) (witnessWords : ℕ) (terminal : Terminal)
    (maskWeights : Array F128) (m : TraceMessages) :
    (pack (· * ·) dual witnessWords terminal maskWeights m).weights
      = ((Bitz.eqTable (· * ·) (terminal.point.drop 7)).extract 0 witnessWords).map
            (packedMap dual terminal m.delta).at
          ++ (sumcheckWeights maskWeights terminal.point).map
            (· * dot (· * ·) dual (gammaOf m.delta))
          ++ (m.delta.toArray.zip (gammaOf m.delta)).map (fun (d, g) => g + m.eta * d)
          ++ #[m.eta, 1] :=
  rfl

/-- The target of the packed claim. -/
theorem target_pack (dual : Array F128) (witnessWords : ℕ) (terminal : Terminal)
    (maskWeights : Array F128) (m : TraceMessages) :
    (pack (· * ·) dual witnessWords terminal maskWeights m).target
      = dot (· * ·) (gammaOf m.delta) m.values.toArray
        + rho * (BitLinear.new (gammaOf m.delta)).at terminal.target
        + m.blinded * m.blinded + m.eta * m.blinded :=
  rfl

/-- There is a square for each batch weight. -/
theorem size_gammaOf (delta : List F128) : (gammaOf delta).size = delta.length := by
  rw [gammaOf, Array.size_map, List.size_toArray]

/-- The squares of the batch weights. -/
theorem getD_gammaOf (delta : List F128) (t : ℕ) :
    (gammaOf delta).getD t 0 = delta.getD t 0 * delta.getD t 0 := by
  rw [gammaOf, getD_map _ (fun d => d * d) (mul_zero 0), getD_toArray]

/-- **The map that batches the 128 bits of a word**: the sum of the squares of the batch weights
at the set bits of the word. -/
theorem at_gammaOf {delta : List F128} (hdelta : delta.length = 128) (w : F128) :
    (BitLinear.new (gammaOf delta)).at w
      = bitSum (fun t => delta.getD t 0 * delta.getD t 0) w := by
  rw [at_new (by rw [size_gammaOf, hdelta]), bitSum]
  exact sum_congr rfl fun t _ => by rw [getD_gammaOf]

/-- An entry of the first words of a table. -/
theorem getD_extract (table : Array F128) {stop i : ℕ} (hi : i < stop) :
    (table.extract 0 stop).getD i 0 = table.getD i 0 := by
  by_cases h : i < table.size
  · rw [getD_of_lt _ (by rw [Array.size_extract]; omega), getD_of_lt _ h, Array.getElem_extract]
    simp
  · rw [getD_of_le _ (by rw [Array.size_extract]; omega), getD_of_le _ (Nat.not_lt.mp h)]

/-- **The weight of a word of the witness in the packed claim.** For each bit `j` of the word,
the element `j` of the dual basis is times the batch of the 128 bits of the weight that the
point gives the bit: the weight of the word times the weight of the bit. -/
theorem at_packedMap {dual : Array F128} (hdual : dual.size = 128) {terminal : Terminal}
    (hpoint : 7 ≤ terminal.point.length) {delta : List F128} (hdelta : delta.length = 128)
    (w : F128) :
    (packedMap dual terminal delta).at w
      = ∑ j ∈ range 128, dual.getD j 0
        * bitSum (fun t => delta.getD t 0 * delta.getD t 0) (w * laneWeight terminal j) := by
  have hsize : ((Bitz.eqTable (· * ·) (terminal.point.take 7)).map
      (· * terminal.weight)).size = 128 := by
    rw [Array.size_map, size_eqTable, List.length_take, Nat.min_eq_left hpoint]
    rfl
  have hlane : ∀ j, ((Bitz.eqTable (· * ·) (terminal.point.take 7)).map
      (· * terminal.weight)).getD j 0 = laneWeight terminal j := fun j => by
    rw [getD_map _ (· * terminal.weight) (zero_mul _), getD_eqTable, laneWeight]
  have hfold : ∀ lane, (((Bitz.eqTable (· * ·) (terminal.point.take 7)).map
        (· * terminal.weight)).zip dual).foldl
        (fun sum (weight, d) =>
          sum + d * ((BitLinear.new (gammaOf delta)).at (fieldOfNat (2 ^ lane) * weight))) 0
      = ∑ j ∈ range 128, dual.getD j 0
        * bitSum (fun t => delta.getD t 0 * delta.getD t 0)
          (fieldOfNat (2 ^ lane) * laneWeight terminal j) := by
    intro lane
    refine (foldl_zip (fun weight d =>
      d * ((BitLinear.new (gammaOf delta)).at (fieldOfNat (2 ^ lane) * weight))) _ _).trans ?_
    rw [hsize, hdual, Nat.min_self]
    exact sum_congr rfl fun j _ => by rw [hlane, at_gammaOf hdelta]
  have hcoefficient : ∀ lane ∈ range 128,
      bitAt w lane * ((Array.range 128).map fun lane =>
          (((Bitz.eqTable (· * ·) (terminal.point.take 7)).map (· * terminal.weight)).zip
            dual).foldl (fun sum (weight, d) =>
              sum + d * ((BitLinear.new (gammaOf delta)).at (fieldOfNat (2 ^ lane) * weight)))
            0).getD lane 0
        = ∑ j ∈ range 128, dual.getD j 0
          * (bitAt w lane * bitSum (fun t => delta.getD t 0 * delta.getD t 0)
            (fieldOfNat (2 ^ lane) * laneWeight terminal j)) := by
    intro lane hlane'
    rw [getD_of_lt _ (by simpa using hlane'), Array.getElem_map, Array.getElem_range, hfold,
      mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [packedMap, at_new (by rw [Array.size_map, Array.size_range]), sum_congr rfl hcoefficient,
    sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, sum_bitAt_mul_bitSum]

/-- The first word of the trace packing's masks: after the witness and the masks of the
opening's sumcheck. -/
def traceWord (witnessWords : ℕ) (terminal : Terminal) (maskWeights : Array F128) : ℕ :=
  witnessWords + (sumcheckWeights maskWeights terminal.point).size

/-- The words of the masks of the opening's sumcheck with their weights: what
`TerminalHolds` adds to the value of the bits. -/
def maskValue (witnessWords : ℕ) (terminal : Terminal) (maskWeights : Array F128)
    (word : ℕ → F128) : F128 :=
  wsum (sumcheckWeights maskWeights terminal.point) (masksOf witnessWords word)

/-- **The words of a message with the weights of the packed claim**, in the four parts of the
weights: the words of the witness, the masks of the opening's sumcheck, the 128 seeds, and the
two blinds. -/
theorem wsum_pack {dual : Array F128} (hdual : dual.size = 128) {witnessWords : ℕ}
    {terminal : Terminal} (hpoint : 7 ≤ terminal.point.length)
    (hwords : witnessWords ≤ 2 ^ (terminal.point.length - 7)) (maskWeights : Array F128)
    {m : TraceMessages} (hm : TraceRead m) (word : ℕ → F128) :
    wsum (pack (· * ·) dual witnessWords terminal maskWeights m).weights word
      = ∑ i ∈ range witnessWords,
            (∑ j ∈ range 128, dual.getD j 0
              * bitSum (fun t => m.delta.getD t 0 * m.delta.getD t 0)
                (wordWeight terminal i * laneWeight terminal j)) * word i
          + (∑ t ∈ range 128, dual.getD t 0 * (m.delta.getD t 0 * m.delta.getD t 0))
            * maskValue witnessWords terminal maskWeights word
          + ∑ t ∈ range 128, (m.delta.getD t 0 * m.delta.getD t 0 + m.eta * m.delta.getD t 0)
            * word (traceWord witnessWords terminal maskWeights + t)
          + (m.eta * word (traceWord witnessWords terminal maskWeights + 128)
            + word (traceWord witnessWords terminal maskWeights + 129)) := by
  have hsize : (((Bitz.eqTable (· * ·) (terminal.point.drop 7)).extract 0 witnessWords).map
      (packedMap dual terminal m.delta).at).size = witnessWords := by
    rw [Array.size_map, Array.size_extract, size_eqTable, List.length_drop]
    omega
  have hfirst : wsum (((Bitz.eqTable (· * ·) (terminal.point.drop 7)).extract 0
        witnessWords).map (packedMap dual terminal m.delta).at) word
      = ∑ i ∈ range witnessWords,
        (∑ j ∈ range 128, dual.getD j 0
          * bitSum (fun t => m.delta.getD t 0 * m.delta.getD t 0)
            (wordWeight terminal i * laneWeight terminal j)) * word i := by
    rw [wsum, hsize]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    rw [getD_of_lt _ (by rw [hsize]; exact hi), Array.getElem_map, ← getD_of_lt,
      getD_extract _ hi, getD_eqTable, at_packedMap hdual hpoint hm.delta_length]
    rfl
  have hsecond : ∀ f : ℕ → F128,
      wsum ((sumcheckWeights maskWeights terminal.point).map
          (· * dot (· * ·) dual (gammaOf m.delta))) f
        = (∑ t ∈ range 128, dual.getD t 0 * (m.delta.getD t 0 * m.delta.getD t 0))
          * wsum (sumcheckWeights maskWeights terminal.point) f := by
    intro f
    rw [wsum_map_mul, dot_eq_wsum, wsum, hdual]
    exact congrArg (· * _) (sum_congr rfl fun t _ => by rw [getD_gammaOf])
  have hsize3 : ((m.delta.toArray.zip (gammaOf m.delta)).map
      fun (d, g) => g + m.eta * d).size = 128 := by
    rw [Array.size_map, Array.size_zip, size_gammaOf, List.size_toArray, hm.delta_length]
    rfl
  have hthird : ∀ f : ℕ → F128,
      wsum ((m.delta.toArray.zip (gammaOf m.delta)).map fun (d, g) => g + m.eta * d) f
        = ∑ t ∈ range 128,
          (m.delta.getD t 0 * m.delta.getD t 0 + m.eta * m.delta.getD t 0) * f t := by
    intro f
    rw [wsum, hsize3]
    refine sum_congr rfl fun t ht => ?_
    have ht := mem_range.mp ht
    have hentry : ((m.delta.toArray.zip (gammaOf m.delta)).map
          fun (d, g) => g + m.eta * d).getD t 0
        = m.delta.getD t 0 * m.delta.getD t 0 + m.eta * m.delta.getD t 0 := by
      rw [getD_of_lt _ (by rw [hsize3]; exact ht), Array.getElem_map, Array.getElem_zip]
      have hd : m.delta.toArray[t]'(by simpa [hm.delta_length] using ht) = m.delta.getD t 0 := by
        rw [← getD_toArray, getD_of_lt]
      have hg : (gammaOf m.delta)[t]'(by rw [size_gammaOf, hm.delta_length]; exact ht)
          = m.delta.getD t 0 * m.delta.getD t 0 := by
        rw [← getD_gammaOf, getD_of_lt]
      rw [hd, hg]
    rw [hentry]
  have hlast : ∀ f : ℕ → F128, wsum #[m.eta, 1] f = m.eta * f 0 + f 1 := by
    intro f
    simp [wsum, sum_range_succ]
  rw [weights_pack, wsum_append, wsum_append, wsum_append, hfirst, hsecond, hthird, hlast,
    Array.size_append, Array.size_append, Array.size_append, hsize, hsize3, Array.size_map]
  rfl

/-- The target of the packed claim, as sums over the 128 bits. -/
theorem target_pack_eq (dual : Array F128) (witnessWords : ℕ) (terminal : Terminal)
    (maskWeights : Array F128) {m : TraceMessages} (hm : TraceRead m) :
    (pack (· * ·) dual witnessWords terminal maskWeights m).target
      = ∑ t ∈ range 128, m.delta.getD t 0 * m.delta.getD t 0 * m.values.getD t 0
        + rho * bitSum (fun t => m.delta.getD t 0 * m.delta.getD t 0) terminal.target
        + m.blinded * m.blinded + m.eta * m.blinded := by
  rw [target_pack, dot_eq_wsum, wsum, size_gammaOf, hm.delta_length, at_gammaOf hm.delta_length]
  have hvalues : ∀ t ∈ range 128,
      (gammaOf m.delta).getD t 0 * m.values.toArray.getD t 0
        = m.delta.getD t 0 * m.delta.getD t 0 * m.values.getD t 0 :=
    fun t _ => by rw [getD_gammaOf, getD_toArray]
  rw [sum_congr rfl hvalues]

/-! ## The gaps -/

/-- **The gap of bit `t` of what the opening's sumcheck ends with**, for the committed words and
the values that the prover sent. It is zero if value `t` is what an honest prover sends: the
words of the witness and the value of the masks with the weights that give bit `t` of the value
of the bits and of the masks, the element of trace one if bit `t` of the claim after the rounds
is set, and the seed's mask, which has trace zero. -/
def laneGap (dual : Array F128) (witnessWords : ℕ) (terminal : Terminal)
    (maskWeights : Array F128) (values : List F128) (word : ℕ → F128) (t : ℕ) : F128 :=
  values.getD t 0
    + (word (traceWord witnessWords terminal maskWeights + t)
        * word (traceWord witnessWords terminal maskWeights + t)
      + word (traceWord witnessWords terminal maskWeights + t))
    + ∑ i ∈ range witnessWords, ∑ j ∈ range 128,
        bitAt (wordWeight terminal i * laneWeight terminal j) t * (dual.getD j 0 * word i)
    + dual.getD t 0 * maskValue witnessWords terminal maskWeights word
    + bitAt terminal.target t * rho

/-- **The gap of the blinded combination**: zero if what the prover sent is the 128 seeds with
the batch weights, plus the first blind. -/
def blindGap (witnessWords : ℕ) (terminal : Terminal) (maskWeights : Array F128)
    (delta : List F128) (blinded : F128) (word : ℕ → F128) : F128 :=
  ∑ t ∈ range 128, delta.getD t 0 * word (traceWord witnessWords terminal maskWeights + t)
    + word (traceWord witnessWords terminal maskWeights + 128) + blinded

/-- **The gap of the two blinds**: zero if the second blind is the square of the first. -/
def squareGap (witnessWords : ℕ) (terminal : Terminal) (maskWeights : Array F128)
    (word : ℕ → F128) : F128 :=
  word (traceWord witnessWords terminal maskWeights + 129)
    + word (traceWord witnessWords terminal maskWeights + 128)
      * word (traceWord witnessWords terminal maskWeights + 128)

/-- **The gap of the packed claim**: the gaps of the 128 bits with the squares of the batch
weights, the gap of the two blinds, and the gap of the blinded combination, squared and times
the last scalar. -/
def packedGap (dual : Array F128) (witnessWords : ℕ) (terminal : Terminal)
    (maskWeights : Array F128) (values delta : List F128) (blinded eta : F128)
    (word : ℕ → F128) : F128 :=
  ∑ t ∈ range 128, delta.getD t 0 * delta.getD t 0
        * laneGap dual witnessWords terminal maskWeights values word t
    + squareGap witnessWords terminal maskWeights word
    + blindGap witnessWords terminal maskWeights delta blinded word
      * blindGap witnessWords terminal maskWeights delta blinded word
    + eta * blindGap witnessWords terminal maskWeights delta blinded word

/-- The sum of the two sides of the packed claim is the gap, as an identity of sums. -/
theorem gap_identity (n : ℕ) (δ d s v τ P : ℕ → F128) (μ η b b2 A : F128) :
    ∑ t ∈ range n, δ t * δ t * (v t + (s t * s t + s t) + P t + d t * μ + τ t * rho)
        + (b2 + b * b)
        + (∑ t ∈ range n, δ t * s t + b + A) * (∑ t ∈ range n, δ t * s t + b + A)
        + η * (∑ t ∈ range n, δ t * s t + b + A)
      = ∑ t ∈ range n, δ t * δ t * P t + (∑ t ∈ range n, d t * (δ t * δ t)) * μ
          + ∑ t ∈ range n, (δ t * δ t + η * δ t) * s t + (η * b + b2)
        + (∑ t ∈ range n, δ t * δ t * v t + rho * ∑ t ∈ range n, τ t * (δ t * δ t) + A * A
          + η * A) := by
  have hsquare : ∑ t ∈ range n, δ t * δ t * (s t * s t)
      = (∑ t ∈ range n, δ t * s t) * (∑ t ∈ range n, δ t * s t) := by
    rw [sum_mul_self]
    exact sum_congr rfl fun t _ => by ring
  have hlanes :
      ∑ t ∈ range n, δ t * δ t * (v t + (s t * s t + s t) + P t + d t * μ + τ t * rho)
        = ∑ t ∈ range n, δ t * δ t * v t + ∑ t ∈ range n, δ t * δ t * (s t * s t)
          + ∑ t ∈ range n, δ t * δ t * s t + ∑ t ∈ range n, δ t * δ t * P t
          + (∑ t ∈ range n, d t * (δ t * δ t)) * μ
          + rho * ∑ t ∈ range n, τ t * (δ t * δ t) := by
    rw [sum_mul, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by ring
  have hseeds : ∑ t ∈ range n, (δ t * δ t + η * δ t) * s t
      = ∑ t ∈ range n, δ t * δ t * s t + η * ∑ t ∈ range n, δ t * s t := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by ring
  have htwo : (2 : F128) = 0 := CharTwo.two_eq_zero
  rw [hlanes, hseeds, hsquare]
  linear_combination
    ((∑ t ∈ range n, δ t * s t) * (∑ t ∈ range n, δ t * s t) + b * b
      + (∑ t ∈ range n, δ t * s t) * b + (∑ t ∈ range n, δ t * s t) * A + b * A) * htwo

/-- The words of the witness with their weights in the packed claim, as a sum over the 128
bits. -/
theorem sum_packed (γ d e ℓ word : ℕ → F128) (witnessWords : ℕ) :
    ∑ i ∈ range witnessWords, (∑ j ∈ range 128, d j * bitSum γ (e i * ℓ j)) * word i
      = ∑ t ∈ range 128, γ t
        * ∑ i ∈ range witnessWords, ∑ j ∈ range 128, bitAt (e i * ℓ j) t * (d j * word i) := by
  have hleft : ∀ i ∈ range witnessWords,
      (∑ j ∈ range 128, d j * bitSum γ (e i * ℓ j)) * word i
        = ∑ t ∈ range 128, ∑ j ∈ range 128, γ t * (bitAt (e i * ℓ j) t * (d j * word i)) := by
    intro i _
    rw [sum_mul, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [bitSum, mul_sum, sum_mul]
    exact sum_congr rfl fun t _ => by ring
  rw [sum_congr rfl hleft, sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]

/-- **The gap of the packed claim is the sum of its two sides**: what the words of the message
give with the weights, and the target. -/
theorem packedGap_eq {dual : Array F128} (hdual : dual.size = 128) {witnessWords : ℕ}
    {terminal : Terminal} (hpoint : 7 ≤ terminal.point.length)
    (hwords : witnessWords ≤ 2 ^ (terminal.point.length - 7)) (maskWeights : Array F128)
    {m : TraceMessages} (hm : TraceRead m) (word : ℕ → F128) :
    packedGap dual witnessWords terminal maskWeights m.values m.delta m.blinded m.eta word
      = wsum (pack (· * ·) dual witnessWords terminal maskWeights m).weights word
        + (pack (· * ·) dual witnessWords terminal maskWeights m).target := by
  rw [wsum_pack hdual hpoint hwords maskWeights hm, target_pack_eq _ _ _ _ hm,
    sum_packed (fun t => m.delta.getD t 0 * m.delta.getD t 0) (fun j => dual.getD j 0)
      (wordWeight terminal) (laneWeight terminal) word witnessWords]
  exact gap_identity 128 (fun t => m.delta.getD t 0) (fun t => dual.getD t 0)
    (fun t => word (traceWord witnessWords terminal maskWeights + t)) (fun t => m.values.getD t 0)
    (fun t => bitAt terminal.target t)
    (fun t => ∑ i ∈ range witnessWords, ∑ j ∈ range 128,
      bitAt (wordWeight terminal i * laneWeight terminal j) t * (dual.getD j 0 * word i))
    (maskValue witnessWords terminal maskWeights word) m.eta
    (word (traceWord witnessWords terminal maskWeights + 128))
    (word (traceWord witnessWords terminal maskWeights + 129)) m.blinded

/-- **The packed claim holds of a message** exactly if its gap is zero. -/
theorem packedHolds_iff_gap {dual : Array F128} (hdual : dual.size = 128) {witnessWords : ℕ}
    {terminal : Terminal} (hpoint : 7 ≤ terminal.point.length)
    (hwords : witnessWords ≤ 2 ^ (terminal.point.length - 7)) (maskWeights : Array F128)
    {m : TraceMessages} (hm : TraceRead m) (message : List F128) :
    PackedHolds (pack (· * ·) dual witnessWords terminal maskWeights m).weights
        (pack (· * ·) dual witnessWords terminal maskWeights m).target message
      ↔ packedGap dual witnessWords terminal maskWeights m.values m.delta m.blinded m.eta
        (wordOf message) = 0 := by
  rw [PackedHolds, beepDot_eq_wsum, packedGap_eq hdual hpoint hwords maskWeights hm,
    CharTwo.add_eq_zero]

/-! ## The sets -/

/-- **The set of the last scalar**: the scalars for which the packed claim holds of the message
although the blinded combination is not that of the committed seeds and blind. It is given by
the message and by what the transcript holds when the scalar is sampled. -/
noncomputable def scalarSet (dual : Array F128) (witnessWords : ℕ) (terminal : Terminal)
    (maskWeights : Array F128) (values delta : List F128) (blinded : F128) (word : ℕ → F128) :
    Finset F128 :=
  {eta | blindGap witnessWords terminal maskWeights delta blinded word ≠ 0
    ∧ packedGap dual witnessWords terminal maskWeights values delta blinded eta word = 0}

/-- The set of the last scalar has one element at most. -/
theorem card_scalarSet_le (dual : Array F128) (witnessWords : ℕ) (terminal : Terminal)
    (maskWeights : Array F128) (values delta : List F128) (blinded : F128) (word : ℕ → F128) :
    #(scalarSet dual witnessWords terminal maskWeights values delta blinded word) ≤ 1 := by
  refine card_le_one.mpr fun a ha b hb => ?_
  rw [scalarSet, mem_filter, packedGap] at ha hb
  obtain ⟨-, hne, ha⟩ := ha
  obtain ⟨-, -, hb⟩ := hb
  rw [CharTwo.add_eq_zero] at ha hb
  exact mul_right_cancel₀ hne (ha.symm.trans hb)

/-- **The set of batch weight `t`**, for the weights `before` it: the weights for which the gaps
of the 128 bits and of the two blinds cancel, if bit `t` is the last whose gap is not zero. It
is given by the message, by what the transcript holds when the weights are sampled, and by the
weights before. -/
noncomputable def weightSet (dual : Array F128) (witnessWords : ℕ) (terminal : Terminal)
    (maskWeights : Array F128) (values before : List F128) (word : ℕ → F128) (t : ℕ) :
    Finset F128 :=
  {y | laneGap dual witnessWords terminal maskWeights values word t ≠ 0
    ∧ (∀ s ∈ range 128, t < s →
      laneGap dual witnessWords terminal maskWeights values word s = 0)
    ∧ y * y * laneGap dual witnessWords terminal maskWeights values word t
        + ∑ s ∈ range t, before.getD s 0 * before.getD s 0
          * laneGap dual witnessWords terminal maskWeights values word s
        + squareGap witnessWords terminal maskWeights word = 0}

/-- The set of a batch weight has one element at most: squaring is one to one. -/
theorem card_weightSet_le (dual : Array F128) (witnessWords : ℕ) (terminal : Terminal)
    (maskWeights : Array F128) (values before : List F128) (word : ℕ → F128) (t : ℕ) :
    #(weightSet dual witnessWords terminal maskWeights values before word t) ≤ 1 := by
  refine card_le_one.mpr fun a ha b hb => ?_
  rw [weightSet, mem_filter] at ha hb
  obtain ⟨-, hne, -, ha⟩ := ha
  obtain ⟨-, -, -, hb⟩ := hb
  rw [add_assoc, CharTwo.add_eq_zero] at ha hb
  have hsquare : (a + b) * (a + b) = 0 := by
    rw [CharTwo.add_mul_self, CharTwo.add_eq_zero]
    exact mul_right_cancel₀ hne (ha.trans hb.symm)
  exact CharTwo.add_eq_zero.mp (mul_self_eq_zero.mp hsquare)

/-- **A challenge of the trace packing is in its set.** -/
inductive TraceHit (dual : Array F128) (witnessWords : ℕ) (terminal : Terminal)
    (maskWeights : Array F128) (m : TraceMessages) (word : ℕ → F128) : Prop
  /-- Batch weight `t` is in its set, for the weights before it. -/
  | weight (t : ℕ) (ht : t < 128)
      (h : m.delta.getD t 0
        ∈ weightSet dual witnessWords terminal maskWeights m.values (m.delta.take t) word t) :
      TraceHit dual witnessWords terminal maskWeights m word
  /-- The last scalar is in its set. -/
  | scalar
      (h : m.eta
        ∈ scalarSet dual witnessWords terminal maskWeights m.values m.delta m.blinded word) :
      TraceHit dual witnessWords terminal maskWeights m word

/-! ## The traces of the gaps -/

/-- **The trace of the gap of bit `t`**, for a dual basis and values of trace zero: bit `t` of
the value of the bits times the value of the claim's weights, of the value of the masks, and of
the claim after the rounds. -/
theorem trace_laneGap {dual : Array F128} (hdual : IsDual dual) (witnessWords : ℕ)
    (terminal : Terminal) (maskWeights : Array F128) {values : List F128}
    (hlength : values.length = 128) (hvalues : ∀ value ∈ values, trace value = 0)
    (word : ℕ → F128) {t : ℕ} (ht : t < 128) :
    trace (laneGap dual witnessWords terminal maskWeights values word t)
      = ∑ i ∈ range witnessWords, ∑ j ∈ range 128,
            bitAt (wordWeight terminal i * laneWeight terminal j) t * bitAt (word i) j
          + bitAt (maskValue witnessWords terminal maskWeights word) t
          + bitAt terminal.target t := by
  have hvalue : trace (values.getD t 0) = 0 := by
    rw [List.getD_eq_getElem _ _ (by rw [hlength]; exact ht)]
    exact hvalues _ (List.getElem_mem _)
  have hwitness : trace (∑ i ∈ range witnessWords, ∑ j ∈ range 128,
        bitAt (wordWeight terminal i * laneWeight terminal j) t * (dual.getD j 0 * word i))
      = ∑ i ∈ range witnessWords, ∑ j ∈ range 128,
        bitAt (wordWeight terminal i * laneWeight terminal j) t * bitAt (word i) j := by
    rw [trace_finset_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [trace_finset_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [trace_bit_mul (bitAt_eq_zero_or _ _), trace_dual_mul hdual (mem_range.mp hj)]
  rw [laneGap, trace_add, trace_add, trace_add, trace_add, hvalue, trace_mul_self_add, hwitness,
    trace_dual_mul hdual ht, trace_bit_mul (bitAt_eq_zero_or _ _), trace_rho, mul_one, zero_add,
    zero_add]

/-- **The value of the bits at the point, times the value of the claim's weights**, from the
words of the witness: bit `j` of word `i` has the weight of the word times the weight of the
bit. -/
theorem weight_mul_foldAll {witnessWords : ℕ} {terminal : Terminal}
    (hpoint : 7 ≤ terminal.point.length)
    (hwords : witnessWords ≤ 2 ^ (terminal.point.length - 7)) (word : ℕ → F128) :
    terminal.weight * foldAll terminal.point (bitsOf witnessWords word) 0
      = ∑ i ∈ range witnessWords, ∑ j ∈ range 128,
        wordWeight terminal i * laneWeight terminal j * bitAt (word i) j := by
  have hsize : 2 ^ terminal.point.length = 128 * 2 ^ (terminal.point.length - 7) := by
    rw [show (128 : ℕ) = 2 ^ 7 from rfl, ← pow_add, Nat.add_sub_cancel' hpoint]
  have hterm : ∀ i, ∀ j ∈ range 128,
      eqAt terminal.point (128 * i + j) * bitsOf witnessWords word (128 * i + j)
        = if i < witnessWords then
            eqAt (terminal.point.take 7) j * wordWeight terminal i * bitAt (word i) j
          else 0 := by
    intro i j hj
    have hj := mem_range.mp hj
    have hdiv : (128 * i + j) / 128 = i := by omega
    have hmod : (128 * i + j) % 128 = j := by omega
    have heq := eqAt_append (terminal.point.take 7) (terminal.point.drop 7) (128 * i + j)
    rw [List.take_append_drop, List.length_take, Nat.min_eq_left hpoint,
      show 2 ^ 7 = 128 from rfl, hdiv, hmod] at heq
    rw [heq, bitsOf, hdiv, hmod, wordWeight]
    split
    · rfl
    · exact mul_zero _
  have hrest : ∀ i ∈ range (2 ^ (terminal.point.length - 7)), i ∉ range witnessWords →
      ∑ j ∈ range 128,
        eqAt terminal.point (128 * i + j) * bitsOf witnessWords word (128 * i + j) = 0 := by
    intro i _ hi
    refine sum_eq_zero fun j hj => ?_
    rw [hterm i j hj, ite_eq_right fun h => hi (mem_range.mpr h)]
  have hsum : ∑ k ∈ range (2 ^ terminal.point.length),
        eqAt terminal.point k * bitsOf witnessWords word k
      = ∑ i ∈ range witnessWords, ∑ j ∈ range 128,
        eqAt (terminal.point.take 7) j * wordWeight terminal i * bitAt (word i) j := by
    rw [hsize, sum_range_mul, ← sum_subset (range_subset_range.mpr hwords) hrest]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [hterm i j hj, ite_eq_left (mem_range.mp hi)]
  rw [← sum_eqAt_mul, hsum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [laneWeight]
  ring

/-- **Bit `t` of what the opening's sumcheck ends with**: the sum of the two sides of
`TerminalHolds`, from the bits of the words of the witness. -/
theorem bitAt_terminal {witnessWords : ℕ} {terminal : Terminal}
    (hpoint : 7 ≤ terminal.point.length)
    (hwords : witnessWords ≤ 2 ^ (terminal.point.length - 7)) (maskWeights : Array F128)
    (word : ℕ → F128) (t : ℕ) :
    bitAt (terminal.weight * foldAll terminal.point (bitsOf witnessWords word) 0
        + maskValue witnessWords terminal maskWeights word + terminal.target) t
      = ∑ i ∈ range witnessWords, ∑ j ∈ range 128,
            bitAt (wordWeight terminal i * laneWeight terminal j) t * bitAt (word i) j
          + bitAt (maskValue witnessWords terminal maskWeights word) t
          + bitAt terminal.target t := by
  have hbits : bitAt (∑ i ∈ range witnessWords, ∑ j ∈ range 128,
        wordWeight terminal i * laneWeight terminal j * bitAt (word i) j) t
      = ∑ i ∈ range witnessWords, ∑ j ∈ range 128,
        bitAt (wordWeight terminal i * laneWeight terminal j) t * bitAt (word i) j := by
    rw [bitAt_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [bitAt_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_comm (wordWeight terminal i * laneWeight terminal j),
      bitAt_bit_mul (bitAt_eq_zero_or _ _), mul_comm]
  rw [bitAt_add, bitAt_add, weight_mul_foldAll hpoint hwords, hbits]

/-! ## The trace packing -/

/-- The last index below a bound at which a property holds, if it holds at one. -/
theorem exists_last (P : ℕ → Prop) (n : ℕ) (h : ∃ t < n, P t) :
    ∃ t < n, P t ∧ ∀ s < n, t < s → ¬P s := by
  induction n with
  | zero =>
    obtain ⟨t, ht, -⟩ := h
    exact absurd ht (Nat.not_lt_zero t)
  | succ n ih =>
    by_cases hn : P n
    · exact ⟨n, Nat.lt_succ_self n, hn, fun s hs hlt => absurd hlt (by omega)⟩
    · obtain ⟨t, ht, hP⟩ := h
      have ht' : t < n := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
        · exact h
        · exact absurd (h ▸ hP) hn
      obtain ⟨last, hlast, hP', hafter⟩ := ih ⟨t, ht', hP⟩
      refine ⟨last, Nat.lt_succ_of_lt hlast, hP', fun s hs hlt => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h | h
      · exact hafter s h hlt
      · rw [h]
        exact hn

/-- The entries of a list before a place are those of the list cut there. -/
theorem getD_take (list : List F128) {s t : ℕ} (h : s < t) :
    (list.take t).getD s 0 = list.getD s 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]

/-- **The trace packing.** Fix the committed message, a basis that is dual to `1, X, …, X ^ 127`
under the trace, and what an accepted trace packing read. Let the point have seven coordinates at
least, and let the witness have no more words than the point's other coordinates address. If the
packed claim holds of the message, then *either* what the opening's sumcheck ended with holds of
the bits and the masks of the message, *or* a batch weight or the last scalar is in its set
(`TraceHit`). Each of the 129 sets has one element at most (`card_weightSet_le`,
`card_scalarSet_le`). -/
theorem terminal_of_packed {dual : Array F128} (hdual : IsDual dual) {witnessWords : ℕ}
    {terminal : Terminal} {maskWeights : Array F128} {m : TraceMessages} (hm : TraceRead m)
    (hpoint : 7 ≤ terminal.point.length)
    (hwords : witnessWords ≤ 2 ^ (terminal.point.length - 7)) {message : List F128}
    (hpacked : PackedHolds (pack (· * ·) dual witnessWords terminal maskWeights m).weights
      (pack (· * ·) dual witnessWords terminal maskWeights m).target message) :
    TerminalHolds maskWeights terminal (bitsOf witnessWords (wordOf message))
        (masksOf witnessWords (wordOf message))
      ∨ TraceHit dual witnessWords terminal maskWeights m (wordOf message) := by
  have hgap := (packedHolds_iff_gap hdual.size hpoint hwords maskWeights hm message).mp hpacked
  by_cases hblind :
      blindGap witnessWords terminal maskWeights m.delta m.blinded (wordOf message) = 0
  · by_cases hlanes : ∀ t < 128,
        laneGap dual witnessWords terminal maskWeights m.values (wordOf message) t = 0
    · -- No gap: each bit of the sum of the two sides is the trace of a gap.
      refine Or.inl (CharTwo.add_eq_zero.mp (eq_zero_of_bitAt fun t ht => ?_))
      exact (bitAt_terminal hpoint hwords maskWeights (wordOf message) t).trans
        ((trace_laneGap hdual _ _ _ hm.values_length hm.values_trace _ ht).symm.trans
          (by rw [hlanes t ht, trace_zero]))
    · -- A gap: the weight of the last bit with one is in its set.
      have hsome : ∃ t < 128,
          laneGap dual witnessWords terminal maskWeights m.values (wordOf message) t ≠ 0 := by
        by_contra hnone
        exact hlanes fun t ht => by_contra fun hne => hnone ⟨t, ht, hne⟩
      obtain ⟨t, ht, hne, hafter⟩ := exists_last _ 128 hsome
      have hzero : ∀ s ∈ range 128, t < s →
          laneGap dual witnessWords terminal maskWeights m.values (wordOf message) s = 0 :=
        fun s hs hlt => not_not.mp (hafter s (mem_range.mp hs) hlt)
      refine Or.inr (TraceHit.weight t ht ?_)
      rw [weightSet, mem_filter]
      refine ⟨mem_univ _, hne, hzero, ?_⟩
      rw [packedGap, hblind, mul_zero, mul_zero, add_zero, add_zero] at hgap
      have hsplit : ∑ s ∈ range 128, m.delta.getD s 0 * m.delta.getD s 0
            * laneGap dual witnessWords terminal maskWeights m.values (wordOf message) s
          = m.delta.getD t 0 * m.delta.getD t 0
              * laneGap dual witnessWords terminal maskWeights m.values (wordOf message) t
            + ∑ s ∈ range t, (m.delta.take t).getD s 0 * (m.delta.take t).getD s 0
              * laneGap dual witnessWords terminal maskWeights m.values (wordOf message) s := by
        have hbefore : ∀ s ∈ range t, (m.delta.take t).getD s 0 * (m.delta.take t).getD s 0
              * laneGap dual witnessWords terminal maskWeights m.values (wordOf message) s
            = m.delta.getD s 0 * m.delta.getD s 0
              * laneGap dual witnessWords terminal maskWeights m.values (wordOf message) s :=
          fun s hs => by rw [getD_take _ (mem_range.mp hs)]
        rw [sum_congr rfl hbefore, add_comm, ← sum_range_succ]
        refine (sum_subset (range_subset_range.mpr (Nat.succ_le_of_lt ht)) fun s hs hs' => ?_).symm
        rw [hzero s hs (by rw [mem_range] at hs'; omega), mul_zero]
      rw [← hsplit]
      exact hgap
  · exact Or.inr (TraceHit.scalar (by
      rw [scalarSet, mem_filter]
      exact ⟨mem_univ _, hblind, hgap⟩))

end PQZcash.Hinoki.RingSwitch.Packing
