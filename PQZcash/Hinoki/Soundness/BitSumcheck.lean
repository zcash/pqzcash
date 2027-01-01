module

public import PQZcash.Hinoki.Bitz.Congruence
public import PQZcash.Polynomial.Sumcheck

@[expose] public section

/-!
# The soundness of the fp64 bit sumcheck

The fourth stage of Hinoki's verifier (`PQZcash/Hinoki/BitSumcheck.lean`) batches the 25 bridge
columns with mixes and follows a sumcheck over the witness bits. This file proves the soundness
of the rounds of that sumcheck, in the form that the reductions share
(`PQZcash/Polynomial/Agreement.lean`): for a fixed committed message, if the claim that the stage
leaves holds of the message, then *either* the claim that the rounds took holds of it *or* the
challenge of some round is in a set of at most 2 elements that is fixed before the challenge.

The mixes are sampled before the rounds, and the claim that the rounds take is the claim after
them. What that claim says of each column apart, and of the slots, is not here.

## The masks

The prover does not send what the sumcheck is about. A bridge column is sent with some of its
bits flipped by a pad of the committed message, and each of the two coefficients of a round is
sent with a pad added. The verifier computes with what was sent, so its last claim is off by the
pads, and the terminal has the weights that put them back: `Terminal.roundWeights` for the pads
of the coefficients and `Terminal.bridgeWeights` for the columns.

The pads are bits of the committed message, at the places that the layout of the BitZ reduction
gives them (`BitzLayout.roundStart`, `BitzLayout.columnStart`). So they are fixed before any
challenge of this stage, and so are the coefficients and the columns that they hide
(`clearRounds`, `clearColumns`). The rounds of the verifier on what was sent end with the same
claim as the rounds of a sumcheck on what is hidden, up to the pads with the terminal's weights
(`claimAfter_clearRounds`).

## The claims, of the committed message

The committed message is its bits, `bit : ℕ → Bool`, as in the statements of the BitZ reduction
(`PQZcash/Hinoki/Bitz/Congruence.lean`).

* `Terminal.Holds` is the claim that the stage leaves: the terminal's value is its weight times
  the value at its point of the extension of the message's bits, plus the pads of the
  coefficients and the differences that the pads of the columns make, each with its weight. It
  is the equation that the BitZ reduction checks of the terminal (`Bitz.fp64Equation`), read in
  the extension field.
* `Batched` is the claim that the rounds take: the columns that the pads hide, each times its
  mix, add up to the sum over the witness bits of the bit times its weight. The weight of a bit
  is the value that the verifier's own `BitWeights.weightAt` has at the bit's vertex of the cube
  (`bitWeight`).

## What is proved

* `dot_eq_or_mem` is the statement for any two tables in the place of the weights and the bits,
  and any pads and hidden columns.
* `weightAt_eq_extension` says that the weight of the terminal, which `BitWeights.weightAt`
  computes at the point, is the value at the point of the multilinear extension of the bits'
  weights. The loops of `BitWeights.weightColumns` add products of an entry of the table of the
  point's low half and an entry of the table of its high half, with coefficients that do not
  depend on the point, so each of its results is a polynomial of degree at most 1 in each
  coordinate of the point (`tableIn_weightColumns`), and such a polynomial is the extension of
  its values on the cube.
* `batched_or_mem` is the statement for the claims above and the challenges of an exchange, and
  `Key.batched_or_mem_of_bitSumcheck` is the same of an accepted stage. A round's set is
  `roundSet`: where the round's polynomial, without its pads, agrees with the honest polynomial
  of the product of the two extensions without being it. It has at most 2 elements
  (`card_roundSet_le`), because the round's polynomial has degree at most 2 and the product of
  two multilinear extensions has degree at most 2 in each variable. It takes the rounds of the
  proof up to its own (`roundSet_take`).

## What is not proved

That the terminal's claim holds is for the stages after this one to give, and what the claim
that the rounds take says of the slots is for the bridge. The chance that a challenge is in its
set is not stated here: how a challenge comes from the transcript is left to the composition.
-/

namespace PQZcash.Hinoki

open CompPoly CompPoly.Extension CompElliptic.Fields.Pasta
open PQZcash.Fields.Fp64 PQZcash.Polynomial
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open BitWeights (Coordinates eqTable size_eqTable getD_eqTable_append weightColumns weightAt)

/-- The 64-bit prime field of the bit sumcheck. -/
local notation "Fq" => PQZcash.Fields.Fp64.Fq

namespace BitSumcheck

/-! ## The masks -/

/-- **The coefficients that the pads hide.** Each of the two coefficients of a round is sent with
a pad added. These are the coefficients without the pads, for the pads in the order of the
coefficients: the constant's and then the quadratic's, round by round. A round without its two
pads is left out, with the rounds after it. -/
def clearRounds : List BitRound → List Fq2 → List (QuadraticMessage Fq2)
  | round :: rounds, constant :: quadratic :: pads =>
    { constant := round.constant - constant, quadratic := round.quadratic - quadratic }
      :: clearRounds rounds pads
  | _, _ => []

/-- There are no more hidden rounds than pairs of pads. -/
theorem length_clearRounds_le (rounds : List BitRound) (pads : List Fq2) :
    (clearRounds rounds pads).length ≤ pads.length / 2 := by
  induction rounds generalizing pads with
  | nil => simp [clearRounds]
  | cons round rounds ih =>
    match pads with
    | [] => simp [clearRounds]
    | [_] => simp [clearRounds]
    | _ :: _ :: pads =>
      have := ih pads
      simp only [clearRounds, List.length_cons]
      omega

/-- With two pads for each round, every round has its hidden coefficients. -/
theorem length_clearRounds (rounds : List BitRound) (pads : List Fq2)
    (h : pads.length = 2 * rounds.length) : (clearRounds rounds pads).length = rounds.length := by
  induction rounds generalizing pads with
  | nil => simp [clearRounds]
  | cons round rounds ih =>
    match pads, h with
    | _ :: _ :: pads, h =>
      simp only [clearRounds, List.length_cons]
      rw [ih pads (by simp only [List.length_cons] at h; omega)]

/-- The hidden coefficients of the first rounds are of the first rounds. -/
theorem take_clearRounds (rounds : List BitRound) (pads : List Fq2) (k : ℕ) :
    (clearRounds rounds pads).take k = clearRounds (rounds.take k) pads := by
  induction rounds generalizing pads k with
  | nil => simp [clearRounds]
  | cons round rounds ih =>
    cases k with
    | zero => simp [clearRounds]
    | succ k =>
      match pads with
      | [] => simp [clearRounds]
      | [_] => simp [clearRounds]
      | _ :: _ :: pads => simp only [List.take_succ_cons, clearRounds, ih]

/-- **What the pads do to the last claim.** The rounds of a sumcheck on the coefficients that the
pads hide, from the claim `clear`, end with the claim that the verifier's rounds end with from
the claim `masked`, plus the difference of the two first claims times the product of the
challenges, less the pads, each times the weight that the terminal gives its coefficient. -/
theorem claimAfter_clearRounds (masked clear : Fq2) (rounds : List BitRound)
    (pads point : List Fq2) (hpoint : rounds.length = point.length)
    (hpads : pads.length = 2 * rounds.length) :
    Polynomial.claimAfter quadraticRound clear (clearRounds rounds pads) point
      = claimAfter masked rounds point + (clear - masked) * point.prod
        - dot (roundWeights point) pads := by
  induction rounds generalizing masked clear pads point with
  | nil =>
    cases point with
    | nil => simp [clearRounds, claimAfter, roundWeights, dot]
    | cons _ _ => exact absurd hpoint (by simp)
  | cons round rounds ih =>
    cases point with
    | nil => exact absurd hpoint (by simp)
    | cons challenge point =>
      match pads, hpads with
      | constant :: quadratic :: pads, hpads =>
        have hlength : rounds.length = point.length := by simpa using hpoint
        have hrest : pads.length = 2 * rounds.length := by
          simp only [List.length_cons] at hpads
          omega
        rw [clearRounds, Polynomial.claimAfter, claimAfter,
          ih (evalRound masked round.constant round.quadratic challenge) _ pads point hlength
            hrest, eval_quadraticRound]
        simp only [roundWeights, dot, List.zipWith_cons_cons, List.sum_cons, List.prod_cons,
          evalRound]
        ring

/-- The sum of products with differences is the difference of the sums of products, for two
lists of the same length. -/
theorem dot_sub (mixes left right : List Fq2) (h : left.length = right.length) :
    dot mixes (List.zipWith (· - ·) left right) = dot mixes left - dot mixes right := by
  induction mixes generalizing left right with
  | nil => simp [dot]
  | cons mix mixes ih =>
    cases left with
    | nil =>
      cases right with
      | nil => simp [dot]
      | cons _ _ => exact absurd h (by simp)
    | cons a left =>
      cases right with
      | nil => exact absurd h (by simp)
      | cons b right =>
        have hrest := ih left right (by simpa using h)
        simp only [dot, List.zipWith_cons_cons, List.sum_cons] at hrest ⊢
        rw [hrest]
        ring

/-! ## The sumcheck, for any two tables -/

section Tables

variable {n : ℕ}

/-- **The set of a round**, for the tables `weights` and `bits`: the challenges at which the
polynomial of the round's hidden coefficients agrees with the honest polynomial of the product
of the two extensions without being it. It is fixed by the tables, the first claim, the hidden
coefficients and the challenges of the rounds before. -/
noncomputable def roundSetOf (weights bits : CMlPolynomialEval Fq2 n) (claim : Fq2)
    (rounds : List (QuadraticMessage Fq2)) (earlier : List Fq2) : Finset Fq2 :=
  (Sumcheck.ofMvPolynomial (extension weights * extension bits)
    (degreeOf_extension_mul_le weights bits)).roundSet quadraticRound claim rounds earlier

/-- The set of a round has at most 2 elements. -/
theorem card_roundSetOf_le (weights bits : CMlPolynomialEval Fq2 n) (claim : Fq2)
    {rounds : List (QuadraticMessage Fq2)} (hrounds : rounds.length ≤ n) (earlier : List Fq2) :
    (roundSetOf weights bits claim rounds earlier).card ≤ 2 :=
  Sumcheck.card_roundSet_le _ natDegree_quadraticRound_le claim hrounds earlier

/-- **Soundness of the rounds, for any two tables.** The verifier's rounds start from the mixed
sum of the columns `announced`, and `pads` and `clear` are what the pads add to the coefficients
and the columns that the pads hide. If the claim after the rounds is the product of the two
extensions' values at the challenges, plus the pads and the differences of the columns, each
with the weight that the terminal gives it, then *either* the mixed sum of the hidden columns is
the sum of the products of the tables' entries *or* the challenge of some round is in the set of
that round. -/
theorem dot_eq_or_mem (weights bits : CMlPolynomialEval Fq2 n)
    (mixes announced clear pads : List Fq2) (rounds : List BitRound) (point : List Fq2)
    (hcolumns : clear.length = announced.length) (hrounds : rounds.length = n)
    (hpoint : point.length = n) (hpads : pads.length = 2 * n)
    (h : claimAfter (dot mixes announced) rounds point
      = MvPolynomial.eval (fun j : Fin n => point.getD j 0) (extension weights)
          * MvPolynomial.eval (fun j : Fin n => point.getD j 0) (extension bits)
        + dot (roundWeights point) pads
        + dot (bridgeWeights mixes point) (List.zipWith (· - ·) clear announced)) :
    dot mixes clear = ∑ p, weights.get p * bits.get p
      ∨ ∃ (i : ℕ) (hi : i < point.length),
        point[i] ∈ roundSetOf weights bits (dot mixes clear) (clearRounds rounds pads)
          (point.take i) := by
  have hclear := claimAfter_clearRounds (dot mixes announced) (dot mixes clear) rounds pads point
    (by omega) (by omega)
  rw [h, dot_bridgeWeights, dot_sub _ _ _ hcolumns] at hclear
  refine dot_eq_or_mem_of_claimAfter weights bits quadraticRound_zero_add_one
    (by rw [length_clearRounds _ _ (by omega), hrounds]) hpoint ?_
  rw [hclear]
  ring

end Tables

/-! ## What the claims say of the committed message -/

/-- **The pad of a coefficient of the rounds**, for the bits of the committed message: the
element whose two coordinates are the integers of the 64 bits from the pad's place on, and of
the 64 bits after them (`BitzLayout.roundStart`). Coefficient `index` is the constant coefficient
of round `index / 2` if `index` is even, and its quadratic coefficient if not. -/
def roundPad (layout : BitzLayout) (bit : ℕ → Bool) (index : ℕ) : Fq2 :=
  ofCoordinates
    ((Bitz.ofBits (fun i => bit (layout.roundStart + 128 * index + i)) 64 : ℕ) : Fq)
    ((Bitz.ofBits (fun i => bit (layout.roundStart + 128 * index + 64 + i)) 64 : ℕ) : Fq)

/-- The pads of the rounds' coefficients, in the order of the coefficients: two for each round
of a sumcheck over the bits of the layout's grid. -/
def roundPads (layout : BitzLayout) (bit : ℕ → Bool) : List Fq2 :=
  (List.range (2 * layout.grid.logBits)).map (roundPad layout bit)

/-- **The columns that the pads hide**, as elements of the extension: column `j` is sent with
bit `i` flipped if bit `columnStart + 64 * j + i` of the committed message is set
(`Bitz.unmasked`). -/
def clearColumns (layout : BitzLayout) (bit : ℕ → Bool) (columns : List UInt64) : List Fq2 :=
  columns.zipIdx.map fun (column, j) =>
    ((Bitz.unmasked bit (layout.columnStart + 64 * j) layout.columnBits column.toNat : ℕ) : Fq2)

/-- **A bit of the data, as the sumcheck takes it**: 1 if the bit is set, is a bit of the
witness, and is in one of the layout's active columns, and 0 if not. A bit of the witness is one
before `firstBit`, where the pads begin. These are the bits that the integer folds of the BitZ
reduction are over. The bit at `address` is in column `address / rows`. -/
def dataBit (layout : BitzLayout) (bit : ℕ → Bool) (address : ℕ) : Fq2 :=
  if address < layout.firstBit ∧ address / layout.grid.rows < layout.activeColumns
      ∧ bit address = true then 1 else 0

/-- The table of the sumcheck: the bits of the layout's grid, as the sumcheck takes them. -/
def dataTable (layout : BitzLayout) (bit : ℕ → Bool) :
    CMlPolynomialEval Fq2 layout.grid.logBits :=
  Vector.ofFn fun p => dataBit layout bit p.val

/-- **The weight of a witness bit**, for the weights `words` of the slots and the mixes: the
value that the verifier's `BitWeights.weightAt` has at the bit's vertex of the cube of `n`
coordinates. -/
def bitWeight (r : Relation) (words : Array PallasBaseField) (mixes : List Fq2) (n address : ℕ) :
    Fq2 :=
  (BitWeights.weightAt r words (mixes.map .ofField) (BitWeights.vertex n address)).toField

/-- The weight of a witness bit is the sum of the mixes, each times the value at the bit's
vertex of its coefficient (`BitWeights.weightColumns`). -/
theorem bitWeight_eq_dot (r : Relation) (words : Array PallasBaseField) (mixes : List Fq2)
    (n address : ℕ) :
    bitWeight r words mixes n address
      = dot mixes
        ((BitWeights.weightColumns r words (BitWeights.vertex n address)).toList.map
          (·.toField)) := by
  rw [bitWeight, BitWeights.toField_weightAt, dot, List.zipWith_map_left, List.zipWith_map_right]
  simp only [BitWeights.Coordinates.toField_ofField]

/-- The table of the weights of the bits of a grid of `2 ^ n` bits. -/
def weightTable (r : Relation) (words : Array PallasBaseField) (mixes : List Fq2) (n : ℕ) :
    CMlPolynomialEval Fq2 n :=
  Vector.ofFn fun p => bitWeight r words mixes n p.val

/-- **The claim that the stage leaves holds of the committed message** (`fp64_equation`), for the
bridge columns that the proof announces. The terminal's value is its weight times the value at
its point of the extension of the message's bits, plus the pads of the rounds' coefficients, each
times its round weight, plus the differences between the columns that the pads hide and the
columns that were announced, each times its bridge weight. -/
def Terminal.Holds (t : Terminal) (layout : BitzLayout) (bit : ℕ → Bool)
    (columns : List UInt64) : Prop :=
  t.value
    = t.weight * MvPolynomial.eval (fun j : Fin layout.grid.logBits => t.point.getD j 0)
        (extension (dataTable layout bit))
      + dot t.roundWeights (roundPads layout bit)
      + dot t.bridgeWeights
        (List.zipWith (· - ·) (clearColumns layout bit columns) (columnValues columns))

/-- **The claim that the rounds take holds of the committed message**, for the weights `words` of
the slots, the bridge columns that the proof announces and the mixes: the columns that the pads
hide, each times its mix, add up to the sum over the bits of the grid of the bit, as the
sumcheck takes it, times its weight. -/
def Batched (r : Relation) (words : Array PallasBaseField) (layout : BitzLayout)
    (bit : ℕ → Bool) (columns : List UInt64) (mixes : List Fq2) : Prop :=
  dot mixes (clearColumns layout bit columns)
    = ∑ p : Fin (2 ^ layout.grid.logBits),
      bitWeight r words mixes layout.grid.logBits p.val * dataBit layout bit p.val

/-! ## The weight at a point

The weight of the terminal is computed by the loops of `BitWeights.weightColumns`. This section
proves that it is the value at the point of the multilinear extension of the bits' weights. A
function of the point is followed through the loops as a polynomial in the point's coordinates:
an entry of the table of the low half has degree at most 1 in each coordinate of that half and
none in the others, and likewise for the high half, so a product of the two has degree at most
1 in each coordinate. Sums, differences and multiples by constants keep that, and the numbers
that the loops count with do not depend on the point. -/

section Weights

variable {n : ℕ}

/-- The point with the coordinates `x`, as the verifier takes a point. -/
def pointOf (x : Fin n → Fq2) : List Coordinates := List.ofFn fun j => Coordinates.ofField (x j)

/-- The point has a coordinate for each of the `n`. -/
theorem length_pointOf (x : Fin n → Fq2) : (pointOf x).length = n := by simp [pointOf]

/-- A function of the point that is a polynomial in its coordinates: of degree at most 1 in each
of the `count` coordinates from `first` on, and without the others. -/
def InWindow (first count : ℕ) (f : (Fin n → Fq2) → Coordinates) : Prop :=
  ∃ Q : MvPolynomial (Fin n) Fq2,
    (∀ j : Fin n, Q.degreeOf j ≤ if first ≤ j.val ∧ j.val < first + count then 1 else 0)
      ∧ ∀ x, (f x).toField = MvPolynomial.eval x Q

/-- Zero is such a polynomial. -/
theorem InWindow.zero (first count : ℕ) :
    InWindow (n := n) first count fun _ => { constant := 0, root := 0 } :=
  ⟨0, fun j => by simp, fun x => by rw [Coordinates.toField_zero, map_zero]⟩

/-- A sum of two such polynomials is one. -/
theorem InWindow.add {first count : ℕ} {f g : (Fin n → Fq2) → Coordinates}
    (hf : InWindow first count f) (hg : InWindow first count g) :
    InWindow first count fun x => (f x).add (g x) := by
  obtain ⟨P, hP, hf⟩ := hf
  obtain ⟨Q, hQ, hg⟩ := hg
  exact ⟨P + Q, fun j => (MvPolynomial.degreeOf_add_le j P Q).trans (max_le (hP j) (hQ j)),
    fun x => by rw [Coordinates.toField_add, hf, hg, map_add]⟩

/-- A difference of two such polynomials is one. -/
theorem InWindow.sub {first count : ℕ} {f g : (Fin n → Fq2) → Coordinates}
    (hf : InWindow first count f) (hg : InWindow first count g) :
    InWindow first count fun x => (f x).sub (g x) := by
  obtain ⟨P, hP, hf⟩ := hf
  obtain ⟨Q, hQ, hg⟩ := hg
  exact ⟨P - Q, fun j => (MvPolynomial.degreeOf_sub_le j P Q).trans (max_le (hP j) (hQ j)),
    fun x => by rw [Coordinates.toField_sub, hf, hg, map_sub]⟩

/-- A multiple of such a polynomial by an element of the prime field is one. -/
theorem InWindow.scale {first count : ℕ} {f : (Fin n → Fq2) → Coordinates}
    (hf : InWindow first count f) (c : Fq) : InWindow first count fun x => (f x).scale c := by
  obtain ⟨P, hP, hf⟩ := hf
  exact ⟨MvPolynomial.C (algebraMap Fq Fq2 c) * P,
    fun j => (MvPolynomial.degreeOf_C_mul_le P j _).trans (hP j),
    fun x => by rw [Coordinates.toField_scale, hf, map_mul, MvPolynomial.eval_C]⟩

/-- A polynomial in the coordinates of a window is one in those of a window with one more. -/
theorem InWindow.mono {first count : ℕ} {f : (Fin n → Fq2) → Coordinates}
    (hf : InWindow first count f) : InWindow first (count + 1) f := by
  obtain ⟨P, hP, hf⟩ := hf
  refine ⟨P, fun j => (hP j).trans ?_, hf⟩
  split_ifs <;> omega

/-- The product with the coordinate after the window is a polynomial in the window with it. -/
theorem InWindow.mulVar {first count : ℕ} {f : (Fin n → Fq2) → Coordinates}
    (hf : InWindow first count f) (h : first + count < n) :
    InWindow first (count + 1)
      fun x => (f x).mul (Coordinates.ofField (x ⟨first + count, h⟩)) := by
  obtain ⟨P, hP, hf⟩ := hf
  refine ⟨P * MvPolynomial.X ⟨first + count, h⟩,
    fun j => (MvPolynomial.degreeOf_mul_le j _ _).trans ?_,
    fun x => by rw [Coordinates.toField_mul, hf, Coordinates.toField_ofField, map_mul,
      MvPolynomial.eval_X]⟩
  have hj := hP j
  have hjk : j = ⟨first + count, h⟩ ↔ j.val = first + count := Fin.ext_iff
  rw [MvPolynomial.degreeOf_X]
  simp only [hjk]
  split_ifs at hj ⊢ <;> omega

/-- The product of a polynomial in the coordinates from `half` on and one in the coordinates
before `half` has degree at most 1 in each coordinate. -/
theorem InWindow.mul {half : ℕ} {f g : (Fin n → Fq2) → Coordinates}
    (hf : InWindow half (n - half) f) (hg : InWindow 0 half g) :
    InWindow 0 n fun x => (f x).mul (g x) := by
  obtain ⟨P, hP, hf⟩ := hf
  obtain ⟨Q, hQ, hg⟩ := hg
  refine ⟨P * Q, fun j => (MvPolynomial.degreeOf_mul_le j P Q).trans ?_,
    fun x => by rw [Coordinates.toField_mul, hf, hg, map_mul]⟩
  have h1 := hP j
  have h2 := hQ j
  have hj := j.isLt
  split_ifs at h1 h2 ⊢ <;> omega

/-! ### The tables of a point -/

/-- A window of the point within its coordinates has its length. -/
theorem length_window (x : Fin n → Fq2) {first count : ℕ} (h : first + count ≤ n) :
    (((pointOf x).drop first).take count).length = count := by
  rw [List.length_take, List.length_drop, length_pointOf]
  omega

/-- **An entry of the table of a window of the point** is a polynomial of degree at most 1 in
each coordinate of the window, and has no other coordinate. -/
theorem inWindow_eqTable (first count : ℕ) (h : first + count ≤ n) (i : ℕ) :
    InWindow first count fun x : Fin n → Fq2 =>
      (eqTable (((pointOf x).drop first).take count)).getD i { constant := 0, root := 0 } := by
  induction count generalizing i with
  | zero =>
    simp only [List.take_zero]
    cases i with
    | zero =>
      refine ⟨1, fun j => by simp, fun x => ?_⟩
      rw [map_one]
      exact Coordinates.toField_one
    | succ i => exact InWindow.zero _ _
  | succ count ih =>
    have hlt : first + count < n := by omega
    have hstep (x : Fin n → Fq2) : ((pointOf x).drop first).take (count + 1)
        = ((pointOf x).drop first).take count
          ++ [Coordinates.ofField (x ⟨first + count, hlt⟩)] := by
      rw [List.take_succ_eq_append_getElem (by rw [List.length_drop, length_pointOf]; omega),
        List.getElem_drop]
      simp [pointOf]
    simp only [hstep, getD_eqTable_append, length_window _ (Nat.le_of_lt hlt)]
    split
    · exact (ih (by omega) i).mono.sub ((ih (by omega) i).mulVar hlt)
    · exact (ih (by omega) _).mulVar hlt

/-- An entry of the table of the point's low half. -/
theorem inWindow_low {half : ℕ} (h : half ≤ n) (i : ℕ) :
    InWindow 0 half fun x : Fin n → Fq2 =>
      (eqTable ((pointOf x).take half)).getD i { constant := 0, root := 0 } := by
  simpa using inWindow_eqTable (n := n) 0 half (by omega) i

/-- An entry of the table of the point's high half. -/
theorem inWindow_high {half : ℕ} (h : half ≤ n) (i : ℕ) :
    InWindow half (n - half) fun x : Fin n → Fq2 =>
      (eqTable ((pointOf x).drop half)).getD i { constant := 0, root := 0 } := by
  have hall := inWindow_eqTable (n := n) half (n - half) (by omega) i
  have htake (x : Fin n → Fq2) :
      ((pointOf x).drop half).take (n - half) = (pointOf x).drop half :=
    List.take_of_length_le (by rw [List.length_drop, length_pointOf])
  simpa only [htake] using hall

/-! ### Loops -/

/-- What holds of a state as a function of a parameter, before a loop, and is kept by each step,
holds after the loop. -/
theorem foldl_induction {π σ α : Type*} (P : (π → σ) → Prop) (step : π → σ → α → σ)
    (init : π → σ) (l : List α) (h0 : P init)
    (hstep : ∀ (s : π → σ) (a : α), P s → P fun x => step x (s x) a) :
    P fun x => l.foldl (step x) (init x) := by
  induction l generalizing init with
  | nil => exact h0
  | cons a l ih =>
    simp only [List.foldl_cons]
    exact ih _ (hstep init a h0)

/-- A table of the point: its size does not depend on the point, and each entry is in the
window. -/
structure TableIn (first count size : ℕ) (t : (Fin n → Fq2) → Array Coordinates) : Prop where
  /-- The table has `size` entries at every point. -/
  size_eq : ∀ x, (t x).size = size
  /-- Each entry, as a function of the point, is in the window. -/
  entry : ∀ i, InWindow first count fun x => (t x).getD i { constant := 0, root := 0 }

/-- A table of zeros. -/
theorem TableIn.replicate (first count size : ℕ) :
    TableIn (n := n) first count size fun _ => Array.replicate size { constant := 0, root := 0 } :=
  ⟨fun _ => Array.size_replicate, fun i => by
    have h : (Array.replicate size ({ constant := 0, root := 0 } : Coordinates)).getD i
        { constant := 0, root := 0 } = { constant := 0, root := 0 } := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
      split <;> rfl
    simp only [h]
    exact InWindow.zero _ _⟩

/-- A table with one entry set to a polynomial in the window. -/
theorem TableIn.set {first count size : ℕ} {t : (Fin n → Fq2) → Array Coordinates}
    (ht : TableIn first count size t) (i : ℕ) {v : (Fin n → Fq2) → Coordinates}
    (hv : InWindow first count v) : TableIn first count size fun x => (t x).set! i (v x) := by
  refine ⟨fun x => by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, ht.size_eq],
    fun k => ?_⟩
  have h (x : Fin n → Fq2) : ((t x).set! i (v x)).getD k { constant := 0, root := 0 }
      = if i = k ∧ i < size then v x else (t x).getD k { constant := 0, root := 0 } := by
    rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds,
      ht.size_eq, Array.getD_eq_getD_getElem?]
    by_cases hik : i = k
    · subst hik
      by_cases hi : i < size
      · simp [hi]
      · have hnone : (t x)[i]? = none := by
          rw [Array.getElem?_eq_none_iff, ht.size_eq]
          omega
        simp [hi, hnone]
    · simp [hik]
  simp only [h]
  split
  · exact hv
  · exact ht.entry k

/-- A table with one entry changed by what keeps the polynomials in the window. -/
theorem TableIn.modify {first count size : ℕ} {t : (Fin n → Fq2) → Array Coordinates}
    (ht : TableIn first count size t) (i : ℕ)
    {f : (Fin n → Fq2) → Coordinates → Coordinates}
    (hf : ∀ v, InWindow first count v → InWindow first count fun x => f x (v x)) :
    TableIn first count size fun x => (t x).modify i (f x) := by
  refine ⟨fun x => by rw [Array.size_modify, ht.size_eq], fun k => ?_⟩
  have h (x : Fin n → Fq2) : ((t x).modify i (f x)).getD k { constant := 0, root := 0 }
      = if i = k ∧ k < size then f x ((t x).getD k { constant := 0, root := 0 })
        else (t x).getD k { constant := 0, root := 0 } := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getD_eq_getD_getElem?]
    by_cases hik : i = k
    · subst hik
      cases hget : (t x)[i]? with
      | none =>
        rw [Array.getElem?_eq_none_iff, ht.size_eq] at hget
        simp [show ¬i < size by omega]
      | some v =>
        have hi : i < size := by
          rw [← ht.size_eq x]
          exact (Array.getElem?_eq_some_iff.mp hget).1
        simp [hi]
    · simp [hik]
  simp only [h]
  split
  · exact hf _ (ht.entry k)
  · exact ht.entry k

/-- A branch between two states of a loop is the state of the branch. -/
private theorem ite_pure_yield {m : Type → Type} [Monad m] {β : Type} (c : Prop) [Decidable c]
    (a b : β) :
    (if c then (Pure.pure (ForInStep.yield a) : m (ForInStep β))
      else Pure.pure (ForInStep.yield b)) = Pure.pure (ForInStep.yield (if c then a else b)) := by
  split <;> rfl

/-- The weight of a limb while its bits are added. The state is that of the loop of
`BitWeights.weightColumns` over the bits of a limb, which has the weight and three counters: the
position of the next bit, the number of bits that remain, and the offset of the next part. -/
structure WeightIn (s : (Fin n → Fq2) → Coordinates × ℕ × ℕ × ℕ) : Prop where
  /-- The weight, as a function of the point, is in the window of the whole point. -/
  weight : InWindow 0 n fun x => (s x).1
  /-- The three counters do not depend on the point. -/
  counters : ∃ position remaining offset : ℕ, ∀ x, (s x).2 = (position, remaining, offset)

/-- The coefficients of the mixes while the slots are added. -/
structure SlotsIn (s : (Fin n → Fq2) → Array Coordinates × ℕ) : Prop where
  /-- The 25 coefficients are a table of the point, in the window of the whole point. -/
  columns : TableIn 0 n 25 fun x => (s x).1
  /-- The counter of the slots does not depend on the point. -/
  slot : ∃ c, ∀ x, (s x).2 = c

/-- **The coefficients of the mixes are polynomials in the point.** `BitWeights.weightColumns`
gives 25 coefficients at every point, and each is a polynomial of degree at most 1 in each
coordinate of the point. -/
theorem tableIn_weightColumns (r : Relation) (words : Array PallasBaseField) :
    TableIn 0 n 25 fun x : Fin n → Fq2 => weightColumns r words (pointOf x) := by
  have hhalf : (n + 1) / 2 ≤ n := by omega
  unfold weightColumns
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure, ite_pure_yield,
    ← Array.forIn_toList, size_eqTable, length_pointOf, List.length_take, min_eq_left hhalf]
  refine (foldl_induction SlotsIn _ _ _ ⟨TableIn.replicate _ _ _, ⟨0, fun _ => rfl⟩⟩ ?_).columns
  intro s span hs
  obtain ⟨slot, hslot⟩ := hs.slot
  refine ⟨?_, ⟨slot + 1, fun x => by simp only [hslot]⟩⟩
  simp only [hslot]
  refine foldl_induction (TableIn 0 n 25) _ _ _ hs.columns ?_
  intro t limb ht
  refine foldl_induction (TableIn 0 n 25) _ _ _ ht ?_
  intro t k ht
  refine ht.modify _ fun v hv => hv.add (InWindow.scale ?_ _)
  refine (foldl_induction WeightIn _ _ _ ⟨InWindow.zero _ _, ⟨_, _, _, fun _ => rfl⟩⟩ ?_).weight
  intro w _ hw
  obtain ⟨position, remaining, offset, hc⟩ := hw.counters
  simp only [hc]
  by_cases hremaining : remaining ≠ 0
  · simp only [ne_eq, hremaining, not_false_eq_true, ↓reduceIte]
    refine ⟨?_, ⟨_, _, _, fun _ => rfl⟩⟩
    have hsuffix := foldl_induction (π := Fin n → Fq2)
      (TableIn 0 ((n + 1) / 2) (2 ^ ((n + 1) / 2) + 1))
      (fun x b a => b.set! (2 ^ ((n + 1) / 2) - 1 - a)
        (((eqTable (List.take ((n + 1) / 2) (pointOf x))).getD (2 ^ ((n + 1) / 2) - 1 - a)
          { constant := 0, root := 0 }).add
            ((b.getD (2 ^ ((n + 1) / 2) - 1 - a + 1) { constant := 0, root := 0 }).scale 2)))
      (fun _ => Array.replicate (2 ^ ((n + 1) / 2) + 1) { constant := 0, root := 0 })
      (List.range' 0 ((2 ^ ((n + 1) / 2) - 0 + 1 - 1) / 1)) (TableIn.replicate _ _ _)
      fun t a ht => ht.set _ ((inWindow_low hhalf _).add ((ht.entry _).scale 2))
    exact hw.weight.add (((inWindow_high hhalf _).mul
      ((hsuffix.entry _).sub ((hsuffix.entry _).scale _))).scale _)
  · simp only [hremaining, ↓reduceIte]
    exact ⟨hw.weight, ⟨_, _, _, fun _ => rfl⟩⟩

/-- A sum of products of fixed mixes with the entries of a list of the point, whose length does
not depend on the point and whose entries are polynomials of degree at most 1 in each coordinate,
is such a polynomial. -/
theorem exists_eval_zipWith (mixes : List Coordinates)
    (columns : (Fin n → Fq2) → List Coordinates) (hlength : ∃ m, ∀ x, (columns x).length = m)
    (hentry : ∀ i, InWindow 0 n fun x => (columns x).getD i { constant := 0, root := 0 }) :
    ∃ Q : MvPolynomial (Fin n) Fq2, (∀ j, Q.degreeOf j ≤ 1) ∧ ∀ x,
      (List.zipWith (fun mix column => mix.toField * column.toField) mixes (columns x)).sum
        = MvPolynomial.eval x Q := by
  induction mixes generalizing columns with
  | nil => exact ⟨0, fun j => by simp, fun x => by simp⟩
  | cons mix mixes ih =>
    obtain ⟨m, hm⟩ := hlength
    cases m with
    | zero =>
      refine ⟨0, fun j => by simp, fun x => ?_⟩
      rw [List.length_eq_zero_iff.mp (hm x)]
      simp
    | succ m =>
      have hcons (x : Fin n → Fq2) : columns x
          = (columns x).getD 0 { constant := 0, root := 0 } :: (columns x).tail := by
        have := hm x
        cases hx : columns x with
        | nil => rw [hx] at this; exact absurd this (by simp)
        | cons c cs => rfl
      obtain ⟨Q, hQ, hsum⟩ := ih (fun x => (columns x).tail)
        ⟨m, fun x => by rw [List.length_tail, hm x]; rfl⟩ fun i => by
          have htail (x : Fin n → Fq2) : (columns x).tail.getD i { constant := 0, root := 0 }
              = (columns x).getD (i + 1) { constant := 0, root := 0 } := by
            cases columns x <;> simp
          simp only [htail]
          exact hentry (i + 1)
      obtain ⟨P, hP, hhead⟩ := hentry 0
      refine ⟨MvPolynomial.C mix.toField * P + Q, fun j => ?_, fun x => ?_⟩
      · refine (MvPolynomial.degreeOf_add_le j _ _).trans (max_le ?_ (hQ j))
        refine (MvPolynomial.degreeOf_C_mul_le P j _).trans ((hP j).trans ?_)
        split_ifs <;> omega
      · rw [hcons x, List.zipWith_cons_cons, List.sum_cons, hsum x, hhead x, map_add, map_mul,
          MvPolynomial.eval_C]

/-- **The value of the bits' weights at a point is a polynomial of degree at most 1 in each
coordinate.** -/
theorem exists_eval_weightAt (r : Relation) (words : Array PallasBaseField)
    (mixes : List Coordinates) :
    ∃ Q : MvPolynomial (Fin n) Fq2, (∀ j, Q.degreeOf j ≤ 1) ∧ ∀ x : Fin n → Fq2,
      (weightAt r words mixes (pointOf x)).toField = MvPolynomial.eval x Q := by
  have htable := tableIn_weightColumns (n := n) r words
  obtain ⟨Q, hQ, hsum⟩ := exists_eval_zipWith mixes
    (fun x : Fin n → Fq2 => (weightColumns r words (pointOf x)).toList)
    ⟨25, fun x => by rw [Array.length_toList, htable.size_eq]⟩ fun i => by
      simpa only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
        using htable.entry i
  exact ⟨Q, hQ, fun x => by rw [BitWeights.toField_weightAt, hsum]⟩

/-- The verifier's point is the point of its coordinates. -/
theorem map_ofField_eq_pointOf (point : List Fq2) {n : ℕ} (h : point.length = n) :
    point.map Coordinates.ofField = pointOf fun j : Fin n => point.getD j 0 := by
  subst h
  refine List.ext_getElem (by simp [pointOf]) fun i h1 h2 => ?_
  simp [pointOf]

/-- **The weight at a point is the extension of the bits' weights.** The value that
`BitWeights.weightAt` computes at a point of `n` coordinates is the value there of the
multilinear extension of the values that it computes at the vertices of the cube. -/
theorem weightAt_eq_extension (r : Relation) (words : Array PallasBaseField)
    (mixes point : List Fq2) {n : ℕ} (h : point.length = n) :
    (weightAt r words (mixes.map .ofField) (point.map .ofField)).toField
      = MvPolynomial.eval (fun j : Fin n => point.getD j 0)
        (extension (weightTable r words mixes n)) := by
  obtain ⟨Q, hQ, heval⟩ := exists_eval_weightAt (n := n) r words (mixes.map .ofField)
  have htable : (Vector.ofFn fun i => MvPolynomial.eval (vertex i) Q)
      = weightTable r words mixes n := by
    unfold weightTable
    congr 1
    funext i
    rw [← heval]
    rfl
  rw [map_ofField_eq_pointOf point h, heval, eq_extension_of_degreeOf_le Q hQ, htable]

end Weights

/-! ## The rounds of the stage -/

/-- **The set of a round of the stage**, for the committed message, the proof, the mixes and the
challenges of the rounds before: the challenges at which the polynomial of the round's
coefficients without their pads agrees with the honest polynomial without being it. The honest
polynomial is of the product of the extensions of the bits' weights and of the bits. -/
noncomputable def roundSet (r : Relation) (words : Array PallasBaseField) (layout : BitzLayout)
    (bit : ℕ → Bool) (proof : BitSumcheckProof) (mixes earlier : List Fq2) : Finset Fq2 :=
  roundSetOf (weightTable r words mixes layout.grid.logBits) (dataTable layout bit)
    (dot mixes (clearColumns layout bit proof.columns.toList))
    (clearRounds proof.rounds (roundPads layout bit)) earlier

/-- **The set of a round has at most 2 elements.** -/
theorem card_roundSet_le (r : Relation) (words : Array PallasBaseField) (layout : BitzLayout)
    (bit : ℕ → Bool) (proof : BitSumcheckProof) (mixes earlier : List Fq2) :
    (roundSet r words layout bit proof mixes earlier).card ≤ 2 := by
  refine card_roundSetOf_le _ _ _ ((length_clearRounds_le _ _).trans ?_) earlier
  simp [roundPads]

/-- **The set of a round takes the rounds of the proof up to its own**: it is the set for the
proof without the rounds after it. So it is fixed when the round's coefficients are sent. -/
theorem roundSet_take (r : Relation) (words : Array PallasBaseField) (layout : BitzLayout)
    (bit : ℕ → Bool) (proof : BitSumcheckProof) (mixes earlier : List Fq2) :
    roundSet r words layout bit
        { proof with rounds := proof.rounds.take (earlier.length + 1) } mixes earlier
      = roundSet r words layout bit proof mixes earlier := by
  simp only [roundSet, roundSetOf, ← take_clearRounds]
  exact Sumcheck.roundSet_take _ _ _ _ _

/-- **Soundness of the rounds.** For a fixed committed message, a proof with a round for each
coordinate of a bit of the grid, and the challenges of an exchange: if the terminal of the
challenges holds of the message, then *either* the claim that the rounds took holds of it *or*
the challenge of some round is in the set of that round. -/
theorem batched_or_mem (r : Relation) (words : Array PallasBaseField) (layout : BitzLayout)
    (bit : ℕ → Bool) (proof : BitSumcheckProof) (c : Challenges)
    (hrounds : proof.rounds.length = layout.grid.logBits)
    (hpoint : c.point.length = layout.grid.logBits)
    (h : (terminal r words proof c).Holds layout bit proof.columns.toList) :
    Batched r words layout bit proof.columns.toList c.mixes
      ∨ ∃ (i : ℕ) (hi : i < c.point.length),
        c.point[i] ∈ roundSet r words layout bit proof c.mixes (c.point.take i) := by
  unfold Terminal.Holds terminal at h
  simp only at h
  rw [weightAt_eq_extension r words c.mixes c.point hpoint] at h
  have hsound := dot_eq_or_mem (weightTable r words c.mixes layout.grid.logBits)
    (dataTable layout bit) c.mixes (columnValues proof.columns.toList)
    (clearColumns layout bit proof.columns.toList) (roundPads layout bit) proof.rounds c.point
    (by simp [clearColumns, columnValues]) hrounds hpoint (by simp [roundPads]) h
  refine hsound.imp (fun hsum => ?_) id
  rw [Batched, hsum]
  exact Finset.sum_congr rfl fun p _ => by rw [weightTable, dataTable, Vector.get_ofFn,
    Vector.get_ofFn]

/-- An accepted exchange has a round for each coordinate of a bit. -/
theorem length_rounds_of_exchange {O : blake3.Tables} {attempts columnBits logBits : ℕ}
    {proof : BitSumcheckProof} {t last : Transcript} {c : Challenges}
    (h : (exchange attempts columnBits logBits proof).result O t = .ok (c, last)) :
    proof.rounds.length = logBits := by
  unfold exchange at h
  split at h
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)
  · obtain ⟨-, state, -, h⟩ := Step.of_result_bind h
    obtain ⟨mixes, state, -, h⟩ := Step.of_result_bind h
    split at h
    · rw [Step.result_refuse] at h
      exact absurd h (by simp)
    · rename_i hlength
      exact not_not.mp hlength

end BitSumcheck

open BitSumcheck in
/-- What an accepted stage leaves is the terminal of the challenges of its exchange, with the
transcript after the exchange. -/
theorem Key.exchange_of_bitSumcheckWithin {O : blake3.Tables} {key : Key} {attempts : ℕ}
    {words : Array PallasBaseField} {proof : Proof} {t : Transcript}
    {output : BitSumcheck.Output}
    (h : (key.bitSumcheckWithin attempts words proof t).runTables O = .ok output) :
    ∃ c : Challenges,
      (exchange attempts key.relation.columnBits key.logBits proof.bits).result O t
          = .ok (c, output.transcript)
        ∧ output.terminal = terminal key.relation words proof.bits c := by
  rw [Key.runTables_bitSumcheckWithin] at h
  cases hexchange :
      (exchange attempts key.relation.columnBits key.logBits proof.bits).result O t with
  | error stopped =>
    rw [hexchange] at h
    exact absurd h (by simp [Except.map])
  | ok left =>
    obtain ⟨c, last⟩ := left
    rw [hexchange] at h
    simp only [Except.map, Except.ok.injEq] at h
    exact ⟨c, by rw [← h], by rw [← h]⟩

open BitSumcheck in
/-- **Soundness of the fp64 bit sumcheck, for any bound on the samples of a challenge.** The
stage accepted, and `layout` is a layout of the BitZ reduction on the key's grid. Then the stage
left the terminal of the challenges `c` of its exchange, and for any committed message: if the
terminal holds of the message, then *either* the claim that the rounds took holds of the message
*or* the challenge of some round is in the set of that round, which has at most 2 elements
(`BitSumcheck.card_roundSet_le`). -/
theorem Key.batched_or_mem_of_bitSumcheckWithin {O : blake3.Tables} {key : Key} {attempts : ℕ}
    {words : Array PallasBaseField} {proof : Proof} {t : Transcript}
    {output : BitSumcheck.Output}
    (h : (key.bitSumcheckWithin attempts words proof t).runTables O = .ok output)
    {layout : BitzLayout} (hgrid : layout.grid.logBits = key.logBits) :
    ∃ c : Challenges,
      (exchange attempts key.relation.columnBits key.logBits proof.bits).result O t
          = .ok (c, output.transcript)
        ∧ output.terminal = terminal key.relation words proof.bits c
        ∧ ∀ bit : ℕ → Bool,
          output.terminal.Holds layout bit proof.bits.columns.toList →
            Batched key.relation words layout bit proof.bits.columns.toList c.mixes
              ∨ ∃ (i : ℕ) (hi : i < c.point.length),
                c.point[i] ∈ roundSet key.relation words layout bit proof.bits c.mixes
                  (c.point.take i) := by
  obtain ⟨c, hexchange, hterminal⟩ := Key.exchange_of_bitSumcheckWithin h
  refine ⟨c, hexchange, hterminal, fun bit hholds => ?_⟩
  have hrounds := length_rounds_of_exchange hexchange
  rw [hterminal] at hholds
  exact batched_or_mem key.relation words layout bit proof.bits c (hrounds.trans hgrid.symm)
    (((lengths_of_exchange hexchange).2.trans hrounds).trans hgrid.symm) hholds

open BitSumcheck in
/-- **Soundness of the fp64 bit sumcheck.** The same of the stage with the verifier's bound on
the samples of a challenge. -/
theorem Key.batched_or_mem_of_bitSumcheck {O : blake3.Tables} {key : Key}
    {words : Array PallasBaseField} {proof : Proof} {t : Transcript}
    {output : BitSumcheck.Output} (h : (key.bitSumcheck words proof t).runTables O = .ok output)
    {layout : BitzLayout} (hgrid : layout.grid.logBits = key.logBits) :
    ∃ c : Challenges,
      (exchange sampleAttempts key.relation.columnBits key.logBits proof.bits).result O t
          = .ok (c, output.transcript)
        ∧ output.terminal = terminal key.relation words proof.bits c
        ∧ ∀ bit : ℕ → Bool,
          output.terminal.Holds layout bit proof.bits.columns.toList →
            Batched key.relation words layout bit proof.bits.columns.toList c.mixes
              ∨ ∃ (i : ℕ) (hi : i < c.point.length),
                c.point[i] ∈ roundSet key.relation words layout bit proof.bits c.mixes
                  (c.point.take i) :=
  Key.batched_or_mem_of_bitSumcheckWithin h hgrid

end PQZcash.Hinoki
