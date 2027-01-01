module

public import PQZcash.Hinoki.Soundness.BinaryGates.Bindings
public import PQZcash.Hinoki.Soundness.BinaryGates.Circuit
public import PQZcash.Hinoki.Soundness.BinaryGates.Equality
public import PQZcash.Hinoki.Soundness.BinaryGates.Pass
public import PQZcash.Hinoki.Soundness.BinaryGates.Sumcheck

@[expose] public section

/-!
# The claim of the binary circuit holds only if the gates do

The sixth stage of Hinoki's verifier starts with a sumcheck over the products of the binary
circuit's gates, and leaves the claim `binaryClaim` about the committed message
(`PQZcash/Hinoki/RingSwitch/Claim.lean`). This file proves the soundness of that part of the
stage, for a fixed committed message: if the claim holds of the message, then *either* the gates
of the circuit hold of the committed bits and the bound bits agree with what they are bound to,
*or* a challenge of the part is in a set that is fixed before the challenge is sampled
(`gates_of_binaryClaim`).

## The challenges and their sets

The part samples six challenges or blocks of them, in this order. `Hit` has a case for each, with
its set. The committed bits and masks are fixed before all of them.

* **The point that batches the gates**, a coordinate for each bit of the index of a gate. Its
  set `gateSet` has the points at which the errors of the gates, which are not all zero, batch
  to zero. Of the `|F| ^ n` points, no more than `n |F| ^ (n - 1)` are in it
  (`card_gateSet_mul_le`).
* **The challenge of each round** of the sumcheck over the products. Its set `roundSet` has two
  elements at most. It depends on the committed message, the point, and the rounds before.
* **The challenge of the sacrifice.** Its set `sacrificeSet` has one element at most, and
  depends on the masks alone.
* **The challenge that joins the two children with the linear term.** Its set `joinSet` has two
  elements at most. It depends on what the prover sent of the three, and on the challenges
  before.
* **The four challenges that batch the forms of the end.** Their set is a hyperplane, one point
  in `|F|` of the space (`card_hyperplane_mul_le`).
* **The weights of the bound bits.** Their set is a hyperplane of the space of the weights.

## How the proof goes

A pass of the verifier is the sum over the gates that it is for, and it is linear in the bits
(`PQZcash/Hinoki/Soundness/BinaryGates/Pass.lean`). So the weights that the claim gives the
witness bits are those that the gates and the bindings give them (`valueAt_binaryClaim`), and
the claim is one equation in the committed bits and masks (`eq_of_claimHolds`). The equation is
taken apart from its last challenge to its first. The weights of the bound bits separate the
bindings from the rest. The block of four separates the forms of the end. The challenge that
joins separates the linear term and the two children. The sacrifice and the rounds give that
the linear term is the sum of the products. With the linear term, that is the batch of the
errors of the gates, which the point separates.

## What is proved and what is not

`gates_of_binaryClaim` is about the stage's own `binaryClaim`, with the product of the field
and the constant that a pass of the verifier gives. That the claim of an accepted first part of the
stage is that one is not proved here: `RingSwitch.Join.claims_of_reduces` has the lemma for an
accepted first part (`PQZcash/Hinoki/Soundness/Join/RingSwitch/Binary.lean`). The circuit of a key
is one that `Circuit.read?` returned, and so well formed (`wellFormed_of_ringSwitchSetup?`).

That the challenges are sampled in this order, each after what its set depends on, is not
proved here, nor that the weights of the bound bits, which an oracle expands from a seed, are
uniform. The scalar that batches this claim with the arithmetic claim is not treated, nor
anything after it in the stage. The chances are not added up. All of that belongs to the
composition of the stages.
-/

namespace PQZcash.Hinoki.RingSwitch.Gates

open PQZcash.Fields PQZcash.Hinoki.Bitz
open Finset

/-! ## Sums over a list, as sums over a range -/

/-- A sum over a list is the sum over its places. -/
theorem sumFrom_eq_sum_fin {α : Type} (term : ℕ → α → F128) (l : List α) (k : ℕ) :
    sumFrom term l k = ∑ t : Fin l.length, term (k + t) (l.get t) := by
  induction l generalizing k with
  | nil => simp [sumFrom]
  | cons x l ih =>
    rw [sumFrom, ih]
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, add_zero, List.get_cons_zero,
      Fin.val_succ]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [Nat.add_assoc, Nat.add_comm 1]
    rfl

/-- A sum over a list is the sum over a range that has its places, if the entry `d`, which
stands for an entry past the end, adds nothing. -/
theorem sumFrom_eq_sum_range {α : Type} (term : ℕ → α → F128) (d : α) (hd : ∀ j, term j d = 0)
    (l : List α) {n : ℕ} (hn : l.length ≤ n) :
    sumFrom term l 0 = ∑ i ∈ range n, term i (l.getD i d) := by
  rw [sumFrom_eq_sum_fin, ← sum_subset (range_mono hn) fun i _ hi => by
    rw [List.getD_eq_default _ _ (by simpa using hi), hd]]
  rw [sum_range]
  refine sum_congr rfl fun t _ => ?_
  rw [Nat.zero_add, List.getD_eq_getElem _ _ t.isLt]
  rfl

/-! ## The gates and the products, as tables -/

/-- A product of the circuit: the index of its gate, and the values of its two factors. -/
structure Product where
  /-- The index of the gate. -/
  gate : ℕ
  /-- The value of the left factor. -/
  left : F128
  /-- The value of the right factor. -/
  right : F128

/-- The products of the gates of a list, in their order, where the first gate has the index
`index`. -/
def productsFrom : List Read → ℕ → List Product
  | [], _ => []
  | gate :: rest, index =>
    match gate.factors with
    | some (left, right) =>
      { gate := index, left := left, right := right } :: productsFrom rest (index + 1)
    | none => productsFrom rest (index + 1)

/-- The products are as many as the gates that have one. -/
theorem length_productsFrom (gates : List Read) (index : ℕ) :
    (productsFrom gates index).length = (gates.filter (·.factors.isSome)).length := by
  induction gates generalizing index with
  | nil => rfl
  | cons gate rest ih =>
    rw [productsFrom]
    cases hfactors : gate.factors with
    | none => simp [hfactors, ih]
    | some factors => simp [hfactors, ih]

/-- **The sum that a pass is for, by parts**: the gates' outputs and forms, and the two factors
of the products. -/
theorem flat_eq (w : Projection) (gates : List Read) (index product : ℕ) :
    flat w gates index product
      = sumFrom (fun i gate => weight w.gate i * gate.sum) gates index
        + sumFrom
            (fun j p => weight w.product j * p.left
              + weight w.product j * (w.eta * weight w.gate p.gate) * p.right)
            (productsFrom gates index) product := by
  induction gates generalizing index product with
  | nil => simp [flat, sumFrom, productsFrom]
  | cons gate rest ih =>
    rw [flat, productsFrom, sumFrom]
    cases hfactors : gate.factors with
    | none =>
      simp only [ih]
      ring
    | some factors =>
      simp only [ih, sumFrom]
      ring

/-- **The errors of the gates, by parts**: the gates' outputs and forms, and the products of
the factors. -/
theorem sumFrom_error (g : ℕ → F128) (gates : List Read) (index product : ℕ) :
    sumFrom (fun i gate => g i * gate.error) gates index
      = sumFrom (fun i gate => g i * gate.sum) gates index
        + sumFrom (fun _ p => g p.gate * (p.left * p.right)) (productsFrom gates index)
            product := by
  induction gates generalizing index product with
  | nil => simp [sumFrom, productsFrom]
  | cons gate rest ih =>
    rw [sumFrom, sumFrom, productsFrom, Read.error]
    cases hfactors : gate.factors with
    | none =>
      simp only [ih (index + 1) product]
      ring
    | some factors =>
      simp only [ih (index + 1) (product + 1), sumFrom]
      ring

/-- A gate with no output, no form and no product, which stands for a gate past the end. -/
def Read.empty : Read := { sum := 0, factors := none, next := 0 }

/-- A product with factors of zero, which stands for a product past the end. -/
def Product.empty : Product := { gate := 0, left := 0, right := 0 }

/-- The products of the circuit at the committed bits, in the order of their gates. -/
def productsAt (c : Circuit) (bit : ℕ → F128) : List Product := productsFrom (gatesAt c bit) 0

/-- **The error of gate `i`** at the committed bits, zero for an index past the gates. -/
def errorAt (c : Circuit) (bit : ℕ → F128) (i : ℕ) : F128 :=
  ((gatesAt c bit).getD i Read.empty).error

/-- **The first table of the sumcheck**: the left factor of product `j` at the committed bits,
zero past the products. -/
def leftAt (c : Circuit) (bit : ℕ → F128) (j : ℕ) : F128 :=
  ((productsAt c bit).getD j Product.empty).left

/-- **The second table of the sumcheck**: the right factor of product `j` at the committed bits,
times the weight of the product's gate at the point that batches the gates. -/
def rightAt (c : Circuit) (bit : ℕ → F128) (point : List F128) (j : ℕ) : F128 :=
  eqAt point ((productsAt c bit).getD j Product.empty).gate
    * ((productsAt c bit).getD j Product.empty).right

/-- **The batch of the gates' outputs and forms** at a point: the sum, over the gates, of the
weight of the gate's index times the value of its output plus its form. -/
def linearAt (c : Circuit) (bit : ℕ → F128) (point : List F128) : F128 :=
  ∑ i ∈ range (2 ^ point.length), eqAt point i * ((gatesAt c bit).getD i Read.empty).sum

/-- There is a gate at the committed bits for each gate of the circuit. -/
theorem length_gatesAt (c : Circuit) (bit : ℕ → F128) : (gatesAt c bit).length = c.gates :=
  length_readGates c _ _

/-- The products at the committed bits are as many as the circuit counts. -/
theorem length_productsAt {c : Circuit} (hc : WellFormed c) (bit : ℕ → F128) :
    (productsAt c bit).length = c.products := by
  rw [productsAt, length_productsFrom]
  exact hc.products _ _

/-- **The sum of a pass with the weights of the stage**: the batch of the gates' outputs and
forms, plus `eta` times the left factors folded at the challenges of the rounds, plus `eta`
squared times the right factors, each with the weight of its gate, folded there. -/
theorem flat_projectionOf {c : Circuit} (hc : WellFormed c) (bit : ℕ → F128)
    {m : BinaryMessages} (hm : BinaryRead c.gates c.products m) :
    flat (projectionOf (· * ·) m) (gatesAt c bit) 0 0
      = linearAt c bit m.point
        + m.layer.join * foldAll (m.layer.rounds.map (·.challenge)) (leftAt c bit) 0
        + m.layer.join ^ 2
          * foldAll (m.layer.rounds.map (·.challenge)) (rightAt c bit m.point) 0 := by
  have hgates : (gatesAt c bit).length ≤ 2 ^ m.point.length := by
    rw [length_gatesAt, hm.point_length]
    exact le_two_pow_arity c.gates
  have hproducts : (productsAt c bit).length
      ≤ 2 ^ (m.layer.rounds.map (·.challenge)).length := by
    rw [length_productsAt hc, List.length_map, hm.rounds_length]
    exact le_two_pow_arity c.products
  have heta : (projectionOf (· * ·) m).eta = m.layer.join := rfl
  have hsum := sumFrom_eq_sum_range
    (fun i gate => weight (projectionOf (· * ·) m).gate i * gate.sum) Read.empty
    (fun j => by simp [Read.empty]) (gatesAt c bit) hgates
  have hfactors := sumFrom_eq_sum_range
    (fun j (p : Product) => weight (projectionOf (· * ·) m).product j * p.left
      + weight (projectionOf (· * ·) m).product j
        * ((projectionOf (· * ·) m).eta * weight (projectionOf (· * ·) m).gate p.gate)
        * p.right)
    Product.empty (fun j => by simp [Product.empty]) (productsAt c bit) hproducts
  rw [flat_eq, hsum, ← productsAt, hfactors, ← sum_eqAt_mul, ← sum_eqAt_mul, linearAt, mul_sum,
    mul_sum, add_assoc, ← sum_add_distrib]
  simp only [weight_gate_projectionOf, weight_product_projectionOf, heta, leftAt, rightAt]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun j _ => ?_)
  ring

/-- **The batch of the errors of the gates**: the batch of their outputs and forms, plus the sum
of the products of the two tables of the sumcheck. -/
theorem sum_errorAt {c : Circuit} (hc : WellFormed c) (bit : ℕ → F128) {point : List F128}
    {n : ℕ} (hgates : c.gates ≤ 2 ^ point.length) (hproducts : c.products ≤ 2 ^ n) :
    ∑ i ∈ range (2 ^ point.length), eqAt point i * errorAt c bit i
      = linearAt c bit point + total (leftAt c bit) (rightAt c bit point) n := by
  have hlength : (gatesAt c bit).length ≤ 2 ^ point.length := by
    rw [length_gatesAt]
    exact hgates
  have hlength' : (productsAt c bit).length ≤ 2 ^ n := by
    rw [length_productsAt hc]
    exact hproducts
  have herror := sumFrom_eq_sum_range (fun i gate => eqAt point i * gate.error) Read.empty
    (fun j => by simp [Read.empty, Read.error]) (gatesAt c bit) hlength
  have hsum := sumFrom_eq_sum_range (fun i gate => eqAt point i * gate.sum) Read.empty
    (fun j => by simp [Read.empty]) (gatesAt c bit) hlength
  have hproduct := sumFrom_eq_sum_range
    (fun _ (p : Product) => eqAt point p.gate * (p.left * p.right)) Product.empty
    (fun j => by simp [Product.empty]) (productsAt c bit) hlength'
  rw [sumFrom_error _ _ 0 0, hsum, ← productsAt, hproduct] at herror
  simp only [errorAt, linearAt, total, leftAt, rightAt]
  rw [← herror]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun j _ => ?_)
  ring

/-! ## The point that batches the gates -/

open Classical in
/-- **The points at which the errors of the gates batch to zero**: the gates do not all hold of
the committed bits, and the sum of their errors, each with the weight of its index at the
point, is zero. -/
noncomputable def gateSet (c : Circuit) (bit : ℕ → F128) :
    Finset (Fin (arity c.gates) → F128) :=
  {r | ¬ GatesHold c bit
    ∧ ∑ i ∈ range (2 ^ arity c.gates), eqAt (List.ofFn r) i * errorAt c bit i = 0}

/-- A gate that does not hold has an error that is not zero, at an index of a gate. -/
theorem exists_errorAt_ne_zero {c : Circuit} {bit : ℕ → F128} (h : ¬ GatesHold c bit) :
    ∃ i < 2 ^ arity c.gates, errorAt c bit i ≠ 0 := by
  by_contra hnone
  refine h fun gate hgate => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgate
  by_contra herror
  refine hnone ⟨i, ?_, ?_⟩
  · rw [length_gatesAt] at hi
    exact hi.trans_le (le_two_pow_arity c.gates)
  · rw [errorAt, List.getD_eq_getElem _ _ hi]
    exact herror

/-- **Schwartz–Zippel for the batch of the gates.** Of the `|F| ^ n` points that batch the
gates, where `n` is the number of bits of the index of a gate, no more than `n |F| ^ (n - 1)`
batch the errors of gates that do not all hold to zero. -/
theorem card_gateSet_mul_le (c : Circuit) (bit : ℕ → F128) :
    #(gateSet c bit) * Fintype.card F128
      ≤ arity c.gates * Fintype.card F128 ^ arity c.gates := by
  classical
  by_cases hgates : GatesHold c bit
  · rw [gateSet, filter_false_of_mem fun r _ hr => hr.1 hgates]
    simp
  · refine (Nat.mul_le_mul_right _ (card_le_card ?_)).trans
      (card_eqAt_vanish_le (exists_errorAt_ne_zero hgates))
    intro r hr
    rw [gateSet, mem_filter] at hr
    rw [mem_filter]
    exact ⟨mem_univ r, hr.2.2⟩

/-- A point is the list of its coordinates. -/
theorem ofFn_getD {n : ℕ} {point : List F128} (h : point.length = n) :
    List.ofFn (fun i : Fin n => point.getD i 0) = point := by
  subst h
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h2]

/-! ## The bound bits -/

/-- **The differences of the bound bits**: for each bound bit, the committed bit plus what it is
bound to. In characteristic two it is zero exactly if the two agree. -/
def differences (c : Circuit) (bit : ℕ → F128) : Fin (boundList c).length → F128 :=
  fun t => bit (c.address ((boundList c).get t).slot) + ((boundList c).get t).value bit

/-- The bound bits agree with what they are bound to exactly if their differences are zero. -/
theorem bindingsHold_iff (c : Circuit) (bit : ℕ → F128) :
    BindingsHold c bit ↔ differences c bit = 0 := by
  constructor
  · intro h
    funext t
    exact CharTwo.add_eq_zero.mpr (h _ (List.get_mem _ _))
  · intro h bound hbound
    obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hbound
    exact CharTwo.add_eq_zero.mp (congrFun h t)

/-! ## The weights that the claim gives the witness bits -/

/-- The table of the weights at a vertex has the size of the cube. -/
theorem size_unit (size index : ℕ) : (unit size index).size = size := by
  simp [unit]

/-- The table of the weights at a vertex is one at the vertex and zero elsewhere. -/
theorem getD_unit (size index k : ℕ) :
    (unit size index).getD k 0 = if k < size ∧ k = index then 1 else 0 := by
  by_cases hk : k < size
  · simp [unit, Array.getD_eq_getD_getElem?, hk]
  · simp [unit, Array.getD_eq_getD_getElem?, hk]

/-- **The weight of a place at a vertex of the grid**: one at the bit of that row and column,
and zero at every other bit. -/
theorem place_unit {rows columns address : ℕ} (hrows : 0 < rows)
    (haddress : address < rows * columns) (a : ℕ) :
    place (unit rows (address % rows)) (unit columns (address / rows)) a
      = if a = address then 1 else 0 := by
  rw [place, size_unit, getD_unit, getD_unit]
  by_cases h : a = address
  · subst h
    simp [Nat.mod_lt _ hrows, Nat.div_lt_of_lt_mul haddress]
  · by_cases hmod : a % rows = address % rows
    · have hdiv : a / rows ≠ address / rows := fun hdiv =>
        h (by rw [← Nat.div_add_mod a rows, ← Nat.div_add_mod address rows, hmod, hdiv])
      simp [h, hdiv]
    · simp [h, hmod]

/-- **The value of the claim's weights at a point** is the value that the gates and the
bindings give the witness bits: the sum, over the bits of the circuit, of the weight that the
gates give the bit times the weight of its place, plus the sum over the bound bits. So a pass
gives the weights that the gates give the bits. -/
theorem valueAt_binaryClaim {setup : Setup} {c : Circuit} (hcircuit : setup.circuit = some c)
    (gkrWords : ℕ) (m : BinaryMessages) (constant : F128) (weights rows columns : Array F128) :
    valueAt setup (binaryClaim (· * ·) c gkrWords m constant weights) rows columns
      = ∑ slot ∈ range c.bits,
          coefficient c (projectionOf (· * ·) m) slot * place rows columns (c.address slot)
        + sumFrom
            (fun index bound => weights.getD index 0
              * (place rows columns (c.address bound.slot) + bound.cell (place rows columns)))
            (boundList c) 0 := by
  have hlinear : c.linear (Scale.of (· * ·) (projectionOf (· * ·) m)) (projectionOf (· * ·) m)
      rows columns
      = ∑ slot ∈ range c.bits,
          coefficient c (projectionOf (· * ·) m) slot * place rows columns (c.address slot) := by
    have hsize : (c.slotValues (Scale.of (· * ·) (projectionOf (· * ·) m)).mul rows
        columns).size = c.bits := by
      simp [Circuit.slotValues]
    rw [Circuit.linear, pass_eq_sum, zero_mul, add_zero, hsize]
    refine sum_congr rfl fun slot hslot => ?_
    rw [mem_range] at hslot
    congr 1
    simp [Circuit.slotValues, Array.getD_eq_getD_getElem?, hslot, place, Scale.of, mul_comm]
  simp only [valueAt, binaryClaim, Claim.value, Claim.valueFrom, Claim.rowValues, Claim.ask,
    Setup.answers, hcircuit, Circuit.answer_eq, Circuit.answerBy, Weights.value,
    dot_boundSums, hlinear, Option.map_some, Option.getD_some]
  simp
  ring

/-- The sum of the bits, each with the weight of its place at a vertex, is the bit at the
vertex. -/
theorem sum_indicator_mul (bit : ℕ → F128) {n a : ℕ} (ha : a < n) :
    ∑ address ∈ range n, (if a = address then 1 else 0) * bit address = bit a := by
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, ha, ite_true]

/-- The bit of a cell that a bit is bound to, as a sum over the bits of the grid. -/
theorem sum_cell_indicator (bound : BoundBit) (bit : ℕ → F128) {n : ℕ}
    (h : ∀ cell width, bound.bits = .cell cell width → bound.offset < width →
      cell + bound.offset < n) :
    ∑ address ∈ range n, bound.cell (fun a => if a = address then 1 else 0) * bit address
      = bound.cell bit := by
  unfold BoundBit.cell
  cases hbits : bound.bits with
  | cell cell width =>
    by_cases hlt : bound.offset < width
    · simp only [hlt, ite_true]
      exact sum_indicator_mul bit (h cell width hbits hlt)
    · simp [hlt]
  | constant value => simp

/-- **The witness bits with the weights of the claim**: the bits of the circuit with the
weights that the gates give them, and the bound bits with their weights, each for its bit of
the circuit and for the bit of the cell that it is bound to. -/
theorem sum_weightAt_binaryClaim {setup : Setup} {c : Circuit}
    (hcircuit : setup.circuit = some c) (hc : WellFormed c)
    (hstop : c.stop ≤ 2 ^ setup.grid.logBits) (gkrWords : ℕ) (m : BinaryMessages)
    (constant : F128) (weights : Array F128) (bit : ℕ → F128) :
    ∑ address ∈ range (2 ^ setup.grid.logBits),
        weightAt setup (binaryClaim (· * ·) c gkrWords m constant weights) address * bit address
      = ∑ slot ∈ range c.bits,
          coefficient c (projectionOf (· * ·) m) slot * bit (c.address slot)
        + sumFrom
            (fun index bound => weights.getD index 0
              * (bit (c.address bound.slot) + bound.cell bit))
            (boundList c) 0 := by
  have hgrid : setup.grid.rows * setup.grid.columns = 2 ^ setup.grid.logBits := by
    rw [Grid.rows, Grid.columns, Grid.logBits, pow_add]
  have hrows : 0 < setup.grid.rows := Nat.pos_of_ne_zero (by simp [Grid.rows])
  -- The weight of a bit: the weights of the places are one at the bit and zero elsewhere.
  have hweight : ∀ address ∈ range (2 ^ setup.grid.logBits),
      weightAt setup (binaryClaim (· * ·) c gkrWords m constant weights) address * bit address
        = ∑ slot ∈ range c.bits, coefficient c (projectionOf (· * ·) m) slot
            * ((if c.address slot = address then 1 else 0) * bit address)
          + ∑ t : Fin (boundList c).length, weights.getD t 0
            * ((if c.address ((boundList c).get t).slot = address then 1 else 0) * bit address
              + ((boundList c).get t).cell (fun a => if a = address then 1 else 0)
                * bit address) := by
    intro address haddress
    rw [mem_range, ← hgrid] at haddress
    have hplace : place (unit setup.grid.rows (address % setup.grid.rows))
        (unit setup.grid.columns (address / setup.grid.rows))
        = fun a => if a = address then 1 else 0 :=
      funext fun a => place_unit hrows haddress a
    rw [weightAt, valueAt_binaryClaim hcircuit, hplace, sumFrom_eq_sum_fin, add_mul, sum_mul,
      sum_mul]
    refine congrArg₂ (· + ·) (sum_congr rfl fun slot _ => mul_assoc _ _ _)
      (sum_congr rfl fun t _ => ?_)
    rw [Nat.zero_add]
    ring
  rw [sum_congr rfl hweight, sum_add_distrib, sumFrom_eq_sum_fin]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [sum_comm]
    refine sum_congr rfl fun slot hslot => ?_
    rw [mem_range] at hslot
    rw [← mul_sum, sum_indicator_mul bit ((hc.address_lt slot hslot).trans_le hstop)]
  · rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    have hbound : (boundList c).get t ∈ boundList c := List.get_mem _ _
    rw [← mul_sum, sum_add_distrib,
      sum_indicator_mul bit
        ((hc.address_lt _ (hc.slot_lt _ hbound)).trans_le hstop),
      sum_cell_indicator _ bit fun cell width hbits hlt =>
        (hc.cell_lt _ hbound cell width hbits hlt).trans_le hstop,
      Nat.zero_add]

/-- **The value of the claim's weights at a point is that of the table of the bits' weights**:
the sum, over the bits of the witness grid, of the weight that the claim gives the bit times the
weight of its place at the point. So what the second part of the stage evaluates at the point
where its rounds end is the table that `ClaimHolds` sums the bits with. -/
theorem valueAt_eq_sum_weightAt {setup : Setup} {c : Circuit}
    (hcircuit : setup.circuit = some c) (hc : WellFormed c)
    (hstop : c.stop ≤ 2 ^ setup.grid.logBits) (gkrWords : ℕ) (m : BinaryMessages)
    (constant : F128) (weights rows columns : Array F128) :
    valueAt setup (binaryClaim (· * ·) c gkrWords m constant weights) rows columns
      = ∑ address ∈ range (2 ^ setup.grid.logBits),
        weightAt setup (binaryClaim (· * ·) c gkrWords m constant weights) address
          * place rows columns address := by
  rw [valueAt_binaryClaim hcircuit, sum_weightAt_binaryClaim hcircuit hc hstop]

/-- The words of the masks with weights that follow `size` zeros: the words from `size` on. -/
theorem sum_append_zeros (size : ℕ) (weights : Array F128) (mask : ℕ → F128) :
    ∑ word ∈ range (Array.replicate size (0 : F128) ++ weights).size,
        (Array.replicate size (0 : F128) ++ weights).getD word 0 * mask word
      = ∑ k ∈ range weights.size, weights.getD k 0 * mask (size + k) := by
  rw [Array.size_append, Array.size_replicate, sum_range_add]
  have hzero : ∑ word ∈ range size,
      (Array.replicate size (0 : F128) ++ weights).getD word 0 * mask word = 0 :=
    sum_eq_zero fun word hword => by
      rw [mem_range] at hword
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_append_left, hword]
  rw [hzero, zero_add]
  refine sum_congr rfl fun k _ => ?_
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_append_right]

/-! ## The claim, as an equation -/

/-- **What the linear term that the prover sent differs by** from the batch of the gates'
outputs and forms at the point that batches the gates. -/
def linearGap (c : Circuit) (bit masks : ℕ → F128) (point : List F128) (linear : F128) : F128 :=
  linear + masks 0 + linearAt c bit point

/-- **What the left child that the prover sent differs by** from the left factors folded at the
challenges of the rounds. -/
def leftGap (c : Circuit) (bit masks : ℕ → F128) (rounds : List Round) (left : F128) : F128 :=
  left + masks (1 + 2 * rounds.length) + foldAll (rounds.map (·.challenge)) (leftAt c bit) 0

/-- **What the right child that the prover sent differs by** from the right factors, each with
the weight of its gate, folded at the challenges of the rounds. -/
def rightGap (c : Circuit) (bit masks : ℕ → F128) (point : List F128) (rounds : List Round)
    (right : F128) : F128 :=
  right + masks (1 + 2 * rounds.length + 1)
    + foldAll (rounds.map (·.challenge)) (rightAt c bit point) 0

/-- **The three differences, joined** by the challenge `eta`: that of the linear term, `eta`
times that of the left child, and `eta` squared times that of the right child. -/
def joinedGap (c : Circuit) (bit masks : ℕ → F128) (point : List F128) (linear : F128)
    (layer : Layer) : F128 :=
  linearGap c bit masks point linear + layer.join * leftGap c bit masks layer.rounds layer.left
    + layer.join ^ 2 * rightGap c bit masks point layer.rounds layer.right

/-- **The claim of the binary circuit, as an equation.** If the claim holds of the committed
message, then the three differences joined, plus the four forms of the end, each times its
challenge, are the differences of the bound bits, each times its weight. The masks of the
sumcheck are the words of the masks after those of the BitZ reduction. -/
theorem eq_of_claimHolds {setup : Setup} {c : Circuit} {m : BinaryMessages}
    {weights : Array F128} {bit mask : ℕ → F128} (gkrWords : ℕ)
    (hcircuit : setup.circuit = some c) (hc : WellFormed c)
    (hstop : c.stop ≤ 2 ^ setup.grid.logBits) (hm : BinaryRead c.gates c.products m)
    (hclaim : ClaimHolds setup
      (binaryClaim (· * ·) c gkrWords m
        (c.constant (Scale.of (· * ·) (projectionOf (· * ·) m)) (projectionOf (· * ·) m))
        weights)
      bit mask) :
    joinedGap c bit (fun k => mask (gkrWords + k)) m.point m.linear m.layer
        + ∑ i : Fin 4, m.batch.getD i 0
          * checkValues m.linear m.layer (fun k => mask (gkrWords + k)) i
      = ∑ t : Fin (boundList c).length, weights.getD t 0 * differences c bit t := by
  have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
  -- The claim: the bits with their weights and the masks with theirs are the target.
  rw [ClaimHolds, sum_weightAt_binaryClaim hcircuit hc hstop] at hclaim
  have hmasks := sum_append_zeros gkrWords (binarySumcheck (· * ·) m).maskWeights mask
  have hvalue := eval_binarySumcheck m hm.batch_length fun k => mask (gkrWords + k)
  -- The bits of the circuit with the weights of the gates, and the constant, are a pass at the
  -- committed bits, which is the sum over the gates.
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
  -- The bound bits: the bit, the bit of the cell and the bit of the constant are the
  -- difference.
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
  simp only [binaryClaim] at hclaim
  rw [hmasks] at hclaim
  simp only [joinedGap, linearGap, leftGap, rightGap]
  simp only [joined] at hvalue
  linear_combination hpass - hvalue + hbound + hclaim
    + (c.constant (Scale.of (· * ·) (projectionOf (· * ·) m)) (projectionOf (· * ·) m)
      + (binarySumcheck (· * ·) m).target
      - sumFrom
          (fun index bound => weights.getD index 0
            * (bit (c.address bound.slot) + bound.cell bit))
          (boundList c) 0) * h2

/-! ## The part of the stage, put together -/

/-- **A challenge of the sumcheck over the binary circuit is in its set**, for the committed
bits, the words of the masks of the sumcheck, what went through the transcript, and the weights
of the bound bits. Each case is one challenge, or one block of them, with its set. The set of a
challenge is given by the committed bits and masks, and by what goes through the transcript
before the challenge. -/
inductive Hit (c : Circuit) (bit masks : ℕ → F128) (m : BinaryMessages)
    (weights : Array F128) : Prop
  /-- The point that batches the gates is in `gateSet`. -/
  | gates (h : (fun i : Fin (arity c.gates) => m.point.getD i 0) ∈ gateSet c bit)
  /-- The challenge of a round of the sumcheck is in its `roundSet`. The tables are the left
  factors of the products, and the right factors with the weights of their gates. -/
  | round
    (h : RoundHit masks (leftAt c bit) (rightAt c bit m.point) (m.linear + masks 0)
      m.layer.rounds 1)
  /-- The challenge of the sacrifice is in `sacrificeSet`. -/
  | sacrifice (h : m.layer.tau ∈ sacrificeSet masks (1 + 2 * m.layer.rounds.length))
  /-- The challenge that joins the two children with the linear term is in `joinSet`. -/
  | join
    (h : m.layer.join
      ∈ joinSet (linearGap c bit masks m.point m.linear)
        (leftGap c bit masks m.layer.rounds m.layer.left)
        (rightGap c bit masks m.point m.layer.rounds m.layer.right))
  /-- The four challenges that batch the forms of the end are in a hyperplane. -/
  | batch
    (h : (fun i : Fin 4 => m.batch.getD i 0)
      ∈ hyperplane (checkValues m.linear m.layer masks)
        (joinedGap c bit masks m.point m.linear m.layer))
  /-- The weights of the bound bits are in a hyperplane. -/
  | bindings
    (h : (fun t : Fin (boundList c).length => weights.getD t 0)
      ∈ hyperplane (differences c bit)
        (joinedGap c bit masks m.point m.linear m.layer
          + ∑ i : Fin 4, m.batch.getD i 0 * checkValues m.linear m.layer masks i))

/-- **The claim of the binary circuit holds only if the gates do.** Fix the committed bits and
masks. If the claim that the sumcheck over the products leaves holds of them, then *either* the
gates of the circuit hold of the committed bits and the bound bits agree with what they are
bound to, *or* a challenge of the sumcheck is in its set (`Hit`).

The circuit is one that `Circuit.read?` returns (`wellFormed_of_read?`), with all its bits in
the witness grid, and the messages are those of an accepted exchange (`of_binaryExchange`). The
claim is the stage's own, with the constant that a pass of the verifier gives. -/
theorem gates_of_binaryClaim {setup : Setup} {c : Circuit} {m : BinaryMessages}
    {weights : Array F128} {bit mask : ℕ → F128} (gkrWords : ℕ)
    (hcircuit : setup.circuit = some c) (hc : WellFormed c)
    (hstop : c.stop ≤ 2 ^ setup.grid.logBits) (hm : BinaryRead c.gates c.products m)
    (hclaim : ClaimHolds setup
      (binaryClaim (· * ·) c gkrWords m
        (c.constant (Scale.of (· * ·) (projectionOf (· * ·) m)) (projectionOf (· * ·) m))
        weights)
      bit mask) :
    (GatesHold c bit ∧ BindingsHold c bit)
      ∨ Hit c bit (fun k => mask (gkrWords + k)) m weights := by
  have heq := eq_of_claimHolds gkrWords hcircuit hc hstop hm hclaim
  generalize (fun k => mask (gkrWords + k)) = masks at heq ⊢
  -- The weights of the bound bits separate the differences of the bound bits from the rest.
  by_cases hbound : differences c bit = 0
  swap
  · refine Or.inr (.bindings ?_)
    rw [hyperplane, mem_filter]
    exact ⟨mem_univ _, hbound, heq.symm⟩
  rw [hbound] at heq
  simp only [Pi.zero_apply, mul_zero, sum_const_zero] at heq
  -- The four challenges separate the forms of the end.
  by_cases hchecks : checkValues m.linear m.layer masks = 0
  swap
  · refine Or.inr (.batch ?_)
    rw [hyperplane, mem_filter]
    exact ⟨mem_univ _, hchecks, (CharTwo.add_eq_zero.mp heq).symm⟩
  rw [hchecks] at heq
  simp only [Pi.zero_apply, mul_zero, sum_const_zero, add_zero] at heq
  -- The challenge that joins separates the linear term and the two children.
  by_cases hgaps : linearGap c bit masks m.point m.linear = 0
      ∧ leftGap c bit masks m.layer.rounds m.layer.left = 0
      ∧ rightGap c bit masks m.point m.layer.rounds m.layer.right = 0
  swap
  · refine Or.inr (.join ?_)
    rw [joinSet, mem_filter]
    refine ⟨mem_univ _, ?_, heq⟩
    by_contra hnone
    exact hgaps ⟨by_contra fun h => hnone (Or.inl h), by_contra fun h => hnone (Or.inr (Or.inl h)),
      by_contra fun h => hnone (Or.inr (Or.inr h))⟩
  obtain ⟨hlinear, hleft, hright⟩ := hgaps
  -- The four forms of the end are zero, so the claim after the rounds is the product of the
  -- two children, unless the sacrifice passes a wrong triple.
  have hproduct : (endChecks m.linear m.layer).product.eval masks = 0 := congrFun hchecks 0
  have hfirst : (endChecks m.linear m.layer).first.eval masks = 0 := congrFun hchecks 1
  have hsecond : (endChecks m.linear m.layer).second.eval masks = 0 := congrFun hchecks 2
  have hthird : (endChecks m.linear m.layer).third.eval masks = 0 := congrFun hchecks 3
  rcases claim_of_layerChecks hproduct hfirst hsecond hthird with hlast | htau
  swap
  · exact Or.inr (.sacrifice htau)
  -- The children are the two tables folded at the challenges of the rounds, so the claim
  -- before the rounds is the sum of the products of the tables, unless a round passes.
  have hend : (binaryRounds (· * ·) (Affine.masked m.linear 0) m.layer.rounds 1).eval masks
      = total (foldAll (m.layer.rounds.map (·.challenge)) (leftAt c bit))
        (foldAll (m.layer.rounds.map (·.challenge)) (rightAt c bit m.point)) 0 := by
    rw [total, pow_zero, sum_range_one, ← CharTwo.add_eq_zero.mp hleft,
      ← CharTwo.add_eq_zero.mp hright]
    exact hlast
  rcases claim_of_binaryRounds masks _ _ _ _ _ hend with hsum | hround
  swap
  · rw [Affine.eval_masked] at hround
    exact Or.inr (.round hround)
  rw [Affine.eval_masked] at hsum
  -- With the linear term, that is the batch of the errors of the gates.
  have herror : ∑ i ∈ range (2 ^ m.point.length), eqAt m.point i * errorAt c bit i = 0 := by
    rw [sum_errorAt hc bit (hm.point_length ▸ le_two_pow_arity c.gates)
      (hm.rounds_length ▸ le_two_pow_arity c.products), ← hsum, add_comm]
    exact hlinear
  by_cases hgates : GatesHold c bit
  · exact Or.inl ⟨hgates, (bindingsHold_iff c bit).mpr hbound⟩
  · refine Or.inr (.gates ?_)
    classical
    rw [gateSet, mem_filter, ofFn_getD hm.point_length, ← hm.point_length]
    exact ⟨mem_univ _, hgates, herror⟩

/-! ## The claim that the stage leaves -/

/-- **The binary circuit that the stage takes from a key is well formed**: it is one that
`Circuit.read?` returned. -/
theorem wellFormed_of_ringSwitchSetup? {key : Key} {setup : Setup} {c : Circuit}
    (hsetup : key.ringSwitchSetup? = some setup) (hcircuit : setup.circuit = some c) :
    WellFormed c := by
  unfold Key.ringSwitchSetup? at hsetup
  obtain ⟨layout, -, hsetup⟩ := Option.bind_eq_some_iff.mp hsetup
  split at hsetup
  · rw [Option.some.injEq] at hsetup
    rw [← hsetup] at hcircuit
    exact absurd hcircuit (by simp)
  · obtain ⟨found, hread, hsetup⟩ := Option.map_eq_some_iff.mp hsetup
    rw [← hsetup, Option.some.injEq] at hcircuit
    rw [← hcircuit]
    exact wellFormed_of_read? hread

end PQZcash.Hinoki.RingSwitch.Gates
