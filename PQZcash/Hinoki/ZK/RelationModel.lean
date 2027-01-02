module

public import PQZcash.Hinoki.Spec.Keygen.Relation
public import PQZcash.Hinoki.ZK.GateData
public import PQZcash.Hinoki.ZK.PallasSum

@[expose] public section

/-!
# The limbs and the binary circuit of a relation record

The profile bounds take the limbs of the witness slots and the binary circuit as parameters
(`limbs`, `circuit`), with hypotheses on their dimensions. This file defines both as functions
of a relation record `Spec.Relation` (`Spec/Keygen/Relation.lean`) and proves the dimension
hypotheses from the executable test `Relation.WF`.

## The objects

* `limbs R`: slot `i` with `w` bits from bit `a` has the limbs of 20 bits at `a`, `a + 20`, …,
  the last one with the bits that remain. `slotVal_limbs`: the integer that the model reads for
  the slot is the integer of those `w` bits, `bitsVal b a w`.
* `circuit R`: the gates, products and bindings of the record as affine forms in the bits of the
  grid. A logical wire is the bit at its address; a derived wire is replaced by its form; the
  gates and the products are numbered by the `index` and the `slot` of the record, which is the
  order of the gate weights and of the product tables. It does not depend on the statement, the
  header or the binding points.

## The dimension facts

For a relation with `R.WF p d`:

* `limbs_slot`, `limbs_pos`, `limbs_width`, `limbs_address`, `limbs_length`: the hypotheses
  `hslot hpos hwidth hlimb hlen` of the profile bounds, with `p.columns * 2 ^ p.rowLog` and
  `2 ^ d.columnBits` for the numerals.
* `circuit_wellFormed`, `circuit_below`: the hypotheses `hshape` and `hread`, with
  `d.productLog` and `p.fieldBits`.

## What is not shown

That `circuit R` holds on the bits of a satisfying grid (`hcirc`) and that the Pallas equations
of `R` are the gate sum of the model (`hrel`) are not proved here; `RelationBinary.lean` and
`RelationGate.lean` reduce them to statements about the record. Nothing here says that `R` is
the relation of a key: the statements are about any record that passes the test.
-/

namespace PQZcash.Hinoki.ZK.RelationModel

open PQZcash.Hinoki.Spec (Relation Profile Dimensions ceilLg)
open PQZcash.Hinoki.ZK.Checks

/-! ## What the test gives -/

section Test

variable {p : Profile} {d : Dimensions} {R : Relation}

/-- A relation that passes the test passes its three parts. -/
theorem wf_iff : R.WF p d ↔ R.fieldOk p = true ∧ R.binaryOk = true ∧ R.dimensions = d := by
  simp [Relation.WF, Relation.wf, and_assoc]

/-- The number of grid bits of a relation that passes the field test is that of the profile. -/
theorem bits_eq (h : R.fieldOk p = true) : R.bits = p.fieldBits := by
  simp only [Relation.fieldOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1

/-- Each slot of a relation that passes the field test has at most 255 bits, and if it has a
bit it is inside the arithmetic columns. The test does not place a slot of width zero in the
columns, so the second bound is stated for a positive width. -/
theorem slot_bounds (h : R.fieldOk p = true) {s : Relation.Slot} (hs : s ∈ R.slots.toList) :
    s.width ≤ 255 ∧ (0 < s.width → s.bit + s.width ≤ p.columns * 2 ^ p.rowLog) := by
  simp only [Relation.fieldOk, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem,
    decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  have := h.1.1.1.1.1.1.2 s (Array.mem_toList_iff.mp hs)
  exact ⟨this.1.1, fun hpos => this.1.2.resolve_left (Nat.ne_of_gt hpos)⟩

/-- `n` is at most two to the power `ceilLg n`. -/
theorem le_two_pow_ceilLg (n : ℕ) : n ≤ 2 ^ ceilLg n := by
  unfold ceilLg
  split
  · simpa using ‹n ≤ 1›
  · have := Nat.lt_log2_self (n := n - 1)
    omega

end Test

/-! ## Limbs -/

/-- The limbs of slot number `i`: 20 bits each, in order, the last one with the bits that
remain. -/
def slotLimbs (i : ℕ) (s : Relation.Slot) : List Limb :=
  (List.range ((s.width + 19) / 20)).map fun k =>
    ⟨i, s.bit + 20 * k, min 20 (s.width - 20 * k), k⟩

/-- The limbs of the slots of the relation. -/
def limbs (R : Relation) : List Limb :=
  R.slots.toList.zipIdx.flatMap fun x => slotLimbs x.2 x.1

/-- A limb of the relation is limb `k` of a slot `s` with number `i`. -/
theorem mem_limbs {R : Relation} {l : Limb} (h : l ∈ limbs R) :
    ∃ s ∈ R.slots.toList, ∃ k, l.slot < R.slots.size ∧ 20 * k < s.width ∧
      l.address = s.bit + 20 * k ∧ l.width = min 20 (s.width - 20 * k) ∧ l.pos = k := by
  simp only [limbs, List.mem_flatMap, slotLimbs, List.mem_map, List.mem_range] at h
  obtain ⟨⟨s, i⟩, hsi, k, hk, rfl⟩ := h
  have hi := List.mem_zipIdx' hsi
  have hk' : k < (s.width + 19) / 20 := hk
  exact ⟨s, hi.2 ▸ List.getElem_mem hi.1, k, by simpa using hi.1, by omega, rfl, rfl, rfl⟩

/-- The number of limbs is the count of the record. -/
theorem limbs_length_eq (R : Relation) : (limbs R).length = R.limbCount := by
  have h : ∀ (l : List Relation.Slot) (n : ℕ),
      ((l.zipIdx n).flatMap fun x => slotLimbs x.2 x.1).length =
        (l.map fun s => (s.width + 19) / 20).sum := by
    intro l
    induction l with
    | nil => intro n; rfl
    | cons s l ih =>
      intro n
      rw [List.zipIdx_cons, List.flatMap_cons, List.length_append, ih (n + 1), List.map_cons,
        List.sum_cons]
      simp [slotLimbs]
  exact h _ 0

section LimbFacts

variable {p : Profile} {d : Dimensions} {R : Relation}

/-- `hslot`: the slot of a limb is a slot of the relation. -/
theorem limbs_slot : ∀ l ∈ limbs R, l.slot < R.slots.size := fun _ h => by
  obtain ⟨_, _, _, h, -⟩ := mem_limbs h
  exact h

/-- `hpos`: a limb and the 13 digits of a weight stay in 25 columns. -/
theorem limbs_pos (h : R.WF p d) : ∀ l ∈ limbs R, l.pos + 13 ≤ 25 := fun l hl => by
  obtain ⟨s, hs, k, -, hk, -, -, rfl⟩ := mem_limbs hl
  have := (slot_bounds (wf_iff.mp h).1 hs).1
  omega

/-- `hwidth`: a limb has at most 20 bits. -/
theorem limbs_width : ∀ l ∈ limbs R, l.width ≤ 20 := fun l hl => by
  obtain ⟨s, -, k, -, -, -, hw, -⟩ := mem_limbs hl
  omega

/-- `hlimb`: the bits of a limb are in the arithmetic columns of the grid. -/
theorem limbs_address (h : R.WF p d) :
    ∀ l ∈ limbs R, l.address + l.width ≤ p.columns * 2 ^ p.rowLog := fun l hl => by
  obtain ⟨s, hs, k, -, hk, ha, hw, -⟩ := mem_limbs hl
  have := (slot_bounds (wf_iff.mp h).1 hs).2 (Nat.zero_lt_of_lt hk)
  omega

/-- `hlen`: the column sums of the limbs fit the column bits of the dimensions. -/
theorem limbs_length (h : R.WF p d) :
    (limbs R).length * (2 ^ 20 - 1) ^ 2 < 2 ^ d.columnBits := by
  have hd := (wf_iff.mp h).2.2
  have hc : d.columnBits = (R.limbCount * 1048575 ^ 2).log2 + 1 := by
    rw [← hd]
    rfl
  rw [limbs_length_eq, hc]
  exact Nat.lt_log2_self

end LimbFacts

/-! ## The integer of a slot -/

section SlotValue

variable (b : ℕ → Bool)

/-- The integer of the `w` bits from bit `a`, lowest bit first. -/
def bitsVal (a w : ℕ) : ℕ := termSum b (limbTerms w a 1)

/-- The integer of `m + n` bits is the integer of the first `m` plus `2 ^ m` times the integer
of the next `n`. -/
theorem bitsVal_add (a m n : ℕ) :
    bitsVal b a (m + n) = bitsVal b a m + 2 ^ m * bitsVal b (a + m) n := by
  simp only [bitsVal, limbTerms, termSum, List.range_add, List.map_append, List.map_map,
    List.sum_append, mul_one]
  congr 1
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, Nat.add_assoc, pow_add]
  split <;> simp

/-- The limbs of a slot of `w` bits from bit `a`, at their positions, sum to the integer of
its bits. -/
theorem sum_slotLimbs : ∀ (n a w : ℕ), w ≤ 20 * n →
    ((List.range n).map fun k =>
      2 ^ (20 * k) * bitsVal b (a + 20 * k) (min 20 (w - 20 * k))).sum = bitsVal b a w
  | 0, a, w, h => by
    have hw : w = 0 := by omega
    simp [hw, bitsVal, limbTerms, termSum]
  | n + 1, a, w, h => by
    have ih := sum_slotLimbs n (a + 20) (w - 20) (by omega)
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    have hstep : ((List.range n).map
        ((fun k => 2 ^ (20 * k) * bitsVal b (a + 20 * k) (min 20 (w - 20 * k))) ∘ Nat.succ)).sum =
        2 ^ 20 * ((List.range n).map fun k =>
          2 ^ (20 * k) * bitsVal b (a + 20 + 20 * k) (min 20 (w - 20 - 20 * k))).sum := by
      rw [← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
      have e1 : a + 20 * (k + 1) = a + 20 + 20 * k := by omega
      have e2 : w - 20 * (k + 1) = w - 20 - 20 * k := by omega
      simp only [Function.comp_apply, Nat.succ_eq_add_one, e1, e2]
      rw [show 20 * (k + 1) = 20 + 20 * k by omega, pow_add, mul_assoc]
    rw [hstep, ih]
    by_cases hw : w ≤ 20
    · have h0 : w - 20 = 0 := by omega
      simp [h0, Nat.min_eq_right hw, bitsVal, limbTerms, termSum]
    · have hsplit := bitsVal_add b a 20 (w - 20)
      rw [show 20 + (w - 20) = w by omega] at hsplit
      simp [hsplit, Nat.min_eq_left (by omega : 20 ≤ w)]

end SlotValue

/-- **The integer that the model reads for a slot is the integer of its bits.** For a slot of
the relation, the sum of its limbs at their positions (`slotVal` at 20 bits per position) is
the integer of the `width` bits from `bit`; for an index that is no slot it is zero. No
hypothesis on the relation is needed. -/
theorem slotVal_limbs (R : Relation) (b : ℕ → Bool) (s₀ : ℕ) :
    slotVal 20 b (limbs R) s₀ = ((R.slots[s₀]?).map fun s => bitsVal b s.bit s.width).getD 0 := by
  have key : ∀ (l : List Relation.Slot) (n : ℕ),
      ((((l.zipIdx n).flatMap fun x => slotLimbs x.2 x.1).filter fun l => l.slot = s₀).map
        fun l => 2 ^ (20 * l.pos) * limbVal b l).sum =
        if n ≤ s₀ then ((l[s₀ - n]?).map fun s => bitsVal b s.bit s.width).getD 0 else 0 := by
    intro l
    induction l with
    | nil =>
      intro n
      simp
    | cons s l ih =>
      intro n
      rw [List.zipIdx_cons, List.flatMap_cons, List.filter_append, List.map_append,
        List.sum_append, ih (n + 1)]
      by_cases hn : n = s₀
      · subst hn
        have hfilter : ((slotLimbs n s).filter fun l => l.slot = n) = slotLimbs n s :=
          List.filter_eq_self.mpr fun l hl => by
            simp only [slotLimbs, List.mem_map] at hl
            obtain ⟨k, -, rfl⟩ := hl
            simp
        have hsum := sum_slotLimbs b ((s.width + 19) / 20) s.bit s.width (by omega)
        rw [hfilter]
        simp only [slotLimbs, List.map_map]
        simpa [Function.comp_def, limbVal, bitsVal] using hsum
      · have hfilter : ((slotLimbs n s).filter fun l => l.slot = s₀) = [] :=
          List.filter_eq_nil_iff.mpr fun l hl => by
            simp only [slotLimbs, List.mem_map] at hl
            obtain ⟨k, -, rfl⟩ := hl
            simpa using hn
        rw [hfilter]
        by_cases hlt : n < s₀
        · have e : s₀ - n = (s₀ - (n + 1)) + 1 := by omega
          simp [le_of_lt hlt, e, show n + 1 ≤ s₀ from hlt]
        · have h1 : ¬ n ≤ s₀ := by omega
          have h2 : ¬ n + 1 ≤ s₀ := by omega
          simp [h1, h2]
  have := key R.slots.toList 0
  simpa [slotVal, limbs] using this

/-! ## Forms -/

section Forms

variable {K : Type} [CommRing K]

/-- The form zero. -/
def zeroForm : Form K := ⟨0, fun _ => 0⟩

/-- The form of the bit at address `a`. -/
def bitForm (a : ℕ) : Form K := ⟨0, fun x => if x = a then 1 else 0⟩

/-- The constant form of a Boolean. -/
def constForm (c : Bool) : Form K := ⟨if c then 1 else 0, fun _ => 0⟩

/-- The zero form has no coefficient. -/
theorem zeroForm_below (n : ℕ) : (zeroForm : Form K).Below n := fun _ _ => rfl

/-- A constant form has no coefficient. -/
theorem constForm_below (c : Bool) (n : ℕ) : (constForm c : Form K).Below n := fun _ _ => rfl

/-- The form of a bit below `n` is below `n`. -/
theorem bitForm_below {a n : ℕ} (h : a < n) : (bitForm a : Form K).Below n := fun x hx => by
  show (if x = a then (1 : K) else 0) = 0
  split
  · omega
  · rfl

/-- The sum of two forms below `n` is below `n`. -/
theorem add_below {f g : Form K} {n : ℕ} (hf : f.Below n) (hg : g.Below n) :
    (f.add g).Below n := fun a ha => by
  simp only [Form.add, hf a ha, hg a ha, add_zero]

variable (K) (R : Relation)

/-- The grid bit of logical wire `i`. -/
def addr (i : ℕ) : ℕ := R.address.getD i 0

/-- The form of a wire: the bit of a logical wire, or the form `aux[j]` of derived wire `j`. -/
def wireForm (aux : List (Form K)) : Relation.Wire → Form K
  | .grid i => bitForm (addr R i)
  | .derived j => aux.getD j zeroForm

/-- The form of a binary form of the record in the grid bits, given the forms `aux` of the
derived wires: its constant plus the forms of its wires. -/
def formOf (aux : List (Form K)) (f : Relation.Form) : Form K :=
  f.wires.toList.foldl (fun acc w => acc.add (wireForm K R aux w)) (constForm f.const)

/-- The forms of the derived wires in the grid bits, each built from the earlier ones. -/
def derivedForms : List (Form K) :=
  R.derived.toList.foldl (fun aux f => aux ++ [formOf K R aux f]) []

/-- The form of a gate that must equal the sum of its products: its output bit plus its affine
part. -/
def gateForm (g : Relation.Gate) : Form K :=
  (bitForm (addr R g.output)).add (formOf K R (derivedForms K R) g.linear)

/-- The form of bit `j` of a binding: the wire plus the bit or the constant it is bound to. A
wire beyond the width of a cell is bound to zero. -/
def bindingBit (b : Relation.Binding) (j : ℕ) : Form K :=
  (bitForm (addr R (b.start + j))).add
    (match b.source with
    | .cell bit width => if j < width then bitForm (bit + j) else zeroForm
    | .constant v => constForm (v.testBit j))

/-- The forms of the bindings, one for each bound wire, in the order of the binding weights. -/
def bindingForms : List (Form K) :=
  R.bindings.toList.flatMap fun b => (List.range b.width).map (bindingBit K R b)

/-- The gate with index `g` in the order of the gate weights. -/
def gateAt (g : ℕ) : Option Relation.Gate := R.gates.toList.find? fun x => x.index == g

/-- The gate and the operands of the product with index `i` in the order of the product
tables. -/
def factorsAt (i : ℕ) : Option (Relation.Gate × Relation.Factors) :=
  R.gates.toList.findSome? fun x =>
    x.product.bind fun f => if f.slot == i then some (x, f) else none

/-- The binary circuit of the relation, as the binary gate reduction reads it: gate `g` and
product `i` are those with `index = g` and `slot = i`. An index that no gate or product has
gives the zero form; for a relation that passes the test there is none below the counts. -/
def circuit : Circuit K where
  gates := R.gates.size
  products := R.productCount
  gateOf i := ((factorsAt R i).map fun x => x.1.index).getD 0
  linear g := ((gateAt R g).map (gateForm K R)).getD zeroForm
  left i := ((factorsAt R i).map fun x => formOf K R (derivedForms K R) x.2.left).getD zeroForm
  right i := ((factorsAt R i).map fun x => formOf K R (derivedForms K R) x.2.right).getD zeroForm
  bindings := (bindingForms K R).length
  binding k := (bindingForms K R).getD k zeroForm

end Forms

/-! ## What the binary test gives -/

section BinaryTest

variable {R : Relation}

/-- A logical wire of a form that passes `formOk` exists. -/
theorem formOk_grid {limit : ℕ} {f : Relation.Form} (h : R.formOk limit f = true) {i : ℕ}
    (hi : Relation.Wire.grid i ∈ f.wires.toList) : i < R.address.size := by
  unfold Relation.formOk at h
  simpa using Array.all_eq_true_iff_forall_mem.mp h _ (Array.mem_toList_iff.mp hi)

/-- What the dimension facts use of the binary test. -/
structure BinaryFacts (R : Relation) : Prop where
  /-- The cells that bindings name end in the grid. -/
  wordBase_le : R.wordBase ≤ R.bits
  /-- Each logical wire is a bit of the grid. -/
  address_lt : ∀ a ∈ R.address.toList, a < R.bits
  /-- Each derived wire is a form over existing logical wires. -/
  derived : ∀ f ∈ R.derived.toList, ∃ limit, R.formOk limit f = true
  /-- The index of each gate is below the number of gates. -/
  index_lt : ∀ g ∈ R.gates.toList, g.index < R.gates.size
  /-- The output of each gate is a logical wire. -/
  output_lt : ∀ g ∈ R.gates.toList, g.output < R.address.size
  /-- The affine part of each gate is a form over existing logical wires. -/
  linear : ∀ g ∈ R.gates.toList, R.formOk g.stop g.linear = true
  /-- The operands of each product are forms over existing logical wires. -/
  factors : ∀ g ∈ R.gates.toList, ∀ f, g.product = some f →
    R.formOk g.stop f.left = true ∧ R.formOk g.stop f.right = true
  /-- The wires of each binding exist. -/
  binding_wires : ∀ b ∈ R.bindings.toList, b.start + b.width ≤ R.address.size
  /-- The cell of each binding is in the cells that bindings name. -/
  binding_cell : ∀ b ∈ R.bindings.toList, ∀ bit width, b.source = .cell bit width →
    ∀ j < width, bit + j < R.wordBase

/-- A relation that passes the binary test has the facts above. -/
theorem binaryFacts (h : R.binaryOk = true) : BinaryFacts R := by
  simp only [Relation.binaryOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Array.all_eq_true_iff_forall_mem, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩, h7⟩, h8⟩, -⟩, -⟩, h11⟩, -⟩ := h
  refine ⟨by omega, fun a ha => h5 a (Array.mem_toList_iff.mp ha), fun f hf => ?_,
    fun g hg => (h8 g (Array.mem_toList_iff.mp hg)).1.1.1.1,
    fun g hg => (h8 g (Array.mem_toList_iff.mp hg)).1.1.1.2,
    fun g hg => (h8 g (Array.mem_toList_iff.mp hg)).1.2, fun g hg f hf => ?_,
    fun b hb => (h11 b (Array.mem_toList_iff.mp hb)).1.2, fun b hb bit width hs j hj => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
    have hi' : i < R.derived.size := by simpa using hi
    refine ⟨i, ?_⟩
    have := h7 i hi'
    rwa [getElem!_pos R.derived i hi'] at this
  · have := (h8 g (Array.mem_toList_iff.mp hg)).2
    rw [hf] at this
    simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.2, this.2⟩
  · have := (h11 b (Array.mem_toList_iff.mp hb)).2
    rw [hs] at this
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    rcases this.2 with h0 | h0
    · omega
    · omega

end BinaryTest

/-! ## The dimension facts of the circuit -/

section CircuitFacts

variable {K : Type} [CommRing K] {p : Profile} {d : Dimensions} {R : Relation}

/-- A form below `n` is below any `m` from `n` on. -/
theorem below_mono {f : Form K} {n m : ℕ} (h : f.Below n) (hnm : n ≤ m) : f.Below m :=
  fun a ha => h a (hnm.trans ha)

/-- A circuit below `n` is below any `m` from `n` on. -/
theorem circuit_below_mono {c : Circuit K} {n m : ℕ} (h : c.Below n) (hnm : n ≤ m) :
    c.Below m :=
  ⟨fun g hg => below_mono (h.linear g hg) hnm, fun i hi => below_mono (h.left i hi) hnm,
    fun i hi => below_mono (h.right i hi) hnm, fun k hk => below_mono (h.binding k hk) hnm⟩

/-- The bit of an existing logical wire is a bit of the grid. -/
theorem addr_lt (B : BinaryFacts R) {i : ℕ} (hi : i < R.address.size) : addr R i < R.bits := by
  have : addr R i = R.address[i] := by simp [addr, hi]
  rw [this]
  exact B.address_lt _ (by simp)

/-- An entry of a list of forms below `n`, or the zero form, is below `n`. -/
theorem getD_below {aux : List (Form K)} {n : ℕ} (haux : ∀ f ∈ aux, f.Below n) (j : ℕ) :
    (aux.getD j zeroForm).Below n := by
  rw [List.getD_eq_getElem?_getD]
  cases h : aux[j]? with
  | none => exact zeroForm_below n
  | some f => exact haux f (List.mem_of_getElem? h)

/-- The form of a binary form that passes `formOk` reads grid bits only, when the forms of the
derived wires do. -/
theorem formOf_below (B : BinaryFacts R) {aux : List (Form K)}
    (haux : ∀ f ∈ aux, f.Below R.bits) {limit : ℕ} {f : Relation.Form}
    (hf : R.formOk limit f = true) : (formOf K R aux f).Below R.bits := by
  have key : ∀ (ws : List Relation.Wire) (init : Form K), init.Below R.bits →
      (∀ i, Relation.Wire.grid i ∈ ws → i < R.address.size) →
      (ws.foldl (fun acc w => acc.add (wireForm K R aux w)) init).Below R.bits := by
    intro ws
    induction ws with
    | nil => intro init h _; exact h
    | cons w ws ih =>
      intro init h hw
      refine ih _ (add_below h ?_) fun i hi => hw i (List.mem_cons_of_mem _ hi)
      cases w with
      | grid i => exact bitForm_below (addr_lt B (hw i List.mem_cons_self))
      | derived j => exact getD_below haux j
  exact key _ _ (constForm_below _ _) fun i hi => formOk_grid hf hi

/-- The forms of the derived wires read grid bits only. -/
theorem derivedForms_below (B : BinaryFacts R) : ∀ f ∈ derivedForms K R, f.Below R.bits := by
  have key : ∀ (ds : List Relation.Form) (aux : List (Form K)),
      (∀ f ∈ aux, f.Below R.bits) → (∀ f ∈ ds, ∃ limit, R.formOk limit f = true) →
      ∀ f ∈ ds.foldl (fun aux f => aux ++ [formOf K R aux f]) aux, f.Below R.bits := by
    intro ds
    induction ds with
    | nil => intro aux h _; exact h
    | cons x ds ih =>
      intro aux h hd
      refine ih _ (fun f hf => ?_) fun f hf => hd f (List.mem_cons_of_mem _ hf)
      rcases List.mem_append.mp hf with hf | hf
      · exact h f hf
      · obtain ⟨limit, hx⟩ := hd x List.mem_cons_self
        rw [List.mem_singleton.mp hf]
        exact formOf_below B h hx
  exact key _ _ (by simp) B.derived

/-- The form of a gate of the relation reads grid bits only. -/
theorem gateForm_below (B : BinaryFacts R) {g : Relation.Gate} (hg : g ∈ R.gates.toList) :
    (gateForm K R g).Below R.bits :=
  add_below (bitForm_below (addr_lt B (B.output_lt g hg)))
    (formOf_below B (derivedForms_below B) (B.linear g hg))

/-- What `factorsAt` finds is a gate of the relation and its product. -/
theorem factorsAt_some {i : ℕ} {x : Relation.Gate × Relation.Factors}
    (h : factorsAt R i = some x) : x.1 ∈ R.gates.toList ∧ x.1.product = some x.2 := by
  obtain ⟨g, hg, hx⟩ := List.exists_of_findSome?_eq_some h
  cases hp : g.product with
  | none => simp [hp] at hx
  | some f =>
    simp only [hp, Option.bind_some] at hx
    split at hx
    · cases hx
      exact ⟨hg, hp⟩
    · cases hx

/-- A form of the bindings reads grid bits only. -/
theorem bindingForms_below (B : BinaryFacts R) : ∀ f ∈ bindingForms K R, f.Below R.bits := by
  intro f hf
  simp only [bindingForms, List.mem_flatMap, List.mem_map, List.mem_range] at hf
  obtain ⟨b, hb, j, hj, rfl⟩ := hf
  have hw := B.binding_wires b hb
  refine add_below (bitForm_below (addr_lt B (by omega))) ?_
  cases hs : b.source with
  | cell bit width =>
    show (if j < width then bitForm (bit + j) else zeroForm : Form K).Below R.bits
    split
    · exact bitForm_below (lt_of_lt_of_le (B.binding_cell b hb bit width hs j ‹_›) B.wordBase_le)
    · exact zeroForm_below _
  | constant v => exact constForm_below _ _

/-- `hread`: no form of the circuit reads a bit from the grid bits of the profile on. -/
theorem circuit_below (h : R.WF p d) : (circuit K R).Below p.fieldBits := by
  have hb := bits_eq (wf_iff.mp h).1
  have B := binaryFacts (wf_iff.mp h).2.1
  rw [← hb]
  refine ⟨fun g _ => ?_, fun i _ => ?_, fun i _ => ?_, fun k _ => ?_⟩
  · show (((gateAt R g).map (gateForm K R)).getD zeroForm).Below R.bits
    cases hg : gateAt R g with
    | none => exact zeroForm_below _
    | some x => exact gateForm_below B (List.mem_of_find?_eq_some hg)
  · show (((factorsAt R i).map fun x => formOf K R (derivedForms K R) x.2.left).getD
      zeroForm).Below R.bits
    cases hx : factorsAt R i with
    | none => exact zeroForm_below _
    | some x =>
      obtain ⟨hg, hp⟩ := factorsAt_some hx
      exact formOf_below B (derivedForms_below B) (B.factors _ hg _ hp).1
  · show (((factorsAt R i).map fun x => formOf K R (derivedForms K R) x.2.right).getD
      zeroForm).Below R.bits
    cases hx : factorsAt R i with
    | none => exact zeroForm_below _
    | some x =>
      obtain ⟨hg, hp⟩ := factorsAt_some hx
      exact formOf_below B (derivedForms_below B) (B.factors _ hg _ hp).2
  · exact getD_below (bindingForms_below B) k

/-- `hshape`: the gate of each product is a gate, and the products fit the product rounds of
the dimensions. -/
theorem circuit_wellFormed (h : R.WF p d) : (circuit K R).WellFormed d.productLog := by
  have B := binaryFacts (wf_iff.mp h).2.1
  have hd := (wf_iff.mp h).2.2
  refine ⟨fun i hi => ?_, ?_⟩
  · show ((factorsAt R i).map fun x => x.1.index).getD 0 < R.gates.size
    cases hx : factorsAt R i with
    | none =>
      have : R.productCount ≤ R.gates.size := by
        simpa [Relation.productCount] using
          (List.countP_le_length (p := fun g : Relation.Gate => g.product.isSome)
            (l := R.gates.toList))
      have hi' : i < R.productCount := hi
      simp only [Option.map_none, Option.getD_none]
      omega
    | some x => exact B.index_lt _ (factorsAt_some hx).1
  · show R.productCount ≤ 2 ^ d.productLog
    have : d.productLog = ceilLg R.productCount := by
      rw [← hd]
      rfl
    rw [this]
    exact le_two_pow_ceilLg _

end CircuitFacts

end PQZcash.Hinoki.ZK.RelationModel
