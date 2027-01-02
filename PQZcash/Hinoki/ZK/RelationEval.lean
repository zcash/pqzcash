module

public import PQZcash.Hinoki.ZK.RelationFacts
public import PQZcash.Hinoki.Spec.Keygen.RelationEval

@[expose] public section

/-!
# The evaluator of a relation record decides `Holds`

`Spec/Keygen/RelationEval.lean` evaluates a relation record on a packed grid and public cells:
`Relation.evalField`, `Relation.evalBinary` and `Relation.eval`. This file proves that they
return `true` exactly when the statements of `RelationGate.lean`, `RelationBinary.lean` and
`RelationFacts.lean` hold on the bits of the grid.

* `evalField_iff`: `R.evalField pub grid = true` if and only if `PallasHolds R` holds on the
  public cells `pub`, cast to the Pallas base field, and the integers of the slot bits.
* `evalBinary_iff`: `R.evalBinary grid = true` if and only if `BinaryHolds R (gridBits grid)`.
* `eval_iff`, `holds_of_eval`: `R.eval pub grid = true` if and only if
  `Holds R (fun c => pub c) (gridBits grid)`.

The three hold for every record, with no hypothesis: the evaluator and the statements read an
index outside a table in the same way.

## What is not shown

Nothing here relates the evaluator to the executable specification. That
`Spec.Satisfies c s e x inputs grid values` gives `R.eval … = true` for the record `R` that
`Spec.parse s e` returns is proved elsewhere: for `evalField` on a record with no bit product
and no selection (`RelationSatisfiesField.lean`), for `evalFieldExtra`, which has the bit
products and the selections, on every record (`RelationSatisfiesExtra.lean`), and for
`evalBinary` on every record (`RelationSatisfiesBinary.lean`). The converse is not proved. For
a record with bit products or selections, `Holds` and `evalField` leave those terms out, so
they do not state the field relation of the key; `PallasHoldsExtra` and `evalFieldExtra`
(`RelationExtra.lean`, `RelationExtraEval.lean`) state it. The binary half is complete for
every record, up to the word additions and the binary inputs that `BinaryHolds` does not read.
-/

namespace PQZcash.Hinoki.ZK.RelationModel

open PQZcash.Fields CompElliptic.Fields.Pasta Checks
open PQZcash.Hinoki.Spec (Relation)

/-- The bits of a packed grid in the model are those that the evaluator reads. -/
theorem gridBits_eq (grid : ByteArray) : gridBits grid = Relation.gridBit grid := rfl

/-! ## Sums and products of lists -/

/-- A left fold that adds `f a` for each element is the sum of the list. -/
theorem foldl_add_eq_sum {α : Type} (f : α → ℕ) : ∀ (l : List α) (s : ℕ),
    l.foldl (fun acc a => acc + f a) s = s + (l.map f).sum
  | [], s => by rw [List.foldl_nil, List.map_nil, List.sum_nil, Nat.add_zero]
  | a :: l, s => by
    rw [List.foldl_cons, foldl_add_eq_sum f l, List.map_cons, List.sum_cons, Nat.add_assoc]

/-- A left fold that multiplies by `f a` for each element is the product of the list. -/
theorem foldl_mul_eq_prod {α : Type} (f : α → ℕ) : ∀ (l : List α) (s : ℕ),
    l.foldl (fun acc a => acc * f a) s = s * (l.map f).prod
  | [], s => by rw [List.foldl_nil, List.map_nil, List.prod_nil, Nat.mul_one]
  | a :: l, s => by
    rw [List.foldl_cons, foldl_mul_eq_prod f l, List.map_cons, List.prod_cons, Nat.mul_assoc]

/-- The cast of a sum of naturals is the sum of the casts. -/
theorem cast_sum_map {α K : Type} [Semiring K] (f : α → ℕ) (g : α → K)
    (h : ∀ a, ((f a : ℕ) : K) = g a) : ∀ l : List α, (((l.map f).sum : ℕ) : K) = (l.map g).sum
  | [] => by rw [List.map_nil, List.map_nil, List.sum_nil, List.sum_nil, Nat.cast_zero]
  | a :: l => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.cast_add, h,
      cast_sum_map f g h l]

/-- The cast of a product of naturals is the product of the casts. -/
theorem cast_prod_map {α K : Type} [Semiring K] (f : α → ℕ) (g : α → K)
    (h : ∀ a, ((f a : ℕ) : K) = g a) : ∀ l : List α, (((l.map f).prod : ℕ) : K) = (l.map g).prod
  | [] => by rw [List.map_nil, List.map_nil, List.prod_nil, List.prod_nil, Nat.cast_one]
  | a :: l => by
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, Nat.cast_mul, h,
      cast_prod_map f g h l]

/-! ## The slot values -/

/-- The integer of one bit. -/
theorem bitsVal_one (b : ℕ → Bool) (a : ℕ) : bitsVal b a 1 = if b a then 1 else 0 := by
  simp [bitsVal, limbTerms, termSum]

/-- The evaluator reads the integer of `w` bits from `a` that the model states. -/
theorem bitsNat_eq (grid : ByteArray) : ∀ (w a : ℕ),
    Relation.bitsNat grid a w = bitsVal (Relation.gridBit grid) a w
  | 0, a => by simp [Relation.bitsNat, bitsVal, limbTerms, termSum]
  | w + 1, a => by
    rw [Relation.bitsNat, bitsNat_eq grid w (a + 1), Nat.add_comm w 1, bitsVal_add, bitsVal_one,
      pow_one]

/-- Entry `s` of the slot values of the evaluator is the integer of the bits of slot `s`, and
zero when there is no such slot. -/
theorem slotValues_getD (R : Relation) (grid : ByteArray) (s : ℕ) :
    (R.slotValues grid).getD s 0 =
      ((R.slots[s]?).map fun x => bitsVal (Relation.gridBit grid) x.bit x.width).getD 0 := by
  unfold Relation.slotValues
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases R.slots[s]? with
  | none => rfl
  | some x => exact bitsNat_eq grid x.width x.bit

/-! ## The equations -/

section Field

variable {K : Type} [CommRing K] (R : Relation) (vals : Array ℕ) (v : ℕ → K)

/-- The integer of a linear form, cast to the ring, is its value in the ring. -/
theorem termsNat_cast (hv : ∀ s, ((vals.getD s 0 : ℕ) : K) = v s) (ts : Array Relation.Term) :
    ((Relation.termsNat R.coeffs vals ts : ℕ) : K) = termsVal R ts.toList v := by
  unfold Relation.termsNat termsVal
  rw [← Array.foldl_toList, foldl_add_eq_sum, Nat.zero_add]
  exact cast_sum_map _ _ (fun t => by rw [Nat.cast_mul, hv, coeff]) _

/-- The integer of a product, cast to the ring, is its value in the ring. -/
theorem productNat_cast (hv : ∀ s, ((vals.getD s 0 : ℕ) : K) = v s) (P : Relation.Product) :
    ((Relation.productNat R.coeffs vals P : ℕ) : K) = productVal R v P := by
  unfold Relation.productNat productVal
  rw [← Array.foldl_toList, foldl_mul_eq_prod, Nat.one_mul, Nat.cast_mul, coeff]
  exact congrArg _ (cast_prod_map _ _ (fun f => termsNat_cast R vals v hv f) _)

/-- Adding at an entry keeps the size. -/
theorem size_addAt (acc : Array ℕ) (i x : ℕ) : (Relation.addAt acc i x).size = acc.size := by
  unfold Relation.addAt
  exact Array.size_modify

/-- Adding `x` at entry `i` adds `x` to that entry and nothing to the others. -/
theorem getD_addAt (acc : Array ℕ) (i x : ℕ) {j : ℕ} (hj : j < acc.size) :
    (Relation.addAt acc i x).getD j 0 = acc.getD j 0 + if i = j then x else 0 := by
  unfold Relation.addAt
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_modify,
    Array.getElem?_eq_getElem hj]
  by_cases h : i = j
  · simp only [h, ↓reduceIte, Option.map_some, Option.getD_some]
  · simp only [h, ↓reduceIte, Option.getD_some, Nat.add_zero]

/-- After adding `val a` at entry `ix a` for each element of a list, entry `i` has grown by
the sum of the values at `i`. -/
theorem getD_foldl_addAt {α : Type} (ix val : α → ℕ) : ∀ (l : List α) (acc : Array ℕ) (i : ℕ),
    i < acc.size →
    (l.foldl (fun acc a => Relation.addAt acc (ix a) (val a)) acc).getD i 0 =
      acc.getD i 0 + (l.map fun a => if ix a = i then val a else 0).sum
  | [], acc, i, _ => by rw [List.foldl_nil, List.map_nil, List.sum_nil, Nat.add_zero]
  | a :: l, acc, i, hi => by
    rw [List.foldl_cons, getD_foldl_addAt ix val l _ i (by rw [size_addAt]; exact hi),
      getD_addAt acc _ _ hi, List.map_cons, List.sum_cons, Nat.add_assoc]

/-- Entry `i` of the sums of the evaluator, cast to the ring: the constant, the linear part and
the products of equation `i`. -/
theorem fieldSums_cast (hv : ∀ s, ((vals.getD s 0 : ℕ) : K) = v s) {i : ℕ}
    (hi : i < R.equations.size) :
    (((R.fieldSums vals).getD i 0 : ℕ) : K) =
      coeff K R (R.equations.getD i default).constant +
        termsVal R (R.equations.getD i default).linear.toList v +
        (R.products.toList.map fun P => if P.eq = i then productVal R v P else 0).sum := by
  unfold Relation.fieldSums
  rw [← Array.foldl_toList, getD_foldl_addAt _ _ _ _ i (by rw [Array.size_map]; exact hi),
    Nat.cast_add, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.map_some,
    Option.getD_some, Option.getD_some, Nat.cast_add, termsNat_cast R vals v hv, coeff]
  refine congrArg _ (cast_sum_map _ _ (fun P => ?_) _)
  by_cases h : P.eq = i
  · simp only [h, ↓reduceIte, productNat_cast R vals v hv]
  · simp only [h, ↓reduceIte, Nat.cast_zero]

/-- Entry `i` of the public sums of the evaluator, cast to the ring: the public cells of
equation `i`. -/
theorem publicSums_cast (pub : ℕ → ℕ) {i : ℕ} (hi : i < R.equations.size) :
    (((R.publicSums pub).getD i 0 : ℕ) : K) =
      (R.publics.toList.map fun c => if c.eq = i then ((pub c.cell : ℕ) : K) else 0).sum := by
  unfold Relation.publicSums
  rw [← Array.foldl_toList, getD_foldl_addAt _ _ _ _ i (by rw [Array.size_replicate]; exact hi),
    Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  simp only [hi, ↓reduceIte, Option.getD_some, Nat.zero_add]
  refine cast_sum_map _ _ (fun c => ?_) _
  by_cases h : c.eq = i
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, Nat.cast_zero]

end Field

/-- The modulus of the specification is the order of the Pallas base field. -/
theorem modulus_eq : Spec.FieldRelation.modulus = PALLAS_BASE_CARD := rfl

/-- **The field half of the evaluator decides `PallasHolds`.** `R.evalField pub grid` returns
`true` if and only if every equation of `R` has value zero in the Pallas base field, on the
public cells `pub` and on the integer of the bits of each slot. The bit products and the
selections of the optional section are in neither side. -/
theorem evalField_iff (R : Relation) (pub : ℕ → ℕ) (grid : ByteArray) :
    R.evalField pub grid = true ↔
      PallasHolds R (fun c => ((pub c : ℕ) : PallasBaseField)) (fun s =>
        ((((R.slots[s]?).map fun x => bitsVal (gridBits grid) x.bit x.width).getD 0 : ℕ) :
          PallasBaseField)) := by
  have hv : ∀ s, (((R.slotValues grid).getD s 0 : ℕ) : PallasBaseField) =
      ((((R.slots[s]?).map fun x => bitsVal (gridBits grid) x.bit x.width).getD 0 : ℕ) :
        PallasBaseField) := fun s => by rw [slotValues_getD, gridBits_eq]
  unfold Relation.evalField PallasHolds
  rw [List.all_eq_true]
  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · have hi' := beq_iff_eq.mp (h i (List.mem_range.mpr hi))
    rw [modulus_eq] at hi'
    rw [equationVal, sub_eq_zero, ← fieldSums_cast R _ _ hv hi, ← publicSums_cast R pub hi]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hi'
  · have hi' := List.mem_range.mp hi
    have := h i hi'
    rw [equationVal, sub_eq_zero, ← fieldSums_cast R _ _ hv hi', ← publicSums_cast R pub hi']
      at this
    rw [beq_iff_eq, modulus_eq]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp this

/-! ## The gates and the bindings -/

/-- The evaluator reads a wire as the model does. -/
theorem wireBit_eq (R : Relation) (grid : ByteArray) (aux : Array Bool) (w : Relation.Wire) :
    Relation.wireBit R grid aux w = wireVal R (Relation.gridBit grid) aux.toList w := by
  cases w with
  | grid i => rfl
  | derived j =>
    show aux.getD j false = aux.toList.getD j false
    rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]

/-- The evaluator reads a binary form as the model does. -/
theorem formBit_eq (R : Relation) (grid : ByteArray) (aux : Array Bool) (f : Relation.Form) :
    Relation.formBit R grid aux f = formVal R (Relation.gridBit grid) aux.toList f := by
  unfold Relation.formBit formVal
  rw [← Array.foldl_toList]
  exact congrArg (fun step => List.foldl step f.const f.wires.toList)
    (funext fun acc => funext fun w => by rw [wireBit_eq])

/-- Pushing onto an array, one element for each entry of a list, gives the list that appending
gives, when the pushed element reads the array only through its list. -/
theorem foldl_push_toList {α β : Type} (g : Array β → α → β) (g' : List β → α → β)
    (h : ∀ aux a, g aux a = g' aux.toList a) : ∀ (l : List α) (acc : Array β),
    (l.foldl (fun aux a => aux.push (g aux a)) acc).toList =
      l.foldl (fun aux a => aux ++ [g' aux a]) acc.toList
  | [], _ => rfl
  | a :: l, acc => by
    rw [List.foldl_cons, List.foldl_cons, foldl_push_toList g g' h l, Array.toList_push, h]

/-- The derived wires of the evaluator are those of the model. -/
theorem derivedBits_toList (R : Relation) (grid : ByteArray) :
    (R.derivedBits grid).toList = derivedVals R (Relation.gridBit grid) := by
  unfold Relation.derivedBits derivedVals
  rw [← Array.foldl_toList]
  exact foldl_push_toList _ _ (formBit_eq R grid) _ #[]

/-- The evaluator accepts a gate exactly when the gate holds. -/
theorem gateOk_iff (R : Relation) (grid : ByteArray) (g : Relation.Gate) :
    Relation.gateOk R grid (R.derivedBits grid) g = true ↔
      GateHolds R (Relation.gridBit grid) g := by
  unfold Relation.gateOk GateHolds
  rw [beq_iff_eq, formBit_eq, derivedBits_toList]
  cases g.product with
  | none => exact Iff.rfl
  | some f =>
    show _ = (_ ^^ (Relation.formBit R grid _ f.left && Relation.formBit R grid _ f.right)) ↔ _
    rw [formBit_eq, formBit_eq, derivedBits_toList]
    exact Iff.rfl

/-- The evaluator accepts a binding exactly when the binding holds. -/
theorem bindingOk_iff (R : Relation) (grid : ByteArray) (B : Relation.Binding) :
    Relation.bindingOk R grid B = true ↔ BindingHolds R (Relation.gridBit grid) B := by
  unfold Relation.bindingOk BindingHolds
  rw [List.all_eq_true]
  cases B.source with
  | cell bit width =>
    exact ⟨fun h j hj => beq_iff_eq.mp (h j (List.mem_range.mpr hj)),
      fun h j hj => beq_iff_eq.mpr (h j (List.mem_range.mp hj))⟩
  | constant value =>
    exact ⟨fun h j hj => beq_iff_eq.mp (h j (List.mem_range.mpr hj)),
      fun h j hj => beq_iff_eq.mpr (h j (List.mem_range.mp hj))⟩

/-- **The binary half of the evaluator decides `BinaryHolds`.** `R.evalBinary grid` returns
`true` if and only if every gate and every binding of `R` holds on the bits of the grid. The
word additions and the binary inputs are in neither side. -/
theorem evalBinary_iff (R : Relation) (grid : ByteArray) :
    R.evalBinary grid = true ↔ BinaryHolds R (gridBits grid) := by
  unfold Relation.evalBinary BinaryHolds
  rw [Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, Array.all_eq_true_iff_forall_mem,
    gridBits_eq]
  exact and_congr
    ⟨fun h g hg => (gateOk_iff R grid g).mp (h g (Array.mem_toList_iff.mp hg)),
      fun h g hg => (gateOk_iff R grid g).mpr (h g (Array.mem_toList_iff.mpr hg))⟩
    ⟨fun h B hB => (bindingOk_iff R grid B).mp (h B (Array.mem_toList_iff.mp hB)),
      fun h B hB => (bindingOk_iff R grid B).mpr (h B (Array.mem_toList_iff.mpr hB))⟩

/-- **The evaluator decides `Holds`.** `R.eval pub grid` returns `true` if and only if the
equations, the gates and the bindings of `R` hold on the bits of the packed grid `grid`, with
the public cells `pub` cast to the Pallas base field. It holds for every record; for a record
with bit products or selections, neither side states the field relation of the key. -/
theorem eval_iff (R : Relation) (pub : ℕ → ℕ) (grid : ByteArray) :
    R.eval pub grid = true ↔
      Holds R (fun c => ((pub c : ℕ) : PallasBaseField)) (gridBits grid) := by
  unfold Relation.eval
  rw [Bool.and_eq_true, holds_iff, evalField_iff, evalBinary_iff]

/-- `Holds` from an accepting run of the evaluator. -/
theorem holds_of_eval {R : Relation} {pub : ℕ → ℕ} {grid : ByteArray}
    (h : R.eval pub grid = true) :
    Holds R (fun c => ((pub c : ℕ) : PallasBaseField)) (gridBits grid) :=
  (eval_iff R pub grid).mp h

end PQZcash.Hinoki.ZK.RelationModel
