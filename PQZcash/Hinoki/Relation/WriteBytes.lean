module

public import PQZcash.Hinoki.Relation.WriteReader
public import PQZcash.Hinoki.Relation.WriteShift
import all Init.Data.String.Defs

@[expose] public section

/-!
# Reading back what `Relation.encode` writes

`Relation.parse` reads a compiled circuit, checks what it read, and writes it again
(`PQZcash/Hinoki/Relation/Bytes.lean`). This file proves its round trip on the bytes that
`Relation.encode` writes, part by part, in the reader's order, with the lemmas of
`PQZcash/Hinoki/Relation/WriteReader.lean` and, for the binary circuit, of
`PQZcash/Hinoki/Relation/WriteShift.lean`.

`Relation.encode_eq` writes the bytes of a compiled circuit as the bytes of its parts, one after
another. `Relation.readsAt_front` reads back the first parts: the eight numbers, the slots and
the equations. `Relation.reads_afterEquations` reads back the next: the tag of factored gates,
the products and the public cells, `Relation.reads_afterPublic` the rule of the public inputs,
and `Relation.reads_afterRule` the tag and the first bit of the binary circuit, the bit products
and the point selections. Where a tag is not written, the reader looks at the next bytes, and
`Relation.factoredTag_absent`, `Relation.readsAt_rowLimit`, `Relation.restAfterRule_ne`,
`Relation.selections_ne` and `Relation.reads_afterRule` show that they are not the tag.
These are for numbers that fit in their bytes (`Relation.Fits`), which halo2's types give.
`encode` copies the bytes of the binary circuit, which give its section back when they are read
alone (`Relation.binaryCounted`), and `Relation.reads_binarySection` reads it back from where
they are. `Relation.parse_encode` gives the round trip from all of them and from what the checks
of `Relation.parse` ask of the circuit (`Relation.Compiled`), which halo2's compiler guarantees.

## What is proved, and what is not

Proved: a compiled circuit with `Relation.Compiled` and `Relation.Fits` reads back from what
`Relation.encode` writes of it (`Relation.parse_encode`), with no other hypothesis.

Not proved: that every compiled circuit of halo2 has the two. Each clause is read from the Rust,
at the lines that its docstring gives, and two clauses of `Relation.Compiled` have no such line,
which their docstrings say. The binary circuit is held as its bytes, so nothing here says that
halo2's writer of a binary circuit (`BinaryCircuit::absorb`) writes bytes that the reader takes:
that is the clause `binaryCounted`.
-/

namespace PQZcash.Hinoki

namespace Relation

/-- A fold whose step appends to what it has appends to nothing, and then the rest. -/
theorem foldl_appending {α : Type} (step : ByteArray → α → ByteArray)
    (hstep : ∀ out value, step out value = out ++ step .empty value) (values : List α)
    (init : ByteArray) : values.foldl step init = init ++ values.foldl step .empty := by
  induction values generalizing init with
  | nil => simp [ByteArray.append_empty]
  | cons value values ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, ih (step .empty value), hstep init value,
      ByteArray.append_assoc]

/-- Pushing a byte appends it. -/
theorem push_eq (out : ByteArray) (byte : UInt8) :
    out.push byte = out ++ ByteArray.empty.push byte := by
  rw [← ByteArray.append_toByteArray_singleton, ← ByteArray.append_toByteArray_singleton,
    ByteArray.empty_append]

/-- The `width` bytes of a number, least significant first, alone. -/
def leBytes (width n : ℕ) : ByteArray := putLE .empty width n

/-- `putLE` appends the bytes of the number. -/
theorem putLE_eq_leBytes (out : ByteArray) (width n : ℕ) :
    putLE out width n = out ++ leBytes width n :=
  putLE_eq out width n

/-- The bytes of each value of a list, one after another. -/
def catMap {α : Type} (enc : α → ByteArray) (values : List α) : ByteArray :=
  values.foldl (fun out value => out ++ enc value) .empty

/-- No values have no bytes. -/
theorem catMap_nil {α : Type} (enc : α → ByteArray) : catMap enc [] = .empty := rfl

/-- The bytes of a value and of the rest are the value's, then the rest's. -/
theorem catMap_cons {α : Type} (enc : α → ByteArray) (value : α) (values : List α) :
    catMap enc (value :: values) = enc value ++ catMap enc values := by
  rw [catMap, List.foldl_cons, foldl_append_eq, ByteArray.empty_append]
  rfl

/-- A fold that appends the bytes of each value appends `catMap` of them. -/
theorem foldl_eq_catMap {α : Type} (enc : α → ByteArray) (values : List α) (init : ByteArray) :
    values.foldl (fun out value => out ++ enc value) init = init ++ catMap enc values :=
  foldl_append_eq enc values init

/-- The bytes of a linear form alone. -/
def formBytes (form : List Term) : ByteArray := putForm .empty form

/-- `putForm` appends the bytes of the form. -/
theorem putForm_eq_formBytes (out : ByteArray) (form : List Term) :
    putForm out form = out ++ formBytes form := by
  rw [formBytes, Reader.putForm_eq, Reader.putForm_eq, ByteArray.empty_append]

/-- The bytes of a list of optional slots alone. -/
def optionsBytes (slots : List (Option ℕ)) : ByteArray := putOptions .empty slots

/-- `putOptions` appends the bytes of the optional slots. -/
theorem putOptions_eq_optionsBytes (out : ByteArray) (slots : List (Option ℕ)) :
    putOptions out slots = out ++ optionsBytes slots := by
  unfold optionsBytes putOptions
  refine foldl_appending _ ?_ _ _
  intro out slot
  cases slot with
  | none => exact push_eq out 0
  | some slot =>
    show putLE (out.push 1) 4 slot = out ++ putLE (ByteArray.empty.push 1) 4 slot
    rw [putLE_eq, putLE_eq (ByteArray.empty.push 1), push_eq out, ByteArray.append_assoc]

/-- The bytes of what a key declares of its public inputs, alone. -/
def instanceRuleBytes (rule : InstanceRule) : ByteArray := putInstanceRule .empty rule

/-- `putInstanceRule` appends the bytes of the rule. -/
theorem putInstanceRule_eq (out : ByteArray) (rule : InstanceRule) :
    putInstanceRule out rule = out ++ instanceRuleBytes rule := by
  unfold instanceRuleBytes
  cases rule with
  | shape columns =>
    simp only [putInstanceRule]
    rw [foldl_appending _ ?hcolumn, foldl_appending _ ?hcolumn _ (putU64 (ByteArray.empty ++ _) _),
      putU64, putU64, putLE_eq (out ++ _), putLE_eq (ByteArray.empty ++ _), ByteArray.empty_append]
    · simp only [ByteArray.append_assoc]
    · intro out column
      rw [foldl_appending _ ?hcell, foldl_appending _ ?hcell _ (putU64 .empty _), putU64, putU64,
        putLE_eq out, ByteArray.append_assoc]
      intro out cell
      cases cell <;>
      · show (out.push _).push _ = out ++ (ByteArray.empty.push _).push _
        rw [push_eq (out.push _), push_eq out, push_eq (ByteArray.empty.push _),
          ByteArray.append_assoc]
  | rowLimit rows =>
    simp only [putInstanceRule, putU64]
    rw [putLE_eq (out ++ _), putLE_eq (ByteArray.empty ++ _), ByteArray.empty_append,
      ByteArray.append_assoc]
  | none => simp [putInstanceRule, ByteArray.append_empty]

/-- The bytes of a slot: its first bit and its width. -/
def slotBytes (slot : Slot) : ByteArray := leBytes 8 slot.bit ++ leBytes 8 slot.width

/-- The bytes of an equation: its constant and its linear form. -/
def equationBytes (equation : Equation) : ByteArray :=
  leBytes 32 equation.constant.val ++ formBytes equation.linear

/-- The bytes of a product: its equation, the number of its forms if the gates are factored,
its forms and its coefficient. -/
def productBytes (factored : Bool) (product : Product) : ByteArray :=
  if factored then
    leBytes 8 product.equation ++ (leBytes 8 product.forms.length
      ++ (catMap formBytes product.forms ++ leBytes 32 product.coefficient.val))
  else leBytes 8 product.equation ++ (catMap formBytes product.forms
    ++ leBytes 32 product.coefficient.val)

/-- The bytes of a public cell: its equation and its cell. -/
def publicCellBytes (cell : PublicCell) : ByteArray :=
  leBytes 8 cell.equation ++ leBytes 4 cell.cell

/-- The bytes of a bit product: its equation and its three slots. -/
def bitProductBytes (product : BitProduct) : ByteArray :=
  leBytes 8 product.equation ++ (leBytes 4 product.output ++ (leBytes 4 product.left
    ++ leBytes 4 product.right))

/-- The bytes of a query of a point selection: its equation and its three lists of slots. -/
def selectionRowBytes (row : SelectionRow) : ByteArray :=
  leBytes 8 row.equation ++ (optionsBytes row.low ++ (optionsBytes row.middle
    ++ optionsBytes row.high))

/-- The bytes of a point selection: the number of its queries, its coefficients and its
queries. -/
def selectionBytes (selection : Selection) : ByteArray :=
  leBytes 8 selection.rows.length ++ (catMap (fun x => leBytes 32 x.val) selection.coefficients
    ++ catMap selectionRowBytes selection.rows)

/-- The bytes of the eight numbers at the start of a compiled circuit. -/
def headerBytes (r : Relation) : ByteArray :=
  catMap (leBytes 8) [r.bits, r.rows, r.adviceLength, r.slots.size, r.equations.size,
    r.products.size, r.publicCells.size, r.instanceColumns]

/-- The tag of factored gates, in a circuit with factored gates. -/
def factoredBytes (r : Relation) : ByteArray :=
  if r.factored then "factored Pallas gates v1".toUTF8 else .empty

/-- The tag and the placement of the binary circuit, and its bytes, if there is one. -/
def binaryBytes : Option BinarySection → ByteArray
  | some binary => "binary circuit placement v1".toUTF8 ++ leBytes 8 binary.start ++ binary.bytes
  | none => .empty

/-- The tag, the number and the bytes of the bit products, if there are any. -/
def bitProductsBytes (r : Relation) : ByteArray :=
  if r.bitProducts.isEmpty then .empty
  else "batched Pallas bit products v1".toUTF8 ++ leBytes 8 r.bitProducts.size
    ++ catMap bitProductBytes r.bitProducts.toList

/-- The tag, the number and the bytes of the point selections, if there are any. -/
def selectionsBytes (r : Relation) : ByteArray :=
  if r.selections.isEmpty then .empty
  else "shared Pallas point selection v2".toUTF8 ++ leBytes 8 r.selections.size
    ++ catMap selectionBytes r.selections.toList

/-- **The bytes of a compiled circuit, part by part.** `Relation.encode` appends the bytes of
each part of the circuit after the last, in the order of `relation_input`
(`halo2_proofs/src/plonk/hinoki/proof/keygen.rs:147-234`). -/
theorem encode_eq (r : Relation) : r.encode = headerBytes r ++ catMap slotBytes r.slots.toList
    ++ catMap equationBytes r.equations.toList ++ factoredBytes r
    ++ catMap (productBytes r.factored) r.products.toList
    ++ catMap publicCellBytes r.publicCells.toList
    ++ instanceRuleBytes r.instanceRule ++ binaryBytes r.binary ++ bitProductsBytes r
    ++ selectionsBytes r := by
  unfold Relation.encode
  cases hf : r.factored <;> cases hb : r.binary <;> cases hp : r.bitProducts.isEmpty <;>
    cases hs : r.selections.isEmpty <;>
  simp only [Id.run, List.forIn_pure_yield_eq_foldl, Array.forIn_pure_yield_eq_foldl,
    bind_pure_comp, map_pure, pure_bind, hf, hp, hs, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_true, ite_false, ← Array.foldl_toList,
    putU64, putU32, putField, putLE_eq_leBytes, putForm_eq_formBytes,
    putOptions_eq_optionsBytes, putInstanceRule_eq, foldl_eq_catMap, ByteArray.append_assoc,
    ByteArray.empty_append, ByteArray.append_empty, headerBytes, factoredBytes, binaryBytes,
    bitProductsBytes, selectionsBytes] <;>
  rfl

/-- What the reader reads of a compiled circuit before the tag of factored gates. -/
structure Front where
  /-- The number of witness bits. -/
  bits : ℕ
  /-- The number of rows. -/
  rows : ℕ
  /-- The number of advice cells. -/
  adviceLength : ℕ
  /-- The number of slots. -/
  slotCount : ℕ
  /-- The number of equations. -/
  equationCount : ℕ
  /-- The number of products. -/
  productCount : ℕ
  /-- The number of public cells. -/
  publicCount : ℕ
  /-- The number of instance columns. -/
  instanceColumns : ℕ
  /-- The slots. -/
  slots : Array Slot
  /-- The equations. -/
  equations : Array Equation

/-- What the reader should read of a compiled circuit before the tag of factored gates. -/
def Front.ofRelation (r : Relation) : Front where
  bits := r.bits
  rows := r.rows
  adviceLength := r.adviceLength
  slotCount := r.slots.size
  equationCount := r.equations.size
  productCount := r.products.size
  publicCount := r.publicCells.size
  instanceColumns := r.instanceColumns
  slots := r.slots
  equations := r.equations

namespace Reader

/-- Read a compiled circuit up to the tag of factored gates: the first lines of
`Relation.Reader.relation`. -/
def front : Reader Front := do
  let bits ← u64
  let rows ← u64
  let adviceLength ← u64
  let slotCount ← u64
  let equationCount ← u64
  let productCount ← u64
  let publicCount ← u64
  let instanceColumns ← u64
  let slots ← many slotCount do
    let bit ← u64
    let width ← u64
    return ({ bit := bit, width := width } : Slot)
  let equations ← many equationCount do
    let constant ← field
    let linear ← form
    return ({ constant := constant, linear := linear } : Equation)
  return {
    bits := bits
    rows := rows
    adviceLength := adviceLength
    slotCount := slotCount
    equationCount := equationCount
    productCount := productCount
    publicCount := publicCount
    instanceColumns := instanceColumns
    slots := slots
    equations := equations }

/-- Read the rest of a compiled circuit, after `front`: the last lines of
`Relation.Reader.relation`. -/
def afterEquations (front : Front) : Reader Relation := do
  let factored ← tag? "factored Pallas gates v1"
  let products ← many front.productCount do
    let equation ← u64
    let forms ← many (← if factored then u64 else pure 2) form
    let coefficient ← field
    return ({ equation := equation, forms := forms.toList, coefficient := coefficient } : Product)
  let publicCells ← many front.publicCount do
    let equation ← u64
    let cell ← u32
    return ({ equation := equation, cell := cell } : PublicCell)
  let instanceRule ← instanceRule front.instanceColumns
  let mut binary := none
  if ← tag? "binary circuit placement v1" then
    binary := some (← binarySection)
  let mut bitProducts := #[]
  if ← tag? "batched Pallas bit products v1" then
    let count ← u64
    if count = 0 then throw "bit products are announced, and there are none"
    bitProducts ← many count do
      let equation ← u64
      let output ← u32
      let left ← u32
      let right ← u32
      return ({ equation := equation, output := output, left := left, right := right } : BitProduct)
  let mut selections := #[]
  if ← tag? "shared Pallas point selection v2" then
    let count ← u64
    if count = 0 then throw "point selections are announced, and there are none"
    selections ← many count do
      let rowCount ← u64
      let coefficients ← many 2048 field
      let rows ← many rowCount do
        let equation ← u64
        let low ← options 8
        let middle ← options 8
        let high ← options 16
        return ({ equation := equation, low := low, middle := middle, high := high } : SelectionRow)
      return ({ coefficients := coefficients.toList, rows := rows.toList } : Selection)
  return {
    bits := front.bits
    rows := front.rows
    adviceLength := front.adviceLength
    slots := front.slots
    equations := front.equations
    factored := factored
    products := products
    publicCells := publicCells
    instanceColumns := front.instanceColumns
    instanceRule := instanceRule
    binary := binary
    bitProducts := bitProducts
    selections := selections }

/-- The reader of a compiled circuit reads its front and then the rest. -/
theorem relation_eq : relation = front >>= afterEquations := by
  simp only [relation, front, afterEquations, bind_assoc, pure_bind]

end Reader

/-- The bytes of a compiled circuit up to the tag of factored gates. -/
def frontBytes (r : Relation) : ByteArray :=
  headerBytes r ++ catMap slotBytes r.slots.toList ++ catMap equationBytes r.equations.toList

/-- The numbers of the front of a compiled circuit fit in the bytes that they are written in.
The paths are under `halo2_proofs/src/plonk/hinoki/`. -/
structure FrontFits (r : Relation) : Prop where
  /-- The eight numbers at the start are below `2 ^ 64`: `relation_input` writes each, a
  `usize`, `as u64` (`proof/keygen.rs:149`, `:151-162`), and a `usize` has at most 64 bits on
  every target of Rust. -/
  counts : ∀ n ∈ [r.bits, r.rows, r.adviceLength, r.slots.size, r.equations.size,
    r.products.size, r.publicCells.size, r.instanceColumns], n < 2 ^ 64
  /-- The first bit and the width of each slot are below `2 ^ 64`: `usize`s written `as u64`
  (`proof/keygen.rs:163-165`). -/
  slots : ∀ slot ∈ r.slots.toList, slot.bit < 2 ^ 64 ∧ slot.width < 2 ^ 64
  /-- Each equation has fewer than `2 ^ 64` terms, a length written `as u64`
  (`proof/keygen.rs:169`), and each term's slot is below `2 ^ 32`: it is a `Var`, which is
  `u32` (`circuit/relation/mod.rs:29`), written in its 4 bytes (`proof/keygen.rs:171`). -/
  terms : ∀ equation ∈ r.equations.toList, equation.linear.length < 2 ^ 64
    ∧ ∀ term ∈ equation.linear, term.slot < 2 ^ 32

open Reader in
/-- **The front of a compiled circuit reads back**, for numbers that fit in their bytes. -/
theorem readsAt_front (r : Relation) (h : r.FrontFits) :
    ReadsAt Reader.front (frontBytes r) (Front.ofRelation r) := by
  have h64 : ∀ n, n < 2 ^ 64 → n < 256 ^ 8 := fun n hn => lt_of_lt_of_eq hn (by decide)
  have hc := h.counts
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
  have hslots := readsAt_many (do
      let bit ← u64
      let width ← u64
      return ({ bit := bit, width := width } : Slot)) slotBytes r.slots.toList (by
    intro slot hslot
    exact readsAt_of_eq (readsAt_bind (readsAt_number (h64 _ (h.slots slot hslot).1))
      (readsAt_map (fun width => ({ bit := slot.bit, width := width } : Slot))
        (readsAt_number (h64 _ (h.slots slot hslot).2)))) rfl)
  have hequations := readsAt_many (do
      let constant ← field
      let linear ← Reader.form
      return ({ constant := constant, linear := linear } : Equation)) equationBytes
      r.equations.toList (by
    intro equation hequation
    exact readsAt_of_eq (readsAt_bind (readsAt_field equation.constant)
      (readsAt_map (fun linear => ({ constant := equation.constant, linear := linear } : Equation))
        (readsAt_form _ (h.terms equation hequation).1 (h.terms equation hequation).2))) rfl)
  have hbytes : frontBytes r = leBytes 8 r.bits ++ (leBytes 8 r.rows ++ (leBytes 8 r.adviceLength
      ++ (leBytes 8 r.slots.size ++ (leBytes 8 r.equations.size ++ (leBytes 8 r.products.size
      ++ (leBytes 8 r.publicCells.size ++ (leBytes 8 r.instanceColumns
      ++ (catMap slotBytes r.slots.toList ++ (catMap equationBytes r.equations.toList
      ++ ByteArray.empty))))))))) := by
    simp only [frontBytes, headerBytes, catMap_cons, catMap_nil, ByteArray.append_assoc,
      ByteArray.append_empty]
  rw [hbytes]
  unfold Reader.front
  refine readsAt_bind (readsAt_number (h64 _ h1)) ?_
  refine readsAt_bind (readsAt_number (h64 _ h2)) ?_
  refine readsAt_bind (readsAt_number (h64 _ h3)) ?_
  refine readsAt_bind (readsAt_number (h64 _ h4)) ?_
  refine readsAt_bind (readsAt_number (h64 _ h5)) ?_
  refine readsAt_bind (readsAt_number (h64 _ h6)) ?_
  refine readsAt_bind (readsAt_number (h64 _ h7)) ?_
  refine readsAt_bind (readsAt_number (h64 _ h8)) ?_
  refine readsAt_bind hslots ?_
  refine readsAt_bind hequations ?_
  exact readsAt_pure _

section

open Reader

/-- The byte `i` of a number written in `width` bytes is its digit `i` in base 256. -/
theorem getElem!_leBytes (width n i : ℕ) (h : i < width) :
    (leBytes width n)[i]! = UInt8.ofNat (n / 256 ^ i % 256) := by
  induction width generalizing n i with
  | zero => omega
  | succ width ih =>
    rw [leBytes, putLE, putLE_eq]
    cases i with
    | zero =>
      rw [getElem!_append_left (by rw [ByteArray.size_push]; omega)]
      have := ByteArray.getElem!_push_eq ByteArray.empty (UInt8.ofNat (n % 256))
      rw [ByteArray.size_empty] at this
      rw [this, pow_zero, Nat.div_one]
    | succ i =>
      have hsize : (ByteArray.empty.push (UInt8.ofNat (n % 256))).size = 1 := by
        rw [ByteArray.size_push, ByteArray.size_empty]
      have hbyte := getElem!_append_right (ByteArray.empty.push (UInt8.ofNat (n % 256)))
        (putLE .empty width (n / 256)) i
      rw [hsize, Nat.add_comm 1 i] at hbyte
      rw [hbyte, ← leBytes, ih _ _ (by omega), pow_succ', Nat.div_div_eq_div_mul]

/-- A number written in `width` bytes is `width` bytes. -/
theorem size_leBytes (width n : ℕ) : (leBytes width n).size = width := by
  rw [leBytes, size_putLE, ByteArray.size_empty, Nat.zero_add]

/-- Bytes that start with a byte that is not the byte of a tag at the same place do not
start with the tag. -/
theorem extract_ne_of_getElem!_ne {x y tag : ByteArray} {i : ℕ} (hx : i < x.size)
    (htag : i < tag.size) (h : x[i]! ≠ tag[i]!) : (x ++ y).extract 0 tag.size ≠ tag := by
  intro heq
  apply h
  have hi : i < ((x ++ y).extract 0 tag.size).size := by rw [heq]; exact htag
  have hxy : i < (x ++ y).size := by rw [ByteArray.size_append]; omega
  rw [← getElem!_append_left (b := y) hx]
  conv_rhs => rw [← heq]
  rw [getElem!_pos ((x ++ y).extract 0 tag.size) i hi, ByteArray.getElem_extract,
    getElem!_pos (x ++ y) i hxy]
  simp

/-- The last of the 8 bytes of a number below `2 ^ 62` is below 64. -/
theorem byte_lt_of_lt (n : ℕ) (hn : n < 2 ^ 62) : (leBytes 8 n)[7]!.toNat < 64 := by
  rw [getElem!_leBytes _ _ _ (by decide), UInt8.toNat_ofNat']
  have h7 : (256 : ℕ) ^ 7 = 72057594037927936 := by decide
  have h62 : (2 : ℕ) ^ 62 = 4611686018427387904 := by decide
  rw [h7]
  rw [h62] at hn
  omega

/-- The bytes of a shape of the public inputs start with its tag. -/
theorem instanceRuleBytes_shape (columns : List (List InstanceValue)) :
    ∃ rest, instanceRuleBytes (.shape columns) = "BitZ instance shape v1".toUTF8 ++ rest := by
  unfold instanceRuleBytes
  simp only [putInstanceRule]
  rw [foldl_appending _ ?hcolumn, putU64, putLE_eq, ByteArray.empty_append,
    ByteArray.append_assoc]
  · exact ⟨_, rfl⟩
  · intro out column
    rw [foldl_appending _ ?hcell, foldl_appending _ ?hcell _ (putU64 .empty _), putU64, putU64,
      putLE_eq out, ByteArray.append_assoc]
    intro out cell
    cases cell <;>
    · show (out.push _).push _ = out ++ (ByteArray.empty.push _).push _
      rw [push_eq (out.push _), push_eq out, push_eq (ByteArray.empty.push _),
        ByteArray.append_assoc]

/-- The bytes of a row limit are its tag and the limit. -/
theorem instanceRuleBytes_rowLimit (rows : ℕ) :
    instanceRuleBytes (.rowLimit rows) = "BitZ instance row limit v1".toUTF8 ++ leBytes 8 rows := by
  simp only [instanceRuleBytes, putInstanceRule, putU64, putLE_eq_leBytes, ByteArray.empty_append]

/-- A circuit that declares nothing of its public inputs writes nothing of them. -/
theorem instanceRuleBytes_none : instanceRuleBytes .none = .empty := rfl

/-- The tag of factored gates. -/
abbrev factoredTag : ByteArray := "factored Pallas gates v1".toUTF8

/-- Bytes that start with a tag whose first byte is not that of the tag of factored gates do
not start with the tag of factored gates. -/
theorem tag_ne (tag : String) (rest : ByteArray) (htag : 0 < tag.toUTF8.size)
    (h : tag.toUTF8[0]! ≠ factoredTag[0]!) :
    (tag.toUTF8 ++ rest).extract 0 factoredTag.size ≠ factoredTag :=
  extract_ne_of_getElem!_ne htag (by decide) h

/-- The products and the public cells of a compiled circuit fit in the bytes that they are
written in, and those of a circuit without factored gates have two forms. The paths are under
`halo2_proofs/src/plonk/hinoki/`. -/
structure ProductsFit (r : Relation) : Prop where
  /-- The equation of each product is below `2 ^ 62`: it is an index of `equations`
  (`proof/keygen.rs:179`), a `Vec<Equation>`, and an `Equation` is a `Coefficient` and a
  `Range<usize>` (`circuit/relation/mod.rs:318-321`), at least 16 bytes, so the vector has
  fewer than `2 ^ 63 / 16` entries. -/
  equation : ∀ product ∈ r.products.toList, product.equation < 2 ^ 62
  /-- The number of forms, the number of terms of each form, and each term's slot fit: two
  `usize`s written `as u64` (`proof/keygen.rs:181`, `:184`) and a `Var`, which is `u32`
  (`circuit/relation/mod.rs:29`, written at `proof/keygen.rs:186`). -/
  forms : ∀ product ∈ r.products.toList, product.forms.length < 2 ^ 64
    ∧ ∀ form ∈ product.forms, form.length < 2 ^ 64 ∧ ∀ term ∈ form, term.slot < 2 ^ 32
  /-- Without factored gates a product has two forms: `Compiler::mul` materializes both
  operands unless the gates are factored (`circuit/relation/mod.rs:1009-1016`), so the one
  product that it pushes is the one with `extra: Vec::new()` (`:1026-1032`). The reader reads
  two forms without their number then (`proof/keygen.rs:180-182`). -/
  twoForms : r.factored = false → ∀ product ∈ r.products.toList, product.forms.length = 2
  /-- The equation of each public cell is below `2 ^ 62`, an index of `equations`
  (`proof/keygen.rs:198`), as for a product. -/
  publicEquation : ∀ cell ∈ r.publicCells.toList, cell.equation < 2 ^ 62
  /-- Each cell is below `2 ^ 32`: it is a `Cell`, which is `u32` (`circuit/layout.rs:12`),
  written in its 4 bytes (`proof/keygen.rs:199`). -/
  publicCell : ∀ cell ∈ r.publicCells.toList, cell.cell < 2 ^ 32

/-- **The tag of factored gates is not read where it is not written.** In a circuit without
factored gates the bytes after the equations do not start with the tag, if the equation of
the first product, or of the first public cell if there is no product, is below `2 ^ 62`. The
tag's eighth byte is `d`, 100, and the last byte of such an index is below 64. Without products
or public cells, the bytes start with another tag, or there are none. -/
theorem factoredTag_absent (r : Relation) (h : r.ProductsFit) :
    (catMap (productBytes false) r.products.toList ++ (catMap publicCellBytes r.publicCells.toList
      ++ (instanceRuleBytes r.instanceRule ++ (binaryBytes r.binary ++ (bitProductsBytes r
      ++ selectionsBytes r))))).extract 0 factoredTag.size ≠ factoredTag := by
  have hbyte7 : factoredTag[7]!.toNat = 100 := by decide
  cases hp : r.products.toList with
  | cons product products =>
    have hlt := byte_lt_of_lt _ (h.equation product (by rw [hp]; exact List.mem_cons_self ..))
    rw [catMap_cons, ByteArray.append_assoc]
    refine extract_ne_of_getElem!_ne (i := 7) ?_ (by decide) ?_
    · show 7 < (leBytes 8 product.equation ++ _).size
      rw [ByteArray.size_append, size_leBytes]; omega
    · show (leBytes 8 product.equation ++ _)[7]! ≠ _
      rw [getElem!_append_left (by rw [size_leBytes]; omega)]
      intro heq
      rw [heq] at hlt
      omega
  | nil =>
    rw [catMap_nil, ByteArray.empty_append]
    cases hc : r.publicCells.toList with
    | cons cell cells =>
      have hlt := byte_lt_of_lt _ (h.publicEquation cell (by rw [hc]; exact List.mem_cons_self ..))
      rw [catMap_cons, ByteArray.append_assoc]
      refine extract_ne_of_getElem!_ne (i := 7) ?_ (by decide) ?_
      · show 7 < (leBytes 8 cell.equation ++ _).size
        rw [ByteArray.size_append, size_leBytes]; omega
      · show (leBytes 8 cell.equation ++ _)[7]! ≠ _
        rw [getElem!_append_left (by rw [size_leBytes]; omega)]
        intro heq
        rw [heq] at hlt
        omega
    | nil =>
      rw [catMap_nil, ByteArray.empty_append]
      cases hrule : r.instanceRule with
      | shape columns =>
        obtain ⟨rest, hrest⟩ := instanceRuleBytes_shape columns
        rw [hrest, ByteArray.append_assoc]
        exact tag_ne _ _ (by decide) (by decide)
      | rowLimit rows =>
        rw [instanceRuleBytes_rowLimit, ByteArray.append_assoc]
        exact tag_ne _ _ (by decide) (by decide)
      | none =>
        rw [instanceRuleBytes_none, ByteArray.empty_append]
        cases hb : r.binary with
        | some binary =>
          simp only [binaryBytes, ByteArray.append_assoc]
          exact tag_ne _ _ (by decide) (by decide)
        | none =>
          simp only [binaryBytes, ByteArray.empty_append]
          by_cases hbp : r.bitProducts.isEmpty
          · simp only [bitProductsBytes, hbp, ite_true, ByteArray.empty_append]
            by_cases hs : r.selections.isEmpty
            · simp only [selectionsBytes, hs, ite_true]
              intro heq
              have := congrArg ByteArray.size heq
              simp at this
              exact absurd this (by decide)
            · simp only [selectionsBytes, hs, Bool.false_eq_true, ite_false,
                ByteArray.append_assoc]
              exact tag_ne _ _ (by decide) (by decide)
          · simp only [bitProductsBytes, hbp, Bool.false_eq_true, ite_false,
              ByteArray.append_assoc]
            exact tag_ne _ _ (by decide) (by decide)

namespace Reader

/-- Read the rest of a compiled circuit after its public cells: the last lines of
`Relation.Reader.relation`. -/
def afterPublic (front : Front) (factored : Bool) (products : Array Product)
    (publicCells : Array PublicCell) : Reader Relation := do
  let instanceRule ← instanceRule front.instanceColumns
  let mut binary := none
  if ← tag? "binary circuit placement v1" then
    binary := some (← binarySection)
  let mut bitProducts := #[]
  if ← tag? "batched Pallas bit products v1" then
    let count ← u64
    if count = 0 then throw "bit products are announced, and there are none"
    bitProducts ← many count do
      let equation ← u64
      let output ← u32
      let left ← u32
      let right ← u32
      return ({ equation := equation, output := output, left := left, right := right } : BitProduct)
  let mut selections := #[]
  if ← tag? "shared Pallas point selection v2" then
    let count ← u64
    if count = 0 then throw "point selections are announced, and there are none"
    selections ← many count do
      let rowCount ← u64
      let coefficients ← many 2048 field
      let rows ← many rowCount do
        let equation ← u64
        let low ← options 8
        let middle ← options 8
        let high ← options 16
        return ({ equation := equation, low := low, middle := middle, high := high } : SelectionRow)
      return ({ coefficients := coefficients.toList, rows := rows.toList } : Selection)
  return {
    bits := front.bits
    rows := front.rows
    adviceLength := front.adviceLength
    slots := front.slots
    equations := front.equations
    factored := factored
    products := products
    publicCells := publicCells
    instanceColumns := front.instanceColumns
    instanceRule := instanceRule
    binary := binary
    bitProducts := bitProducts
    selections := selections }
/-- Read a product: the reader's loop body in `Relation.Reader.relation`. -/
def productReader (factored : Bool) : Reader Product := do
  let equation ← u64
  let forms ← many (← if factored then u64 else pure 2) form
  let coefficient ← field
  return ({ equation := equation, forms := forms.toList, coefficient := coefficient } : Product)

/-- Read a public cell: the reader's loop body in `Relation.Reader.relation`. -/
def publicCellReader : Reader PublicCell := do
  let equation ← u64
  let cell ← u32
  return ({ equation := equation, cell := cell } : PublicCell)

/-- The reader of the parts after the equations reads the tag of factored gates, the products
and the public cells, and then the rest. -/
theorem afterEquations_eq (front : Front) : afterEquations front = (do
    let factored ← tag? "factored Pallas gates v1"
    let products ← many front.productCount (productReader factored)
    let publicCells ← many front.publicCount publicCellReader
    afterPublic front factored products publicCells) := rfl

end Reader

/-- **A product reads back**, for an equation below `2 ^ 62`, forms that fit in their bytes,
and two forms in a circuit without factored gates. -/
theorem readsAt_product (factored : Bool) (product : Product)
    (hequation : product.equation < 2 ^ 62)
    (hforms : product.forms.length < 2 ^ 64
      ∧ ∀ form ∈ product.forms, form.length < 2 ^ 64 ∧ ∀ term ∈ form, term.slot < 2 ^ 32)
    (htwo : factored = false → product.forms.length = 2) :
    ReadsAt (productReader factored) (productBytes factored product) product := by
  have h64 : ∀ n, n < 2 ^ 64 → n < 256 ^ 8 := fun n hn => lt_of_lt_of_eq hn (by decide)
  have hequation' : product.equation < 256 ^ 8 := h64 _ (lt_trans hequation (by decide))
  have hmany := readsAt_many Reader.form formBytes product.forms (fun form hform =>
    readsAt_form form (hforms.2 form hform).1 (hforms.2 form hform).2)
  have hvalue : (⟨product.equation, product.forms.toArray.toList, product.coefficient⟩ : Product)
      = product := rfl
  unfold productReader
  cases factored with
  | true =>
    refine readsAt_of_value_eq ?_ hvalue
    refine readsAt_bind (readsAt_number hequation') ?_
    refine readsAt_bind (readsAt_number (h64 _ hforms.1)) ?_
    refine readsAt_bind hmany ?_
    exact readsAt_map _ (readsAt_field product.coefficient)
  | false =>
    rw [htwo rfl] at hmany
    refine readsAt_of_value_eq (readsAt_of_eq ?_ (x := leBytes 8 product.equation
      ++ (ByteArray.empty ++ (catMap formBytes product.forms
        ++ leBytes 32 product.coefficient.val))) ?_) hvalue
    · refine readsAt_bind (readsAt_number hequation') ?_
      refine readsAt_bind (readsAt_pure 2) ?_
      refine readsAt_bind hmany ?_
      exact readsAt_map _ (readsAt_field product.coefficient)
    · simp only [productBytes, Bool.false_eq_true, ite_false, ByteArray.empty_append]

/-- **A public cell reads back**, for an equation below `2 ^ 62` and a cell below `2 ^ 32`. -/
theorem readsAt_publicCell (cell : PublicCell) (hequation : cell.equation < 2 ^ 62)
    (hcell : cell.cell < 2 ^ 32) : ReadsAt publicCellReader (publicCellBytes cell) cell :=
  readsAt_bind (readsAt_number (lt_trans hequation (by decide)))
    (readsAt_map (fun c => ({ equation := cell.equation, cell := c } : PublicCell))
      (readsAt_number (lt_of_lt_of_eq hcell (by decide))))

/-- The bytes of a compiled circuit up to the rule of its public inputs. -/
def productsEnd (r : Relation) : ByteArray :=
  frontBytes r ++ factoredBytes r ++ catMap (productBytes r.factored) r.products.toList
    ++ catMap publicCellBytes r.publicCells.toList

/-- **The tag of factored gates, the products and the public cells read back**, for a circuit
whose products and public cells fit (`Relation.ProductsFit`), if the parts after them read
back. -/
theorem reads_afterEquations (r : Relation) (h : r.ProductsFit)
    (hrest : Reads (Reader.afterPublic (Front.ofRelation r) r.factored r.products r.publicCells)
      r.encode (productsEnd r).size r r.encode.size) :
    Reads (Reader.afterEquations (Front.ofRelation r)) r.encode (frontBytes r).size r
      r.encode.size := by
  have henc : r.encode = frontBytes r ++ (factoredBytes r
      ++ (catMap (productBytes r.factored) r.products.toList
      ++ (catMap publicCellBytes r.publicCells.toList ++ (instanceRuleBytes r.instanceRule
      ++ (binaryBytes r.binary ++ (bitProductsBytes r ++ selectionsBytes r)))))) := by
    rw [encode_eq, frontBytes]; simp only [ByteArray.append_assoc]
  have htag : Reads (tag? "factored Pallas gates v1") r.encode (frontBytes r).size r.factored
      (frontBytes r ++ factoredBytes r).size := by
    cases hf : r.factored with
    | false =>
      have hfb : factoredBytes r = .empty := by
        simp only [factoredBytes, hf, Bool.false_eq_true, ite_false]
      have habsent := factoredTag_absent r h
      rw [henc, hfb, ByteArray.empty_append, ByteArray.append_empty, hf]
      exact reads_tag_absent _ (frontBytes r) _ habsent
    | true =>
      have hfb : factoredBytes r = "factored Pallas gates v1".toUTF8 := by
        simp only [factoredBytes, hf, ite_true]
      have := readsAt_tag "factored Pallas gates v1" (frontBytes r)
        (catMap (productBytes r.factored) r.products.toList
          ++ (catMap publicCellBytes r.publicCells.toList ++ (instanceRuleBytes r.instanceRule
          ++ (binaryBytes r.binary ++ (bitProductsBytes r ++ selectionsBytes r)))))
      rw [henc, hfb, ByteArray.size_append, ← ByteArray.append_assoc]
      exact this
  have hproducts : Reads (many r.products.size (productReader r.factored)) r.encode
      (frontBytes r ++ factoredBytes r).size r.products
      (frontBytes r ++ factoredBytes r
        ++ catMap (productBytes r.factored) r.products.toList).size := by
    have := readsAt_many (productReader r.factored) (productBytes r.factored) r.products.toList
      (fun product hproduct => readsAt_product _ product (h.equation product hproduct)
        (h.forms product hproduct) (fun hf => h.twoForms hf product hproduct))
      (frontBytes r ++ factoredBytes r)
      (catMap publicCellBytes r.publicCells.toList ++ (instanceRuleBytes r.instanceRule
          ++ (binaryBytes r.binary ++ (bitProductsBytes r ++ selectionsBytes r))))
    rw [henc, ByteArray.size_append (a := frontBytes r ++ factoredBytes r)]
    simp only [ByteArray.append_assoc] at this ⊢
    exact this
  have hpublic : Reads (many r.publicCells.size publicCellReader) r.encode
      (frontBytes r ++ factoredBytes r ++ catMap (productBytes r.factored) r.products.toList).size
      r.publicCells (productsEnd r).size := by
    have := readsAt_many publicCellReader publicCellBytes r.publicCells.toList
      (fun cell hcell => readsAt_publicCell cell (h.publicEquation cell hcell)
        (h.publicCell cell hcell))
      (frontBytes r ++ factoredBytes r ++ catMap (productBytes r.factored) r.products.toList)
      (instanceRuleBytes r.instanceRule
          ++ (binaryBytes r.binary ++ (bitProductsBytes r ++ selectionsBytes r)))
    rw [henc, productsEnd, ByteArray.size_append (a := frontBytes r ++ factoredBytes r
      ++ catMap (productBytes r.factored) r.products.toList)]
    simp only [ByteArray.append_assoc] at this ⊢
    exact this
  rw [Reader.afterEquations_eq]
  exact reads_bind htag (reads_bind hproducts (reads_bind hpublic hrest))



/-- Two folds agree if their steps agree. -/
theorem foldl_congr_fun {α : Type} {f g : ByteArray → α → ByteArray}
    (h : ∀ out value, f out value = g out value) (values : List α) (init : ByteArray) :
    values.foldl f init = values.foldl g init := by
  rw [show f = g from funext fun out => funext (h out)]

/-- A number in one byte is that byte. -/
theorem leBytes_one (n : ℕ) : leBytes 1 n = ByteArray.empty.push (UInt8.ofNat n) := by
  show ByteArray.empty.push (UInt8.ofNat (n % 256)) = _
  congr 1
  exact UInt8.toNat_inj.mp (by simp only [UInt8.toNat_ofNat']; omega)

/-- The two bytes of the bound of a public input: its kind and its bits. -/
def cellBytes : InstanceValue → ByteArray
  | .field => leBytes 1 0 ++ leBytes 1 0
  | .unsigned bits => leBytes 1 1 ++ leBytes 1 bits
  | .signed bits => leBytes 1 2 ++ leBytes 1 bits

/-- The bytes of a column of the shape of the public inputs: the number of its cells and
their bounds. -/
def columnBytes (column : List InstanceValue) : ByteArray :=
  leBytes 8 column.length ++ catMap cellBytes column

/-- The bytes of a shape of the public inputs: its tag, the number of its columns, and the
columns. -/
theorem instanceRuleBytes_shape_eq (columns : List (List InstanceValue)) :
    instanceRuleBytes (.shape columns) = "BitZ instance shape v1".toUTF8
      ++ (leBytes 8 columns.length ++ catMap columnBytes columns) := by
  unfold instanceRuleBytes
  simp only [putInstanceRule]
  rw [foldl_congr_fun (g := fun out column => out ++ columnBytes column) ?hcolumn,
    foldl_eq_catMap, putU64, putLE_eq_leBytes, ByteArray.empty_append, ByteArray.append_assoc]
  intro out column
  rw [foldl_congr_fun (g := fun out cell => out ++ cellBytes cell) ?hcell, foldl_eq_catMap,
    putU64, putLE_eq_leBytes, columnBytes, ByteArray.append_assoc]
  intro out cell
  cases cell with
  | field =>
    show (out.push 0).push 0 = out ++ (leBytes 1 0 ++ leBytes 1 0)
    rw [leBytes_one, push_eq (out.push 0), push_eq out, ByteArray.append_assoc]
    rfl
  | unsigned bits =>
    show (out.push 1).push (UInt8.ofNat bits) = out ++ (leBytes 1 1 ++ leBytes 1 bits)
    rw [leBytes_one, leBytes_one, push_eq (out.push 1), push_eq out, ByteArray.append_assoc]
    rfl
  | signed bits =>
    show (out.push 2).push (UInt8.ofNat bits) = out ++ (leBytes 1 2 ++ leBytes 1 bits)
    rw [leBytes_one, leBytes_one, push_eq (out.push 2), push_eq out, ByteArray.append_assoc]
    rfl

namespace Reader

/-- Read the bound of a public input: the reader's loop body in `Relation.Reader.instanceRule`. -/
def cellReader : Reader InstanceValue := do
  let start ← get
  let kind ← u8
  let bits ← u8
  match kind, bits with
  | 0, 0 => return InstanceValue.field
  | 1, bits => return InstanceValue.unsigned bits
  | 2, bits => return InstanceValue.signed bits
  | _, _ => throw s!"the two bytes at {start} are no bound of a public input"

/-- Read a column of the shape of the public inputs, as `Relation.Reader.instanceRule` does. -/
def columnReader : Reader (List InstanceValue) := do
  let cells ← many (← u64) cellReader
  return cells.toList

/-- Read a shape of the public inputs after its tag, as `Relation.Reader.instanceRule` does. -/
def shapeReader : Reader InstanceRule := do
  let shape ← many (← u64) columnReader
  return .shape shape.toList

/-- Read what a key declares of its public inputs if it is not a shape, as
`Relation.Reader.instanceRule` does. -/
def noShapeReader (columns : ℕ) : Reader InstanceRule := do
  if ← tag? "BitZ instance row limit v1" then
    if columns = 0 then throw "a circuit without instance columns has a row limit"
    return .rowLimit (← u64)
  else
    if columns ≠ 0 then throw "a circuit with instance columns declares nothing of them"
    return .none

/-- The reader of the rule of the public inputs reads a shape after its tag, and else the
rest. -/
theorem instanceRule_eq (columns : ℕ) : instanceRule columns = (do
    if ← tag? "BitZ instance shape v1" then shapeReader else noShapeReader columns) := rfl

/-- A reader that looks at its position first reads what it reads from every position. -/
theorem readsAt_get_bind {α : Type} {f : ℕ → Reader α} {x : ByteArray} {value : α}
    (h : ∀ start, ReadsAt (f start) x value) : ReadsAt (get >>= f) x value :=
  fun before after => h before.size before after

end Reader

/-- **The bound of a public input reads back**, for bits below 256. -/
theorem readsAt_cell (cell : InstanceValue)
    (hbits : ∀ bits, (cell = .unsigned bits ∨ cell = .signed bits) → bits < 256) :
    ReadsAt cellReader (cellBytes cell) cell := by
  unfold cellReader
  refine readsAt_get_bind fun start => ?_
  cases cell with
  | field =>
    exact readsAt_of_eq (readsAt_bind (readsAt_number (n := 0) (by decide))
      (readsAt_bind (readsAt_number (n := 0) (by decide)) (readsAt_pure _))) (by
        rw [ByteArray.append_empty]; rfl)
  | unsigned bits =>
    exact readsAt_of_eq (readsAt_bind (readsAt_number (n := 1) (by decide))
      (readsAt_bind (readsAt_number (n := bits) (by simpa using hbits bits (.inl rfl)))
        (readsAt_pure _))) (by rw [ByteArray.append_empty]; rfl)
  | signed bits =>
    exact readsAt_of_eq (readsAt_bind (readsAt_number (n := 2) (by decide))
      (readsAt_bind (readsAt_number (n := bits) (by simpa using hbits bits (.inr rfl)))
        (readsAt_pure _))) (by rw [ByteArray.append_empty]; rfl)

namespace Reader

/-- Read the rest of a compiled circuit after the rule of its public inputs: the last lines
of `Relation.Reader.relation`. -/
def afterRule (front : Front) (factored : Bool) (products : Array Product)
    (publicCells : Array PublicCell) (instanceRule : InstanceRule) : Reader Relation := do
  let mut binary := none
  if ← tag? "binary circuit placement v1" then
    binary := some (← binarySection)
  let mut bitProducts := #[]
  if ← tag? "batched Pallas bit products v1" then
    let count ← u64
    if count = 0 then throw "bit products are announced, and there are none"
    bitProducts ← many count do
      let equation ← u64
      let output ← u32
      let left ← u32
      let right ← u32
      return ({ equation := equation, output := output, left := left, right := right } : BitProduct)
  let mut selections := #[]
  if ← tag? "shared Pallas point selection v2" then
    let count ← u64
    if count = 0 then throw "point selections are announced, and there are none"
    selections ← many count do
      let rowCount ← u64
      let coefficients ← many 2048 field
      let rows ← many rowCount do
        let equation ← u64
        let low ← options 8
        let middle ← options 8
        let high ← options 16
        return ({ equation := equation, low := low, middle := middle, high := high } : SelectionRow)
      return ({ coefficients := coefficients.toList, rows := rows.toList } : Selection)
  return {
    bits := front.bits
    rows := front.rows
    adviceLength := front.adviceLength
    slots := front.slots
    equations := front.equations
    factored := factored
    products := products
    publicCells := publicCells
    instanceColumns := front.instanceColumns
    instanceRule := instanceRule
    binary := binary
    bitProducts := bitProducts
    selections := selections }
/-- The reader of the parts after the public cells reads the rule of the public inputs, and
then the rest. -/
theorem afterPublic_eq (front : Front) (factored : Bool) (products : Array Product)
    (publicCells : Array PublicCell) : afterPublic front factored products publicCells
      = (instanceRule front.instanceColumns >>= afterRule front factored products publicCells) :=
  rfl

end Reader

/-- The rule of the public inputs of a compiled circuit fits in the bytes that it is written in,
and agrees with the number of instance columns as halo2 writes it. The paths are under
`halo2_proofs/src/plonk/hinoki/`. -/
structure InstanceFits (r : Relation) : Prop where
  /-- The numbers of columns and of cells fit, and the bits of each bound are below 256:
  `InstanceShape::bind` writes the two lengths `as u64` (`instance.rs:57`, `:59`), and the
  bits are a `u8` (`instance.rs:77`, `:84`). -/
  shape : ∀ columns, r.instanceRule = .shape columns → columns.length < 2 ^ 64
    ∧ ∀ column ∈ columns, column.length < 2 ^ 64
      ∧ ∀ bits, (InstanceValue.unsigned bits ∈ column ∨ InstanceValue.signed bits ∈ column)
        → bits < 256
  /-- A row limit is written only for a circuit with instance columns, and the limit is a
  `usize` written `as u64` (`proof/keygen.rs:203-207`). -/
  rowLimit : ∀ rows, r.instanceRule = .rowLimit rows → r.instanceColumns ≠ 0 ∧ rows < 2 ^ 64
  /-- Nothing is written only for a circuit without instance columns (`proof/keygen.rs:201-208`).
  -/
  none : r.instanceRule = .none → r.instanceColumns = 0

/-- **A shape of the public inputs reads back**, for numbers that fit in their bytes. -/
theorem readsAt_shape (columns : ℕ) (shape : List (List InstanceValue))
    (h : shape.length < 2 ^ 64 ∧ ∀ column ∈ shape, column.length < 2 ^ 64
      ∧ ∀ bits, (InstanceValue.unsigned bits ∈ column ∨ InstanceValue.signed bits ∈ column)
        → bits < 256) :
    ReadsAt (Reader.instanceRule columns) (instanceRuleBytes (.shape shape)) (.shape shape) := by
  have h64 : ∀ n, n < 2 ^ 64 → n < 256 ^ 8 := fun n hn => lt_of_lt_of_eq hn (by decide)
  rw [instanceRuleBytes_shape_eq, instanceRule_eq]
  refine readsAt_bind (readsAt_tag _) ?_
  show ReadsAt shapeReader _ _
  unfold shapeReader
  refine readsAt_of_value_eq (readsAt_bind (readsAt_number (h64 _ h.1))
    (readsAt_map (fun s => InstanceRule.shape s.toList)
      (readsAt_many columnReader columnBytes shape ?_))) (by simp)
  intro column hcolumn
  unfold columnReader
  refine readsAt_of_value_eq (readsAt_bind (readsAt_number (h64 _ (h.2 column hcolumn).1))
    (readsAt_map (fun cells => cells.toList)
      (readsAt_many cellReader cellBytes column fun cell hcell => readsAt_cell cell ?_))) (by simp)
  intro bits hbits
  rcases hbits with hbits | hbits <;> subst hbits
  · exact (h.2 column hcolumn).2 bits (.inl hcell)
  · exact (h.2 column hcolumn).2 bits (.inr hcell)

/-- A row limit reads back after the place of a shape, in a circuit with instance columns. -/
theorem readsAt_noShape_rowLimit (columns rows : ℕ) (hcolumns : columns ≠ 0)
    (hrows : rows < 2 ^ 64) :
    ReadsAt (noShapeReader columns) ("BitZ instance row limit v1".toUTF8 ++ leBytes 8 rows)
      (.rowLimit rows) := by
  unfold noShapeReader
  refine readsAt_bind (readsAt_tag _) ?_
  simp only [ite_true, hcolumns, ite_false]
  exact readsAt_map _ (readsAt_number (lt_of_lt_of_eq hrows (by decide)))

/-- **A row limit reads back**, in a circuit with instance columns: the reader looks for the
tag of a shape, and the 15th byte of the tag of a row limit is not that of a shape. -/
theorem readsAt_rowLimit (columns rows : ℕ) (hcolumns : columns ≠ 0) (hrows : rows < 2 ^ 64) :
    ReadsAt (Reader.instanceRule columns) (instanceRuleBytes (.rowLimit rows))
      (.rowLimit rows) := by
  rw [instanceRuleBytes_rowLimit]
  intro before after
  have hne : ("BitZ instance row limit v1".toUTF8 ++ (leBytes 8 rows ++ after)).extract 0
      "BitZ instance shape v1".toUTF8.size ≠ "BitZ instance shape v1".toUTF8 :=
    extract_ne_of_getElem!_ne (i := 14) (by decide) (by decide) (by decide)
  have habsent := reads_tag_absent "BitZ instance shape v1" before
    ("BitZ instance row limit v1".toUTF8 ++ (leBytes 8 rows ++ after)) hne
  have hrest := readsAt_noShape_rowLimit columns rows hcolumns hrows before after
  rw [instanceRule_eq]
  simp only [ByteArray.append_assoc] at habsent hrest ⊢
  exact reads_bind habsent hrest

/-- **Nothing declared reads back as nothing**, in a circuit without instance columns, if the
bytes that follow start with neither tag. -/
theorem reads_instanceRule_none (columns : ℕ) (hcolumns : columns = 0) (before after : ByteArray)
    (hshape : after.extract 0 "BitZ instance shape v1".toUTF8.size
      ≠ "BitZ instance shape v1".toUTF8)
    (hrow : after.extract 0 "BitZ instance row limit v1".toUTF8.size
      ≠ "BitZ instance row limit v1".toUTF8) :
    Reads (Reader.instanceRule columns) (before ++ after) before.size .none before.size := by
  rw [instanceRule_eq]
  refine reads_bind (reads_tag_absent _ before after hshape) ?_
  show Reads (noShapeReader columns) _ _ _ _
  unfold noShapeReader
  refine reads_bind (reads_tag_absent _ before after hrow) ?_
  simp only [Bool.false_eq_true, ite_false, hcolumns, ne_eq, not_true_eq_false]
  rfl

/-- The bytes after the rule of the public inputs do not start with a tag whose first byte is
`B`: they start with another tag, or there are none. -/
theorem restAfterRule_ne (r : Relation) (tag : ByteArray) (hsize : 0 < tag.size)
    (h0 : tag[0]!.toNat = 66) :
    (binaryBytes r.binary ++ (bitProductsBytes r ++ selectionsBytes r)).extract 0 tag.size
      ≠ tag := by
  have hfirst : ∀ (s : String) (rest : ByteArray), 0 < s.toUTF8.size →
      s.toUTF8[0]!.toNat ≠ 66 → (s.toUTF8 ++ rest).extract 0 tag.size ≠ tag :=
    fun s rest hs hne => extract_ne_of_getElem!_ne hs hsize (fun heq => hne (by rw [heq, h0]))
  cases hb : r.binary with
  | some binary =>
    simp only [binaryBytes, ByteArray.append_assoc]
    exact hfirst _ _ (by decide) (by decide)
  | none =>
    simp only [binaryBytes, ByteArray.empty_append]
    by_cases hbp : r.bitProducts.isEmpty
    · simp only [bitProductsBytes, hbp, ite_true, ByteArray.empty_append]
      by_cases hs : r.selections.isEmpty
      · simp only [selectionsBytes, hs, ite_true]
        intro heq
        have := congrArg ByteArray.size heq
        rw [ByteArray.size_extract, ByteArray.size_empty] at this
        omega
      · simp only [selectionsBytes, hs, Bool.false_eq_true, ite_false, ByteArray.append_assoc]
        exact hfirst _ _ (by decide) (by decide)
    · simp only [bitProductsBytes, hbp, Bool.false_eq_true, ite_false, ByteArray.append_assoc]
      exact hfirst _ _ (by decide) (by decide)

/-- The bytes of a compiled circuit up to its binary circuit. -/
def ruleEnd (r : Relation) : ByteArray := productsEnd r ++ instanceRuleBytes r.instanceRule

/-- **The rule of the public inputs reads back**, for a circuit whose rule fits
(`Relation.InstanceFits`), if the parts after it read back. -/
theorem reads_afterPublic (r : Relation) (h : r.InstanceFits)
    (hrest : Reads (Reader.afterRule (Front.ofRelation r) r.factored r.products r.publicCells
      r.instanceRule) r.encode (ruleEnd r).size r r.encode.size) :
    Reads (Reader.afterPublic (Front.ofRelation r) r.factored r.products r.publicCells) r.encode
      (productsEnd r).size r r.encode.size := by
  have henc : r.encode = productsEnd r ++ instanceRuleBytes r.instanceRule
      ++ (binaryBytes r.binary ++ (bitProductsBytes r ++ selectionsBytes r)) := by
    rw [encode_eq, productsEnd, frontBytes]; simp only [ByteArray.append_assoc]
  have hrule : Reads (Reader.instanceRule r.instanceColumns) r.encode (productsEnd r).size
      r.instanceRule (ruleEnd r).size := by
    rw [ruleEnd, ByteArray.size_append, henc]
    cases hr : r.instanceRule with
    | shape shape =>
      exact readsAt_shape _ shape (h.shape shape hr) _ _
    | rowLimit rows =>
      exact readsAt_rowLimit _ rows (h.rowLimit rows hr).1 (h.rowLimit rows hr).2 _ _
    | none =>
      rw [instanceRuleBytes_none, ByteArray.append_empty, ByteArray.size_empty, Nat.add_zero]
      exact reads_instanceRule_none _ (h.none hr) _ _
        (restAfterRule_ne r _ (by decide) (by decide))
        (restAfterRule_ne r _ (by decide) (by decide))
  rw [Reader.afterPublic_eq]
  exact reads_bind hrule hrest



namespace Reader

/-- Read the rest of a compiled circuit after its binary circuit: the last lines of
`Relation.Reader.relation`. -/
def afterBinary (front : Front) (factored : Bool) (products : Array Product)
    (publicCells : Array PublicCell) (instanceRule : InstanceRule)
    (binary : Option BinarySection) : Reader Relation := do
  let mut bitProducts := #[]
  if ← tag? "batched Pallas bit products v1" then
    let count ← u64
    if count = 0 then throw "bit products are announced, and there are none"
    bitProducts ← many count do
      let equation ← u64
      let output ← u32
      let left ← u32
      let right ← u32
      return ({ equation := equation, output := output, left := left, right := right } : BitProduct)
  let mut selections := #[]
  if ← tag? "shared Pallas point selection v2" then
    let count ← u64
    if count = 0 then throw "point selections are announced, and there are none"
    selections ← many count do
      let rowCount ← u64
      let coefficients ← many 2048 field
      let rows ← many rowCount do
        let equation ← u64
        let low ← options 8
        let middle ← options 8
        let high ← options 16
        return ({ equation := equation, low := low, middle := middle, high := high } : SelectionRow)
      return ({ coefficients := coefficients.toList, rows := rows.toList } : Selection)
  return {
    bits := front.bits
    rows := front.rows
    adviceLength := front.adviceLength
    slots := front.slots
    equations := front.equations
    factored := factored
    products := products
    publicCells := publicCells
    instanceColumns := front.instanceColumns
    instanceRule := instanceRule
    binary := binary
    bitProducts := bitProducts
    selections := selections }
/-- The reader of the parts after the rule of the public inputs reads the binary circuit if its
tag is there, and then the rest. -/
theorem afterRule_eq (front : Front) (factored : Bool) (products : Array Product)
    (publicCells : Array PublicCell) (instanceRule : InstanceRule) :
    afterRule front factored products publicCells instanceRule = (do
      if ← tag? "binary circuit placement v1" then
        afterBinary front factored products publicCells instanceRule (some (← binarySection))
      else afterBinary front factored products publicCells instanceRule none) := rfl

/-- The reader `m`, started where the bytes `x` start, after any bytes and with nothing after
`x`, returns `value` and stops at the end. -/
def ReadsEnd {α : Type} (m : Reader α) (x : ByteArray) (value : α) : Prop :=
  ∀ before : ByteArray, Reads m (before ++ x) before.size value (before.size + x.size)

/-- Reading to the end composes with reading a part before it. -/
theorem readsEnd_bind {α β : Type} {m : Reader α} {f : α → Reader β} {x y : ByteArray} {a : α}
    {b : β} (hm : ReadsAt m x a) (hf : ReadsEnd (f a) y b) : ReadsEnd (m >>= f) (x ++ y) b := by
  intro before
  have h1 := hm before y
  have h2 := hf (before ++ x)
  rw [ByteArray.size_append] at h2
  rw [← ByteArray.append_assoc, ByteArray.size_append, ← Nat.add_assoc]
  exact reads_bind h1 h2

/-- A tag that is not there is read as not there, before bytes that do not start with it. -/
theorem readsEnd_tag_absent {β : Type} (tag : String) {f : Bool → Reader β} {y : ByteArray}
    {b : β} (hne : y.extract 0 tag.toUTF8.size ≠ tag.toUTF8) (hf : ReadsEnd (f false) y b) :
    ReadsEnd (tag? tag >>= f) y b := fun before =>
  reads_bind (reads_tag_absent tag before y hne) (hf before)

/-- A reader that returns a value without reading reads it at the end. -/
theorem readsEnd_pure {α : Type} (value : α) : ReadsEnd (pure value) .empty value := by
  intro before
  rw [ByteArray.append_empty, ByteArray.size_empty, Nat.add_zero]
  rfl

end Reader

/-- The bytes of an optional slot: a byte 1 and the slot, or a byte 0. -/
def optionBytes : Option ℕ → ByteArray
  | none => leBytes 1 0
  | some slot => leBytes 1 1 ++ leBytes 4 slot

/-- The bytes of a list of optional slots are those of each, one after another. -/
theorem optionsBytes_eq (slots : List (Option ℕ)) :
    optionsBytes slots = catMap optionBytes slots := by
  unfold optionsBytes putOptions catMap
  refine foldl_congr_fun ?_ _ _
  intro out slot
  cases slot with
  | none =>
    show out.push 0 = out ++ leBytes 1 0
    rw [leBytes_one, push_eq]
    rfl
  | some slot =>
    show putLE (out.push 1) 4 slot = out ++ (leBytes 1 1 ++ leBytes 4 slot)
    rw [putLE_eq_leBytes, leBytes_one, push_eq out, ByteArray.append_assoc]
    rfl

/-- **A list of optional slots reads back**, for slots below `2 ^ 32`. -/
theorem readsAt_options (slots : List (Option ℕ))
    (h : ∀ slot ∈ slots, ∀ s, slot = some s → s < 2 ^ 32) :
    ReadsAt (options slots.length) (optionsBytes slots) slots := by
  rw [optionsBytes_eq]
  unfold options
  refine readsAt_of_value_eq (readsAt_map (fun slots : Array (Option ℕ) => slots.toList)
    (readsAt_many _ optionBytes slots ?_)) (by simp)
  intro slot hslot
  refine readsAt_get_bind fun start => ?_
  cases slot with
  | none =>
    exact readsAt_of_eq (readsAt_bind (readsAt_number (n := 0) (by decide)) (readsAt_pure _))
      ByteArray.append_empty
  | some s =>
    exact readsAt_bind (readsAt_number (n := 1) (by decide))
      (readsAt_map _ (readsAt_number (lt_of_lt_of_eq (h _ hslot s rfl) (by decide))))

/-- The parts of a compiled circuit after the rule of its public inputs fit in the bytes that
they are written in. The paths are under `halo2_proofs/src/plonk/hinoki/`. -/
structure TailFits (r : Relation) : Prop where
  /-- Interchange precedes selection of the S1 transcript. -/
  legacy : r.upperLimbs = false
  /-- The first bit of the binary circuit is a `usize` written `as u64`
  (`proof/keygen.rs:211`). -/
  binaryStart : ∀ binary, r.binary = some binary → binary.start < 2 ^ 64
  /-- The number of bit products is a `usize` written `as u64` (`proof/keygen.rs:219`). -/
  bitProductsSize : r.bitProducts.size < 2 ^ 64
  /-- A bit product's equation is a `usize` written `as u64`, and its three slots are `Var`s,
  which are `u32` (`proof/keygen.rs:221-224`, `circuit/relation/mod.rs:29`). -/
  bitProducts : ∀ product ∈ r.bitProducts.toList, product.equation < 2 ^ 64
    ∧ product.output < 2 ^ 32 ∧ product.left < 2 ^ 32 ∧ product.right < 2 ^ 32
  /-- The number of point selections is a `usize` written `as u64` (`proof/keygen.rs:229`). -/
  selectionsSize : r.selections.size < 2 ^ 64
  /-- A point selection has 2048 coefficients, 16 for each of the two coordinates of each of
  its 64 pairs, which `SplitSelection::absorb` writes all (`circuit/relation/split_lookup.rs:31-35`,
  64 from `:158`); its number of queries and each query's equation are `usize`s written
  `as u64` (`:30`, `:37`); a query has 8, 8 and 16 optional slots, its types
  `[Option<Var>; 8]`, `[Option<Var>; 8]` and `[Option<Var>; 16]` (`:23-25`), and each slot is a
  `Var`, which is `u32` (`:40`). -/
  selections : ∀ selection ∈ r.selections.toList, selection.coefficients.length = 2048
    ∧ selection.rows.length < 2 ^ 64
    ∧ ∀ row ∈ selection.rows, row.equation < 2 ^ 64 ∧ row.low.length = 8
      ∧ row.middle.length = 8 ∧ row.high.length = 16
      ∧ ∀ slot ∈ row.low ++ row.middle ++ row.high, ∀ s, slot = some s → s < 2 ^ 32

/-- **A bit product reads back**, for numbers that fit in their bytes. -/
theorem readsAt_bitProduct (product : BitProduct) (h : product.equation < 2 ^ 64
    ∧ product.output < 2 ^ 32 ∧ product.left < 2 ^ 32 ∧ product.right < 2 ^ 32) :
    ReadsAt (do
      let equation ← u64
      let output ← u32
      let left ← u32
      let right ← u32
      return (⟨equation, output, left, right⟩ : BitProduct))
      (bitProductBytes product) product :=
  readsAt_bind (readsAt_number (lt_of_lt_of_eq h.1 (by decide)))
    (readsAt_bind (readsAt_number (lt_of_lt_of_eq h.2.1 (by decide)))
      (readsAt_bind (readsAt_number (lt_of_lt_of_eq h.2.2.1 (by decide)))
        (readsAt_map (fun right =>
          (⟨product.equation, product.output, product.left, right⟩ : BitProduct))
          (readsAt_number (lt_of_lt_of_eq h.2.2.2 (by decide))))))

/-- **A query of a point selection reads back**, for lists of 8, 8 and 16 optional slots
and numbers that fit in their bytes. -/
theorem readsAt_selectionRow (row : SelectionRow) (h : row.equation < 2 ^ 64 ∧ row.low.length = 8
      ∧ row.middle.length = 8 ∧ row.high.length = 16
      ∧ ∀ slot ∈ row.low ++ row.middle ++ row.high, ∀ s, slot = some s → s < 2 ^ 32) :
    ReadsAt (do
      let equation ← u64
      let low ← options 8
      let middle ← options 8
      let high ← options 16
      return ({ equation := equation, low := low, middle := middle, high := high } : SelectionRow))
      (selectionRowBytes row) row := by
  obtain ⟨hequation, hlow, hmiddle, hhigh, hslots⟩ := h
  have hl := readsAt_options row.low (fun slot hslot => hslots slot (by simp [hslot]))
  have hm := readsAt_options row.middle (fun slot hslot => hslots slot (by simp [hslot]))
  have hh := readsAt_options row.high (fun slot hslot => hslots slot (by simp [hslot]))
  rw [hlow] at hl
  rw [hmiddle] at hm
  rw [hhigh] at hh
  exact readsAt_bind (readsAt_number (lt_of_lt_of_eq hequation (by decide)))
    (readsAt_bind hl (readsAt_bind hm (readsAt_map (fun high =>
      (⟨row.equation, row.low, row.middle, high⟩ : SelectionRow)) hh)))

/-- **A point selection reads back**, for 2048 coefficients and queries that fit. -/
theorem readsAt_selection (selection : Selection) (h : selection.coefficients.length = 2048
    ∧ selection.rows.length < 2 ^ 64
    ∧ ∀ row ∈ selection.rows, row.equation < 2 ^ 64 ∧ row.low.length = 8
      ∧ row.middle.length = 8 ∧ row.high.length = 16
      ∧ ∀ slot ∈ row.low ++ row.middle ++ row.high, ∀ s, slot = some s → s < 2 ^ 32) :
    ReadsAt (do
      let rowCount ← u64
      let coefficients ← many 2048 field
      let rows ← many rowCount do
        let equation ← u64
        let low ← options 8
        let middle ← options 8
        let high ← options 16
        return ({ equation := equation, low := low, middle := middle, high := high } : SelectionRow)
      return ({ coefficients := coefficients.toList, rows := rows.toList } : Selection))
      (selectionBytes selection) selection := by
  obtain ⟨hcoefficients, hrows, hrow⟩ := h
  have hc := readsAt_many field (fun x => leBytes 32 x.val) selection.coefficients
    (fun x _ => readsAt_field x)
  rw [hcoefficients] at hc
  exact readsAt_bind (readsAt_number (lt_of_lt_of_eq hrows (by decide)))
    (readsAt_bind hc (readsAt_map (fun rows : Array SelectionRow =>
      (⟨selection.coefficients.toArray.toList, rows.toList⟩ : Selection))
      (readsAt_many _ selectionRowBytes selection.rows fun row hmem =>
        readsAt_selectionRow row (hrow row hmem))))

/-- What is read to the end as a value is read as a value equal to it. -/
theorem readsEnd_of_value_eq {α : Type} {m : Reader α} {x : ByteArray} {value value' : α}
    (h : ReadsEnd m x value) (hvalue : value = value') : ReadsEnd m x value' := hvalue ▸ h

/-- No bytes do not start with a tag. -/
theorem extract_empty_ne (tag : String) (h : 0 < tag.toUTF8.size) :
    ByteArray.empty.extract 0 tag.toUTF8.size ≠ tag.toUTF8 := by
  intro heq
  have := congrArg ByteArray.size heq
  rw [ByteArray.size_extract, ByteArray.size_empty] at this
  omega

/-- The bytes of the point selections do not start with a tag whose first byte is not `s`. -/
theorem selections_ne (r : Relation) (tag : String) (hsize : 0 < tag.toUTF8.size)
    (h0 : tag.toUTF8[0]!.toNat ≠ 115) :
    (selectionsBytes r).extract 0 tag.toUTF8.size ≠ tag.toUTF8 := by
  by_cases hs : r.selections.isEmpty
  · simp only [selectionsBytes, hs, ite_true]
    exact extract_empty_ne tag hsize
  · simp only [selectionsBytes, hs, Bool.false_eq_true, ite_false, ByteArray.append_assoc]
    exact extract_ne_of_getElem!_ne (i := 0) (by decide) hsize
      (fun heq => h0 (by rw [← heq]; decide))

/-- **The bit products and the point selections read back**, to the end of the bytes, for a
circuit whose parts fit (`Relation.TailFits`). Where a tag is not written, the bytes that
follow are the other tag, whose first byte differs, or none. -/
theorem readsEnd_afterBinary (r : Relation) (h : r.TailFits) :
    ReadsEnd (afterBinary (Front.ofRelation r) r.factored r.products r.publicCells
      r.instanceRule r.binary) (bitProductsBytes r ++ selectionsBytes r) r := by
  unfold afterBinary
  by_cases hbp : r.bitProducts.isEmpty
  · have hbpEq : r.bitProducts = #[] := by simpa using hbp
    rw [show bitProductsBytes r = .empty by simp only [bitProductsBytes, hbp, ite_true],
      ByteArray.empty_append]
    refine readsEnd_tag_absent _ (selections_ne r _ (by decide) (by decide)) ?_
    simp only [Bool.false_eq_true, ite_false]
    by_cases hs : r.selections.isEmpty
    · have hsEq : r.selections = #[] := by simpa using hs
      rw [show selectionsBytes r = .empty by simp only [selectionsBytes, hs, ite_true]]
      refine readsEnd_tag_absent _ (extract_empty_ne _ (by decide)) ?_
      simp only [Bool.false_eq_true, ite_false]
      refine readsEnd_of_value_eq (readsEnd_pure _) ?_
      rw [← hbpEq, ← hsEq]
      rw [← h.legacy]
      rfl
    · have hne : r.selections.size ≠ 0 := by simpa using hs
      rw [show selectionsBytes r = "shared Pallas point selection v2".toUTF8
        ++ (leBytes 8 r.selections.size ++ (catMap selectionBytes r.selections.toList
          ++ ByteArray.empty)) by
        simp only [selectionsBytes, hs, Bool.false_eq_true, ite_false, ByteArray.append_assoc,
          ByteArray.append_empty]]
      refine readsEnd_bind (readsAt_tag _) ?_
      simp only [ite_true]
      refine readsEnd_bind (readsAt_number (lt_of_lt_of_eq h.selectionsSize (by decide))) ?_
      simp only [hne, ite_false]
      refine readsEnd_bind (readsAt_many _ selectionBytes r.selections.toList
        fun selection hmem => readsAt_selection selection (h.selections selection hmem)) ?_
      refine readsEnd_of_value_eq (readsEnd_pure _) ?_
      rw [← hbpEq]
      rw [← h.legacy]
      rfl
  · have hbpne : r.bitProducts.size ≠ 0 := by simpa using hbp
    rw [show bitProductsBytes r = "batched Pallas bit products v1".toUTF8
      ++ (leBytes 8 r.bitProducts.size ++ catMap bitProductBytes r.bitProducts.toList) by
      simp only [bitProductsBytes, hbp, Bool.false_eq_true, ite_false, ByteArray.append_assoc]]
    simp only [ByteArray.append_assoc]
    refine readsEnd_bind (readsAt_tag _) ?_
    simp only [ite_true]
    refine readsEnd_bind (readsAt_number (lt_of_lt_of_eq h.bitProductsSize (by decide))) ?_
    simp only [hbpne, ite_false]
    refine readsEnd_bind (readsAt_many _ bitProductBytes r.bitProducts.toList
      fun product hmem => readsAt_bitProduct product (h.bitProducts product hmem)) ?_
    by_cases hs : r.selections.isEmpty
    · have hsEq : r.selections = #[] := by simpa using hs
      rw [show selectionsBytes r = .empty by simp only [selectionsBytes, hs, ite_true]]
      refine readsEnd_tag_absent _ (extract_empty_ne _ (by decide)) ?_
      simp only [Bool.false_eq_true, ite_false]
      refine readsEnd_of_value_eq (readsEnd_pure _) ?_
      rw [← hsEq]
      rw [← h.legacy]
      rfl
    · have hne : r.selections.size ≠ 0 := by simpa using hs
      rw [show selectionsBytes r = "shared Pallas point selection v2".toUTF8
        ++ (leBytes 8 r.selections.size ++ (catMap selectionBytes r.selections.toList
          ++ ByteArray.empty)) by
        simp only [selectionsBytes, hs, Bool.false_eq_true, ite_false, ByteArray.append_assoc,
          ByteArray.append_empty]]
      refine readsEnd_bind (readsAt_tag _) ?_
      simp only [ite_true]
      refine readsEnd_bind (readsAt_number (lt_of_lt_of_eq h.selectionsSize (by decide))) ?_
      simp only [hne, ite_false]
      refine readsEnd_bind (readsAt_many _ selectionBytes r.selections.toList
        fun selection hmem => readsAt_selection selection (h.selections selection hmem)) ?_
      refine readsEnd_of_value_eq (readsEnd_pure _) ?_
      rw [← h.legacy]
      rfl

/-- **The parts after the rule of the public inputs read back**, for a circuit whose parts fit
(`Relation.TailFits`), if the binary circuit reads back from where it is in the bytes of the
compiled circuit (`hbinary`). Where the tag of the binary circuit is not written, the bytes
that follow start with another tag: the second byte of the bit products' tag, and the first of
the point selections', differ from it. -/
theorem reads_afterRule (r : Relation) (h : r.TailFits)
    (hbinary : ∀ binary, r.binary = some binary → Reads (binaryCircuit binary.start) r.encode
      (ruleEnd r ++ "binary circuit placement v1".toUTF8 ++ leBytes 8 binary.start).size binary
      (ruleEnd r ++ binaryBytes r.binary).size) :
    Reads (Reader.afterRule (Front.ofRelation r) r.factored r.products r.publicCells
      r.instanceRule) r.encode (ruleEnd r).size r r.encode.size := by
  have henc : r.encode = ruleEnd r ++ binaryBytes r.binary
      ++ (bitProductsBytes r ++ selectionsBytes r) := by
    rw [encode_eq, ruleEnd, productsEnd, frontBytes]; simp only [ByteArray.append_assoc]
  have hend := readsEnd_afterBinary r h (ruleEnd r ++ binaryBytes r.binary)
  rw [← henc, ← ByteArray.size_append, ← henc] at hend
  rw [Reader.afterRule_eq]
  cases hb : r.binary with
  | none =>
    rw [hb] at hend henc
    have hne : (bitProductsBytes r ++ selectionsBytes r).extract 0
        "binary circuit placement v1".toUTF8.size ≠ "binary circuit placement v1".toUTF8 := by
      by_cases hbp : r.bitProducts.isEmpty
      · rw [show bitProductsBytes r = .empty by simp only [bitProductsBytes, hbp, ite_true],
          ByteArray.empty_append]
        exact selections_ne r _ (by decide) (by decide)
      · simp only [bitProductsBytes, hbp, Bool.false_eq_true, ite_false, ByteArray.append_assoc]
        exact extract_ne_of_getElem!_ne (i := 1) (by decide) (by decide) (by decide)
    have habsent := reads_tag_absent _ (ruleEnd r) _ hne
    simp only [binaryBytes, ByteArray.append_empty] at henc hend
    rw [← henc] at habsent
    exact reads_bind habsent hend
  | some binary =>
    rw [hb] at hend henc hbinary
    have hstart := h.binaryStart binary hb
    simp only [binaryBytes] at henc hend hbinary
    have htag := readsAt_tag "binary circuit placement v1" (ruleEnd r)
      (leBytes 8 binary.start ++ binary.bytes ++ (bitProductsBytes r ++ selectionsBytes r))
    have hnumber := readsAt_number (width := 8) (n := binary.start)
      (lt_of_lt_of_eq hstart (by decide)) (ruleEnd r ++ "binary circuit placement v1".toUTF8)
      (binary.bytes ++ (bitProductsBytes r ++ selectionsBytes r))
    have hencTag : r.encode = ruleEnd r ++ "binary circuit placement v1".toUTF8
        ++ (leBytes 8 binary.start ++ binary.bytes
          ++ (bitProductsBytes r ++ selectionsBytes r)) := by
      rw [henc]; simp only [ByteArray.append_assoc]
    have hencNumber : r.encode = ruleEnd r ++ "binary circuit placement v1".toUTF8
        ++ putLE .empty 8 binary.start
          ++ (binary.bytes ++ (bitProductsBytes r ++ selectionsBytes r)) := by
      rw [henc]; simp only [ByteArray.append_assoc]; rfl
    rw [← hencTag, ← ByteArray.size_append] at htag
    rw [← hencNumber, ← ByteArray.size_append] at hnumber
    refine reads_bind htag ?_
    show Reads ((u64 >>= binaryCircuit) >>= fun binary => afterBinary _ _ _ _ _ (some binary))
      _ _ _ _
    exact reads_bind (reads_bind hnumber (hbinary binary rfl)) hend


end

end Relation

/-- What `Relation.parse` checks of a compiled circuit that it has read, beside the bytes: the
shapes that no compiled circuit of halo2 has, and the counts of the binary circuit. The paths
are under `halo2_proofs/src/plonk/hinoki/`. -/
structure Relation.Compiled (r : Relation) : Prop where
  /-- Every index of the Pallas side names something that the circuit has. halo2's compiler
  makes every index from a slot, an equation or a cell that it has made, and its verifier
  indexes without asking (`Relation.inRange`); no one line of the Rust says it. -/
  inRange : r.inRange = true
  /-- Every product has two forms at least: halo2's product is a left form, a right form and
  a list of more (`FactoredProduct`, `circuit/relation/mod.rs:127-133`). -/
  productsHaveTwoForms : r.productsHaveTwoForms = true
  /-- The first equation of each query of a point selection is even (`split_lookup`,
  `circuit/relation/split_lookup.rs:147-157`). -/
  evenEquations : r.evenEquations = true
  /-- The binary section's counts are those that its own bytes give. This is how the Lean
  holds a binary circuit, and no type of the Rust: `Relation.encode` writes the bytes and not
  the counts. -/
  binaryCounted : r.binaryCounted = true
  /-- Every slot is at most 255 bits wide (`Compiler::view`, `circuit/relation/mod.rs:895-899`,
  and its callers, which `Relation.slotsWithinField` lists). -/
  slotsWithinField : r.slotsWithinField = true
  /-- Every derived wire of the binary circuit names only derived wires before it
  (`BinaryCircuitBuilder::derive`, `circuit/binary_circuit/mod.rs:635-647`). -/
  derivedInOrder : (r.binary.all (·.derivedInOrder)) = true

/-- The numbers of a compiled circuit fit in the bytes that they are written in: its front
(`Relation.FrontFits`), its products and public cells (`Relation.ProductsFit`), the rule of its
public inputs (`Relation.InstanceFits`), and the parts after it (`Relation.TailFits`). -/
structure Relation.Fits (r : Relation) : Prop where
  /-- The front fits. -/
  front : r.FrontFits
  /-- The products and the public cells fit. -/
  products : r.ProductsFit
  /-- The rule of the public inputs fits. -/
  instanceRule : r.InstanceFits
  /-- The parts after the rule fit. -/
  tail : r.TailFits

/-- A binary section that `Relation.BinarySection.ofBytes` gives is what the reader reads from
its bytes alone, from the first to the last. -/
theorem Relation.reads_of_ofBytes {start : ℕ} {bytes : ByteArray}
    {binary : Relation.BinarySection}
    (h : Relation.BinarySection.ofBytes start bytes = some binary) :
    Relation.Reader.Reads (Relation.Reader.binaryCircuit start) bytes 0 binary bytes.size := by
  unfold Relation.BinarySection.ofBytes at h
  unfold Relation.Reader.Reads
  split at h
  · rename_i read last hrun
    split at h
    · rename_i hlast
      rw [Option.some.injEq] at h
      rw [hrun, h, hlast]
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- **The binary section of a compiled circuit reads back from where it is**, after its tag and
its first bit. The section's bytes give it back alone (`Relation.binaryCounted`, in
`Relation.Compiled`), and so they do among other bytes (`Relation.Reader.binaryFrames`): the
bytes after them start with the tag of the bit products or of the point selections, whose first
or second byte differs from the tag of a placement, or there are none. -/
theorem Relation.reads_binarySection {r : Relation} (hr : r.Compiled)
    (binary : Relation.BinarySection) (hb : r.binary = some binary) : Relation.Reader.Reads
      (Relation.Reader.binaryCircuit binary.start) r.encode
      (Relation.ruleEnd r ++ "binary circuit placement v1".toUTF8
        ++ Relation.leBytes 8 binary.start).size binary
      (Relation.ruleEnd r ++ Relation.binaryBytes r.binary).size := by
  have hcounted := hr.binaryCounted
  simp only [Relation.binaryCounted, hb, Option.all_some] at hcounted
  have hread := Relation.reads_of_ofBytes (eq_of_beq hcounted)
  have hafter : (Relation.bitProductsBytes r ++ Relation.selectionsBytes r).extract 0
      "separated binary witness v1".toUTF8.size ≠ "separated binary witness v1".toUTF8 := by
    by_cases hbp : r.bitProducts.isEmpty
    · rw [show Relation.bitProductsBytes r = .empty by
        simp only [Relation.bitProductsBytes, hbp, ite_true], ByteArray.empty_append]
      by_cases hs : r.selections.isEmpty
      · simp only [Relation.selectionsBytes, hs, ite_true]
        exact Relation.extract_empty_ne _ (by decide)
      · simp only [Relation.selectionsBytes, hs, Bool.false_eq_true, ite_false,
          ByteArray.append_assoc]
        exact Relation.extract_ne_of_getElem!_ne (i := 1) (by decide) (by decide) (by decide)
    · simp only [Relation.bitProductsBytes, hbp, Bool.false_eq_true, ite_false,
        ByteArray.append_assoc]
      exact Relation.extract_ne_of_getElem!_ne (i := 0) (by decide) (by decide) (by decide)
  have h := Relation.Reader.binaryFrames
    (before := Relation.ruleEnd r ++ "binary circuit placement v1".toUTF8
      ++ Relation.leBytes 8 binary.start) hread hafter
  have henc : r.encode = Relation.ruleEnd r ++ "binary circuit placement v1".toUTF8
      ++ Relation.leBytes 8 binary.start ++ binary.bytes
      ++ (Relation.bitProductsBytes r ++ Relation.selectionsBytes r) := by
    rw [Relation.encode_eq, Relation.ruleEnd, Relation.productsEnd, Relation.frontBytes, hb]
    simp only [Relation.binaryBytes, ByteArray.append_assoc]
  rw [← henc] at h
  rw [hb]
  simp only [Relation.binaryBytes]
  rw [show Relation.ruleEnd r ++ ("binary circuit placement v1".toUTF8
      ++ Relation.leBytes 8 binary.start ++ binary.bytes) = Relation.ruleEnd r
      ++ "binary circuit placement v1".toUTF8 ++ Relation.leBytes 8 binary.start
      ++ binary.bytes by
    simp only [ByteArray.append_assoc], ByteArray.size_append (b := binary.bytes)]
  exact h

/-- **The reader reads a compiled circuit from its bytes**, to the last byte, if it has what
`Relation.parse` checks and its numbers fit in their bytes. -/
theorem Relation.reads_relation {r : Relation} (hr : r.Compiled) (hfits : r.Fits) :
    Relation.Reader.Reads Relation.Reader.relation r.encode 0 r r.encode.size := by
  obtain ⟨suffix, hsuffix⟩ : ∃ suffix, r.encode = Relation.frontBytes r ++ suffix :=
    ⟨Relation.factoredBytes r
      ++ Relation.catMap (Relation.productBytes r.factored) r.products.toList
      ++ Relation.catMap Relation.publicCellBytes r.publicCells.toList
      ++ Relation.instanceRuleBytes r.instanceRule ++ Relation.binaryBytes r.binary
      ++ Relation.bitProductsBytes r ++ Relation.selectionsBytes r,
      by rw [Relation.encode_eq, Relation.frontBytes]; simp only [ByteArray.append_assoc]⟩
  have hfront := Relation.readsAt_front r hfits.front ByteArray.empty suffix
  rw [ByteArray.empty_append, ByteArray.size_empty, Nat.zero_add, ← hsuffix] at hfront
  rw [Relation.Reader.relation_eq]
  exact Relation.Reader.reads_bind hfront
    (Relation.reads_afterEquations r hfits.products
      (Relation.reads_afterPublic r hfits.instanceRule
        (Relation.reads_afterRule r hfits.tail (Relation.reads_binarySection hr))))

/-- **A compiled circuit reads back from its bytes**, if it has what `Relation.parse` checks
(`Relation.Compiled`) and its numbers fit in their bytes (`Relation.Fits`), which halo2's
compiler and types give. -/
theorem Relation.parse_encode {r : Relation} (hr : r.Compiled) (hfits : r.Fits) :
    Relation.parse r.encode = .ok r := by
  have hread : (Relation.Reader.relation.run r.encode).run 0 = .ok (r, r.encode.size) :=
    Relation.reads_relation hr hfits
  have hreadOk : Relation.read r.encode = .ok r := by
    simp [Relation.read, hread, bind, Except.bind, hr.productsHaveTwoForms, hr.evenEquations,
      hr.binaryCounted, hr.slotsWithinField, hr.derivedInOrder, pure, Except.pure]
  simp [Relation.parse, hreadOk, bind, Except.bind, hr.inRange, pure, Except.pure]

end PQZcash.Hinoki
