module

public import PQZcash.Hinoki.Capture.WriteKey
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Witness
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Written
import all Init.Data.String.Defs
import all Init.Data.Array.Basic

@[expose] public section

/-!
# A key that the round trip of a key file is about

`Capture.key_of_exportKey` (`PQZcash/Hinoki/Capture/WriteKey.lean`) and `Relation.parse_encode`
(`PQZcash/Hinoki/Relation/WriteBytes.lean`) take conditions on a key: that halo2 can export it
(`Capture.Exportable`), that its compiled circuit has what `Relation.parse` checks
(`Relation.Compiled`), and that its numbers fit in their bytes (`Relation.Fits`). This file
shows that a key has all three, so the two theorems are not about no key.

The key is `Composition.Witness.smallKey`
(`PQZcash/Hinoki/Soundness/Composition/Verifier/Witness.lean`). Its compiled circuit has factored
gates, two slots, two equations, a product of three forms, a public cell, a declared shape of the
public inputs, a binary circuit of five gates and two derived wires, a bit product, and a point
selection of one query. It has no row limit, and its binary circuit has no word addition, no
binding and no placement.

## What is proved, and what is not

Proved: the three conditions of the small key (`smallKey_exportable`, `smallKey_compiled`,
`smallKey_fits`), and the two theorems at it (`smallKey_parse_encode`, `smallKey_exportKey`).
Its binary circuit is given as halo2 holds it (`smallBinary`), and its section is what halo2's
writer writes of it (`smallBinary_section`), so the key meets `Relation.WrittenCompiled`
(`smallKey_written`) and the count of its binary section is a theorem
(`smallKey_compiled`). A binary circuit with a word addition, a binding and a placement,
which the small key lacks, is given too (`placedBinary`, `placedBinary_section`,
`placedBinary_fits`): it is that of `Relation.testPlaced`. The two meet what the sixth stage
checks, `placedBinary` with an address for each bit (`smallBinary_stage`,
`placedBinaryStage_stage`), so the stage's gates and bindings are theirs
(`placedBinaryStage_holds_iff`), and the binary half of the soundness theorem's relation at the
small key is that every gate of `smallBinary` holds at the message's bits
(`smallKey_binaryHolds_iff`).
Most clauses are computed by the kernel. The size of the bytes of the compiled circuit is not:
the point selection's 2048 coefficients are 64 KiB of bytes, and the kernel does not finish
building them, so their size is counted by hand (`size_selectionsBytes_lt`). Nothing is said of
the Recovery key.
-/

namespace PQZcash.Hinoki.Composition.Witness

open PQZcash.Hinoki.Relation

/-- The bytes of the values of a list, one after another, are as many as the bytes of each,
added. -/
theorem size_catMap {α : Type} (enc : α → ByteArray) (values : List α) :
    (catMap enc values).size = (values.map fun value => (enc value).size).sum := by
  induction values with
  | nil => rfl
  | cons value values ih =>
    rw [catMap_cons, ByteArray.size_append, ih, List.map_cons, List.sum_cons]

/-- The coefficients of a point selection are 32 bytes each. -/
theorem size_coefficients (coefficients : List CompElliptic.Fields.Pasta.PallasBaseField) :
    (catMap (fun x => leBytes 32 x.val) coefficients).size = 32 * coefficients.length := by
  rw [size_catMap]
  simp only [size_leBytes, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]

/-- The point selection of the small key. -/
def smallSelection : Selection :=
  ⟨List.replicate 2048 4, [⟨0, List.replicate 8 none, some 1 :: List.replicate 7 none,
    List.replicate 16 (some 0)⟩]⟩

/-- The small key has that one point selection. -/
theorem smallKey_selections : smallKey.relation.selections = #[smallSelection] := rfl

/-- The bytes of the small key's point selection are fewer than `2 ^ 20`: 8 for the number of
its queries, 32 for each of its 2048 coefficients, and the bytes of its one query. -/
theorem size_smallSelection_lt : (selectionBytes smallSelection).size < 2 ^ 20 := by
  rw [selectionBytes, ByteArray.size_append, ByteArray.size_append, size_coefficients]
  have hrows : (catMap selectionRowBytes smallSelection.rows).size < 1000 := by decide +kernel
  have hcount : (leBytes 8 smallSelection.rows.length).size = 8 := size_leBytes _ _
  have hlength : smallSelection.coefficients.length = 2048 := List.length_replicate
  omega

/-- The bytes of the small key's point selections, with their tag and number, are fewer than
`2 ^ 21`. -/
theorem size_selectionsBytes_lt : (selectionsBytes smallKey.relation).size < 2 ^ 21 := by
  have hne : (#[smallSelection] : Array Selection).isEmpty = false := rfl
  have hselection := size_smallSelection_lt
  rw [selectionsBytes, smallKey_selections, hne]
  simp only [Bool.false_eq_true, ite_false, ByteArray.size_append, List.size_toArray,
    size_leBytes, catMap_cons, catMap_nil, ByteArray.append_empty]
  have htag : "shared Pallas point selection v2".toUTF8.size = 32 := by decide
  omega

/-- The bytes of the small key's compiled circuit are fewer than `2 ^ 63`. -/
theorem size_encode_smallKey_lt : smallKey.relation.encode.size < 2 ^ 63 := by
  have hselections := size_selectionsBytes_lt
  rw [encode_eq]
  have hrest : (headerBytes smallKey.relation ++ catMap slotBytes smallKey.relation.slots.toList
      ++ catMap equationBytes smallKey.relation.equations.toList
      ++ factoredBytes smallKey.relation
      ++ catMap (productBytes smallKey.relation.factored) smallKey.relation.products.toList
      ++ catMap publicCellBytes smallKey.relation.publicCells.toList
      ++ instanceRuleBytes smallKey.relation.instanceRule ++ binaryBytes smallKey.relation.binary
      ++ bitProductsBytes smallKey.relation).size < 2 ^ 20 := by decide +kernel
  rw [ByteArray.size_append]
  omega

/-- **The small key can be exported**: its domain is short, its two logarithms are small, and
its compiled circuit has fewer than `2 ^ 63` bytes. -/
theorem smallKey_exportable : Capture.Exportable smallKey where
  domain_lt := by decide +kernel
  logRows_lt := by decide +kernel
  logBits_lt := by decide +kernel
  circuit_lt := size_encode_smallKey_lt

/-- Every product of the small key's compiled circuit has two forms at least. -/
theorem smallKey_productsHaveTwoForms : smallKey.relation.productsHaveTwoForms = true := by
  decide +kernel

/-- The query of the small key's point selection has an even first equation. -/
theorem smallKey_evenEquations : smallKey.relation.evenEquations = true := by decide +kernel

/-- Every slot of the small key's compiled circuit is at most 255 bits wide. -/
theorem smallKey_slotsWithinField : smallKey.relation.slotsWithinField = true := by
  decide +kernel

/-- Every derived wire of the small key's binary circuit names only those before it. -/
theorem smallKey_derivedInOrder : smallKey.relation.binary.all (·.derivedInOrder) = true := by
  decide +kernel

/-- A wire of a small test circuit as a wire of a binary circuit. -/
def binaryWire : RingSwitch.Circuit.TestWire → Binary.Wire
  | .bit index => .witness index
  | .derived index => .derived index

/-- A form of a small test circuit as an affine form. -/
def binaryForm (form : RingSwitch.Circuit.TestForm) : Binary.Affine :=
  ⟨form.constant, form.wires.map binaryWire⟩

/-- The small key's binary circuit as halo2 holds it: three inputs, two derived wires, and five
gates, of which the second, third and fifth have a product; no word addition, binding or
placement. The test writer gives each gate 0 derived wires before it. -/
def smallBinary : Binary.Circuit :=
  let t := RingSwitch.Circuit.testCircuit 3 2 5
  { derived := t.derived.map binaryForm
    bits := t.bits
    inputs := t.inputs
    gates := t.gates.map fun gate =>
      ⟨gate.output, 0, binaryForm gate.linear,
        gate.factors.map fun f => ⟨binaryForm f.left, binaryForm f.right⟩⟩
    additions := []
    bindings := []
    placement := none }

/-- The small key's binary section is what halo2's writer writes of that circuit, with first
bit 12. -/
theorem smallBinary_section : smallKey.relation.binary = some (smallBinary.section 12) := by
  decide +kernel

/-- The small key's binary circuit fits. -/
theorem smallBinary_fits : smallBinary.Fits := by
  constructor <;> decide +kernel

/-- A binary circuit of two bits that is placed apart, with a word addition of a constant and a
bit, a binding, and a placement with an address and two bindings, to a slot and to constant
bytes: the binary circuit of `Relation.testPlaced`. -/
def placedBinary : Binary.Circuit where
  derived := []
  bits := 2
  inputs := []
  gates := []
  additions := [⟨0, 0, 0, 0, [.constant true, .witness 0 false]⟩]
  bindings := [⟨0, 0, 0, 0⟩]
  placement := some ⟨8, 0, 0, [0], [⟨0, 0, .cell 0 0⟩, ⟨0, 0, .constant (List.replicate 32 0)⟩]⟩

/-- The binary section of `Relation.testPlaced` is what halo2's writer writes of that circuit,
with first bit 11. -/
theorem placedBinary_section : Relation.testPlaced.binary = some (placedBinary.section 11) := by
  decide +kernel

/-- That binary circuit fits. -/
theorem placedBinary_fits : placedBinary.Fits := by
  constructor <;> decide +kernel

/-- **The small key's binary circuit is one that halo2 wrote**, and its compiled circuit has the
other checks of `Relation.parse`. -/
theorem smallKey_written : smallKey.relation.WrittenCompiled where
  inRange := smallKey_inRange
  productsHaveTwoForms := smallKey_productsHaveTwoForms
  evenEquations := smallKey_evenEquations
  slotsWithinField := smallKey_slotsWithinField
  derivedInOrder := smallKey_derivedInOrder
  binary := by
    intro section_ hsection
    rw [smallBinary_section, Option.some.injEq] at hsection
    subst hsection
    exact ⟨smallBinary, smallBinary_fits, rfl⟩

/-- **The small key's compiled circuit has what `Relation.parse` checks**: its binary section is
counted in its own bytes because halo2's writer wrote it (`Relation.WrittenCompiled.compiled`). -/
theorem smallKey_compiled : smallKey.relation.Compiled := smallKey_written.compiled

/-- **The numbers of the small key's compiled circuit fit in their bytes.** -/
theorem smallKey_fits : smallKey.relation.Fits where
  front := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  products := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
  instanceRule := {
    shape := by
      intro columns h
      cases h
      refine ⟨by decide, fun column hcolumn => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcolumn
      rcases hcolumn with rfl | rfl <;> refine ⟨by decide, fun bits hbits => ?_⟩ <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
          InstanceValue.unsigned.injEq, InstanceValue.signed.injEq, false_or] at hbits <;> omega
    rowLimit := fun _ h => by cases h
    none := fun h => by cases h }
  tail := {
    legacy := rfl
    binaryStart := by
      intro binary h
      cases h
      decide +kernel
    bitProductsSize := by decide +kernel
    bitProducts := by decide +kernel
    selectionsSize := by decide +kernel
    selections := by
      rw [smallKey_selections]
      intro selection hselection
      simp only [List.mem_singleton] at hselection
      subst hselection
      exact ⟨List.length_replicate, by decide +kernel, by decide +kernel⟩ }

/-- **The small key's compiled circuit reads back from its bytes.** -/
theorem smallKey_parse_encode :
    Relation.parse smallKey.relation.encode = .ok smallKey.relation :=
  Relation.parse_encode smallKey_compiled smallKey_fits

/-- **The small key's file reads back to the small key.** -/
theorem smallKey_exportKey :
    ∃ file, Capture.KeyFile.parse (Capture.exportKey smallKey) = some file
      ∧ file.key = .ok smallKey :=
  Capture.key_of_exportKey smallKey_exportable smallKey_compiled smallKey_fits

/-! ## The gates and the bindings of a written circuit, at the instances -/

/-- The small key's binary circuit meets what the sixth stage checks. -/
theorem smallBinary_stage : RingSwitch.StageChecks smallBinary 12 where
  outputs := by decide +kernel
  placement := by intro p hp; cases hp
  start := by decide +kernel

/-- `placedBinary` with the placement that the sixth stage takes: an address for each of its two
bits, below an end of 8. `placedBinary` itself, which is `Relation.testPlaced`'s circuit, has one
address for two bits and an end of 0, which `RingSwitch.Circuit.read?` refuses. -/
def placedBinaryStage : Binary.Circuit :=
  { placedBinary with
    placement := some ⟨8, 0, 8, [0, 1],
      [⟨0, 0, .cell 0 0⟩, ⟨0, 0, .constant (List.replicate 32 0)⟩]⟩ }

/-- That circuit fits. -/
theorem placedBinaryStage_fits : placedBinaryStage.Fits := by
  constructor <;> decide +kernel

/-- That circuit meets what the sixth stage checks. -/
theorem placedBinaryStage_stage : RingSwitch.StageChecks placedBinaryStage 11 where
  outputs := by decide +kernel
  placement := by
    intro p hp
    cases hp
    refine ⟨rfl, by decide, by decide, by decide, ?_⟩
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp [Binary.Equality.counts]
  start := by decide +kernel

/-- **The gates and the bindings that the sixth stage reads of `placedBinaryStage` are its own**:
`Gates.GatesHold` and `Gates.BindingsHold` of what `RingSwitch.Circuit.read?` returns are that
every gate and every binding of the structure holds. -/
theorem placedBinaryStage_holds_iff {C : RingSwitch.Circuit}
    (hC : RingSwitch.Circuit.read? (placedBinaryStage.section 11) = some C)
    (bit : ℕ → PQZcash.Fields.F128) :
    (RingSwitch.Gates.GatesHold C bit ↔ placedBinaryStage.GatesHold 11 bit)
      ∧ (RingSwitch.Gates.BindingsHold C bit ↔ placedBinaryStage.BindingsHold 11 bit) :=
  ⟨RingSwitch.gatesHold_iff _ placedBinaryStage_fits 11 placedBinaryStage_stage hC bit,
    RingSwitch.bindingsHold_iff _ placedBinaryStage_fits 11 placedBinaryStage_stage hC bit⟩

/-- **The binary half of the soundness theorem's relation at the small key**: every gate of
the small key's binary circuit holds at the bits of the message (it has no placement, so no
binding). -/
theorem smallKey_binaryHolds_iff (message : List PQZcash.Fields.F128) :
    RingSwitch.Join.BinaryHolds smallParts.setup.circuit smallParts.layout.endWord message
      ↔ smallBinary.GatesHold 12
          (RingSwitch.Packing.bitsOf smallParts.layout.endWord
            (RingSwitch.Packing.wordOf message))
        ∧ smallBinary.BindingsHold 12
          (RingSwitch.Packing.bitsOf smallParts.layout.endWord
            (RingSwitch.Packing.wordOf message)) :=
  binaryHolds_iff_written smallParts smallBinary_section smallBinary_fits smallBinary_stage message

end PQZcash.Hinoki.Composition.Witness
