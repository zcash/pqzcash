module

public import PQZcash.Hinoki.RingSwitch.WriteCircuit
public import PQZcash.Hinoki.Soundness.BinaryGates.Gates
import all Init.Data.String.Defs

@[expose] public section

/-!
# The gates and the bindings that the sixth stage reads, for a circuit that halo2 wrote

The soundness of the sixth stage speaks of the binary circuit as the stage reads it from its
bytes: `Gates.GatesHold` and `Gates.BindingsHold` (`PQZcash/Hinoki/Soundness/BinaryGates/
Gates.lean`) are about the gates that a pass reads (`Gates.readGates`, over `Circuit.form`) and
the bound bits of the placement it finds. This file proves that, on the bytes that halo2's writer
writes of a binary circuit (`Relation.Binary.Circuit.write`), the two are statements about the
circuit as halo2 holds it:

* `RingSwitch.gatesHold_iff`: `Gates.GatesHold` of what the stage reads iff every gate of the
  structure holds (`Relation.Binary.Circuit.GatesHold`): its output is its affine form plus the
  product of its factors, at the values of the slots and of the derived wires.
* `RingSwitch.bindingsHold_iff`: `Gates.BindingsHold` iff every binding of the structure's
  placement holds (`Relation.Binary.Circuit.BindingsHold`).

The structure's evaluation is given as plain functions: `Relation.Binary.Wire.value`,
`Affine.value`, `deriveValues` and `Gate.error`. The stage reads a form in three ways: byte by
byte (`Circuit.wires`), and eight bytes at a time with or without derived wires
(`Circuit.wiresTagged`, `Circuit.wiresPlain`). Each gives the form's value on the writer's bytes
(`wires_bytes`, `wiresTagged_bytes`, `wiresPlain_bytes`), and so does `Circuit.form`
(`form_bytes`). Then `derive_bytes` gives the derived wires and `reads_bytes` the gates
(`readGates_error`).

## What is proved, and what is not

Proved: `RingSwitch.gatesHold_iff` and `RingSwitch.bindingsHold_iff`, for a circuit with
`Relation.Binary.Circuit.Fits` and `RingSwitch.StageChecks`. That halo2's writer is
`Circuit.write` is read by eye.
-/

namespace PQZcash.Hinoki.Relation.Binary

open PQZcash.Fields

/-- The value of a wire at values of the bits and of the derived wires; an index past them
counts as zero. -/
def Wire.value (slots derived : Array F128) : Wire → F128
  | .witness index => slots.getD index 0
  | .derived index => derived.getD index 0

/-- **The value of an affine form** (`evaluate_affine`, `circuit/binary_circuit/mod.rs:288-296`):
`unit` if it has a constant, plus the values of its wires. -/
def Affine.value (slots derived : Array F128) (unit : F128) (form : Affine) : F128 :=
  form.wires.foldl (fun sum wire => sum + wire.value slots derived)
    (if form.constant then unit else 0)

/-- The values of derived wires, after `values`: each is the value of its form over the bits and
the derived wires before it (`evaluate_recording_products`,
`circuit/binary_circuit/mod.rs:343-345`). -/
def deriveValues (slots : Array F128) (unit : F128) (forms : List Affine) (values : Array F128) :
    Array F128 :=
  forms.foldl (fun values form => values.push (form.value slots values unit)) values

/-- **The error of a gate** at values of the bits and of the derived wires: its output plus its
form plus the product of its factors. In characteristic two it is zero exactly if the output is
the form plus the product, which is what a gate says ("In characteristic two the output equals
linear + left * right", `Gate`, `circuit/binary_circuit/mod.rs:142-147`, and its evaluation at
`:346-352`). -/
def Gate.error (slots derived : Array F128) (unit : F128) (gate : Gate) : F128 :=
  slots.getD gate.output 0 + gate.linear.value slots derived unit
    + match gate.factors with
      | some factors =>
        factors.left.value slots derived unit * factors.right.value slots derived unit
      | none => 0

end PQZcash.Hinoki.Relation.Binary

namespace PQZcash.Hinoki.RingSwitch

open PQZcash.Fields PQZcash.Hinoki.Relation Relation.Reader Relation.Binary

/-- `load` is what `leAt` reads, where 8 bytes are there. -/
theorem load_eq {bytes : ByteArray} {position : ℕ} (h : position + 8 ≤ bytes.size) :
    load bytes position = leAt bytes position 8 := by
  have := wordAt_eq bytes position
  unfold wordAt at this
  rwa [ite_eq_left h] at this

/-- A number of `width` bytes is below `256 ^ width`. -/
theorem leAt_lt (bytes : ByteArray) (position width : ℕ) :
    leAt bytes position width < 256 ^ width := by
  induction width generalizing position with
  | zero => simp [leAt]
  | succ width ih =>
    rw [leAt, pow_succ]
    have := ih (position + 1)
    have := UInt8.toNat_lt bytes[position]!
    omega

/-- The first byte of 8, and the next 4, from what `leAt` reads. -/
theorem leAt_split (bytes : ByteArray) (position : ℕ) :
    leAt bytes position 8 % 256 = bytes[position]!.toNat
      ∧ leAt bytes position 8 / 256 % 4294967296 = leAt bytes (position + 1) 4
      ∧ leAt bytes position 8 % 4294967296 = leAt bytes position 4 := by
  have h1 := leAt_add bytes position 1 7
  have h2 := leAt_add bytes (position + 1) 4 3
  have h3 := leAt_add bytes position 4 4
  have hL1 : leAt bytes position 1 = bytes[position]!.toNat := by simp [leAt]
  have hb := UInt8.toNat_lt bytes[position]!
  have h4 : leAt bytes (position + 1) 4 < 256 ^ 4 := leAt_lt _ _ _
  have h4' : leAt bytes position 4 < 256 ^ 4 := leAt_lt _ _ _
  rw [show (1 : ℕ) + 7 = 8 from rfl] at h1
  rw [show (4 : ℕ) + 4 = 8 from rfl] at h3
  rw [show (4 : ℕ) + 3 = 7 from rfl] at h2
  rw [hL1] at h1
  simp only [Nat.reducePow, pow_one] at h1 h2 h3 h4 h4'
  refine ⟨by omega, by omega, by omega⟩

/-- The index of a wire, read with `leAt` where the writer wrote the wire. -/
theorem leAt_wire (before after : ByteArray) (hasDerived : Bool) (wire : Wire)
    (index : ℕ) (hindex : index < 2 ^ 32)
    (hwire : wire = .witness index ∨ wire = .derived index) :
    leAt (before ++ (wire.bytes hasDerived ++ after))
      (before.size + if hasDerived then 1 else 0) 4 = index := by
  have hpre : wire.bytes hasDerived
      = (if hasDerived then byte (if wire = .witness index then 0 else 1) else .empty)
        ++ leBytes 4 index := by
    rcases hwire with rfl | rfl <;> cases hasDerived <;> simp [Wire.bytes]
  rw [hpre, ← ByteArray.append_assoc, ← ByteArray.append_assoc (a := before),
    show before.size + (if hasDerived then 1 else 0)
      = (before ++ if hasDerived then byte (if wire = .witness index then 0 else 1)
        else .empty).size by
        cases hasDerived <;> simp [ByteArray.size_append, byte, size_leBytes],
    ByteArray.append_assoc, leAt_leBytes, Nat.mod_eq_of_lt (lt_of_lt_of_eq hindex (by decide))]

/-- The tag byte of a wire in a circuit with derived wires. -/
theorem tag_wire (before after : ByteArray) (wire : Wire) :
    (before ++ (wire.bytes true ++ after))[before.size]!.toNat
      = match wire with
        | .witness _ => 0
        | .derived _ => 1 := by
  cases wire <;> simp only [Wire.bytes, ite_true, ByteArray.append_assoc, getElem!_byte]

/-- **The stage adds the values of wires, byte by byte, where the writer wrote them.** -/
theorem wires_bytes (hasDerived : Bool) (wires : List Wire)
    (hfits : ∀ wire ∈ wires, wire.fits hasDerived) (slots derived : Array F128)
    (before after : ByteArray) (sum : F128) :
    Circuit.wires (before ++ (catMap (Wire.bytes hasDerived) wires ++ after)) hasDerived slots
      derived wires.length before.size sum
      = wires.foldl (fun sum wire => sum + wire.value slots derived) sum := by
  induction wires generalizing before sum with
  | nil => rfl
  | cons wire wires ih =>
    have hwire := hfits wire (List.mem_cons_self ..)
    have hrest := ih (fun w hw => hfits w (List.mem_cons_of_mem _ hw))
      (before ++ wire.bytes hasDerived)
    rw [catMap_cons, List.length_cons, List.foldl_cons, Circuit.wires]
    have hB : before ++ (wire.bytes hasDerived ++ catMap (Wire.bytes hasDerived) wires ++ after)
        = before ++ (wire.bytes hasDerived ++ (catMap (Wire.bytes hasDerived) wires ++ after)) := by
      simp only [ByteArray.append_assoc]
    have hB' : before ++ (wire.bytes hasDerived ++ (catMap (Wire.bytes hasDerived) wires ++ after))
        = before ++ wire.bytes hasDerived ++ (catMap (Wire.bytes hasDerived) wires ++ after) := by
      simp only [ByteArray.append_assoc]
    rw [hB]
    cases hasDerived with
    | true =>
      simp only [ite_true]
      cases wire with
      | witness index =>
        have hi := leAt_wire before (catMap (Wire.bytes true) wires ++ after) true
          (.witness index) index hwire (.inl rfl)
        simp only [ite_true] at hi
        rw [numberAt_eq, hi, byteAt_eq, tag_wire]
        simp only [ite_true]
        rw [hB', show before.size + 5 = (before ++ Wire.bytes true (.witness index)).size by
          simp [ByteArray.size_append, Wire.bytes, byte, size_leBytes], hrest]
        rfl
      | derived index =>
        have hi := leAt_wire before (catMap (Wire.bytes true) wires ++ after) true
          (.derived index) index hwire.2 (.inr rfl)
        simp only [ite_true] at hi
        rw [numberAt_eq, hi, byteAt_eq, tag_wire]
        simp only [Nat.one_ne_zero, ite_false]
        rw [hB', show before.size + 5 = (before ++ Wire.bytes true (.derived index)).size by
          simp [ByteArray.size_append, Wire.bytes, byte, size_leBytes], hrest]
        rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases wire with
      | witness index =>
        have hi := leAt_wire before (catMap (Wire.bytes false) wires ++ after) false
          (.witness index) index hwire (.inl rfl)
        simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hi
        rw [numberAt_eq, hi, hB', show before.size + 4
          = (before ++ Wire.bytes false (.witness index)).size by
            simp [ByteArray.size_append, Wire.bytes, size_leBytes], hrest]
        rfl
      | derived index => exact absurd hwire.1 (by simp)

/-- **The stage adds the values of wires of a circuit without derived wires, eight bytes at a
time, where the writer wrote them**, if four more bytes follow them. -/
theorem wiresPlain_bytes (wires : List Wire) (hfits : ∀ wire ∈ wires, wire.fits false)
    (slots derived : Array F128) (before after : ByteArray) (sum : F128)
    (hsize : before.size + wires.length * 4 + 4
      ≤ (before ++ (catMap (Wire.bytes false) wires ++ after)).size) :
    Circuit.wiresPlain (before ++ (catMap (Wire.bytes false) wires ++ after)) slots
      wires.length before.size sum
      = wires.foldl (fun sum wire => sum + wire.value slots derived) sum := by
  induction wires generalizing before sum with
  | nil => rfl
  | cons wire wires ih =>
    have hwire := hfits wire (List.mem_cons_self ..)
    rw [catMap_cons, List.length_cons, List.foldl_cons, Circuit.wiresPlain]
    have hB : before ++ (wire.bytes false ++ catMap (Wire.bytes false) wires ++ after)
        = before ++ (wire.bytes false ++ (catMap (Wire.bytes false) wires ++ after)) := by
      simp only [ByteArray.append_assoc]
    have hB' : before ++ (wire.bytes false ++ (catMap (Wire.bytes false) wires ++ after))
        = before ++ wire.bytes false ++ (catMap (Wire.bytes false) wires ++ after) := by
      simp only [ByteArray.append_assoc]
    rw [catMap_cons, List.length_cons, hB] at hsize
    rw [hB]
    cases wire with
    | witness index =>
      have hi := leAt_wire before (catMap (Wire.bytes false) wires ++ after) false
        (.witness index) index hwire (.inl rfl)
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hi
      rw [load_eq (by omega), (leAt_split _ _).2.2, hi]
      have hsize4 : (Wire.bytes false (.witness index)).size = 4 := by
        simp [Wire.bytes, size_leBytes]
      rw [hB'] at hsize ⊢
      rw [show before.size + 4 = (before ++ Wire.bytes false (.witness index)).size by
        rw [ByteArray.size_append, hsize4]]
      refine ih (fun w hw => hfits w (List.mem_cons_of_mem _ hw)) _ _ ?_
      rw [ByteArray.size_append, hsize4]
      omega
    | derived index => exact absurd hwire.1 (by simp)

/-- **The stage adds the values of wires of a circuit with derived wires, eight bytes at a
time, where the writer wrote them**, if four more bytes follow them. -/
theorem wiresTagged_bytes (wires : List Wire) (hfits : ∀ wire ∈ wires, wire.fits true)
    (slots derived : Array F128) (before after : ByteArray) (sum : F128)
    (hsize : before.size + wires.length * 5 + 4
      ≤ (before ++ (catMap (Wire.bytes true) wires ++ after)).size) :
    Circuit.wiresTagged (before ++ (catMap (Wire.bytes true) wires ++ after)) slots derived
      wires.length before.size sum
      = wires.foldl (fun sum wire => sum + wire.value slots derived) sum := by
  induction wires generalizing before sum with
  | nil => rfl
  | cons wire wires ih =>
    have hwire := hfits wire (List.mem_cons_self ..)
    rw [catMap_cons, List.length_cons, List.foldl_cons, Circuit.wiresTagged]
    have hB : before ++ (wire.bytes true ++ catMap (Wire.bytes true) wires ++ after)
        = before ++ (wire.bytes true ++ (catMap (Wire.bytes true) wires ++ after)) := by
      simp only [ByteArray.append_assoc]
    have hB' : before ++ (wire.bytes true ++ (catMap (Wire.bytes true) wires ++ after))
        = before ++ wire.bytes true ++ (catMap (Wire.bytes true) wires ++ after) := by
      simp only [ByteArray.append_assoc]
    rw [catMap_cons, List.length_cons, hB] at hsize
    rw [hB]
    have hsize5 : (wire.bytes true).size = 5 := by rw [size_wire]; rfl
    have hload := load_eq (bytes := before ++ (wire.bytes true
      ++ (catMap (Wire.bytes true) wires ++ after))) (position := before.size) (by omega)
    obtain ⟨htag, hindex, -⟩ := leAt_split (before ++ (wire.bytes true
      ++ (catMap (Wire.bytes true) wires ++ after))) before.size
    rw [← hload, tag_wire] at htag
    rw [← hload] at hindex
    have hrec : ∀ s, Circuit.wiresTagged (before ++ (wire.bytes true
        ++ (catMap (Wire.bytes true) wires ++ after))) slots derived wires.length
        (before.size + 5) s = wires.foldl (fun sum wire => sum + wire.value slots derived) s := by
      intro s
      rw [hB', show before.size + 5 = (before ++ wire.bytes true).size by
        rw [ByteArray.size_append, hsize5]]
      refine ih (fun w hw => hfits w (List.mem_cons_of_mem _ hw)) _ _ ?_
      rw [← hB', ByteArray.size_append, hsize5]
      omega
    cases wire with
    | witness index =>
      have hi := leAt_wire before (catMap (Wire.bytes true) wires ++ after) true
        (.witness index) index hwire (.inl rfl)
      simp only [ite_true] at hi
      rw [hindex, hi] at *
      simp only at htag
      rw [htag, ite_eq_left rfl, hrec]
      rfl
    | derived index =>
      have hi := leAt_wire before (catMap (Wire.bytes true) wires ++ after) true
        (.derived index) index hwire.2 (.inr rfl)
      simp only [ite_true] at hi
      rw [hindex, hi] at *
      simp only at htag
      rw [htag, ite_eq_right (by decide), hrec]
      rfl

/-- **The stage reads an affine form where the writer wrote it**: its value at the values of
the bits and of the derived wires, and the position after it. -/
theorem form_bytes (C : Circuit) (h : Bool) (htagged : C.tagged = h) (form : Affine)
    (hfits : form.fits h) (slots derived : Array F128) (unit : F128) (before after : ByteArray)
    (hbytes : C.bytes = before ++ (form.bytes h ++ after)) :
    C.form slots derived unit before.size
      = { value := form.value slots derived unit
          next := before.size + (form.bytes h).size } := by
  have hhead : (before ++ byte (if form.constant then 1 else 0)
      ++ leBytes 8 form.wires.length).size = before.size + 9 := by
    simp [ByteArray.size_append, byte, size_leBytes]
  have hB : C.bytes = (before ++ byte (if form.constant then 1 else 0)
      ++ leBytes 8 form.wires.length) ++ (catMap (Wire.bytes h) form.wires ++ after) := by
    rw [hbytes]; simp only [Affine.bytes, ByteArray.append_assoc]
  have hcount : wordAt C.bytes (before.size + 1) = form.wires.length := by
    rw [hbytes, show before ++ (form.bytes h ++ after)
      = (before ++ byte (if form.constant then 1 else 0)) ++ (leBytes 8 form.wires.length
        ++ (catMap (Wire.bytes h) form.wires ++ after)) by
          simp only [Affine.bytes, ByteArray.append_assoc],
      show before.size + 1 = (before ++ byte (if form.constant then 1 else 0)).size by
        simp [ByteArray.size_append, byte, size_leBytes], wordAt_leBytes _ _ hfits.1]
  have hconst : byteAt C.bytes before.size = if form.constant then 1 else 0 := by
    rw [hbytes]
    simp only [Affine.bytes, ByteArray.append_assoc]
    rw [byteAt_byte]
    split <;> rfl
  have hconstant : (if byteAt C.bytes before.size = 0 then (0 : F128) else unit)
      = if form.constant then unit else 0 := by
    rw [hconst]; cases form.constant <;> simp
  have hwires : (catMap (Wire.bytes h) form.wires).size
      = form.wires.length * Circuit.wireBytes h :=
    size_catMap_const _ _ _ fun w _ => size_wire h w
  have hsizeC : C.bytes.size = before.size + 9 + form.wires.length * Circuit.wireBytes h
      + after.size := by
    rw [hB, ByteArray.size_append (a := before ++ byte (if form.constant then 1 else 0)
      ++ leBytes 8 form.wires.length), hhead, ByteArray.size_append, hwires]
    omega
  unfold Circuit.form
  simp only [hcount, hconstant, htagged]
  congr 1
  · by_cases hroom : before.size + 9 + form.wires.length * Circuit.wireBytes h + 4
        ≤ C.bytes.size
    · rw [ite_eq_left hroom]
      cases h with
      | true =>
        simp only [ite_true]
        simp only [Circuit.wireBytes, ite_true] at hroom hsizeC
        rw [hB, ← hhead]
        exact wiresTagged_bytes _ hfits.2 _ _ _ _ _ (by rw [← hB, hhead]; omega)
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        simp only [Circuit.wireBytes, Bool.false_eq_true, ite_false] at hroom hsizeC
        rw [hB, ← hhead]
        exact wiresPlain_bytes _ hfits.2 _ _ _ _ _ (by rw [← hB, hhead]; omega)
    · rw [ite_eq_right hroom, Circuit.min_wiresLeft (by rw [hsizeC]; omega), hB, ← hhead]
      exact wires_bytes h _ hfits.2 _ _ _ _ _
  · rw [size_affine]
    omega

/-- **The stage computes the derived wires where the writer wrote them.** -/
theorem derive_bytes (C : Circuit) (htagged : C.tagged = true) (forms : List Affine)
    (hfits : ∀ form ∈ forms, form.fits true) (slots : Array F128) (unit : F128)
    (before after : ByteArray)
    (hbytes : C.bytes = before ++ (catMap (Affine.bytes true) forms ++ after))
    (values : Array F128) :
    C.derive slots unit forms.length { values := values, next := before.size }
      = { values := deriveValues slots unit forms values
          next := before.size + (catMap (Affine.bytes true) forms).size } := by
  induction forms generalizing before values with
  | nil => simp [Circuit.derive, deriveValues, catMap_nil]
  | cons form forms ih =>
    rw [catMap_cons] at hbytes
    have hform := form_bytes C true htagged form (hfits form (List.mem_cons_self ..)) slots
      values unit before (catMap (Affine.bytes true) forms ++ after)
      (by rw [hbytes]; simp only [ByteArray.append_assoc])
    rw [List.length_cons, Circuit.derive]
    simp only [hform]
    rw [← ByteArray.size_append, ih (fun f hf => hfits f (List.mem_cons_of_mem _ hf))
      (before ++ form.bytes true) (by rw [hbytes]; simp only [ByteArray.append_assoc])]
    simp [deriveValues, catMap_cons, ByteArray.size_append, Nat.add_assoc]

/-- **The stage reads a gate where the writer wrote it**: its error is the gate's, and the next
gate starts after it. -/
theorem read_bytes (C : Circuit) (h : Bool) (htagged : C.tagged = h) (gate : Gate)
    (hfits : gate.fits h) (houtput : gate.output < 2 ^ 32) (slots derived : Array F128)
    (unit : F128) (before after : ByteArray)
    (hbytes : C.bytes = before ++ (gate.bytes h ++ after)) :
    (Gates.read C slots derived unit before.size).error = gate.error slots derived unit
      ∧ (Gates.read C slots derived unit before.size).next = before.size + (gate.bytes h).size := by
  set head := leBytes 4 gate.output ++ (if h then leBytes 8 gate.through else .empty) with hhead
  have hheadSize : head.size = if h then 12 else 4 := by
    rw [hhead]; cases h <;> simp [size_leBytes]
  set tail := (match gate.factors with
    | some factors => factors.left.bytes h ++ factors.right.bytes h
    | none => .empty) with htail
  have hgate : gate.bytes h = head ++ gate.linear.bytes h
      ++ byte (if gate.factors.isSome then 1 else 0) ++ tail := by
    rw [hhead, htail, Gate.bytes]
    rfl
  have houtput' : wordAt C.bytes before.size % 4294967296 = gate.output := by
    rw [hbytes, hgate, hhead]; simp only [ByteArray.append_assoc]
    exact wordAt_leBytes4 _ _ houtput
  have hlinear := form_bytes C h htagged gate.linear hfits.1 slots derived unit (before ++ head)
    (byte (if gate.factors.isSome then 1 else 0) ++ tail ++ after)
    (by rw [hbytes, hgate]; simp only [ByteArray.append_assoc])
  rw [ByteArray.size_append, hheadSize] at hlinear
  have hflag : byteAt C.bytes (before.size + (if h then 12 else 4) + (gate.linear.bytes h).size)
      = if gate.factors.isSome then 1 else 0 := by
    rw [hbytes, hgate, show before.size + (if h then 12 else 4) + (gate.linear.bytes h).size
      = (before ++ head ++ gate.linear.bytes h).size by
        rw [ByteArray.size_append, ByteArray.size_append, hheadSize]]
    rw [show before ++ (head ++ gate.linear.bytes h ++ byte (if gate.factors.isSome then 1 else 0)
      ++ tail ++ after) = before ++ head ++ gate.linear.bytes h
        ++ (byte (if gate.factors.isSome then 1 else 0) ++ (tail ++ after)) by
          simp only [ByteArray.append_assoc], byteAt_byte]
    split <;> rfl
  unfold Gates.read
  simp only [houtput', htagged, hlinear, hflag]
  cases hf : gate.factors with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Nat.zero_ne_one]
    refine ⟨?_, ?_⟩
    · simp [Gates.Read.error, Binary.Gate.error, hf]
    · rw [hgate, htail, hf]
      simp [ByteArray.size_append, byte, size_leBytes, hheadSize]
      omega
  | some factors =>
    obtain ⟨hleft, hright⟩ := hfits.2 factors hf
    have hpos : before.size + (if h then 12 else 4) + (gate.linear.bytes h).size + 1
        = (before ++ head ++ gate.linear.bytes h ++ byte 1).size := by
      simp only [ByteArray.size_append, hheadSize, byte, size_leBytes]
    have hl := form_bytes C h htagged factors.left hleft slots derived unit
      (before ++ head ++ gate.linear.bytes h ++ byte 1) (factors.right.bytes h ++ after)
      (by rw [hbytes, hgate, htail, hf]; simp only [Option.isSome_some, ite_true,
            ByteArray.append_assoc])
    have hr := form_bytes C h htagged factors.right hright slots derived unit
      (before ++ head ++ gate.linear.bytes h ++ byte 1 ++ factors.left.bytes h) after
      (by rw [hbytes, hgate, htail, hf]; simp only [Option.isSome_some, ite_true,
            ByteArray.append_assoc])
    simp only [Option.isSome_some, ite_true]
    rw [hpos, hl]
    simp only
    rw [← ByteArray.size_append, hr]
    refine ⟨?_, ?_⟩
    · simp [Gates.Read.error, Binary.Gate.error, hf]
    · rw [hgate, htail, hf]
      simp [ByteArray.size_append, byte, size_leBytes, hheadSize]
      omega

/-- **The stage reads gates where the writer wrote them**: their errors are the gates'. -/
theorem reads_bytes (C : Circuit) (h : Bool) (htagged : C.tagged = h) (gates : List Gate)
    (hfits : ∀ gate ∈ gates, gate.fits h ∧ gate.output < 2 ^ 32) (slots derived : Array F128)
    (unit : F128) (before after : ByteArray)
    (hbytes : C.bytes = before ++ (catMap (Gate.bytes h) gates ++ after)) :
    (Gates.reads C slots derived unit gates.length before.size).map Gates.Read.error
      = gates.map (Binary.Gate.error slots derived unit) := by
  induction gates generalizing before with
  | nil => rfl
  | cons gate gates ih =>
    rw [catMap_cons] at hbytes
    obtain ⟨herror, hnext⟩ := read_bytes C h htagged gate (hfits gate (List.mem_cons_self ..)).1
      (hfits gate (List.mem_cons_self ..)).2 slots derived unit before
      (catMap (Gate.bytes h) gates ++ after) (by rw [hbytes]; simp only [ByteArray.append_assoc])
    rw [List.length_cons, Gates.reads]
    simp only [List.map_cons, herror, hnext]
    rw [← ByteArray.size_append, ih (fun g hg => hfits g (List.mem_cons_of_mem _ hg))
      (before ++ gate.bytes h) (by rw [hbytes]; simp only [ByteArray.append_assoc])]

/-! ## The gates and the bindings of a written circuit, as statements about the structure -/

/-- The values of the slots of a binary circuit whose first bit is `start`, at values of the
witness bits. -/
def _root_.PQZcash.Hinoki.Relation.Binary.Circuit.slotValues (c : Relation.Binary.Circuit)
    (start : ℕ) (bit : ℕ → F128) : Array F128 :=
  (Array.range c.bits).map fun slot => bit (c.slotAddress start slot)

/-- **Every gate of a binary circuit holds at values of the witness bits**: its output is its
affine form plus the product of its factors, over the values of the slots and of the derived
wires, with one for a constant ("In characteristic two the output equals linear + left *
right", `Gate`, `circuit/binary_circuit/mod.rs:142-147`; `evaluate_recording_products`,
`:346-352`). -/
def _root_.PQZcash.Hinoki.Relation.Binary.Circuit.GatesHold (c : Relation.Binary.Circuit)
    (start : ℕ) (bit : ℕ → F128) : Prop :=
  ∀ gate ∈ c.gates,
    (c.slotValues start bit).getD gate.output 0
      = gate.linear.value (c.slotValues start bit)
          (deriveValues (c.slotValues start bit) 1 c.derived #[]) 1
        + match gate.factors with
          | some factors =>
            factors.left.value (c.slotValues start bit)
                (deriveValues (c.slotValues start bit) 1 c.derived #[]) 1
              * factors.right.value (c.slotValues start bit)
                (deriveValues (c.slotValues start bit) 1 c.derived #[]) 1
          | none => 0

/-- **Every binding of a binary circuit's placement holds at values of the witness bits**
(`BinaryEquality`, `circuit/relation/separated_binary.rs:19-23`): bit `offset` of the binding
is bit `offset` of its cell, zero past the cell's width, or bit `offset` of its constant. -/
def _root_.PQZcash.Hinoki.Relation.Binary.Circuit.BindingsHold (c : Relation.Binary.Circuit)
    (start : ℕ) (bit : ℕ → F128) : Prop :=
  ∀ placement ∈ c.placement, ∀ equality ∈ placement.bindings, ∀ offset < equality.width,
    bit (c.slotAddress start (equality.start + offset))
      = match equality.bits with
        | .cell cell width => if offset < width then bit (cell + offset) else 0
        | .constant bytes => if (leAt bytes.toByteArray 0 32).testBit offset then 1 else 0

/-- The values of the slots that the stage takes are the structure's. -/
theorem slots_eq (c : Relation.Binary.Circuit) (start : ℕ) (C : Circuit) (hbits : C.bits = c.bits)
    (haddress : ∀ slot < c.bits, C.address slot = c.slotAddress start slot) (bit : ℕ → F128) :
    Gates.slots C bit = c.slotValues start bit := by
  unfold Gates.slots Relation.Binary.Circuit.slotValues
  rw [hbits]
  apply Array.ext (by simp)
  intro i hi _
  simp only [Array.getElem_map, Array.getElem_range]
  rw [Array.size_map, Array.size_range] at hi
  rw [haddress i hi]

/-- The derived wires that the stage computes are the structure's. -/
theorem derived_eq (c : Relation.Binary.Circuit) (h : c.Fits) (C : Circuit)
    (hbytes : C.bytes = c.write) (htagged : C.tagged = c.hasDerived)
    (hderived : C.derived = c.derived.length)
    (hderivedAt : C.derivedAt = if c.hasDerived then 30 else 22) (slots : Array F128)
    (unit : F128) :
    Gates.derived C slots unit = deriveValues slots unit c.derived #[] := by
  unfold Gates.derived
  rw [hderived, hderivedAt]
  cases hd : c.hasDerived with
  | true =>
    have hwrite := c.write_eq
    simp only [hd, ite_true] at hwrite
    rw [hd] at htagged
    have hpre : ("bitz-binary-circuit-v2".toUTF8 ++ leBytes 8 c.derived.length).size = 30 := by
      rw [ByteArray.size_append, size_leBytes]; decide
    have := derive_bytes C htagged c.derived (fun f hf => (h.derived f hf).1) slots unit
      ("bitz-binary-circuit-v2".toUTF8 ++ leBytes 8 c.derived.length) c.tailBytes
      (by rw [hbytes, hwrite]; simp only [ByteArray.append_assoc])
      (Array.mkEmpty c.derived.length)
    simp only [ite_true]
    rw [← hpre, this]
    rfl
  | false =>
    have hnil : c.derived = [] := by
      simp only [Relation.Binary.Circuit.hasDerived, Bool.not_eq_false', List.isEmpty_iff] at hd
      exact hd
    simp [hnil, Circuit.derive, deriveValues]

/-- **The gates that a pass of the stage reads at values of the bits are the structure's**:
their errors are those of the structure's gates, at the structure's values of the slots and of
the derived wires. -/
theorem readGates_error (c : Relation.Binary.Circuit) (h : c.Fits) (start : ℕ)
    (hs : StageChecks c start) {C : Circuit} (hC : Circuit.read? (c.section start) = some C)
    (slots : Array F128) (unit : F128) :
    (Gates.readGates C slots unit).map Gates.Read.error
      = c.gates.map (Relation.Binary.Gate.error slots
          (deriveValues slots unit c.derived #[]) unit) := by
  obtain ⟨C', hC', hbytes, htagged, -, -, hderived, hderivedAt, hgates, -, -, hprefix, -⟩ :=
    read?_section c h start hs
  rw [hC] at hC'
  cases hC'
  obtain ⟨before, after, hwrite, hgatesAt⟩ := hprefix
  unfold Gates.readGates
  rw [derived_eq c h C hbytes htagged hderived hderivedAt, hgates, hgatesAt]
  exact reads_bytes C c.hasDerived htagged c.gates
    (fun g hg => ⟨(h.gates g hg).1, (hs.outputs g hg).2⟩) slots _ unit before after
    (by rw [hbytes, hwrite])

/-- **`Gates.GatesHold` of what the stage reads is that every gate of the structure holds.** -/
theorem gatesHold_iff (c : Relation.Binary.Circuit) (h : c.Fits) (start : ℕ)
    (hs : StageChecks c start) {C : Circuit} (hC : Circuit.read? (c.section start) = some C)
    (bit : ℕ → F128) : Gates.GatesHold C bit ↔ c.GatesHold start bit := by
  obtain ⟨C', hC', -, -, -, hbits, -, -, -, -, -, -, haddress⟩ := read?_section c h start hs
  rw [hC] at hC'
  cases hC'
  have herror := readGates_error c h start hs hC (Gates.slots C bit) 1
  rw [slots_eq c start C hbits haddress] at herror
  unfold Gates.GatesHold Gates.gatesAt Relation.Binary.Circuit.GatesHold
  rw [slots_eq c start C hbits haddress]
  constructor
  · intro hall gate hgate
    have hmem : gate.error (c.slotValues start bit)
        (deriveValues (c.slotValues start bit) 1 c.derived #[]) 1
        ∈ (Gates.readGates C (c.slotValues start bit) 1).map Gates.Read.error := by
      rw [herror]; exact List.mem_map_of_mem hgate
    obtain ⟨read, hread, hreadError⟩ := List.mem_map.mp hmem
    have hzero := hall read hread
    rw [hreadError] at hzero
    unfold Relation.Binary.Gate.error at hzero
    rw [add_assoc] at hzero
    exact CharTwo.add_eq_zero.mp hzero
  · intro hall read hread
    have hmem : read.error ∈ (Gates.readGates C (c.slotValues start bit) 1).map
        Gates.Read.error := List.mem_map_of_mem hread
    rw [herror] at hmem
    obtain ⟨gate, hgate, hgateError⟩ := List.mem_map.mp hmem
    rw [← hgateError]
    unfold Relation.Binary.Gate.error
    rw [add_assoc]
    exact CharTwo.add_eq_zero.mpr (hall gate hgate)

/-- What a bound bit of a binding is bound to, as the stage reads the binding, is what the
structure's binding binds it to. -/
theorem boundValue_toStage (equality : Equality) (slot offset : ℕ) (bit : ℕ → F128) :
    ({ slot := slot, bits := equality.toStage.bits, offset := offset } : Gates.BoundBit).value bit
      = match equality.bits with
        | .cell cell width => if offset < width then bit (cell + offset) else 0
        | .constant bytes => if (leAt bytes.toByteArray 0 32).testBit offset then 1 else 0 := by
  unfold Gates.BoundBit.value Gates.BoundBit.cell Gates.BoundBit.constant Equality.toStage
  cases equality.bits <;> simp

/-- **`Gates.BindingsHold` of what the stage reads is that every binding of the structure's
placement holds.** -/
theorem bindingsHold_iff (c : Relation.Binary.Circuit) (h : c.Fits) (start : ℕ)
    (hs : StageChecks c start) {C : Circuit} (hC : Circuit.read? (c.section start) = some C)
    (bit : ℕ → F128) : Gates.BindingsHold C bit ↔ c.BindingsHold start bit := by
  obtain ⟨C', hC', -, -, -, -, -, -, -, -, hbindings, -, haddress⟩ := read?_section c h start hs
  rw [hC] at hC'
  cases hC'
  unfold Gates.BindingsHold Gates.boundList Relation.Binary.Circuit.BindingsHold
  have hCb : C.bindings = (c.placement.map fun p => (p.bindings.map Equality.toStage).toArray).getD
      #[] := by
    unfold Circuit.bindings; rw [hbindings]
  rw [hCb]
  cases hp : c.placement with
  | none => simp
  | some placement =>
    have hchecks := hs.placement placement hp
    simp only [Option.map_some, Option.getD_some, List.toList_toArray, List.flatMap_map,
      List.mem_flatMap, List.mem_map, List.mem_range, Option.mem_def, Option.some.injEq,
      forall_eq']
    constructor
    · intro hall equality hequality offset hoffset
      have hslot : equality.start + offset < c.bits := by
        have := (hchecks.2.2.2.2 equality hequality).2.1
        omega
      have := hall _ ⟨equality, hequality, offset, hoffset, rfl⟩
      simp only [Equality.toStage] at this
      have hv := boundValue_toStage equality (equality.start + offset) offset bit
      simp only [Equality.toStage] at hv
      rw [haddress _ hslot, hv] at this
      exact this
    · rintro hall bound ⟨equality, hequality, offset, hoffset, rfl⟩
      have hslot : equality.start + offset < c.bits := by
        have := (hchecks.2.2.2.2 equality hequality).2.1
        simp only [Equality.toStage] at hoffset
        omega
      simp only [Equality.toStage] at hoffset ⊢
      rw [haddress _ hslot]
      have hv := boundValue_toStage equality (equality.start + offset) offset bit
      simp only [Equality.toStage] at hv
      rw [hv]
      exact hall equality hequality offset hoffset

end PQZcash.Hinoki.RingSwitch
