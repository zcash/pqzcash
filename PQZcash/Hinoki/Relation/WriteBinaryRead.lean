module

public import PQZcash.Hinoki.Relation.WriteBinary
public import PQZcash.Hinoki.Relation.WriteShift
import all Init.Data.String.Defs

@[expose] public section

/-!
# Reading back what halo2 writes of a binary circuit

`Relation.Binary.Circuit.write` transcribes halo2's writer of a binary circuit
(`PQZcash/Hinoki/Relation/WriteBinary.lean`). This file proves that the reader of the loader,
`Relation.Reader.binaryCircuit` (`PQZcash/Hinoki/Relation/Bytes.lean`), reads it back: from the
writer's bytes of a circuit that fits (`Binary.Circuit.Fits`), from the first to the last, it
returns the circuit's section, the writer's bytes with the circuit's counts
(`Binary.reads_write`, `Binary.ofBytes_write`). So the counts that the reader takes from a
section are those of the circuit that halo2 wrote.

The reader is taken part by part, in its order, with the lemmas of
`PQZcash/Hinoki/Relation/WriteReader.lean`: an affine form, whose wires `wireNeeds` reads
(`Binary.readsAt_affine`), a loop whose body reads each value and passes a state on
(`Binary.readsAt_forIn_fold`), a gate, a word addition and a binding of a placement, and the
parts after the derived wires, to the end of the bytes (`Binary.endAt_afterDerived`). The reader
refuses a wire that names a bit or a derived wire that the circuit does not have; what the
wires need is shown to be within the circuit (`Binary.NeedsWithin`).

Where the reader looks for a tag that is not written, the next bytes are not it: the tag of a
circuit with derived wires differs from the other at its 22nd byte, the eighth byte of the
number of bindings is not that of the tag of word additions, and at the end there are no bytes.

## What is proved, and what is not

Proved: `Binary.reads_write` and `Binary.ofBytes_write`, for a circuit with
`Binary.Circuit.Fits`, each clause of which is read from the Rust at the lines that its
docstring gives. That halo2's writer is `Binary.Circuit.write` is read by eye.
-/
namespace PQZcash.Hinoki.Relation.Binary

open Reader

/-- Values whose bytes have the same size have bytes of that size times their number. -/
theorem size_catMap_const {α : Type} (enc : α → ByteArray) (values : List α) (width : ℕ)
    (h : ∀ value ∈ values, (enc value).size = width) :
    (catMap enc values).size = values.length * width := by
  induction values with
  | nil => simp [catMap_nil]
  | cons value values ih =>
    rw [catMap_cons, ByteArray.size_append, h value (List.mem_cons_self ..),
      ih fun v hv => h v (List.mem_cons_of_mem _ hv), List.length_cons, Nat.succ_mul]
    omega

/-- What a wire needs of a circuit: one more bit, or derived wire, than its index. -/
def Wire.need (needs : WireNeeds) : Wire → WireNeeds
  | .witness index => { needs with bits := max needs.bits (index + 1) }
  | .derived index => { needs with derived := max needs.derived (index + 1) }

/-- What the wires of a form need of a circuit, after `needs`. -/
def Affine.need (needs : WireNeeds) (form : Affine) : WireNeeds :=
  form.wires.foldl Wire.need needs

/-- Whether a wire fits: its index is below `2 ^ 32`, and in a circuit without derived wires it
is a bit. -/
def Wire.fits (hasDerived : Bool) : Wire → Prop
  | .witness index => index < 2 ^ 32
  | .derived index => hasDerived = true ∧ index < 2 ^ 32

/-- A wire is 5 bytes in a circuit with derived wires, and 4 in one without. -/
theorem size_wire (hasDerived : Bool) (wire : Wire) :
    (wire.bytes hasDerived).size = if hasDerived then 5 else 4 := by
  cases wire <;> cases hasDerived <;> simp [Wire.bytes, byte, size_leBytes]

/-- The byte of a number of one byte, among other bytes. -/
theorem getElem!_byte (before after : ByteArray) (n : ℕ) :
    (before ++ (byte n ++ after))[before.size]!.toNat = n % 256 := by
  have h := getElem!_append_right before (byte n ++ after) 0
  rw [Nat.add_zero] at h
  rw [h, getElem!_append_left (by rw [byte, size_leBytes]; omega), byte, getElem!_leBytes _ _ _
    (by omega), UInt8.toNat_ofNat', pow_zero, Nat.div_one]
  omega

/-- A number of `width` bytes among other bytes. -/
theorem leAt_leBytes (before after : ByteArray) (width n : ℕ) :
    leAt (before ++ (leBytes width n ++ after)) before.size width = n % 256 ^ width := by
  rw [← ByteArray.append_assoc]
  exact leAt_putLE before after width n

/-- **The wires of a form read back**: `wireNeeds` over their bytes, wherever they are, gives
what they need. -/
theorem wireNeeds_bytes (hasDerived : Bool) (wires : List Wire)
    (h : ∀ wire ∈ wires, wire.fits hasDerived) (before after : ByteArray) (needs : WireNeeds) :
    wireNeeds (before ++ (catMap (Wire.bytes hasDerived) wires ++ after)) hasDerived
      wires.length before.size needs = some (wires.foldl Wire.need needs) := by
  induction wires generalizing before needs with
  | nil => rfl
  | cons wire wires ih =>
    have hwire := h wire (List.mem_cons_self ..)
    have hrest := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
      (before ++ wire.bytes hasDerived)
    rw [catMap_cons, List.length_cons, List.foldl_cons]
    have hbytes : before ++ (wire.bytes hasDerived ++ catMap (Wire.bytes hasDerived) wires
        ++ after) = before ++ wire.bytes hasDerived
          ++ (catMap (Wire.bytes hasDerived) wires ++ after) := by
      simp only [ByteArray.append_assoc]
    rw [hbytes] at ⊢
    rw [ByteArray.size_append, size_wire] at hrest
    cases hasDerived with
    | false =>
      cases wire with
      | witness index =>
        simp only [Wire.fits] at hwire
        simp only [wireNeeds, Bool.false_eq_true, ite_false]
        have hleAt : leAt (before ++ Wire.bytes false (.witness index)
            ++ (catMap (Wire.bytes false) wires ++ after)) before.size 4 = index := by
          simp only [Wire.bytes, Bool.false_eq_true, ite_false, ByteArray.empty_append,
            ByteArray.append_assoc]
          rw [leAt_leBytes, Nat.mod_eq_of_lt (lt_of_lt_of_eq hwire (by decide))]
        rw [hleAt]
        exact hrest _
      | derived index => exact absurd hwire.1 (by simp)
    | true =>
      simp only [wireNeeds, ite_true]
      cases wire with
      | witness index =>
        simp only [Wire.fits] at hwire
        have hbyte : (before ++ Wire.bytes true (.witness index)
            ++ (catMap (Wire.bytes true) wires ++ after))[before.size]! = 0 := by
          apply UInt8.toNat_inj.mp
          simp only [Wire.bytes, ite_true, ByteArray.append_assoc]
          rw [getElem!_byte]
          rfl
        have hleAt : leAt (before ++ Wire.bytes true (.witness index)
            ++ (catMap (Wire.bytes true) wires ++ after)) (before.size + 1) 4 = index := by
          simp only [Wire.bytes, ite_true, ByteArray.append_assoc]
          rw [← ByteArray.append_assoc (a := before),
            show before.size + 1 = (before ++ byte 0).size by
            rw [ByteArray.size_append, byte, size_leBytes], leAt_leBytes,
            Nat.mod_eq_of_lt (lt_of_lt_of_eq hwire (by decide))]
        rw [hbyte]
        simp only
        rw [hleAt]
        exact hrest _
      | derived index =>
        simp only [Wire.fits] at hwire
        have hbyte : (before ++ Wire.bytes true (.derived index)
            ++ (catMap (Wire.bytes true) wires ++ after))[before.size]! = 1 := by
          apply UInt8.toNat_inj.mp
          simp only [Wire.bytes, ite_true, ByteArray.append_assoc]
          rw [getElem!_byte]
          rfl
        have hleAt : leAt (before ++ Wire.bytes true (.derived index)
            ++ (catMap (Wire.bytes true) wires ++ after)) (before.size + 1) 4 = index := by
          simp only [Wire.bytes, ite_true, ByteArray.append_assoc]
          rw [← ByteArray.append_assoc (a := before),
            show before.size + 1 = (before ++ byte 1).size by
            rw [ByteArray.size_append, byte, size_leBytes], leAt_leBytes,
            Nat.mod_eq_of_lt (lt_of_lt_of_eq hwire.2 (by decide))]
        rw [hbyte]
        simp only
        rw [hleAt]
        exact hrest _

/-- Reading the position returns it. -/
theorem reads_get (bytes : ByteArray) (start : ℕ) :
    Reads (get : Reader ℕ) bytes start start start := rfl

/-- Reading the bytes returns them. -/
theorem reads_read (bytes : ByteArray) (start : ℕ) :
    Reads (MonadReader.read : Reader ByteArray) bytes start bytes start := rfl

/-- The wires of a form are read back, after the number of them: the reader passes over their
bytes and asks `wireNeeds` what they need. -/
theorem readsAt_wires (hasDerived : Bool) (wires : List Wire)
    (h : ∀ wire ∈ wires, wire.fits hasDerived) (needs : WireNeeds) (message : String) :
    ReadsAt (get >>= fun position =>
        skip (wires.length * (if hasDerived then 5 else 4)) >>= fun _ =>
        MonadReader.read >>= fun bytes =>
        match wireNeeds bytes hasDerived wires.length position needs with
        | some needs => pure needs
        | none => throw message)
      (catMap (Wire.bytes hasDerived) wires) (wires.foldl Wire.need needs) := by
  intro before after
  have hsize : (catMap (Wire.bytes hasDerived) wires).size
      = wires.length * (if hasDerived then 5 else 4) :=
    size_catMap_const _ _ _ fun wire _ => size_wire hasDerived wire
  refine reads_bind (reads_get _ _) ?_
  refine reads_bind (reads_skip (by simp only [ByteArray.size_append]; omega)) ?_
  refine reads_bind (reads_read _ _) ?_
  have hneeds := wireNeeds_bytes hasDerived wires h before after needs
  rw [← ByteArray.append_assoc] at hneeds
  rw [hneeds, hsize]
  rfl

/-- Whether a form fits: its wires do, and they are fewer than `2 ^ 64`. -/
def Affine.fits (hasDerived : Bool) (form : Affine) : Prop :=
  form.wires.length < 2 ^ 64 ∧ ∀ wire ∈ form.wires, wire.fits hasDerived

/-- **An affine form reads back**, and the reader gives what its wires need. -/
theorem readsAt_affine (hasDerived : Bool) (form : Affine) (h : form.fits hasDerived)
    (needs : WireNeeds) :
    ReadsAt (affine hasDerived needs) (form.bytes hasDerived) (form.need needs) := by
  unfold affine Affine.bytes Affine.need
  rw [ByteArray.append_assoc]
  refine readsAt_get_bind fun start => ?_
  have hlength : form.wires.length < 256 ^ 8 := lt_of_lt_of_eq h.1 (by decide)
  cases form.constant with
  | false =>
    refine readsAt_bind (readsAt_number (n := 0) (by decide)) ?_
    simp only [Nat.not_lt_zero, ite_false]
    exact readsAt_bind (readsAt_number hlength) (readsAt_wires _ _ h.2 _ _)
  | true =>
    refine readsAt_bind (readsAt_number (n := 1) (by decide)) ?_
    simp only [Nat.lt_irrefl, ite_false]
    exact readsAt_bind (readsAt_number hlength) (readsAt_wires _ _ h.2 _ _)

/-- **A loop reads back** the values that the writer wrote one after another, if its body reads
each from its bytes, in every state, and goes on with the next state. -/
theorem readsAt_forIn_fold {σ α : Type} (body : σ → Reader (ForInStep σ)) (enc : α → ByteArray)
    (next : σ → α → σ) (items : List α)
    (h : ∀ item ∈ items, ∀ state, ReadsAt (body state) (enc item) (.yield (next state item)))
    (init : σ) :
    ReadsAt (forIn [0:items.length] init fun _ state => body state) (catMap enc items)
      (items.foldl next init) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have hlength : (List.range' 0 [0:items.length].size [0:items.length].step).length
      = items.length := by simp [Std.Legacy.Range.size]
  generalize List.range' _ _ _ = indices at hlength ⊢
  induction items generalizing indices init with
  | nil =>
    cases indices with
    | nil => exact readsAt_pure init
    | cons _ _ => exact absurd hlength (by simp)
  | cons item items ih =>
    cases indices with
    | nil => exact absurd hlength (by simp)
    | cons index indices =>
      rw [List.forIn_cons, catMap_cons, List.foldl_cons]
      exact readsAt_bind (h item (List.mem_cons_self ..) init)
        (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) (init := _) (indices := indices)
          (by simpa using hlength))

/-- Passing over bytes reads them, whatever they are. -/
theorem readsAt_skip (x : ByteArray) : ReadsAt (skip x.size) x () := by
  intro before after
  exact reads_skip (by simp only [ByteArray.size_append]; omega)

/-- What a gate's forms need of a circuit, after `needs`. -/
def Gate.need (needs : WireNeeds) (gate : Gate) : WireNeeds :=
  match gate.factors with
  | some factors => factors.right.need (factors.left.need (gate.linear.need needs))
  | none => gate.linear.need needs

/-- Whether a gate fits: its forms do. The reader passes over its output and its number of
derived wires. -/
def Gate.fits (hasDerived : Bool) (gate : Gate) : Prop :=
  gate.linear.fits hasDerived
    ∧ ∀ factors ∈ gate.factors, factors.left.fits hasDerived ∧ factors.right.fits hasDerived

/-- The state of the loop over the gates after a gate: what the forms need, and the number of
products. -/
def Gate.next : WireNeeds × ℕ → Gate → WireNeeds × ℕ
  | (needs, products), gate =>
    (gate.need needs, products + if gate.factors.isSome then 1 else 0)

/-- **A gate reads back**, and the reader goes on with what its forms need and one more
product if it has one. -/
theorem readsAt_gate (hasDerived : Bool) (gate : Gate) (h : gate.fits hasDerived)
    (needs : WireNeeds) (products : ℕ) :
    ReadsAt (gateStep hasDerived needs products) (gate.bytes hasDerived)
      (.yield (Gate.next (needs, products) gate)) := by
  obtain ⟨hlinear, hfactors⟩ := h
  have hhead : (leBytes 4 gate.output ++ (if hasDerived then leBytes 8 gate.through
      else .empty)).size = if hasDerived then 12 else 4 := by
    cases hasDerived <;> simp [size_leBytes]
  unfold gateStep
  have hbytes : gate.bytes hasDerived = (leBytes 4 gate.output
      ++ (if hasDerived then leBytes 8 gate.through else .empty))
      ++ (gate.linear.bytes hasDerived ++ (byte (if gate.factors.isSome then 1 else 0)
      ++ ((match gate.factors with
        | some factors => factors.left.bytes hasDerived ++ factors.right.bytes hasDerived
        | none => .empty) ++ .empty))) := by
    simp only [Gate.bytes, ByteArray.append_assoc, ByteArray.append_empty]
    rfl
  rw [hbytes]
  refine readsAt_bind (hhead ▸ readsAt_skip _) ?_
  refine readsAt_bind (readsAt_affine hasDerived gate.linear hlinear needs) ?_
  refine readsAt_get_bind fun position => ?_
  cases hf : gate.factors with
  | none =>
    simp only [Gate.next, Gate.need, hf, Option.isSome_none, Bool.false_eq_true, ite_false,
      Nat.add_zero, ByteArray.empty_append]
    exact readsAt_bind (readsAt_number (n := 0) (by decide)) (readsAt_pure _)
  | some factors =>
    obtain ⟨hleft, hright⟩ := hfactors factors hf
    simp only [Gate.next, Gate.need, hf, Option.isSome_some, ite_true, ByteArray.append_empty]
    refine readsAt_bind (readsAt_number (n := 1) (by decide)) ?_
    refine readsAt_of_eq (readsAt_bind (readsAt_affine hasDerived _ hleft _)
      (readsAt_bind (readsAt_affine hasDerived _ hright _) (readsAt_pure _))) ?_
    simp only [ByteArray.append_empty]

/-- **A derived wire reads back**, and the reader goes on with what its wires need. -/
theorem readsAt_derived (form : Affine) (h : form.fits true) (needs : WireNeeds) :
    ReadsAt (derivedStep true needs) (form.bytes true) (.yield (form.need needs)) :=
  readsAt_of_eq (readsAt_bind (readsAt_affine true form h needs) (readsAt_pure _))
    ByteArray.append_empty

/-- Whether a bit of a word addition fits: a bit of the circuit is below `2 ^ 32`. -/
def AdditionBit.fits : AdditionBit → Prop
  | .constant _ => True
  | .witness slot _ => slot < 2 ^ 32

/-- **A bit of a word addition reads back.** -/
theorem readsAt_additionBit (bit : AdditionBit) (h : bit.fits) :
    ReadsAt additionBitStep bit.bytes (.yield PUnit.unit) := by
  unfold additionBitStep
  refine readsAt_get_bind fun position => ?_
  cases bit with
  | constant value =>
    cases value with
    | false => exact readsAt_of_eq (readsAt_bind (readsAt_number (n := 0) (by decide))
        (readsAt_pure _)) ByteArray.append_empty
    | true => exact readsAt_of_eq (readsAt_bind (readsAt_number (n := 1) (by decide))
        (readsAt_pure _)) ByteArray.append_empty
  | witness slot inverted =>
    have hskip : (leBytes 4 slot).size = 4 := size_leBytes _ _
    cases inverted with
    | false =>
      exact readsAt_of_eq (readsAt_bind (readsAt_number (n := 2) (by decide))
        (readsAt_bind (hskip ▸ readsAt_skip _) (readsAt_pure _))) (by
          simp only [AdditionBit.bytes, ByteArray.append_empty]; rfl)
    | true =>
      exact readsAt_of_eq (readsAt_bind (readsAt_number (n := 3) (by decide))
        (readsAt_bind (hskip ▸ readsAt_skip _) (readsAt_pure _))) (by
          simp only [AdditionBit.bytes, ByteArray.append_empty]; rfl)

/-- Whether a word addition fits: its number of input bits is below `2 ^ 64`, and its bits
fit. The reader passes over its other numbers. -/
def Addition.fits (addition : Addition) : Prop :=
  addition.inputs.length < 2 ^ 64 ∧ ∀ bit ∈ addition.inputs, bit.fits

/-- **A word addition reads back.** -/
theorem readsAt_addition (addition : Addition) (h : addition.fits) :
    ReadsAt additionStep addition.bytes (.yield PUnit.unit) := by
  unfold additionStep
  have hhead : (leBytes 8 addition.width ++ leBytes 8 addition.output
      ++ leBytes 8 addition.carryWidth ++ leBytes 8 addition.beforeGate).size = 32 := by
    simp only [ByteArray.size_append, size_leBytes]
  have hbytes : addition.bytes = (leBytes 8 addition.width ++ leBytes 8 addition.output
      ++ leBytes 8 addition.carryWidth ++ leBytes 8 addition.beforeGate)
      ++ (leBytes 8 addition.inputs.length ++ (catMap AdditionBit.bytes addition.inputs
        ++ .empty)) := by
    simp only [Addition.bytes, ByteArray.append_assoc, ByteArray.append_empty]
  rw [hbytes]
  refine readsAt_bind (hhead ▸ readsAt_skip _) ?_
  refine readsAt_bind (readsAt_number (lt_of_lt_of_eq h.1 (by decide))) ?_
  exact readsAt_bind (readsAt_forIn_fold (fun _ => additionBitStep) AdditionBit.bytes
    (fun _ _ => PUnit.unit) addition.inputs
    (fun bit hbit _ => readsAt_additionBit bit (h.2 bit hbit))
    PUnit.unit) (readsAt_pure _)

/-- Whether a binding of a placed witness fits: constant bytes are 32. -/
def Equality.fits (equality : Equality) : Prop :=
  match equality.bits with
  | .constant bytes => bytes.length = 32
  | .cell _ _ => True

instance (equality : Equality) : Decidable equality.fits := by
  unfold Equality.fits
  cases equality.bits <;> infer_instance

/-- **A binding of a placed witness reads back.** -/
theorem readsAt_equality (equality : Equality) (h : equality.fits) :
    ReadsAt placementStep equality.bytes (.yield PUnit.unit) := by
  unfold placementStep
  have hhead : (leBytes 8 equality.start ++ leBytes 8 equality.width).size = 16 := by
    simp only [ByteArray.size_append, size_leBytes]
  refine readsAt_bind (hhead ▸ readsAt_skip _) ?_
  refine readsAt_get_bind fun position => ?_
  cases hbits : equality.bits with
  | cell bit width =>
    have hsize : (leBytes 8 bit ++ leBytes 8 width).size = 16 := by
      simp only [ByteArray.size_append, size_leBytes]
    rw [show (BoundBits.cell bit width).bytes
        = byte 0 ++ ((leBytes 8 bit ++ leBytes 8 width) ++ .empty) by
      rw [ByteArray.append_empty]; simp only [BoundBits.bytes, ByteArray.append_assoc]]
    exact readsAt_bind (readsAt_number (n := 0) (by decide))
      (readsAt_bind (hsize ▸ readsAt_skip _) (readsAt_pure _))
  | constant bytes =>
    have hlength : bytes.length = 32 := by
      have h' := h
      unfold Equality.fits at h'
      rw [hbits] at h'
      exact h'
    have hsize : bytes.toByteArray.size = 32 := by rw [List.size_toByteArray, hlength]
    rw [show (BoundBits.constant bytes).bytes = byte 1 ++ (bytes.toByteArray ++ .empty) by
      rw [ByteArray.append_empty]; rfl]
    exact readsAt_bind (readsAt_number (n := 1) (by decide))
      (readsAt_bind (hsize ▸ readsAt_skip _) (readsAt_pure _))

/-! ## The whole circuit, to the end of its bytes -/

/-- The reader `m`, run on `before ++ x` from the end of `before`, returns `value` and stops at
the end. -/
def EndAt {α : Type} (m : Reader α) (before x : ByteArray) (value : α) : Prop :=
  Reads m (before ++ x) before.size value (before.size + x.size)

/-- Reading to the end composes with reading a part before it. -/
theorem endAt_bind {α β : Type} {m : Reader α} {f : α → Reader β} {before x y : ByteArray}
    {a : α} {b : β} (hm : ReadsAt m x a) (hf : EndAt (f a) (before ++ x) y b) :
    EndAt (m >>= f) before (x ++ y) b := by
  have h1 := hm before y
  unfold EndAt at *
  rw [ByteArray.size_append] at hf
  rw [← ByteArray.append_assoc, ByteArray.size_append, ← Nat.add_assoc]
  exact reads_bind h1 hf

/-- What is read to the end from bytes is read from bytes equal to them. -/
theorem endAt_of_eq {α : Type} {m : Reader α} {before x y : ByteArray} {value : α}
    (h : EndAt m before x value) (hxy : x = y) : EndAt m before y value := hxy ▸ h

/-- A tag that is not there is read as not there, before bytes that do not start with it. -/
theorem endAt_tag_absent {β : Type} (tag : String) {f : Bool → Reader β} {before y : ByteArray}
    {b : β} (hne : y.extract 0 tag.toUTF8.size ≠ tag.toUTF8) (hf : EndAt (f false) before y b) :
    EndAt (tag? tag >>= f) before y b :=
  reads_bind (reads_tag_absent tag before y hne) hf

/-- The end of the reader of a binary circuit returns the bytes from its first position to the
end. -/
theorem endAt_last (before : ByteArray) (section_ : ℕ → ByteArray → BinarySection) :
    EndAt (get >>= fun last => MonadReader.read >>= fun bytes => pure (section_ last bytes))
      before .empty (section_ before.size before) := by
  unfold EndAt
  rw [ByteArray.append_empty, ByteArray.size_empty, Nat.add_zero]
  rfl

/-- The bytes of the placement, if there is one. -/
def placementBytes : Option Placement → ByteArray
  | some placement => placement.bytes
  | none => .empty

/-- Whether a placement fits: the numbers that the reader reads are below `2 ^ 64`, and its
bindings fit. -/
def Placement.fits (placement : Placement) : Prop :=
  placement.arithmeticBits < 2 ^ 64 ∧ placement.addresses.length < 2 ^ 64
    ∧ placement.bindings.length < 2 ^ 64 ∧ ∀ equality ∈ placement.bindings, equality.fits

/-- What is read to the end as a value is read as a value equal to it. -/
theorem endAt_of_value_eq {α : Type} {m : Reader α} {before x : ByteArray} {value value' : α}
    (h : EndAt m before x value) (hvalue : value = value') : EndAt m before x value' :=
  hvalue ▸ h

/-- The section that the reader of a binary circuit returns at its end. -/
def sectionOf (start first bits derived inputs gates products additions bindings : ℕ)
    (arithmeticBits : Option ℕ) (bytes : ByteArray) : BinarySection where
  start := start
  bytes := bytes.extract first bytes.size
  bits := bits
  derived := derived
  inputs := inputs
  gates := gates
  products := products
  additions := additions
  bindings := bindings
  arithmeticBits := arithmeticBits

/-- **The bindings and the placement read back**, to the end of the bytes. -/
theorem endAt_afterAdditions (start first bits derived inputs gates products additions : ℕ)
    (bindings : List Binding) (placement : Option Placement) (hbindings : bindings.length < 2 ^ 64)
    (hplacement : ∀ p, placement = some p → p.fits) (before : ByteArray) :
    EndAt (afterAdditions start first bits derived inputs gates products additions) before
      (leBytes 8 bindings.length ++ catMap Binding.bytes bindings ++ placementBytes placement)
      (sectionOf start first bits derived inputs gates products additions bindings.length
        (placement.map (·.arithmeticBits)) (before ++ (leBytes 8 bindings.length
          ++ catMap Binding.bytes bindings ++ placementBytes placement))) := by
  have hskip : (catMap Binding.bytes bindings).size = 32 * bindings.length := by
    rw [size_catMap_const _ _ 32 fun b _ => by simp [Binding.bytes, size_leBytes], Nat.mul_comm]
  unfold afterAdditions
  rw [ByteArray.append_assoc]
  refine endAt_bind (readsAt_number (lt_of_lt_of_eq hbindings (by decide))) ?_
  refine endAt_bind (hskip ▸ readsAt_skip _) ?_
  cases placement with
  | none =>
    refine endAt_tag_absent _ (extract_empty_ne _ (by decide)) ?_
    refine endAt_of_value_eq (endAt_last _ _) ?_
    simp only [placementBytes, ByteArray.append_assoc, ByteArray.append_empty, sectionOf,
      ByteArray.size_append]
    rfl
  | some placement =>
    obtain ⟨harithmetic, haddresses, hcount, hequalities⟩ := hplacement placement rfl
    have hhead : (leBytes 8 placement.projectionStart ++ leBytes 8 placement.stop).size = 16 := by
      simp only [ByteArray.size_append, size_leBytes]
    have haddressBytes : (catMap (leBytes 4) placement.addresses).size
        = 4 * placement.addresses.length := by
      rw [size_catMap_const _ _ 4 fun a _ => size_leBytes _ _, Nat.mul_comm]
    have hbytes : placementBytes (some placement) = "separated binary witness v1".toUTF8
        ++ (leBytes 8 placement.arithmeticBits
        ++ ((leBytes 8 placement.projectionStart ++ leBytes 8 placement.stop)
        ++ (leBytes 8 placement.addresses.length ++ (catMap (leBytes 4) placement.addresses
        ++ (leBytes 8 placement.bindings.length ++ (catMap Equality.bytes placement.bindings
        ++ .empty)))))) := by
      simp only [placementBytes, Placement.bytes, ByteArray.append_assoc, ByteArray.append_empty]
    rw [hbytes]
    refine endAt_bind (readsAt_tag _) ?_
    refine endAt_bind (readsAt_number (lt_of_lt_of_eq harithmetic (by decide))) ?_
    refine endAt_bind (hhead ▸ readsAt_skip _) ?_
    refine endAt_bind (readsAt_number (lt_of_lt_of_eq haddresses (by decide))) ?_
    refine endAt_bind (haddressBytes ▸ readsAt_skip _) ?_
    refine endAt_bind (readsAt_number (lt_of_lt_of_eq hcount (by decide))) ?_
    refine endAt_bind (readsAt_forIn_fold (fun _ => placementStep) Equality.bytes
      (fun _ _ => PUnit.unit) placement.bindings
      (fun equality hequality _ => readsAt_equality equality (hequalities equality hequality))
      PUnit.unit) ?_
    refine endAt_of_value_eq (endAt_last _ _) ?_
    simp only [ByteArray.append_assoc, ByteArray.append_empty, sectionOf, ByteArray.size_append]
    rfl

/-- The bytes of the word additions, with their tag and number, if there are some. -/
def additionsBytes (additions : List Addition) : ByteArray :=
  if additions.isEmpty then .empty
  else "bitz-word-additions-v1".toUTF8 ++ leBytes 8 additions.length
    ++ catMap Addition.bytes additions

/-- **The word additions, the bindings and the placement read back**, to the end of the bytes.
Without word additions the reader looks for their tag, and the eighth byte of the number of
bindings, below `2 ^ 62`, is not the tag's. -/
theorem endAt_afterGates (start first bits derived inputs gates products : ℕ)
    (additions : List Addition) (bindings : List Binding) (placement : Option Placement)
    (hadditions : additions.length < 2 ^ 64 ∧ ∀ addition ∈ additions, addition.fits)
    (hbindings : bindings.length < 2 ^ 62) (hplacement : ∀ p, placement = some p → p.fits)
    (before : ByteArray) :
    EndAt (afterGates start first bits derived inputs gates products) before
      (additionsBytes additions ++ (leBytes 8 bindings.length ++ catMap Binding.bytes bindings
        ++ placementBytes placement))
      (sectionOf start first bits derived inputs gates products additions.length bindings.length
        (placement.map (·.arithmeticBits)) (before ++ (additionsBytes additions
          ++ (leBytes 8 bindings.length ++ catMap Binding.bytes bindings
          ++ placementBytes placement)))) := by
  have hbindings64 : bindings.length < 2 ^ 64 := lt_trans hbindings (by decide)
  unfold afterGates
  by_cases hempty : additions = []
  · subst hempty
    have hne : (leBytes 8 bindings.length ++ catMap Binding.bytes bindings
        ++ placementBytes placement).extract 0 "bitz-word-additions-v1".toUTF8.size
        ≠ "bitz-word-additions-v1".toUTF8 := by
      rw [ByteArray.append_assoc]
      refine extract_ne_of_getElem!_ne (i := 7) (by rw [size_leBytes]; omega) (by decide) ?_
      intro heq
      have hlt := byte_lt_of_lt _ hbindings
      rw [heq] at hlt
      have htag : "bitz-word-additions-v1".toUTF8[7]!.toNat = 114 := by decide
      omega
    simp only [additionsBytes, List.isEmpty_nil, ite_true, ByteArray.empty_append]
    exact endAt_tag_absent _ hne (endAt_afterAdditions start first bits derived inputs gates
      products 0 bindings placement hbindings64 hplacement before)
  · have hne : additions.length ≠ 0 := by simpa using hempty
    have hbytes : additionsBytes additions = "bitz-word-additions-v1".toUTF8
        ++ (leBytes 8 additions.length ++ catMap Addition.bytes additions) := by
      simp only [additionsBytes, List.isEmpty_iff, hempty, ite_false, ByteArray.append_assoc]
    rw [hbytes]
    simp only [ByteArray.append_assoc]
    refine endAt_bind (readsAt_tag _) ?_
    refine endAt_bind (readsAt_number (lt_of_lt_of_eq hadditions.1 (by decide))) ?_
    simp only [hne, ite_false]
    refine endAt_bind (readsAt_forIn_fold (fun _ => additionStep) Addition.bytes
      (fun _ _ => PUnit.unit) additions
      (fun addition haddition _ => readsAt_addition addition (hadditions.2 addition haddition))
      PUnit.unit) ?_
    refine endAt_of_value_eq (endAt_afterAdditions start first bits derived inputs gates
      products additions.length bindings placement hbindings64 hplacement _) ?_
    simp only [ByteArray.append_assoc]

/-! ## What the wires need -/

/-- Whether what wires need is within `bits` bits and `derived` derived wires. -/
def NeedsWithin (bits derived : ℕ) (needs : WireNeeds) : Prop :=
  needs.bits ≤ bits ∧ needs.derived ≤ derived

/-- Whether a wire names a bit below `bits` or a derived wire below `derived`. -/
def Wire.within (bits derived : ℕ) : Wire → Prop
  | .witness index => index < bits
  | .derived index => index < derived

/-- Whether every wire of a form is within `bits` bits and `derived` derived wires. -/
def Affine.within (bits derived : ℕ) (form : Affine) : Prop :=
  ∀ wire ∈ form.wires, wire.within bits derived

/-- Whether every wire of a gate's forms is within `bits` bits and `derived` derived wires. -/
def Gate.within (bits derived : ℕ) (gate : Gate) : Prop :=
  gate.linear.within bits derived
    ∧ ∀ factors ∈ gate.factors,
      factors.left.within bits derived ∧ factors.right.within bits derived

/-- Wires within the bounds need no more than them. -/
theorem foldl_wireNeed_within {bits derived : ℕ} (wires : List Wire)
    (h : ∀ wire ∈ wires, wire.within bits derived) {needs : WireNeeds}
    (hneeds : NeedsWithin bits derived needs) :
    NeedsWithin bits derived (wires.foldl Wire.need needs) := by
  induction wires generalizing needs with
  | nil => exact hneeds
  | cons wire wires ih =>
    rw [List.foldl_cons]
    refine ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) ?_
    have hwire := h wire (List.mem_cons_self ..)
    cases wire with
    | witness index =>
      simp only [Wire.within] at hwire
      exact ⟨by have := hneeds.1; simp only [Wire.need]; omega, hneeds.2⟩
    | derived index =>
      simp only [Wire.within] at hwire
      exact ⟨hneeds.1, by have := hneeds.2; simp only [Wire.need]; omega⟩

/-- A form within the bounds needs no more than them. -/
theorem Affine.need_within {bits derived : ℕ} {form : Affine} (h : form.within bits derived)
    {needs : WireNeeds} (hneeds : NeedsWithin bits derived needs) :
    NeedsWithin bits derived (form.need needs) :=
  foldl_wireNeed_within form.wires h hneeds

/-- A gate within the bounds needs no more than them. -/
theorem Gate.need_within {bits derived : ℕ} {gate : Gate} (h : gate.within bits derived)
    {needs : WireNeeds} (hneeds : NeedsWithin bits derived needs) :
    NeedsWithin bits derived (gate.need needs) := by
  unfold Gate.need
  cases hf : gate.factors with
  | none => exact Affine.need_within h.1 hneeds
  | some factors =>
    obtain ⟨hleft, hright⟩ := h.2 factors hf
    exact Affine.need_within hright (Affine.need_within hleft (Affine.need_within h.1 hneeds))

/-- The loop over the gates ends with what their forms need and the number of their products. -/
theorem foldl_gateNext (gates : List Gate) (needs : WireNeeds) (products : ℕ) :
    gates.foldl Gate.next (needs, products)
      = (gates.foldl Gate.need needs, products + (gates.filter (·.factors.isSome)).length) := by
  induction gates generalizing needs products with
  | nil => rfl
  | cons gate gates ih =>
    rw [List.foldl_cons, Gate.next, ih, List.foldl_cons, List.filter_cons]
    by_cases hs : gate.factors.isSome = true
    · simp only [hs, ite_true, List.length_cons, Prod.mk.injEq, true_and]
      omega
    · simp only [hs, Bool.false_eq_true, ite_false, Nat.add_zero]

/-- What gates within the bounds need is within them. -/
theorem foldl_gateNeed_within {bits derived : ℕ} (gates : List Gate)
    (h : ∀ gate ∈ gates, gate.within bits derived) {needs : WireNeeds}
    (hneeds : NeedsWithin bits derived needs) :
    NeedsWithin bits derived (gates.foldl Gate.need needs) := by
  induction gates generalizing needs with
  | nil => exact hneeds
  | cons gate gates ih =>
    exact ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
      (Gate.need_within (h gate (List.mem_cons_self ..)) hneeds)

/-- What forms within the bounds need is within them. -/
theorem foldl_affineNeed_within {bits derived : ℕ} (forms : List Affine)
    (h : ∀ form ∈ forms, form.within bits derived) {needs : WireNeeds}
    (hneeds : NeedsWithin bits derived needs) :
    NeedsWithin bits derived (forms.foldl Affine.need needs) := by
  induction forms generalizing needs with
  | nil => exact hneeds
  | cons form forms ih =>
    exact ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
      (Affine.need_within (h form (List.mem_cons_self ..)) hneeds)

/-! ## Deciding the conditions -/

/-- Whether a wire fits is decided. -/
instance (hasDerived : Bool) (wire : Wire) : Decidable (wire.fits hasDerived) := by
  cases wire <;> unfold Wire.fits <;> infer_instance

/-- Whether a wire is within bounds is decided. -/
instance (bits derived : ℕ) (wire : Wire) : Decidable (wire.within bits derived) := by
  cases wire <;> unfold Wire.within <;> infer_instance

/-- Whether a form fits is decided. -/
instance (hasDerived : Bool) (form : Affine) : Decidable (form.fits hasDerived) := by
  unfold Affine.fits; infer_instance

/-- Whether a form is within bounds is decided. -/
instance (bits derived : ℕ) (form : Affine) : Decidable (form.within bits derived) := by
  unfold Affine.within; infer_instance

/-- Whether a gate fits is decided. -/
instance (hasDerived : Bool) (gate : Gate) : Decidable (gate.fits hasDerived) := by
  unfold Gate.fits; infer_instance

/-- Whether a gate is within bounds is decided. -/
instance (bits derived : ℕ) (gate : Gate) : Decidable (gate.within bits derived) := by
  unfold Gate.within; infer_instance

/-- Whether a bit of a word addition fits is decided. -/
instance (bit : AdditionBit) : Decidable bit.fits := by
  cases bit <;> unfold AdditionBit.fits <;> infer_instance

/-- Whether a word addition fits is decided. -/
instance (addition : Addition) : Decidable addition.fits := by
  unfold Addition.fits; infer_instance

/-- Whether a placement fits is decided. -/
instance (placement : Placement) : Decidable placement.fits := by
  unfold Placement.fits; infer_instance

/-! ## The round trip -/

/-- **What halo2 guarantees of a binary circuit that it writes**, which the reader needs. The
paths are under `halo2_proofs/src/plonk/hinoki/`. -/
structure Circuit.Fits (c : Circuit) : Prop where
  /-- The circuit has bits: `relation_input` writes a binary circuit only if it has
  (`proof/keygen.rs:209`), and their number, a `usize`, is written `as u64` (`:441`). -/
  bits : c.bits ≠ 0 ∧ c.bits < 2 ^ 64
  /-- The numbers of derived wires, of inputs, of gates and of word additions are `usize`s
  written `as u64` (`circuit/binary_circuit/mod.rs:434`, `:442`, `:446`, `:461`). -/
  counts : c.derived.length < 2 ^ 64 ∧ c.inputs.length < 2 ^ 64 ∧ c.gates.length < 2 ^ 64
    ∧ c.additions.length < 2 ^ 64
  /-- The number of bindings is below `2 ^ 62`: a `Binding` holds two `usize`s, a
  `CellAddress` and a boxed slice (`:150-158`), more than 8 bytes, so a `Vec<Binding>` has
  fewer than `2 ^ 63 / 8` entries. -/
  bindings : c.bindings.length < 2 ^ 62
  /-- Each derived wire is a form whose wires are `u32`s (`Wire`, `:15-18`), fewer than `2 ^ 64`
  (written `as u64`, `:420`), that name bits that there are and derived wires before it:
  `derive` checks the form against them before it adds the wire (`validate`, `:581-594`, called
  at `:636`), and the bits only grow (`slot`, `:596-607`). -/
  derived : ∀ form ∈ c.derived, form.fits true ∧ form.within c.bits c.derived.length
  /-- Each gate's forms are as a derived wire's: `assign` validates them (`:672-675`). -/
  gates : ∀ gate ∈ c.gates, gate.fits c.hasDerived ∧ gate.within c.bits c.derived.length
  /-- Each word addition has fewer than `2 ^ 64` input bits, a `usize` written `as u64`
  (`word_additions.rs:73`), and its bits of the circuit are `u32`s (`Bit`, `:9-13`). -/
  additions : ∀ addition ∈ c.additions, addition.fits
  /-- The placement's numbers are `usize`s written `as u64`, and constant bytes are a
  `[u8; 32]` (`circuit/relation/separated_binary.rs:14-17`, `:179-206`). -/
  placement : ∀ p ∈ c.placement, p.fits

/-- The bytes of a binary circuit from its number of bits on. -/
def Circuit.tailBytes (c : Circuit) : ByteArray :=
  leBytes 8 c.bits ++ (leBytes 8 c.inputs.length ++ (catMap (leBytes 4) c.inputs
    ++ (leBytes 8 c.gates.length ++ (catMap (Gate.bytes c.hasDerived) c.gates
    ++ (additionsBytes c.additions ++ (leBytes 8 c.bindings.length
      ++ catMap Binding.bytes c.bindings ++ placementBytes c.placement))))))

/-- The bytes of a binary circuit are its tag, with its derived wires if it has some, and then
the rest. -/
theorem Circuit.write_eq (c : Circuit) : c.write = (if c.hasDerived then
      "bitz-binary-circuit-v2".toUTF8 ++ (leBytes 8 c.derived.length
        ++ catMap (Affine.bytes true) c.derived)
    else "bitz-binary-circuit-v1".toUTF8) ++ c.tailBytes := by
  unfold Circuit.write Circuit.tailBytes additionsBytes placementBytes
  simp only [ByteArray.append_assoc]
  rfl

/-- **The bits, the inputs, the gates and the rest read back**, to the end of the bytes, after
derived wires that need `needs`. -/
theorem endAt_afterDerived (start first : ℕ) (c : Circuit) (h : c.Fits) (needs : WireNeeds)
    (hneeds : NeedsWithin c.bits c.derived.length needs) (before : ByteArray) :
    EndAt (afterDerived start first c.hasDerived c.derived.length needs) before c.tailBytes
      (sectionOf start first c.bits c.derived.length c.inputs.length c.gates.length
        (c.gates.filter (·.factors.isSome)).length c.additions.length c.bindings.length
        (c.placement.map (·.arithmeticBits)) (before ++ c.tailBytes)) := by
  have h64 : ∀ n, n < 2 ^ 64 → n < 256 ^ 8 := fun n hn => lt_of_lt_of_eq hn (by decide)
  obtain ⟨hderivedCount, hinputs, hgates, hadditions⟩ := h.counts
  have hinputBytes : (catMap (leBytes 4) c.inputs).size = 4 * c.inputs.length := by
    rw [size_catMap_const _ _ 4 fun a _ => size_leBytes _ _, Nat.mul_comm]
  unfold afterDerived Circuit.tailBytes
  refine endAt_bind (readsAt_number (h64 _ h.bits.2)) ?_
  simp only [h.bits.1, ite_false]
  refine endAt_bind (readsAt_number (h64 _ hinputs)) ?_
  refine endAt_bind (hinputBytes ▸ readsAt_skip _) ?_
  refine endAt_bind (readsAt_number (h64 _ hgates)) ?_
  refine endAt_bind (readsAt_forIn_fold
    (fun state => gateStep c.hasDerived state.1 state.2) (Gate.bytes c.hasDerived) Gate.next
    c.gates (fun gate hgate state => readsAt_gate c.hasDerived gate (h.gates gate hgate).1
      state.1 state.2) (needs, 0)) ?_
  rw [foldl_gateNext]
  have hwithin := foldl_gateNeed_within c.gates (fun g hg => (h.gates g hg).2) hneeds
  simp only [Nat.zero_add]
  rw [ite_eq_right (Nat.not_lt.mpr hwithin.1), ite_eq_right (Nat.not_lt.mpr hwithin.2)]
  refine endAt_of_value_eq (endAt_afterGates start first c.bits c.derived.length
    c.inputs.length c.gates.length _ c.additions c.bindings c.placement
    ⟨hadditions, h.additions⟩ h.bindings h.placement _) ?_
  simp only [ByteArray.append_assoc]

/-- A reader that asks for its position first goes on with the end of the bytes before. -/
theorem endAt_get_bind {β : Type} {f : ℕ → Reader β} {before x : ByteArray} {value : β}
    (h : EndAt (f before.size) before x value) : EndAt (get >>= f) before x value := h

/-- **The reader of a binary circuit reads what halo2 writes**: from the bytes that
`Circuit.write` writes of a circuit that fits, from the first to the last, it reads the
circuit's section. -/
theorem reads_write (start : ℕ) (c : Circuit) (h : c.Fits) :
    Reads (binaryCircuit start) c.write 0 (c.section start) c.write.size := by
  have hend : EndAt (binaryCircuit start) .empty c.write (c.section start) := by
    have hvalue : sectionOf start 0 c.bits c.derived.length c.inputs.length c.gates.length
        (c.gates.filter (·.factors.isSome)).length c.additions.length c.bindings.length
        (c.placement.map (·.arithmeticBits)) (ByteArray.empty ++ c.write) = c.section start := by
      simp only [sectionOf, ByteArray.empty_append, ByteArray.extract_zero_size, Circuit.section]
    rw [← hvalue, Circuit.write_eq]
    unfold binaryCircuit
    refine endAt_get_bind ?_
    rw [ByteArray.size_empty]
    cases hd : c.hasDerived with
    | true =>
      have hne : c.derived.length ≠ 0 := by
        simp only [Circuit.hasDerived, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hd
        simpa using hd
      simp only [ite_true, ByteArray.append_assoc]
      refine endAt_bind (readsAt_tag _) ?_
      refine endAt_bind (readsAt_number (lt_of_lt_of_eq h.counts.1 (by decide))) ?_
      simp only [hne, ite_false]
      refine endAt_bind (readsAt_forIn_fold (derivedStep true) (Affine.bytes true) Affine.need
        c.derived (fun form hform state => readsAt_derived form (h.derived form hform).1 state)
        { bits := 0, derived := 0 }) ?_
      have hneeds := foldl_affineNeed_within c.derived (fun f hf => (h.derived f hf).2)
        (needs := { bits := 0, derived := 0 }) ⟨Nat.zero_le _, Nat.zero_le _⟩
      have hafter := endAt_afterDerived start 0 c h _ hneeds
      rw [hd] at hafter
      refine endAt_of_value_eq (hafter _) ?_
      simp only [ByteArray.append_assoc]
    | false =>
      have hnil : c.derived.length = 0 := by
        simp only [Circuit.hasDerived, Bool.not_eq_false', List.isEmpty_iff] at hd
        simp [hd]
      simp only [Bool.false_eq_true, ite_false]
      have hne : ("bitz-binary-circuit-v1".toUTF8 ++ c.tailBytes).extract 0
          "bitz-binary-circuit-v2".toUTF8.size ≠ "bitz-binary-circuit-v2".toUTF8 :=
        extract_ne_of_getElem!_ne (i := 21) (by decide) (by decide) (by decide)
      refine endAt_tag_absent _ hne ?_
      refine endAt_bind (readsAt_tag _) ?_
      have hafter := endAt_afterDerived start 0 c h { bits := 0, derived := 0 }
        ⟨Nat.zero_le _, Nat.zero_le _⟩
      rw [hd, hnil] at hafter
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      refine endAt_of_value_eq (hafter _) ?_
      simp only [ByteArray.append_assoc, hnil]
  have hread := hend
  unfold EndAt at hread
  rw [ByteArray.empty_append, ByteArray.size_empty, Nat.zero_add] at hread
  exact hread

/-- **The section of a written binary circuit is counted in its own bytes**:
`Relation.BinarySection.ofBytes` gives, for the writer's bytes of a circuit that fits, the
circuit's section. -/
theorem ofBytes_write (start : ℕ) (c : Circuit) (h : c.Fits) :
    BinarySection.ofBytes start c.write = some (c.section start) := by
  have hread := reads_write start c h
  unfold Reads at hread
  unfold BinarySection.ofBytes
  rw [hread]
  simp

end PQZcash.Hinoki.Relation.Binary

namespace PQZcash.Hinoki

/-- **What halo2's compiler guarantees of a compiled circuit whose binary circuit halo2 wrote**:
the checks of `Relation.parse` but the count of the binary circuit, which follows
(`Relation.WrittenCompiled.compiled`), and that the binary section is the writer's of a circuit
that fits. The paths are under `halo2_proofs/src/plonk/hinoki/`. -/
structure Relation.WrittenCompiled (r : Relation) : Prop where
  /-- Every index of the Pallas side names something that the circuit has
  (`Relation.Compiled.inRange`). -/
  inRange : r.inRange = true
  /-- Every product has two forms at least (`Relation.Compiled.productsHaveTwoForms`). -/
  productsHaveTwoForms : r.productsHaveTwoForms = true
  /-- The first equation of each query of a point selection is even
  (`Relation.Compiled.evenEquations`). -/
  evenEquations : r.evenEquations = true
  /-- Every slot is at most 255 bits wide (`Relation.Compiled.slotsWithinField`). -/
  slotsWithinField : r.slotsWithinField = true
  /-- Every derived wire names only derived wires before it
  (`Relation.Compiled.derivedInOrder`). -/
  derivedInOrder : (r.binary.all (·.derivedInOrder)) = true
  /-- The binary section is what `BinaryCircuit::absorb` and `SeparatedBinary::absorb` write of
  a binary circuit (`proof/keygen.rs:209-215`), whose first bit is the section's. -/
  binary : ∀ section_, r.binary = some section_ →
    ∃ c : Relation.Binary.Circuit, c.Fits ∧ section_ = c.section section_.start

/-- **The count of a written binary circuit is a theorem**: a compiled circuit whose binary
section halo2 wrote has every check of `Relation.parse`. -/
theorem Relation.WrittenCompiled.compiled {r : Relation} (h : r.WrittenCompiled) :
    r.Compiled where
  inRange := h.inRange
  productsHaveTwoForms := h.productsHaveTwoForms
  evenEquations := h.evenEquations
  binaryCounted := by
    unfold Relation.binaryCounted
    cases hb : r.binary with
    | none => rfl
    | some section_ =>
      obtain ⟨c, hfits, hsection⟩ := h.binary section_ hb
      rw [Option.all_some, hsection]
      show (BinarySection.ofBytes section_.start c.write == some (c.section section_.start))
        = true
      rw [Relation.Binary.ofBytes_write _ c hfits]
      exact beq_self_eq_true _
  slotsWithinField := h.slotsWithinField
  derivedInOrder := h.derivedInOrder

/-- **A compiled circuit whose binary circuit halo2 wrote reads back from its bytes**, if its
numbers fit in their bytes. -/
theorem Relation.parse_encode_of_written {r : Relation} (h : r.WrittenCompiled)
    (hfits : r.Fits) : Relation.parse r.encode = .ok r :=
  Relation.parse_encode h.compiled hfits

end PQZcash.Hinoki
