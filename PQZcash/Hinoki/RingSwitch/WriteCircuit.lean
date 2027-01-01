module

public import PQZcash.Hinoki.Relation.WriteBinaryRead
public import PQZcash.Hinoki.RingSwitch.Circuit
import all Init.Data.String.Defs
import all Init.Data.ByteArray.Extra

@[expose] public section

/-!
# The sixth stage's reading of a binary circuit that halo2 wrote

The sixth stage of the verifier finds the parts of a binary circuit in its bytes again
(`RingSwitch.Circuit.read?`, `PQZcash/Hinoki/RingSwitch/Circuit.lean`), with readers of its own:
`wordAt`, which reads 8 bytes with the core library, `afterForms`, `skipGates`,
`afterAdditions` and `readPlacement`. This file proves that on the bytes that halo2's writer
writes of a binary circuit (`Relation.Binary.Circuit.write`,
`PQZcash/Hinoki/Relation/WriteBinary.lean`) those readers find the parts that were written:
`RingSwitch.read?_section` says that `read?` returns a circuit for the section, with the
writer's bytes, the circuit's numbers of bits, of derived wires, of gates and of products, the
place of the first derived wire, and the placement's bindings.

Each reader is taken on the writer's bytes: `wordAt_eq` (the core library's reading of 8 bytes
is the number they spell), `afterForms_bytes`, `skipGates_bytes`, `afterAdditions_bytes`,
`readBindings_bytes` and `readPlacement_bytes`. The stage checks more than the loader's reader:
that every gate's output and every address is a bit of the circuit, and what a binding binds
(`RingSwitch.StageChecks`, with `RingSwitch.placementChecks`).

## What is proved, and what is not

Proved: `RingSwitch.read?_section`, for a circuit with `Relation.Binary.Circuit.Fits` and
`RingSwitch.StageChecks`.

Not here: that the gates that a pass of the stage reads at values of the bits (`Gates.readGates`,
over `Circuit.form`) are the structure's gates evaluated at those values.
`PQZcash/Hinoki/Soundness/BinaryGates/Written.lean` proves it (`RingSwitch.gatesHold_iff`,
`RingSwitch.bindingsHold_iff`), so `Gates.GatesHold` and `Gates.BindingsHold` of what the stage
reads say what the structure's gates and bindings say.
-/

namespace PQZcash.Hinoki.RingSwitch

/-- Two numbers whose bits do not meet, the first a multiple of `2 ^ k` and the second below it,
have as their `or` their sum. -/
theorem or_eq_add {x y k : ℕ} (hx : x % 2 ^ k = 0) (hy : y < 2 ^ k) : x ||| y = x + y := by
  have h := Nat.two_pow_add_eq_or_of_lt hy (x / 2 ^ k)
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hx)] at h
  exact h.symm

/-- A byte of a byte array is that of its array. -/
theorem getElem!_data (e : ByteArray) (i : ℕ) : e[i]! = e.data[i]! := by
  by_cases h : i < e.size
  · rw [getElem!_pos e i h, getElem!_pos e.data i h, ByteArray.getElem_eq_getElem_data]
  · rw [getElem!_neg e i h, getElem!_neg e.data i h]

/-- **The core library's reading of 8 bytes** is the number that they spell, least significant
first. -/
theorem toUInt64LE!_toNat (e : ByteArray) (h : e.size = 8) :
    e.toUInt64LE!.toNat = e[0]!.toNat + 256 * (e[1]!.toNat + 256 * (e[2]!.toNat
      + 256 * (e[3]!.toNat + 256 * (e[4]!.toNat + 256 * (e[5]!.toNat + 256 * (e[6]!.toNat
      + 256 * e[7]!.toNat)))))) := by
  unfold ByteArray.toUInt64LE!
  simp only [h, beq_self_eq_true, ite_true, UInt64.toNat_or, UInt64.toNat_shiftLeft,
    UInt8.toNat_toUInt64, ByteArray.get!]
  simp only [getElem!_data]
  have h0 := UInt8.toNat_lt e.data[0]!
  have h1 := UInt8.toNat_lt e.data[1]!
  have h2 := UInt8.toNat_lt e.data[2]!
  have h3 := UInt8.toNat_lt e.data[3]!
  have h4 := UInt8.toNat_lt e.data[4]!
  have h5 := UInt8.toNat_lt e.data[5]!
  have h6 := UInt8.toNat_lt e.data[6]!
  have h7 := UInt8.toNat_lt e.data[7]!
  generalize e.data[0]!.toNat = b0 at *
  generalize e.data[1]!.toNat = b1 at *
  generalize e.data[2]!.toNat = b2 at *
  generalize e.data[3]!.toNat = b3 at *
  generalize e.data[4]!.toNat = b4 at *
  generalize e.data[5]!.toNat = b5 at *
  generalize e.data[6]!.toNat = b6 at *
  generalize e.data[7]!.toNat = b7 at *
  simp only [Nat.shiftLeft_eq, UInt64.reduceToNat] at *
  norm_num at *
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  rw [or_eq_add
      (x := b7 * 72057594037927936)
      (y := b6 * 281474976710656) (k := 56) (by simp only [Nat.reducePow]; omega)
    (by simp only [Nat.reducePow]; omega)]
  rw [or_eq_add
      (x := b7 * 72057594037927936
        + b6 * 281474976710656)
      (y := b5 * 1099511627776) (k := 48) (by simp only [Nat.reducePow]; omega)
    (by simp only [Nat.reducePow]; omega)]
  rw [or_eq_add
      (x := b7 * 72057594037927936
        + b6 * 281474976710656
        + b5 * 1099511627776)
      (y := b4 * 4294967296) (k := 40) (by simp only [Nat.reducePow]; omega)
    (by simp only [Nat.reducePow]; omega)]
  rw [or_eq_add
      (x := b7 * 72057594037927936
        + b6 * 281474976710656
        + b5 * 1099511627776
        + b4 * 4294967296)
      (y := b3 * 16777216) (k := 32) (by simp only [Nat.reducePow]; omega)
    (by simp only [Nat.reducePow]; omega)]
  rw [or_eq_add
      (x := b7 * 72057594037927936
        + b6 * 281474976710656
        + b5 * 1099511627776
        + b4 * 4294967296
        + b3 * 16777216)
      (y := b2 * 65536) (k := 24) (by simp only [Nat.reducePow]; omega)
    (by simp only [Nat.reducePow]; omega)]
  rw [or_eq_add
      (x := b7 * 72057594037927936
        + b6 * 281474976710656
        + b5 * 1099511627776
        + b4 * 4294967296
        + b3 * 16777216
        + b2 * 65536)
      (y := b1 * 256) (k := 16) (by simp only [Nat.reducePow]; omega)
    (by simp only [Nat.reducePow]; omega)]
  rw [or_eq_add
      (x := b7 * 72057594037927936
        + b6 * 281474976710656
        + b5 * 1099511627776
        + b4 * 4294967296
        + b3 * 16777216
        + b2 * 65536
        + b1 * 256)
      (y := b0) (k := 8) (by simp only [Nat.reducePow]; omega)
    (by simp only [Nat.reducePow]; omega)]
  omega

open PQZcash.Hinoki.Relation Relation.Reader Relation.Binary

/-- The byte at a position, as a number, is the byte that `getElem!` gives. -/
theorem byteAt_eq (bytes : ByteArray) (position : ℕ) :
    byteAt bytes position = bytes[position]!.toNat := by
  unfold byteAt
  by_cases h : position < bytes.size
  · rw [getElem?_pos bytes position h, getElem!_pos bytes position h]
    rfl
  · rw [getElem?_neg bytes position h, getElem!_neg bytes position h]
    rfl

/-- `numberAt` is `leAt`: both count a byte past the end as 0. -/
theorem numberAt_eq (bytes : ByteArray) (position width : ℕ) :
    numberAt bytes position width = leAt bytes position width := by
  induction width generalizing position with
  | zero => rfl
  | succ width ih => rw [numberAt, leAt, byteAt_eq, ih]

/-- **The eight bytes from a position, as `wordAt` reads them**, are the number that `leAt`
reads there. -/
theorem wordAt_eq (bytes : ByteArray) (position : ℕ) :
    wordAt bytes position = leAt bytes position 8 := by
  unfold wordAt
  split
  · rename_i h
    unfold load
    have hsize : (bytes.extract position (position + 8)).size = 8 := by
      rw [ByteArray.size_extract]; omega
    have hbyte : ∀ i, i < 8 →
        (bytes.extract position (position + 8))[i]! = bytes[position + i]! := by
      intro i hi
      rw [getElem!_pos _ i (by omega), ByteArray.getElem_extract,
        getElem!_pos bytes (position + i) (by omega)]
    rw [toUInt64LE!_toNat _ hsize, hbyte 0 (by omega), hbyte 1 (by omega), hbyte 2 (by omega),
      hbyte 3 (by omega), hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega),
      hbyte 7 (by omega)]
    simp only [leAt, Nat.add_zero, Nat.add_assoc]
    rfl
  · exact numberAt_eq bytes position 8

/-- A number of `m + n` bytes is the first `m`, and `256 ^ m` times the next `n`. -/
theorem leAt_add (bytes : ByteArray) (position m n : ℕ) :
    leAt bytes position (m + n)
      = leAt bytes position m + 256 ^ m * leAt bytes (position + m) n := by
  induction m generalizing position with
  | zero => simp [leAt]
  | succ m ih =>
    rw [Nat.add_right_comm, leAt, leAt, ih, pow_succ, Nat.add_assoc position 1 m,
      Nat.add_comm 1 m]
    ring

/-- `wordAt` reads a number of 8 bytes where the writer wrote it. -/
theorem wordAt_leBytes (before after : ByteArray) {n : ℕ} (hn : n < 2 ^ 64) :
    wordAt (before ++ (leBytes 8 n ++ after)) before.size = n := by
  rw [wordAt_eq, leAt_leBytes, Nat.mod_eq_of_lt (lt_of_lt_of_eq hn (by decide))]

/-- The low 32 bits of what `wordAt` reads where the writer wrote 4 bytes are those 4 bytes. -/
theorem wordAt_leBytes4 (before after : ByteArray) {n : ℕ} (hn : n < 2 ^ 32) :
    wordAt (before ++ (leBytes 4 n ++ after)) before.size % 4294967296 = n := by
  rw [wordAt_eq, show (8 : ℕ) = 4 + 4 from rfl, leAt_add, leAt_leBytes,
    Nat.mod_eq_of_lt (lt_of_lt_of_eq hn (by decide))]
  have h4 := leAt_leBytes before after 4 n
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_eq hn (by decide))] at h4
  have : (256 : ℕ) ^ 4 = 4294967296 := by decide
  rw [this]
  omega

/-- `byteAt` reads a byte where the writer wrote it. -/
theorem byteAt_byte (before after : ByteArray) (n : ℕ) :
    byteAt (before ++ (byte n ++ after)) before.size = n % 256 := by
  rw [byteAt_eq, getElem!_byte]

/-- A tag that is there is found. -/
theorem hasTag_present (before after : ByteArray) (tag : String) :
    hasTag (before ++ (tag.toUTF8 ++ after)) before.size tag = true := by
  unfold hasTag
  rw [extract_append_middle, (Relation.beq_iff_eq _ _).mpr rfl, Bool.and_true]
  simp only [ByteArray.size_append, decide_eq_true_eq]
  omega

/-- The bytes of an affine form: 9, and those of its wires. -/
theorem size_affine (hasDerived : Bool) (form : Affine) :
    (form.bytes hasDerived).size = 9 + form.wires.length * Circuit.wireBytes hasDerived := by
  rw [Affine.bytes, ByteArray.size_append, ByteArray.size_append, byte, size_leBytes,
    size_leBytes, size_catMap_const _ _ _ fun w _ => size_wire hasDerived w]
  rfl

/-- **The stage passes over an affine form where the writer wrote it.** -/
theorem afterForm_bytes (hasDerived : Bool) (form : Affine)
    (hlength : form.wires.length < 2 ^ 64)
    (before after : ByteArray) :
    Circuit.afterForm (before ++ (form.bytes hasDerived ++ after)) hasDerived before.size
      = before.size + (form.bytes hasDerived).size := by
  unfold Circuit.afterForm
  have hbytes : before ++ (form.bytes hasDerived ++ after)
      = (before ++ byte (if form.constant then 1 else 0)) ++ (leBytes 8 form.wires.length
        ++ (catMap (Wire.bytes hasDerived) form.wires ++ after)) := by
    simp only [Affine.bytes, ByteArray.append_assoc]
  have hsize : (before ++ byte (if form.constant then 1 else 0)).size = before.size + 1 := by
    rw [ByteArray.size_append, byte, size_leBytes]
  rw [hbytes, ← hsize, wordAt_leBytes _ _ hlength, size_affine]
  omega

/-- The stage passes over affine forms where the writer wrote them. -/
theorem afterForms_bytes (hasDerived : Bool) (forms : List Affine)
    (hlength : ∀ form ∈ forms, form.wires.length < 2 ^ 64) (before after : ByteArray) :
    Circuit.afterForms (before ++ (catMap (Affine.bytes hasDerived) forms ++ after)) hasDerived
      forms.length before.size
      = before.size + (catMap (Affine.bytes hasDerived) forms).size := by
  induction forms generalizing before with
  | nil => simp [Circuit.afterForms, catMap_nil]
  | cons form forms ih =>
    have hrest := ih (fun f hf => hlength f (List.mem_cons_of_mem _ hf))
      (before ++ form.bytes hasDerived)
    rw [catMap_cons, List.length_cons, Circuit.afterForms]
    have hbytes : before ++ (form.bytes hasDerived ++ catMap (Affine.bytes hasDerived) forms
        ++ after) = before ++ (form.bytes hasDerived
          ++ (catMap (Affine.bytes hasDerived) forms ++ after)) := by
      simp only [ByteArray.append_assoc]
    rw [hbytes, afterForm_bytes _ _ (hlength form (List.mem_cons_self ..))]
    have hbytes' : before ++ (form.bytes hasDerived
        ++ (catMap (Affine.bytes hasDerived) forms ++ after))
        = before ++ form.bytes hasDerived ++ (catMap (Affine.bytes hasDerived) forms ++ after) := by
      simp only [ByteArray.append_assoc]
    rw [hbytes', ← ByteArray.size_append, hrest]
    simp only [ByteArray.size_append]
    omega

/-- Whether a gate's forms have fewer than `2 ^ 64` wires each, and its output is below
`2 ^ 32`: what the stage needs to pass over it. -/
def gateCounts (gate : Gate) : Prop :=
  gate.output < 2 ^ 32 ∧ gate.linear.wires.length < 2 ^ 64
    ∧ ∀ factors ∈ gate.factors,
      factors.left.wires.length < 2 ^ 64 ∧ factors.right.wires.length < 2 ^ 64

/-- **The stage passes over gates where the writer wrote them**: it ends after them, counts
their products, and finds every output below `bits` if every output is. -/
theorem skipGates_bytes (hasDerived : Bool) (bits : ℕ) (gates : List Gate)
    (h : ∀ gate ∈ gates, gateCounts gate) (before after : ByteArray) (products : ℕ)
    (valid : Bool) :
    Circuit.skipGates (before ++ (catMap (Gate.bytes hasDerived) gates ++ after)) hasDerived bits
      gates.length { next := before.size, products := products, valid := valid }
      = { next := before.size + (catMap (Gate.bytes hasDerived) gates).size
          products := products + (gates.filter (·.factors.isSome)).length
          valid := valid && gates.all fun gate => decide (gate.output < bits) } := by
  induction gates generalizing before products valid with
  | nil => simp [Circuit.skipGates, catMap_nil]
  | cons gate gates ih =>
    obtain ⟨houtput, hlinear, hfactors⟩ := h gate (List.mem_cons_self ..)
    have hrest := ih (fun g hg => h g (List.mem_cons_of_mem _ hg)) (before ++ gate.bytes hasDerived)
    rw [catMap_cons, List.length_cons, Circuit.skipGates]
    -- the gate's head: its output and its number of derived wires before it
    set head := leBytes 4 gate.output ++ (if hasDerived then leBytes 8 gate.through
      else .empty) with hhead_def
    have hhead : head.size = if hasDerived then 12 else 4 := by
      rw [hhead_def]; cases hasDerived <;> simp [size_leBytes]
    set rest := catMap (Gate.bytes hasDerived) gates ++ after with hrest_def
    set flagByte := byte (if gate.factors.isSome then 1 else 0) with hflag_def
    set tail := (match gate.factors with
      | some factors => factors.left.bytes hasDerived ++ factors.right.bytes hasDerived
      | none => .empty) with htail_def
    have hgateBytes : gate.bytes hasDerived = head ++ gate.linear.bytes hasDerived ++ flagByte
        ++ tail := by
      rw [hhead_def, hflag_def, htail_def, Gate.bytes]
      simp only [ByteArray.append_assoc]
      rfl
    have hB : before ++ (gate.bytes hasDerived ++ catMap (Gate.bytes hasDerived) gates ++ after)
        = before ++ (gate.bytes hasDerived ++ rest) := by
      rw [hrest_def]; simp only [ByteArray.append_assoc]
    rw [hB]
    set B := before ++ (gate.bytes hasDerived ++ rest) with hB_def
    have hsizeHead : (before ++ head).size = before.size + if hasDerived then 12 else 4 := by
      rw [ByteArray.size_append, hhead]
    have ho : wordAt B before.size % 4294967296 = gate.output := by
      have : B = before ++ (leBytes 4 gate.output ++ ((if hasDerived then leBytes 8 gate.through
          else .empty) ++ gate.linear.bytes hasDerived ++ flagByte ++ tail ++ rest)) := by
        rw [hB_def, hgateBytes, hhead_def]; simp only [ByteArray.append_assoc]
      rw [this]
      exact wordAt_leBytes4 _ _ houtput
    have hf : Circuit.afterForm B hasDerived (before.size + if hasDerived then 12 else 4)
        = (before ++ head ++ gate.linear.bytes hasDerived).size := by
      have : B = (before ++ head)
          ++ (gate.linear.bytes hasDerived ++ (flagByte ++ tail ++ rest)) := by
        rw [hB_def, hgateBytes]; simp only [ByteArray.append_assoc]
      rw [this, ← hsizeHead, afterForm_bytes _ _ hlinear]
      simp only [ByteArray.size_append]
    have hb : byteAt B (before ++ head ++ gate.linear.bytes hasDerived).size
        = if gate.factors.isSome then 1 else 0 := by
      have : B = (before ++ head ++ gate.linear.bytes hasDerived)
          ++ (flagByte ++ (tail ++ rest)) := by
        rw [hB_def, hgateBytes]; simp only [ByteArray.append_assoc]
      rw [this, hflag_def, byteAt_byte]
      split <;> rfl
    have hnext : B = (before ++ gate.bytes hasDerived) ++ rest := by
      rw [hB_def]; simp only [ByteArray.append_assoc]
    simp only [ho, hf, hb]
    cases hfac : gate.factors with
    | none =>
      have htail : tail = .empty := by rw [htail_def, hfac]
      have hend : (before ++ head ++ gate.linear.bytes hasDerived).size + 1
          = (before ++ gate.bytes hasDerived).size := by
        rw [hgateBytes, htail, hflag_def, hfac]
        simp [ByteArray.size_append, byte, size_leBytes]
        omega
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Nat.zero_ne_one]
      rw [hend, hnext, hrest]
      simp only [List.filter_cons, hfac, Option.isSome_none, Bool.false_eq_true, ite_false,
        List.all_cons, ByteArray.size_append, Nat.add_assoc]
      simp [Bool.and_assoc]
    | some factors =>
      obtain ⟨hleft, hright⟩ := hfactors factors hfac
      have htail : tail = catMap (Affine.bytes hasDerived) [factors.left, factors.right] := by
        rw [htail_def, hfac, catMap_cons, catMap_cons, catMap_nil, ByteArray.append_empty]
      have hforms : Circuit.afterForms B hasDerived 2
          ((before ++ head ++ gate.linear.bytes hasDerived).size + 1)
          = (before ++ gate.bytes hasDerived).size := by
        have hpos : (before ++ head ++ gate.linear.bytes hasDerived).size + 1
            = (before ++ head ++ gate.linear.bytes hasDerived ++ flagByte).size := by
          rw [ByteArray.size_append (b := flagByte), hflag_def, byte, size_leBytes]
        have : B = (before ++ head ++ gate.linear.bytes hasDerived ++ flagByte)
            ++ (catMap (Affine.bytes hasDerived) [factors.left, factors.right] ++ rest) := by
          rw [hB_def, hgateBytes, htail]; simp only [ByteArray.append_assoc]
        rw [hpos, this]
        have h2 := afterForms_bytes hasDerived [factors.left, factors.right]
          (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            exact ⟨hleft, hright⟩) (before ++ head ++ gate.linear.bytes hasDerived ++ flagByte)
          rest
        simp only [List.length_cons, List.length_nil] at h2
        rw [h2]
        conv_rhs => rw [hgateBytes, htail]
        simp only [ByteArray.size_append]
        omega
      simp only [Option.isSome_some, ite_true]
      rw [hforms, hnext, hrest]
      simp only [List.filter_cons, hfac, Option.isSome_some, ite_true, List.all_cons,
        ByteArray.size_append, List.length_cons]
      simp only [Nat.le_refl, decide_true, Bool.and_true, Bool.and_assoc]
      congr 1 <;> omega

/-- The bytes of the bits of a word addition are at least as many as the bits. -/
theorem length_le_size_bits (bits : List AdditionBit) :
    bits.length ≤ (catMap AdditionBit.bytes bits).size := by
  induction bits with
  | nil => simp [catMap_nil]
  | cons bit bits ih =>
    rw [catMap_cons, ByteArray.size_append, List.length_cons]
    have : 1 ≤ bit.bytes.size := by
      cases bit <;> simp [AdditionBit.bytes, ByteArray.size_append, byte, size_leBytes]
    omega

/-- **The stage passes over the bits of a word addition where the writer wrote them.** -/
theorem afterAdditionBits_bytes (bits : List AdditionBit) (before after : ByteArray) :
    Circuit.afterAdditionBits (before ++ (catMap AdditionBit.bytes bits ++ after)) bits.length
      before.size = some (before.size + (catMap AdditionBit.bytes bits).size) := by
  induction bits generalizing before with
  | nil => simp [Circuit.afterAdditionBits, catMap_nil]
  | cons bit bits ih =>
    have hrest := ih (before ++ bit.bytes)
    rw [catMap_cons, List.length_cons, Circuit.afterAdditionBits]
    have hB : before ++ (bit.bytes ++ catMap AdditionBit.bytes bits ++ after)
        = before ++ bit.bytes ++ (catMap AdditionBit.bytes bits ++ after) := by
      simp only [ByteArray.append_assoc]
    cases bit with
    | constant value =>
      have hkind : byteAt (before ++ (AdditionBit.bytes (.constant value)
          ++ catMap AdditionBit.bytes bits ++ after)) before.size = if value then 1 else 0 := by
        simp only [AdditionBit.bytes, ByteArray.append_assoc]
        rw [byteAt_byte]
        split <;> rfl
      simp only [hkind]
      have hle : (if value = true then 1 else 0) ≤ 1 := by split <;> decide
      rw [ite_eq_left hle, hB,
        show before.size + 1 = (before ++ AdditionBit.bytes (.constant value)).size
        by simp [AdditionBit.bytes, ByteArray.size_append, byte, size_leBytes], hrest]
      simp [ByteArray.size_append, Nat.add_assoc]
    | witness slot inverted =>
      have hkind : byteAt (before ++ (AdditionBit.bytes (.witness slot inverted)
          ++ catMap AdditionBit.bytes bits ++ after)) before.size = if inverted then 3 else 2 := by
        simp only [AdditionBit.bytes, ByteArray.append_assoc]
        rw [byteAt_byte]
        split <;> rfl
      simp only [hkind]
      have hnle : ¬ (if inverted = true then 3 else 2) ≤ 1 := by split <;> decide
      have hle : (if inverted = true then 3 else 2) ≤ 3 := by split <;> decide
      rw [ite_eq_right hnle, ite_eq_left hle, hB,
        show before.size + 5 = (before ++ AdditionBit.bytes (.witness slot inverted)).size
        by simp [AdditionBit.bytes, ByteArray.size_append, byte, size_leBytes], hrest]
      simp [ByteArray.size_append, Nat.add_assoc]

/-- **The stage passes over word additions where the writer wrote them.** -/
theorem afterAdditions_bytes (additions : List Addition)
    (h : ∀ addition ∈ additions, addition.inputs.length < 2 ^ 64) (before after : ByteArray) :
    Circuit.afterAdditions (before ++ (catMap Addition.bytes additions ++ after))
      additions.length before.size
      = some (before.size + (catMap Addition.bytes additions).size) := by
  induction additions generalizing before with
  | nil => simp [Circuit.afterAdditions, catMap_nil]
  | cons addition additions ih =>
    have hrest := ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) (before ++ addition.bytes)
    have hinputs := h addition (List.mem_cons_self ..)
    rw [catMap_cons, List.length_cons, Circuit.afterAdditions]
    set head := leBytes 8 addition.width ++ leBytes 8 addition.output
      ++ leBytes 8 addition.carryWidth ++ leBytes 8 addition.beforeGate with hhead_def
    have hhead : head.size = 32 := by simp [hhead_def, ByteArray.size_append, size_leBytes]
    have hbytes : addition.bytes = head ++ leBytes 8 addition.inputs.length
        ++ catMap AdditionBit.bytes addition.inputs := by
      simp only [Addition.bytes, hhead_def]
    have hcount : wordAt (before ++ (addition.bytes ++ catMap Addition.bytes additions ++ after))
        (before.size + 32) = addition.inputs.length := by
      have : before ++ (addition.bytes ++ catMap Addition.bytes additions ++ after)
          = (before ++ head) ++ (leBytes 8 addition.inputs.length
            ++ (catMap AdditionBit.bytes addition.inputs ++ catMap Addition.bytes additions
              ++ after)) := by
        rw [hbytes]; simp only [ByteArray.append_assoc]
      rw [this, show before.size + 32 = (before ++ head).size by
        rw [ByteArray.size_append, hhead], wordAt_leBytes _ _ hinputs]
    simp only [hcount]
    have hlen := length_le_size_bits addition.inputs
    have hfits : before.size + 32 + 8 + addition.inputs.length
        ≤ (before ++ (addition.bytes ++ catMap Addition.bytes additions ++ after)).size := by
      rw [hbytes]
      simp only [ByteArray.size_append, hhead, size_leBytes]
      omega
    rw [ite_eq_left (by omega)]
    have hbits := afterAdditionBits_bytes addition.inputs (before ++ head
      ++ leBytes 8 addition.inputs.length) (catMap Addition.bytes additions ++ after)
    have hpos : (before ++ head ++ leBytes 8 addition.inputs.length).size
        = before.size + 32 + 8 := by
      simp [ByteArray.size_append, hhead, size_leBytes]
    have hB : before ++ (addition.bytes ++ catMap Addition.bytes additions ++ after)
        = before ++ head ++ leBytes 8 addition.inputs.length
          ++ (catMap AdditionBit.bytes addition.inputs ++ (catMap Addition.bytes additions
            ++ after)) := by
      rw [hbytes]; simp only [ByteArray.append_assoc]
    rw [hB, show before.size + 32 + 8 = (before ++ head ++ leBytes 8 addition.inputs.length).size
      by rw [hpos], hbits, Option.bind_some]
    have hB' : before ++ head ++ leBytes 8 addition.inputs.length
        ++ (catMap AdditionBit.bytes addition.inputs ++ (catMap Addition.bytes additions ++ after))
        = before ++ addition.bytes ++ (catMap Addition.bytes additions ++ after) := by
      rw [hbytes]; simp only [ByteArray.append_assoc]
    rw [hB', show (before ++ head ++ leBytes 8 addition.inputs.length).size
      + (catMap AdditionBit.bytes addition.inputs).size = (before ++ addition.bytes).size by
        rw [hbytes]; simp only [ByteArray.size_append]; omega, hrest]
    simp [ByteArray.size_append, Nat.add_assoc]

/-- A binding of a placed witness as the stage reads it: a constant is the number that its 32
bytes spell, least significant first. -/
def _root_.PQZcash.Hinoki.Relation.Binary.Equality.toStage (equality : Equality) : Binding where
  start := equality.start
  width := equality.width
  bits := match equality.bits with
    | .cell bit width => .cell bit width
    | .constant bytes => .constant (leAt bytes.toByteArray 0 32)

/-- Whether the numbers of a binding of a placed witness are below `2 ^ 64`, and constant bytes
are 32. -/
def _root_.PQZcash.Hinoki.Relation.Binary.Equality.counts (equality : Equality) : Prop :=
  equality.start < 2 ^ 64 ∧ equality.width < 2 ^ 64
    ∧ match equality.bits with
      | .cell bit width => bit < 2 ^ 64 ∧ width < 2 ^ 64
      | .constant bytes => bytes.length = 32

/-- The bytes of a binding of a placed witness are at least 33. -/
theorem size_equality (equality : Equality) (h : equality.counts) : 33 ≤ equality.bytes.size := by
  obtain ⟨-, -, hbits⟩ := h
  unfold Equality.bytes BoundBits.bytes
  cases hb : equality.bits with
  | cell bit width => simp [ByteArray.size_append, size_leBytes, byte]
  | constant bytes =>
    rw [hb] at hbits
    simp [ByteArray.size_append, size_leBytes, byte, List.size_toByteArray, hbits]

/-- **The stage reads the bindings of a placement where the writer wrote them.** -/
theorem readBindings_bytes (equalities : List Equality) (h : ∀ e ∈ equalities, e.counts)
    (before after : ByteArray) (found : Array Binding) :
    Circuit.readBindings (before ++ (catMap Equality.bytes equalities ++ after))
      equalities.length { found := found, next := before.size }
      = some { found := found ++ (equalities.map Equality.toStage).toArray
               next := before.size + (catMap Equality.bytes equalities).size } := by
  induction equalities generalizing before found with
  | nil => simp [Circuit.readBindings, catMap_nil]
  | cons e es ih =>
    obtain ⟨hstart, hwidth, hbits⟩ := h e (List.mem_cons_self ..)
    have hrest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (before ++ e.bytes)
    rw [catMap_cons, List.length_cons, Circuit.readBindings]
    have hB : before ++ (e.bytes ++ catMap Equality.bytes es ++ after)
        = before ++ (leBytes 8 e.start ++ (leBytes 8 e.width ++ (e.bits.bytes
          ++ (catMap Equality.bytes es ++ after)))) := by
      simp only [Equality.bytes, ByteArray.append_assoc]
    have hB' : before ++ (e.bytes ++ catMap Equality.bytes es ++ after)
        = before ++ e.bytes ++ (catMap Equality.bytes es ++ after) := by
      simp only [ByteArray.append_assoc]
    have hs : wordAt (before ++ (e.bytes ++ catMap Equality.bytes es ++ after)) before.size
        = e.start := by rw [hB, wordAt_leBytes _ _ hstart]
    have hw : wordAt (before ++ (e.bytes ++ catMap Equality.bytes es ++ after))
        (before.size + 8) = e.width := by
      rw [hB, show before.size + 8 = (before ++ leBytes 8 e.start).size by
        simp [ByteArray.size_append, size_leBytes], ← ByteArray.append_assoc (a := before),
        wordAt_leBytes _ _ hwidth]
    simp only [hs, hw]
    have hP : (before ++ leBytes 8 e.start ++ leBytes 8 e.width).size = before.size + 16 := by
      simp [ByteArray.size_append, size_leBytes]
    have hB2 : before ++ (e.bytes ++ catMap Equality.bytes es ++ after)
        = (before ++ leBytes 8 e.start ++ leBytes 8 e.width) ++ (e.bits.bytes
          ++ (catMap Equality.bytes es ++ after)) := by
      simp only [Equality.bytes, ByteArray.append_assoc]
    set rest := catMap Equality.bytes es ++ after with hrest_def
    set P := before ++ leBytes 8 e.start ++ leBytes 8 e.width with hP_def
    cases hb : e.bits with
    | cell bit width =>
      rw [hb] at hbits
      obtain ⟨hbit, hcw⟩ := hbits
      have hE : e.bytes = leBytes 8 e.start ++ leBytes 8 e.width ++ (byte 0 ++ leBytes 8 bit
          ++ leBytes 8 width) := by
        simp only [Equality.bytes, hb, BoundBits.bytes]
      have hkind : byteAt (before ++ (e.bytes ++ rest)) (before.size + 16) = 0 := by
        rw [show before ++ (e.bytes ++ rest) = P ++ (byte 0 ++ (leBytes 8 bit ++ leBytes 8 width
          ++ rest)) by rw [hE, hP_def]; simp only [ByteArray.append_assoc], ← hP, byteAt_byte]
      have hcellBit : wordAt (before ++ (e.bytes ++ rest)) (before.size + 16 + 1) = bit := by
        rw [show before ++ (e.bytes ++ rest) = (P ++ byte 0) ++ (leBytes 8 bit
          ++ (leBytes 8 width ++ rest)) by rw [hE, hP_def]; simp only [ByteArray.append_assoc],
          show before.size + 16 + 1 = (P ++ byte 0).size by
            rw [ByteArray.size_append, hP, byte, size_leBytes], wordAt_leBytes _ _ hbit]
      have hcellWidth : wordAt (before ++ (e.bytes ++ rest)) (before.size + 16 + 1 + 8)
          = width := by
        rw [show before ++ (e.bytes ++ rest) = (P ++ byte 0 ++ leBytes 8 bit) ++ (leBytes 8 width
          ++ rest) by rw [hE, hP_def]; simp only [ByteArray.append_assoc],
          show before.size + 16 + 1 + 8 = (P ++ byte 0 ++ leBytes 8 bit).size by
            rw [ByteArray.size_append, ByteArray.size_append, hP, byte, size_leBytes,
              size_leBytes], wordAt_leBytes _ _ hcw]
      have hsize : (before ++ e.bytes).size = before.size + 33 := by
        rw [ByteArray.size_append, hE]; simp [ByteArray.size_append, byte, size_leBytes]
      rw [hB', ← hrest_def] at *
      rw [show before ++ e.bytes ++ rest = before ++ (e.bytes ++ rest) by
        rw [ByteArray.append_assoc]]
      rw [show before.size + 17 = before.size + 16 + 1 by omega,
        show before.size + 25 = before.size + 16 + 1 + 8 by omega, hkind, hcellBit, hcellWidth]
      simp only
      rw [show before ++ (e.bytes ++ rest) = before ++ e.bytes ++ rest by
        rw [ByteArray.append_assoc], ← hsize, hrest_def, hrest]
      simp [Equality.toStage, hb, ByteArray.size_append, Nat.add_assoc]
    | constant bytes =>
      rw [hb] at hbits
      have hE : e.bytes = leBytes 8 e.start ++ leBytes 8 e.width ++ (byte 1
          ++ bytes.toByteArray) := by
        simp only [Equality.bytes, hb, BoundBits.bytes]
      have hkind : byteAt (before ++ (e.bytes ++ rest)) (before.size + 16) = 1 := by
        rw [show before ++ (e.bytes ++ rest) = P ++ (byte 1 ++ (bytes.toByteArray ++ rest)) by
          rw [hE, hP_def]; simp only [ByteArray.append_assoc], ← hP, byteAt_byte]
      have hvalue : numberAt (before ++ (e.bytes ++ rest)) (before.size + 16 + 1) 32
          = leAt bytes.toByteArray 0 32 := by
        rw [numberAt_eq, show before ++ (e.bytes ++ rest) = (P ++ byte 1) ++ bytes.toByteArray
          ++ rest by rw [hE, hP_def]; simp only [ByteArray.append_assoc],
          show before.size + 16 + 1 = (P ++ byte 1).size + 0 by
            rw [ByteArray.size_append, hP, byte, size_leBytes],
          leAt_shift _ _ 32 (by rw [List.size_toByteArray, hbits])]
      have hsize : (before ++ e.bytes).size = before.size + 49 := by
        rw [ByteArray.size_append, hE]
        simp [ByteArray.size_append, byte, size_leBytes, List.size_toByteArray, hbits]
      rw [hB', ← hrest_def] at *
      rw [show before ++ e.bytes ++ rest = before ++ (e.bytes ++ rest) by
        rw [ByteArray.append_assoc]]
      rw [show before.size + 17 = before.size + 16 + 1 by omega, hkind, hvalue]
      simp only
      rw [show before ++ (e.bytes ++ rest) = before ++ e.bytes ++ rest by
        rw [ByteArray.append_assoc], ← hsize, hrest_def, hrest]
      simp [Equality.toStage, hb, ByteArray.size_append, Nat.add_assoc]

/-- **The stage checks the addresses of a placement where the writer wrote them.** -/
theorem addressesBelow_bytes (addresses : List ℕ) (h : ∀ a ∈ addresses, a < 2 ^ 32)
    (stop : ℕ)
    (before after : ByteArray) :
    Circuit.addressesBelow (before ++ (catMap (leBytes 4) addresses ++ after)) stop
      addresses.length before.size = addresses.all fun a => decide (a < stop) := by
  induction addresses generalizing before with
  | nil => rfl
  | cons a as ih =>
    have hrest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (before ++ leBytes 4 a)
    rw [catMap_cons, List.length_cons, Circuit.addressesBelow, List.all_cons]
    have hB : before ++ (leBytes 4 a ++ catMap (leBytes 4) as ++ after)
        = before ++ (leBytes 4 a ++ (catMap (leBytes 4) as ++ after)) := by
      simp only [ByteArray.append_assoc]
    rw [hB, wordAt_leBytes4 _ _ (h a (List.mem_cons_self ..))]
    rw [show before ++ (leBytes 4 a ++ (catMap (leBytes 4) as ++ after))
      = before ++ leBytes 4 a ++ (catMap (leBytes 4) as ++ after) by
        rw [ByteArray.append_assoc], show before.size + 4 = (before ++ leBytes 4 a).size by
        rw [ByteArray.size_append, size_leBytes], hrest]

/-- What the stage needs of a placement, beyond what the loader's reader needs: an address for
each bit of the circuit, each below the end, and bindings of bits of the circuit, at most 255
wide, to cells below the end. -/
def placementChecks (bits : ℕ) (placement : Relation.Binary.Placement) : Prop :=
  placement.addresses.length = bits ∧ placement.stop < 2 ^ 64
    ∧ placement.projectionStart < 2 ^ 64
    ∧ (∀ a ∈ placement.addresses, a < 2 ^ 32 ∧ a < placement.stop)
    ∧ ∀ e ∈ placement.bindings, e.counts ∧ e.start + e.width ≤ bits ∧ e.width ≤ 255
      ∧ match e.bits with
        | .cell bit width => bit + min e.width width ≤ placement.stop
        | .constant _ => True

/-- The bytes of bindings of a placed witness are at least 33 for each. -/
theorem size_equalities (equalities : List Equality) (h : ∀ e ∈ equalities, e.counts) :
    33 * equalities.length ≤ (catMap Equality.bytes equalities).size := by
  induction equalities with
  | nil => simp [catMap_nil]
  | cons e es ih =>
    rw [catMap_cons, ByteArray.size_append, List.length_cons]
    have := size_equality e (h e (List.mem_cons_self ..))
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    omega

/-- **The stage reads a placement where the writer wrote it.** -/
theorem readPlacement_bytes (placement : Relation.Binary.Placement) (bits : ℕ)
    (h : placementChecks bits placement)
    (hcounts : placement.addresses.length < 2 ^ 64 ∧ placement.bindings.length < 2 ^ 64)
    (before after : ByteArray) :
    Circuit.readPlacement (before ++ (placement.bytes ++ after)) bits before.size
      = some (some { projectionStart := placement.projectionStart, stop := placement.stop
                     addressesAt := before.size + 27 + 32
                     bindings := (placement.bindings.map Equality.toStage).toArray },
              before.size + placement.bytes.size) := by
  obtain ⟨hlength, hstop, hproj, haddresses, hbindings⟩ := h
  set T := "separated binary witness v1".toUTF8 with hT
  have hTsize : T.size = 27 := by rw [hT]; decide
  set AD := catMap (leBytes 4) placement.addresses with hAD
  set EQ := catMap Equality.bytes placement.bindings with hEQ
  have hADsize : AD.size = 4 * bits := by
    rw [hAD, size_catMap_const _ _ 4 fun a _ => size_leBytes _ _, hlength, Nat.mul_comm]
  have hpb : placement.bytes = T ++ leBytes 8 placement.arithmeticBits
      ++ leBytes 8 placement.projectionStart ++ leBytes 8 placement.stop
      ++ leBytes 8 placement.addresses.length ++ AD ++ leBytes 8 placement.bindings.length
      ++ EQ := by
    simp only [Placement.bytes, hT, hAD, hEQ]
  set B := before ++ (placement.bytes ++ after) with hB
  have htag : hasTag B before.size "separated binary witness v1" = true := by
    rw [hB, hpb]; simp only [ByteArray.append_assoc]; exact hasTag_present _ _ _
  have hstopAt : wordAt B (before.size + 27 + 16) = placement.stop := by
    rw [show B = (before ++ T ++ leBytes 8 placement.arithmeticBits
        ++ leBytes 8 placement.projectionStart) ++ (leBytes 8 placement.stop
        ++ (leBytes 8 placement.addresses.length ++ AD ++ leBytes 8 placement.bindings.length
        ++ EQ ++ after)) by rw [hB, hpb]; simp only [ByteArray.append_assoc],
      show before.size + 27 + 16 = (before ++ T ++ leBytes 8 placement.arithmeticBits
        ++ leBytes 8 placement.projectionStart).size by
          simp only [ByteArray.size_append, hTsize, size_leBytes],
      wordAt_leBytes _ _ hstop]
  have hprojAt : wordAt B (before.size + 27 + 8) = placement.projectionStart := by
    rw [show B = (before ++ T ++ leBytes 8 placement.arithmeticBits) ++ (leBytes 8
        placement.projectionStart ++ (leBytes 8 placement.stop
        ++ leBytes 8 placement.addresses.length ++ AD ++ leBytes 8 placement.bindings.length
        ++ EQ ++ after)) by rw [hB, hpb]; simp only [ByteArray.append_assoc],
      show before.size + 27 + 8 = (before ++ T ++ leBytes 8 placement.arithmeticBits).size by
          simp only [ByteArray.size_append, hTsize, size_leBytes],
      wordAt_leBytes _ _ hproj]
  have hlenAt : wordAt B (before.size + 27 + 24) = bits := by
    rw [show B = (before ++ T ++ leBytes 8 placement.arithmeticBits
        ++ leBytes 8 placement.projectionStart ++ leBytes 8 placement.stop)
        ++ (leBytes 8 placement.addresses.length ++ (AD ++ leBytes 8 placement.bindings.length
        ++ EQ ++ after)) by rw [hB, hpb]; simp only [ByteArray.append_assoc],
      show before.size + 27 + 24 = (before ++ T ++ leBytes 8 placement.arithmeticBits
        ++ leBytes 8 placement.projectionStart ++ leBytes 8 placement.stop).size by
          simp only [ByteArray.size_append, hTsize, size_leBytes],
      wordAt_leBytes _ _ hcounts.1, hlength]
  set Q := before ++ T ++ leBytes 8 placement.arithmeticBits
    ++ leBytes 8 placement.projectionStart ++ leBytes 8 placement.stop
    ++ leBytes 8 placement.addresses.length with hQ
  have hQsize : Q.size = before.size + 27 + 32 := by
    simp only [hQ, ByteArray.size_append, hTsize, size_leBytes]
  have hcountAt : wordAt B (before.size + 27 + 32 + 4 * bits) = placement.bindings.length := by
    rw [show B = (Q ++ AD) ++ (leBytes 8 placement.bindings.length ++ (EQ ++ after)) by
        rw [hB, hpb, hQ]; simp only [ByteArray.append_assoc],
      show before.size + 27 + 32 + 4 * bits = (Q ++ AD).size by
        rw [ByteArray.size_append, hQsize, hADsize],
      wordAt_leBytes _ _ hcounts.2]
  have hsizeB : B.size = before.size + 27 + 32 + 4 * bits + 8 + EQ.size + after.size := by
    rw [hB, hpb]
    simp only [ByteArray.size_append, hTsize, size_leBytes, hADsize]
    omega
  have hEQsize : 33 * placement.bindings.length ≤ EQ.size :=
    size_equalities placement.bindings fun e he => (hbindings e he).1
  have hbelow : Circuit.addressesBelow B placement.stop bits (before.size + 27 + 32) = true := by
    rw [show B = Q ++ (AD ++ (leBytes 8 placement.bindings.length ++ EQ ++ after)) by
        rw [hB, hpb, hQ]; simp only [ByteArray.append_assoc], ← hQsize, ← hlength, hAD,
      addressesBelow_bytes _ (fun a ha => (haddresses a ha).1)]
    simp only [List.all_eq_true, decide_eq_true_eq]
    exact fun a ha => (haddresses a ha).2
  have hread := readBindings_bytes placement.bindings (fun e he => (hbindings e he).1)
    (Q ++ AD ++ leBytes 8 placement.bindings.length) after
    (Array.mkEmpty placement.bindings.length)
  have hBread : B = Q ++ AD ++ leBytes 8 placement.bindings.length ++ (EQ ++ after) := by
    rw [hB, hpb, hQ]; simp only [ByteArray.append_assoc]
  have hpos : (Q ++ AD ++ leBytes 8 placement.bindings.length).size
      = before.size + 27 + 32 + 4 * bits + 8 := by
    simp only [ByteArray.size_append, hQsize, hADsize, size_leBytes]
  rw [← hEQ, ← hBread, hpos] at hread
  unfold Circuit.readPlacement
  simp only [htag, ite_true, hstopAt, hlenAt, hcountAt, hprojAt]
  rw [ite_eq_left ⟨trivial, by rw [hsizeB]; omega, hbelow⟩, hread, Option.bind_some]
  dsimp only
  rw [ite_eq_left ?hall]
  · simp [hpb, ByteArray.size_append, hTsize, size_leBytes, hADsize]
    omega
  case hall =>
    have hempty : Array.mkEmpty (α := Binding) placement.bindings.length = #[] := rfl
    rw [hempty, Array.empty_append, List.all_toArray, List.all_eq_true]
    intro b hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
    obtain ⟨-, hwithin, hwide, hcell⟩ := hbindings e he
    simp only [Equality.toStage, Bool.and_eq_true]
    refine ⟨⟨decide_eq_true hwithin, decide_eq_true hwide⟩, ?_⟩
    cases hb' : e.bits with
    | cell bit width =>
      rw [hb'] at hcell
      exact decide_eq_true hcell
    | constant bytes => rfl

/-- A tag that is not at a position is not found there. -/
theorem hasTag_absent (before after : ByteArray) (tag : String)
    (h : after.extract 0 tag.toUTF8.size ≠ tag.toUTF8) :
    hasTag (before ++ after) before.size tag = false := by
  unfold hasTag
  have hextract : (before ++ after).extract before.size (before.size + tag.toUTF8.size)
      = after.extract 0 tag.toUTF8.size := by
    have := ByteArray.extract_append_size_add (a := before) (b := after) (i := 0)
      (j := tag.toUTF8.size)
    rwa [Nat.add_zero] at this
  rw [hextract]
  have : (after.extract 0 tag.toUTF8.size == tag.toUTF8) = false := by
    rw [Bool.eq_false_iff]; exact fun heq => h ((Relation.beq_iff_eq _ _).mp heq)
  rw [this, Bool.and_false]

/-- At the end of the bytes there is no placement. -/
theorem readPlacement_end (bytes : ByteArray) (bits : ℕ) :
    Circuit.readPlacement bytes bits bytes.size = some (none, bytes.size) := by
  unfold Circuit.readPlacement hasTag
  have hpos : 0 < "separated binary witness v1".toUTF8.size := by decide
  simp only [show ¬ (bytes.size + "separated binary witness v1".toUTF8.size ≤ bytes.size) by
    omega, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]

/-- What the stage needs of a binary circuit, beyond what the loader's reader needs: every
gate's output is a bit of the circuit, a `u32` (`slot`, `circuit/binary_circuit/mod.rs:596-607`,
called by `assign` at `:698`), the placement meets `placementChecks`, and the first witness bit
and the number of bits add up to less than `2 ^ 64` (`Circuit.read?`). -/
structure StageChecks (c : Relation.Binary.Circuit) (start : ℕ) : Prop where
  /-- Every gate's output is a bit of the circuit, below `2 ^ 32`. -/
  outputs : ∀ gate ∈ c.gates, gate.output < c.bits ∧ gate.output < 2 ^ 32
  /-- The placement meets what the stage checks. -/
  placement : ∀ p ∈ c.placement, placementChecks c.bits p
  /-- The first bit and the number of bits add up to less than `2 ^ 64`. -/
  start : start + c.bits < 2 ^ 64

/-- The address of a slot, where the writer wrote the addresses. -/
theorem wordAt_addresses (addresses : List ℕ) (h : ∀ a ∈ addresses, a < 2 ^ 32)
    (before after : ByteArray) (slot : ℕ) (hslot : slot < addresses.length) :
    wordAt (before ++ (catMap (leBytes 4) addresses ++ after)) (before.size + 4 * slot)
      % 4294967296 = addresses.getD slot 0 := by
  induction addresses generalizing before slot with
  | nil => exact absurd hslot (by simp)
  | cons a as ih =>
    rw [catMap_cons]
    cases slot with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero, ByteArray.append_assoc,
        wordAt_leBytes4 _ _ (h a (List.mem_cons_self ..))]
      rfl
    | succ slot =>
      rw [show before ++ (leBytes 4 a ++ catMap (leBytes 4) as ++ after)
          = (before ++ leBytes 4 a) ++ (catMap (leBytes 4) as ++ after) by
            simp only [ByteArray.append_assoc],
        show before.size + 4 * (slot + 1) = (before ++ leBytes 4 a).size + 4 * slot by
          rw [ByteArray.size_append, size_leBytes]; ring,
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _ slot
          (by simpa using hslot)]
      rfl

/-- The placement as the stage reads it, at `addressesAt`. -/
def stagePlacement (addressesAt : ℕ) (placement : Relation.Binary.Placement) : Placement where
  projectionStart := placement.projectionStart
  stop := placement.stop
  addressesAt := addressesAt
  bindings := (placement.bindings.map Equality.toStage).toArray

/-- **What the stage reads after the tag and the derived wires**, on bytes that the writer wrote:
the bits, the inputs, the gates, the word additions, the bindings and the placement, each where
`Circuit.read?` looks for it. -/
theorem tail_facts (c : Relation.Binary.Circuit) (h : c.Fits) (start : ℕ)
    (hs : StageChecks c start) (head : ByteArray) :
    let W := head ++ c.tailBytes
    let gatesAt := head.size + 16 + 4 * c.inputs.length + 8
    let next := gatesAt + (catMap (Gate.bytes c.hasDerived) c.gates).size
    let bindingsAt := next + (additionsBytes c.additions).size
    let placementAt := bindingsAt + 8 + 32 * c.bindings.length
    wordAt W head.size = c.bits ∧ wordAt W (head.size + 8) = c.inputs.length
      ∧ wordAt W (gatesAt - 8) = c.gates.length
      ∧ Circuit.skipGates W c.hasDerived c.bits c.gates.length
          { next := gatesAt, products := 0, valid := true }
        = { next := next, products := (c.gates.filter (·.factors.isSome)).length, valid := true }
      ∧ (if hasTag W next "bitz-word-additions-v1" then
          if wordAt W (next + 22) = c.additions.length then
            Circuit.afterAdditions W c.additions.length (next + 30)
          else none
        else some next) = some bindingsAt
      ∧ wordAt W bindingsAt = c.bindings.length
      ∧ Circuit.readPlacement W c.bits placementAt
        = some (c.placement.map (stagePlacement (placementAt + 27 + 32)), W.size)
      ∧ (∃ before after, W = before ++ (catMap (Gate.bytes c.hasDerived) c.gates ++ after)
          ∧ before.size = gatesAt)
      ∧ ∀ p ∈ c.placement, ∀ slot < p.addresses.length,
          wordAt W (placementAt + 27 + 32 + 4 * slot) % 4294967296 = p.addresses.getD slot 0 := by
  intro W gatesAt next bindingsAt placementAt
  obtain ⟨hderivedCount, hinputs, hgates, hadditions⟩ := h.counts
  set IN := catMap (leBytes 4) c.inputs with hIN
  set GS := catMap (Gate.bytes c.hasDerived) c.gates with hGS
  set AB := additionsBytes c.additions with hAB
  set BS := catMap Binding.bytes c.bindings with hBS
  set PB := placementBytes c.placement with hPB
  have hINsize : IN.size = 4 * c.inputs.length := by
    rw [hIN, size_catMap_const _ _ 4 fun a _ => size_leBytes _ _, Nat.mul_comm]
  have hBSsize : BS.size = 32 * c.bindings.length := by
    rw [hBS, size_catMap_const _ _ 32 fun b _ => by simp [Binding.bytes, ByteArray.size_append,
      size_leBytes], Nat.mul_comm]
  have hW : W = head ++ (leBytes 8 c.bits ++ (leBytes 8 c.inputs.length ++ (IN
      ++ (leBytes 8 c.gates.length ++ (GS ++ (AB ++ (leBytes 8 c.bindings.length
        ++ (BS ++ (PB ++ .empty))))))))) := by
    simp only [W, Circuit.tailBytes, hIN, hGS, hAB, hBS, hPB, ByteArray.append_assoc,
      ByteArray.append_empty]
  -- the prefixes
  set P1 := head ++ leBytes 8 c.bits with hP1
  set P2 := P1 ++ leBytes 8 c.inputs.length ++ IN with hP2
  set P3 := P2 ++ leBytes 8 c.gates.length with hP3
  set P4 := P3 ++ GS with hP4
  set P5 := P4 ++ AB with hP5
  set P6 := P5 ++ leBytes 8 c.bindings.length ++ BS with hP6
  have hP1size : P1.size = head.size + 8 := by simp [hP1, ByteArray.size_append, size_leBytes]
  have hP2size : P2.size = head.size + 16 + 4 * c.inputs.length := by
    simp [hP2, hP1size, ByteArray.size_append, size_leBytes, hINsize]
  have hP3size : P3.size = gatesAt := by
    simp [hP3, hP2size, ByteArray.size_append, size_leBytes, gatesAt]
  have hP4size : P4.size = next := by simp [hP4, ByteArray.size_append, hP3size, next, hGS]
  have hP5size : P5.size = bindingsAt := by
    simp [hP5, ByteArray.size_append, hP4size, bindingsAt, hAB]
  have hP6size : P6.size = placementAt := by
    simp [hP6, ByteArray.size_append, hP5size, size_leBytes, hBSsize, placementAt]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hW, wordAt_leBytes _ _ h.bits.2]
  · rw [show W = P1 ++ (leBytes 8 c.inputs.length ++ (IN ++ (leBytes 8 c.gates.length ++ (GS
      ++ (AB ++ (leBytes 8 c.bindings.length ++ (BS ++ (PB ++ .empty)))))))) by
        rw [hW, hP1]; simp only [ByteArray.append_assoc], ← hP1size,
      wordAt_leBytes _ _ hinputs]
  · rw [show gatesAt - 8 = P2.size by rw [hP2size]; simp only [gatesAt]; omega,
      show W = P2 ++ (leBytes 8 c.gates.length ++ (GS ++ (AB ++ (leBytes 8 c.bindings.length
        ++ (BS ++ (PB ++ .empty)))))) by
        rw [hW, hP2, hP1]; simp only [ByteArray.append_assoc], wordAt_leBytes _ _ hgates]
  · rw [show W = P3 ++ (GS ++ (AB ++ (leBytes 8 c.bindings.length ++ (BS ++ (PB ++ .empty)))))
        by rw [hW, hP3, hP2, hP1]; simp only [ByteArray.append_assoc], ← hP3size, hGS,
      skipGates_bytes _ _ _ (fun g hg => ⟨(hs.outputs g hg).2, (h.gates g hg).1.1.1,
        fun f hf => ⟨((h.gates g hg).1.2 f hf).1.1, ((h.gates g hg).1.2 f hf).2.1⟩⟩)]
    simp only [Nat.zero_add, Bool.true_and, ← hGS, hP3size]
    congr
    rw [List.all_eq_true]
    exact fun g hg => decide_eq_true (hs.outputs g hg).1
  · have hrestW : W = P4 ++ (AB ++ (leBytes 8 c.bindings.length ++ (BS ++ (PB ++ .empty)))) := by
      rw [hW, hP4, hP3, hP2, hP1]; simp only [ByteArray.append_assoc]
    by_cases hempty : c.additions = []
    · have hABe : AB = .empty := by rw [hAB, hempty]; rfl
      have hne : (leBytes 8 c.bindings.length ++ (BS ++ (PB ++ .empty))).extract 0
          "bitz-word-additions-v1".toUTF8.size ≠ "bitz-word-additions-v1".toUTF8 := by
        refine extract_ne_of_getElem!_ne (i := 7) (by rw [size_leBytes]; omega) (by decide) ?_
        intro heq
        have hlt := byte_lt_of_lt _ h.bindings
        rw [heq] at hlt
        have htag : "bitz-word-additions-v1".toUTF8[7]!.toNat = 114 := by decide
        omega
      rw [hrestW, hABe, ByteArray.empty_append, ← hP4size, hasTag_absent _ _ _ hne]
      simp only [Bool.false_eq_true, ite_false, bindingsAt]
      rw [← hAB, hABe, ByteArray.size_empty, Nat.add_zero, hP4size]
    · have hABn : AB = "bitz-word-additions-v1".toUTF8 ++ (leBytes 8 c.additions.length
          ++ catMap Addition.bytes c.additions) := by
        rw [hAB, additionsBytes]
        simp only [List.isEmpty_iff, hempty, ite_false, ByteArray.append_assoc]
      have htag : hasTag W next "bitz-word-additions-v1" = true := by
        rw [hrestW, hABn, ← hP4size]; simp only [ByteArray.append_assoc]
        exact hasTag_present _ _ _
      have hcount : wordAt W (next + 22) = c.additions.length := by
        rw [hrestW, hABn, show next + 22 = (P4 ++ "bitz-word-additions-v1".toUTF8).size by
          rw [ByteArray.size_append, hP4size]; rfl]
        simp only [ByteArray.append_assoc]
        rw [← ByteArray.append_assoc (a := P4), wordAt_leBytes _ _ hadditions]
      have hafter := afterAdditions_bytes c.additions (fun a ha => (h.additions a ha).1)
        (P4 ++ "bitz-word-additions-v1".toUTF8 ++ leBytes 8 c.additions.length)
        (leBytes 8 c.bindings.length ++ (BS ++ (PB ++ .empty)))
      have hpos : (P4 ++ "bitz-word-additions-v1".toUTF8 ++ leBytes 8 c.additions.length).size
          = next + 30 := by
        simp only [ByteArray.size_append, hP4size, size_leBytes]; rfl
      rw [hpos, show P4 ++ "bitz-word-additions-v1".toUTF8 ++ leBytes 8 c.additions.length
        ++ (catMap Addition.bytes c.additions ++ (leBytes 8 c.bindings.length
          ++ (BS ++ (PB ++ .empty)))) = W by
            rw [hrestW, hABn]; simp only [ByteArray.append_assoc]] at hafter
      rw [htag]
      simp only [ite_true, hcount]
      rw [hafter]
      have : "bitz-word-additions-v1".toUTF8.size = 22 := by decide
      have hABsize : AB.size = 30 + (catMap Addition.bytes c.additions).size := by
        rw [hABn]; simp only [ByteArray.size_append, size_leBytes, this]; omega
      simp only [bindingsAt, ← hAB, hABsize]
      congr 1
      omega
  · rw [show W = P5 ++ (leBytes 8 c.bindings.length ++ (BS ++ (PB ++ .empty))) by
        rw [hW, hP5, hP4, hP3, hP2, hP1]; simp only [ByteArray.append_assoc], ← hP5size,
      wordAt_leBytes _ _ (lt_trans h.bindings (by decide))]
  · cases hp : c.placement with
    | none =>
      have hPBe : PB = .empty := by rw [hPB, hp]; rfl
      have hend : placementAt = W.size := by
        rw [hW, hPBe, ← hP6size]
        simp [hP6, hP5, hP4, hP3, hP2, hP1, ByteArray.size_append]
        omega
      rw [hend, readPlacement_end]
      rfl
    | some placement =>
      have hPBs : PB = placement.bytes := by rw [hPB, hp]; rfl
      obtain ⟨-, hcount, hbcount, -⟩ := h.placement placement hp
      have hread := readPlacement_bytes placement c.bits (hs.placement placement hp)
        ⟨hcount, hbcount⟩ P6 .empty
      rw [show P6 ++ (placement.bytes ++ .empty) = W by
        rw [hW, hPBs, hP6, hP5, hP4, hP3, hP2, hP1]; simp only [ByteArray.append_assoc],
        hP6size] at hread
      rw [hread]
      have hsize : placementAt + placement.bytes.size = W.size := by
        rw [hW, hPBs, ← hP6size]
        simp [hP6, hP5, hP4, hP3, hP2, hP1, ByteArray.size_append]
        omega
      rw [hsize]
      rfl
  · exact ⟨P3, AB ++ (leBytes 8 c.bindings.length ++ (BS ++ (PB ++ .empty))), by
      rw [hW, hP3, hP2, hP1]; simp only [ByteArray.append_assoc], hP3size⟩
  · intro placement hp slot hslot
    have hPBs : PB = placement.bytes := by rw [hPB, hp]; rfl
    have hT : "separated binary witness v1".toUTF8.size = 27 := by decide
    set Q := P6 ++ "separated binary witness v1".toUTF8 ++ leBytes 8 placement.arithmeticBits
      ++ leBytes 8 placement.projectionStart ++ leBytes 8 placement.stop
      ++ leBytes 8 placement.addresses.length with hQ
    have hQsize : Q.size = placementAt + 27 + 32 := by
      simp only [hQ, ByteArray.size_append, hT, size_leBytes, hP6size]
    rw [show W = Q ++ (catMap (leBytes 4) placement.addresses
        ++ (leBytes 8 placement.bindings.length ++ catMap Equality.bytes placement.bindings
          ++ .empty)) by
        rw [hW, hPBs, hQ, hP6, hP5, hP4, hP3, hP2, hP1]
        simp only [Placement.bytes, ByteArray.append_assoc], ← hQsize]
    exact wordAt_addresses _ (fun a ha => ((hs.placement placement hp).2.2.2.1 a ha).1) _ _ _
      hslot

/-- The witness bit of a slot of a binary circuit whose first bit is `start`: its address in
the placement, or `start` and the slot for a circuit that is not placed apart. -/
def _root_.PQZcash.Hinoki.Relation.Binary.Circuit.slotAddress (c : Relation.Binary.Circuit)
    (start slot : ℕ) : ℕ :=
  match c.placement with
  | some placement => placement.addresses.getD slot 0
  | none => start + slot

/-- **The stage finds the parts of a binary circuit that halo2 wrote**: `Circuit.read?` returns
a circuit for its section, with the writer's bytes, the circuit's numbers of bits, of derived
wires, of gates and of products, and its placement's bindings. -/
theorem read?_section (c : Relation.Binary.Circuit) (h : c.Fits) (start : ℕ)
    (hs : StageChecks c start) :
    ∃ C, Circuit.read? (c.section start) = some C ∧ C.bytes = c.write
      ∧ C.tagged = c.hasDerived ∧ C.start = start ∧ C.bits = c.bits
      ∧ C.derived = c.derived.length ∧ C.derivedAt = (if c.hasDerived then 30 else 22)
      ∧ C.gates = c.gates.length ∧ C.products = (c.gates.filter (·.factors.isSome)).length
      ∧ C.placement.map (·.bindings)
        = c.placement.map (fun p => (p.bindings.map Equality.toStage).toArray)
      ∧ (∃ before after, c.write = before ++ (catMap (Gate.bytes c.hasDerived) c.gates ++ after)
          ∧ C.gatesAt = before.size)
      ∧ ∀ slot < c.bits, C.address slot = c.slotAddress start slot := by
  unfold Circuit.read?
  simp only [Relation.Binary.Circuit.section]
  have hwrite := c.write_eq
  cases hd : c.hasDerived with
  | true =>
    simp only [hd, ite_true] at hwrite
    set head := "bitz-binary-circuit-v2".toUTF8 ++ (leBytes 8 c.derived.length
      ++ catMap (Affine.bytes true) c.derived) with hhead
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := tail_facts c h start hs head
    simp only [hd] at f1 f2 f3 f4 f5 f6 f7 f8 f9
    rw [← hwrite] at f1 f2 f3 f4 f5 f6 f7 f8 f9
    have htag : hasTag c.write 0 "bitz-binary-circuit-v2" = true := by
      have := hasTag_present .empty (leBytes 8 c.derived.length
        ++ catMap (Affine.bytes true) c.derived ++ c.tailBytes) "bitz-binary-circuit-v2"
      rw [ByteArray.empty_append, ByteArray.size_empty] at this
      rw [hwrite, hhead]; simpa only [ByteArray.append_assoc] using this
    have hcount : wordAt c.write 22 = c.derived.length := by
      rw [hwrite, hhead, show (22 : ℕ) = "bitz-binary-circuit-v2".toUTF8.size by decide]
      simp only [ByteArray.append_assoc]
      exact wordAt_leBytes _ _ h.counts.1
    have hbitsAt : Circuit.afterForms c.write true c.derived.length 30 = head.size := by
      have := afterForms_bytes true c.derived (fun f hf => (h.derived f hf).1.1)
        ("bitz-binary-circuit-v2".toUTF8 ++ leBytes 8 c.derived.length) c.tailBytes
      rw [show "bitz-binary-circuit-v2".toUTF8 ++ leBytes 8 c.derived.length
        ++ (catMap (Affine.bytes true) c.derived ++ c.tailBytes) = c.write by
          rw [hwrite, hhead]; simp only [ByteArray.append_assoc]] at this
      rw [show (30 : ℕ) = ("bitz-binary-circuit-v2".toUTF8 ++ leBytes 8 c.derived.length).size by
        rw [ByteArray.size_append, size_leBytes]; decide, this, hhead]
      simp only [ByteArray.size_append]
      omega
    simp only [htag, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, ite_true,
      hcount, hbitsAt, f1, f2, f4, f5, Option.bind_some, f6, f7, f3, hs.start, and_self]
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · cases c.placement <;> rfl
    · obtain ⟨before, after, hb, hs'⟩ := f8
      exact ⟨before, after, hb, hs'.symm⟩
    · intro slot hslot
      cases hp : c.placement with
      | none => simp [Circuit.address, hp, Relation.Binary.Circuit.slotAddress]
      | some placement =>
        have hlen := (hs.placement placement hp).1
        simp only [Circuit.address, hp, Option.map_some, stagePlacement,
          Relation.Binary.Circuit.slotAddress]
        exact f9 placement hp slot (by omega)
  | false =>
    simp only [hd, Bool.false_eq_true, ite_false] at hwrite
    have hnil : c.derived.length = 0 := by
      simp only [Relation.Binary.Circuit.hasDerived, Bool.not_eq_false', List.isEmpty_iff] at hd
      simp [hd]
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ :=
      tail_facts c h start hs "bitz-binary-circuit-v1".toUTF8
    simp only [hd] at f1 f2 f3 f4 f5 f6 f7 f8 f9
    rw [← hwrite] at f1 f2 f3 f4 f5 f6 f7 f8 f9
    have hv2 : hasTag c.write 0 "bitz-binary-circuit-v2" = false := by
      have := hasTag_absent .empty ("bitz-binary-circuit-v1".toUTF8 ++ c.tailBytes)
        "bitz-binary-circuit-v2" (extract_ne_of_getElem!_ne (i := 21) (by decide) (by decide)
          (by decide))
      rw [ByteArray.empty_append, ByteArray.size_empty] at this
      rw [hwrite]; exact this
    have hv1 : hasTag c.write 0 "bitz-binary-circuit-v1" = true := by
      have := hasTag_present .empty c.tailBytes "bitz-binary-circuit-v1"
      rw [ByteArray.empty_append, ByteArray.size_empty] at this
      rw [hwrite]; exact this
    have hsize : "bitz-binary-circuit-v1".toUTF8.size = 22 := by decide
    rw [hsize] at f1 f2 f3 f4 f5 f6 f7 f8 f9
    simp only [hv2, hv1, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_eq_true,
      ite_false, hnil, Circuit.afterForms, f1, f2, f4, f5, Option.bind_some, f6, f7, f3,
      hs.start, and_self, ite_true]
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · cases c.placement <;> rfl
    · obtain ⟨before, after, hb, hs'⟩ := f8
      exact ⟨before, after, hb, hs'.symm⟩
    · intro slot hslot
      cases hp : c.placement with
      | none => simp [Circuit.address, hp, Relation.Binary.Circuit.slotAddress]
      | some placement =>
        have hlen := (hs.placement placement hp).1
        simp only [Circuit.address, hp, Option.map_some, stagePlacement,
          Relation.Binary.Circuit.slotAddress]
        exact f9 placement hp slot (by omega)

end PQZcash.Hinoki.RingSwitch
