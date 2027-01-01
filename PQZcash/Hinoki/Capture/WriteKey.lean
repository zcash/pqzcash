module

public import PQZcash.Hinoki.Capture.Key
public import PQZcash.Hinoki.Relation.WriteBinaryRead
public import PQZcash.Hinoki.Relation.WriteBytes
public import PQZcash.Hinoki.Relation.WriteReader
import all Init.Data.String.Defs

@[expose] public section

/-!
# Writing a key file, and reading it back

halo2's `HinokiKey::export_key` (`halo2_proofs/src/plonk/hinoki/fingerprint/key.rs:36-58`)
writes a key file, which `Capture.KeyFile.parse` and `Capture.KeyFile.key` read
(`PQZcash/Hinoki/Capture/Key.lean`). This file transcribes the writer: `KeyFile.write` writes
the magic and the two inputs behind their lengths (`key.rs:51-57`), `keyInputBytes` writes
what the key digest hashes (`HinokiKey::key_input`, `proof/mod.rs:125-131`), and `exportKey`
writes the file of a key, with `Relation.encode` for the compiled circuit (`relation_input`,
`proof/keygen.rs:147-234`). The paths are under `halo2_proofs/src/plonk/hinoki/`.

Reading what they write gives it back:

* `readU64_putU64`: a length of 8 bytes, for a number below `2 ^ 64`;
* `KeyFile.parse_write`: the key file, for two inputs shorter than `2 ^ 64` bytes;
* `KeyInput.parse_keyInputBytes` and `KeyInput.key?_ofKey`: the key digest's input, for a
  domain shorter than `2 ^ 64` bytes and two logarithms below 256;
* `key_of_exportKey`: **the whole key file**. `KeyFile.key` of what `KeyFile.parse` reads of
  `exportKey key` is `key`, for a key that halo2 can export (`Exportable`) and whose compiled
  circuit has what `Relation.parse` checks (`Relation.Compiled`) and has numbers that fit in
  their bytes (`Relation.Fits`).

## What is proved, and what is not

Proved: the four round trips above. Each clause of `Exportable` is guaranteed by a type of the
Rust or by its key generation, at the lines that its docstring gives, and so is each clause of
`Relation.Compiled` but two, which its docstrings say
(`PQZcash/Hinoki/Relation/WriteBytes.lean`).

Not proved: that a key of halo2 has these conditions, which are read from the Rust. That the
Rust's writer is the function of this file is read by eye; `export_key` also asserts that each
input hashes to the key's digest, which only says which keys have a file, and is not
transcribed.
-/

namespace PQZcash.Hinoki.Capture

open PQZcash.Hinoki.Relation (putLE putU64 getElem!_append_left getElem!_append_right
  extract_append_middle putLE_eq size_putLE)

/-! ## Bytes -/

/-- The loop of `ByteArray.toList` from the byte `i` puts the bytes from `i` after the reversed
entries that it has. -/
theorem toList_loop_eq (bytes : ByteArray) (i : ℕ) (entries : List UInt8) :
    ByteArray.toList.loop bytes i entries = entries.reverse ++ bytes.data.toList.drop i := by
  induction hleft : bytes.size - i generalizing i entries with
  | zero =>
    rw [ByteArray.toList.loop, ite_eq_right (by omega), List.drop_eq_nil_of_le, List.append_nil]
    rw [Array.length_toList]
    exact Nat.le_of_sub_eq_zero hleft
  | succ left ih =>
    have hi : i < bytes.size := by omega
    have hi' : i < bytes.data.size := hi
    have hlength : i < bytes.data.toList.length := by rw [Array.length_toList]; exact hi
    rw [ByteArray.toList.loop, ite_eq_left hi, ih _ _ (by omega), List.reverse_cons,
      List.append_assoc]
    congr 1
    conv_rhs => rw [List.drop_eq_getElem_cons hlength]
    simp only [ByteArray.get!, Array.getElem_toList]
    rw [getElem!_pos bytes.data i hi']
    rfl

/-- The bytes of a list, listed, are the list. -/
theorem toList_toByteArray (bytes : List UInt8) : bytes.toByteArray.toList = bytes := by
  rw [ByteArray.toList, toList_loop_eq, List.reverse_nil, List.nil_append, List.drop_zero,
    List.toList_data_toByteArray]

/-! ## A number of 8 bytes -/

/-- Two folds of digits agree if the digits agree on the indices that they fold. -/
theorem foldr_digits_congr (digit digit' : ℕ → ℕ) (indices : List ℕ)
    (h : ∀ i ∈ indices, digit i = digit' i) :
    indices.foldr (fun i acc => digit i + 256 * acc) 0
      = indices.foldr (fun i acc => digit' i + 256 * acc) 0 := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    rw [List.foldr_cons, List.foldr_cons, h i (by simp),
      ih fun j hj => h j (List.mem_cons_of_mem _ hj)]

/-- The first `width` digits of a number in base 256, read least significant first, spell the
number modulo `256 ^ width`. -/
theorem foldr_range_digits (width n : ℕ) :
    (List.range width).foldr (fun i acc => n / 256 ^ i % 256 + 256 * acc) 0
      = n % 256 ^ width := by
  induction width generalizing n with
  | zero => simp [Nat.mod_one]
  | succ width ih =>
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
    have hshift : ∀ i ∈ List.range width,
        n / 256 ^ (i + 1) % 256 = n / 256 / 256 ^ i % 256 := by
      intro i _
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [foldr_digits_congr _ _ _ hshift, ih, pow_zero, Nat.div_one, pow_succ', Nat.mod_mul]

/-- **A length reads back.** `readU64` reads a number below `2 ^ 64` from where `putU64`
wrote it, whatever is before and after. -/
theorem readU64_putU64 (before after : ByteArray) {n : ℕ} (hn : n < 2 ^ 64) :
    readU64 (before ++ (putU64 .empty n ++ after)) before.size = some n := by
  unfold readU64
  rw [ite_eq_left (by
    simp only [ByteArray.size_append, putU64, size_putLE, ByteArray.size_empty]; omega)]
  have hdigit : ∀ i ∈ List.range 8,
      (before ++ (putU64 .empty n ++ after))[before.size + i]!.toNat = n / 256 ^ i % 256 := by
    intro i hi
    rw [List.mem_range] at hi
    rw [getElem!_append_right,
      getElem!_append_left (by simp only [putU64, size_putLE, ByteArray.size_empty]; omega),
      putU64, ← Relation.leBytes, Relation.getElem!_leBytes _ _ _ hi, UInt8.toNat_ofNat',
      Nat.mod_mod_of_dvd _ (by decide)]
  rw [foldr_digits_congr _ _ _ hdigit, foldr_range_digits,
    Nat.mod_eq_of_lt (lt_of_lt_of_eq hn (by decide))]

/-! ## The key file -/

/-- **A key file's bytes**, as `export_key` writes them (`fingerprint/key.rs:51-57`): the magic,
then each of the key digest's input and the circuit digest's input behind its length in 8
bytes, least significant first. -/
def KeyFile.write (file : KeyFile) : ByteArray :=
  keyFileMagic ++ putU64 .empty file.keyInput.size ++ file.keyInput
    ++ putU64 .empty file.circuitInput.size ++ file.circuitInput

/-- **A key file reads back.** `KeyFile.parse` reads the key file that `KeyFile.write` writes of
two inputs shorter than `2 ^ 64` bytes. -/
theorem KeyFile.parse_write (file : KeyFile) (hkey : file.keyInput.size < 2 ^ 64)
    (hcircuit : file.circuitInput.size < 2 ^ 64) : KeyFile.parse file.write = some file := by
  obtain ⟨keyInput, circuitInput⟩ := file
  have h8 : ∀ n, (putU64 .empty n).size = 8 := fun n => by
    rw [putU64, size_putLE, ByteArray.size_empty]
  have hbytes : KeyFile.write ⟨keyInput, circuitInput⟩
      = keyFileMagic ++ (putU64 .empty keyInput.size
        ++ (keyInput ++ (putU64 .empty circuitInput.size ++ circuitInput))) := by
    simp only [KeyFile.write, ByteArray.append_assoc]
  have hbytes' : KeyFile.write ⟨keyInput, circuitInput⟩
      = (keyFileMagic ++ (putU64 .empty keyInput.size ++ keyInput))
        ++ (putU64 .empty circuitInput.size ++ circuitInput) := by
    simp only [KeyFile.write, ByteArray.append_assoc]
  have hleft : (keyFileMagic ++ (putU64 .empty keyInput.size ++ keyInput)).size
      = keyFileMagic.size + 8 + keyInput.size := by
    rw [ByteArray.size_append, ByteArray.size_append, h8]
    omega
  have hmagic : (KeyFile.write ⟨keyInput, circuitInput⟩).extract 0 keyFileMagic.size
      = keyFileMagic := by
    rw [hbytes]
    exact ByteArray.extract_append_eq_left rfl
  have hkeyLength : readU64 (KeyFile.write ⟨keyInput, circuitInput⟩) keyFileMagic.size
      = some keyInput.size := by
    rw [hbytes]
    exact readU64_putU64 _ _ hkey
  have hcircuitLength : readU64 (KeyFile.write ⟨keyInput, circuitInput⟩)
      (keyFileMagic.size + 8 + keyInput.size) = some circuitInput.size := by
    rw [hbytes', ← hleft]
    exact readU64_putU64 _ _ hcircuit
  have hsize : (KeyFile.write ⟨keyInput, circuitInput⟩).size
      = keyFileMagic.size + 8 + keyInput.size + 8 + circuitInput.size := by
    rw [hbytes', ByteArray.size_append, hleft, ByteArray.size_append, h8]
    omega
  have hkeyInput : (KeyFile.write ⟨keyInput, circuitInput⟩).extract (keyFileMagic.size + 8)
      (keyFileMagic.size + 8 + keyInput.size) = keyInput := by
    have : KeyFile.write ⟨keyInput, circuitInput⟩
        = (keyFileMagic ++ putU64 .empty keyInput.size)
          ++ (keyInput ++ (putU64 .empty circuitInput.size ++ circuitInput)) := by
      simp only [KeyFile.write, ByteArray.append_assoc]
    have hs : (keyFileMagic ++ putU64 .empty keyInput.size).size = keyFileMagic.size + 8 := by
      rw [ByteArray.size_append, h8]
    rw [this, ← hs]
    exact extract_append_middle _ _ _
  have hcircuitInput : (KeyFile.write ⟨keyInput, circuitInput⟩).extract
      (keyFileMagic.size + 8 + keyInput.size + 8)
      (keyFileMagic.size + 8 + keyInput.size + 8 + circuitInput.size) = circuitInput := by
    have : KeyFile.write ⟨keyInput, circuitInput⟩
        = (keyFileMagic ++ (putU64 .empty keyInput.size ++ keyInput)
          ++ putU64 .empty circuitInput.size) ++ (circuitInput ++ ByteArray.empty) := by
      simp only [KeyFile.write, ByteArray.append_assoc, ByteArray.append_empty]
    have hs : (keyFileMagic ++ (putU64 .empty keyInput.size ++ keyInput)
        ++ putU64 .empty circuitInput.size).size = keyFileMagic.size + 8 + keyInput.size + 8 := by
      rw [ByteArray.size_append, hleft, h8]
    rw [this, ← hs]
    exact extract_append_middle _ _ _
  simp only [KeyFile.parse, hmagic, hkeyLength, hcircuitLength, hsize, hkeyInput,
    hcircuitInput, beq_self_eq_true, guard_true, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some]
  have hbeq : (keyFileMagic == keyFileMagic) = true := by decide
  simp [hbeq, guard]

/-! ## The key digest's input -/

/-- **What the key digest hashes**, as `HinokiKey::key_input` writes it (`proof/mod.rs:125-131`):
the length of the domain in 8 bytes, least significant first, the domain, the circuit digest,
the base-two logarithms of the numbers of rows and of bits of the witness grid in one byte each
(`as u8`, which keeps the low 8 bits), and the frame of the opening parameters. -/
def keyInputBytes (key : Key) : ByteArray :=
  putU64 .empty key.domain.length ++ key.domain.toByteArray ++ key.circuitDigest.toList.toByteArray
    ++ [UInt8.ofNat key.logRows, UInt8.ofNat key.logBits].toByteArray
    ++ key.frame.toList.toByteArray

/-- The key digest's input that `KeyInput.parse` should read of a key's: its parts, as bytes. -/
def KeyInput.ofKey (key : Key) : KeyInput where
  domain := key.domain.toByteArray
  circuitDigest := key.circuitDigest.toList.toByteArray
  logRows := key.logRows
  logBits := key.logBits
  frame := key.frame.toList.toByteArray

/-- **The key digest's input reads back.** `KeyInput.parse` reads the parts of a key from the
bytes that `keyInputBytes` writes, for a domain shorter than `2 ^ 64` bytes and two logarithms
below 256. -/
theorem KeyInput.parse_keyInputBytes (key : Key) (hdomain : key.domain.length < 2 ^ 64)
    (hrows : key.logRows < 256) (hbits : key.logBits < 256) :
    KeyInput.parse (keyInputBytes key) = some (KeyInput.ofKey key) := by
  have h8 : (putU64 .empty key.domain.length).size = 8 := by
    rw [putU64, size_putLE, ByteArray.size_empty]
  have hdomainSize : key.domain.toByteArray.size = key.domain.length := List.size_toByteArray
  have hdigestSize : key.circuitDigest.toList.toByteArray.size = 32 := by
    rw [List.size_toByteArray, Vector.length_toList]
  have hlogsSize : [UInt8.ofNat key.logRows, UInt8.ofNat key.logBits].toByteArray.size = 2 := by
    rw [List.size_toByteArray]; rfl
  have hframeSize : key.frame.toList.toByteArray.size = 6 := by
    rw [List.size_toByteArray, Vector.length_toList]
  have hlength : readU64 (keyInputBytes key) 0 = some key.domain.length := by
    have h := readU64_putU64 ByteArray.empty (key.domain.toByteArray
      ++ key.circuitDigest.toList.toByteArray
      ++ [UInt8.ofNat key.logRows, UInt8.ofNat key.logBits].toByteArray
      ++ key.frame.toList.toByteArray) hdomain
    rw [ByteArray.empty_append, ByteArray.size_empty] at h
    rw [← h, keyInputBytes]
    simp only [ByteArray.append_assoc]
  have hsize : 8 + key.domain.length + 32 + 2 + 6 = (keyInputBytes key).size := by
    simp only [keyInputBytes, ByteArray.size_append, h8, hdomainSize, hdigestSize, hlogsSize,
      hframeSize]
  have hdomainBytes : (keyInputBytes key).extract 8 (8 + key.domain.length)
      = key.domain.toByteArray := by
    have h := extract_append_middle (putU64 .empty key.domain.length) key.domain.toByteArray
      (key.circuitDigest.toList.toByteArray
        ++ [UInt8.ofNat key.logRows, UInt8.ofNat key.logBits].toByteArray
        ++ key.frame.toList.toByteArray)
    rw [h8, hdomainSize] at h
    rw [← h, keyInputBytes]
    simp only [ByteArray.append_assoc]
  have hdigestBytes : (keyInputBytes key).extract (8 + key.domain.length)
      (8 + key.domain.length + 32) = key.circuitDigest.toList.toByteArray := by
    have h := extract_append_middle (putU64 .empty key.domain.length ++ key.domain.toByteArray)
      key.circuitDigest.toList.toByteArray
      ([UInt8.ofNat key.logRows, UInt8.ofNat key.logBits].toByteArray
        ++ key.frame.toList.toByteArray)
    rw [ByteArray.size_append, h8, hdomainSize, hdigestSize] at h
    rw [← h, keyInputBytes]
    simp only [ByteArray.append_assoc]
  have hfront : (putU64 .empty key.domain.length ++ key.domain.toByteArray
      ++ key.circuitDigest.toList.toByteArray).size = 8 + key.domain.length + 32 := by
    simp only [ByteArray.size_append, h8, hdomainSize, hdigestSize]
  have hsplit : keyInputBytes key = (putU64 .empty key.domain.length ++ key.domain.toByteArray
      ++ key.circuitDigest.toList.toByteArray)
      ++ ([UInt8.ofNat key.logRows, UInt8.ofNat key.logBits].toByteArray
        ++ key.frame.toList.toByteArray) := by
    simp only [keyInputBytes, ByteArray.append_assoc]
  have hlog : ∀ i (hi : i < 2), (keyInputBytes key)[8 + key.domain.length + 32 + i]!
      = [UInt8.ofNat key.logRows, UInt8.ofNat key.logBits].toByteArray[i]'(by
        rw [hlogsSize]; exact hi) := by
    intro i hi
    rw [hsplit, ← hfront, getElem!_append_right, getElem!_append_left (by rw [hlogsSize]; exact hi),
      getElem!_pos]
  have hrowsByte : (keyInputBytes key)[8 + key.domain.length + 32]!.toNat = key.logRows := by
    have h := hlog 0 (by decide)
    rw [Nat.add_zero] at h
    rw [h, List.getElem_toByteArray]
    simp only [List.getElem_cons_zero, UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt hrows
  have hbitsByte : (keyInputBytes key)[8 + key.domain.length + 33]!.toNat = key.logBits := by
    have h := hlog 1 (by decide)
    rw [h, List.getElem_toByteArray]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt hbits
  have hframeBytes : (keyInputBytes key).extract (8 + key.domain.length + 34)
      (keyInputBytes key).size = key.frame.toList.toByteArray := by
    have hstart : 8 + key.domain.length + 34 = (putU64 .empty key.domain.length
        ++ key.domain.toByteArray ++ key.circuitDigest.toList.toByteArray
        ++ [UInt8.ofNat key.logRows, UInt8.ofNat key.logBits].toByteArray).size := by
      simp only [ByteArray.size_append, h8, hdomainSize, hdigestSize, hlogsSize]
    rw [hstart]
    exact ByteArray.extract_append_eq_right rfl ByteArray.size_append
  have hguard : (8 + key.domain.length + 32 + 2 + 6 == (keyInputBytes key).size) = true := by
    rw [hsize]
    exact beq_self_eq_true _
  simp only [KeyInput.parse, hlength, hguard, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, hdomainBytes, hdigestBytes, hrowsByte, hbitsByte,
    hframeBytes]
  simp [guard, KeyInput.ofKey]

/-- **The key of the parts read back is the key.** `KeyInput.key?` of a key's parts, with the
key's compiled circuit, is the key. -/
theorem KeyInput.key?_ofKey (key : Key) : (KeyInput.ofKey key).key? key.relation = some key := by
  simp [KeyInput.key?, KeyInput.ofKey, toList_toByteArray]

/-! ## The whole key file -/

/-- What halo2 guarantees of a key that it exports, which the readers need: each clause is
given by a type of the Rust or by its key generation. The paths are under
`halo2_proofs/src/plonk/hinoki/`. -/
structure Exportable (key : Key) : Prop where
  /-- The domain is shorter than `2 ^ 63` bytes: it is a `&'static [u8]` (`proof/mod.rs:65`),
  and a slice of Rust has at most `isize::MAX` bytes. -/
  domain_lt : key.domain.length < 2 ^ 63
  /-- The base-two logarithm of the rows is below 256: it is `Shape::log_rows`
  (`pcs/mod.rs:52-54`), the field `rows_log`, which only `Shape::new` sets (`:36-49`), and that
  refuses `rows_log + columns_log > MAX_WITNESS_LOG = 25` (`:31`, `:45`). -/
  logRows_lt : key.logRows < 256
  /-- The base-two logarithm of the bits is below 256: it is `Shape::log_bits`, which is
  `rows_log + columns_log` (`pcs/mod.rs:56-58`), at most 25 by `Shape::new` (`:45`). -/
  logBits_lt : key.logBits < 256
  /-- The bytes of the compiled circuit are fewer than `2 ^ 63`: `export_key` writes them into
  a `Vec<u8>` (`fingerprint/key.rs:44-45`), which holds at most `isize::MAX` bytes. -/
  circuit_lt : key.relation.encode.size < 2 ^ 63

/-- The key file of a key, as `export_key` collects it (`fingerprint/key.rs:37-45`): the key
digest's input that `key_input` writes, and the compiled circuit that `relation_input` writes. -/
def KeyFile.ofKey (key : Key) : KeyFile := ⟨keyInputBytes key, key.relation.encode⟩

/-- **The bytes of a key's file**, as `HinokiKey::export_key` writes them
(`fingerprint/key.rs:36-58`). halo2 asserts before it writes that each input hashes to the
key's digest, which this does not check: it says which keys have a file, and not what the file
is. -/
def exportKey (key : Key) : ByteArray := (KeyFile.ofKey key).write

/-- **Reading a key's file gives the key back.** `KeyFile.parse` reads the file that
`exportKey` writes of a key that halo2 can export, and `KeyFile.key` gives the key, if its
compiled circuit has what `Relation.parse` checks and its numbers fit in their bytes. -/
theorem key_of_exportKey {key : Key} (hkey : Exportable key) (hcompiled : key.relation.Compiled)
    (hfits : key.relation.Fits) :
    ∃ file, KeyFile.parse (exportKey key) = some file ∧ file.key = .ok key := by
  refine ⟨KeyFile.ofKey key, KeyFile.parse_write _ ?_ ?_, ?_⟩
  · have h8 : (putU64 .empty key.domain.length).size = 8 := by
      rw [putU64, size_putLE, ByteArray.size_empty]
    simp only [KeyFile.ofKey, keyInputBytes, ByteArray.size_append, h8, List.size_toByteArray,
      Vector.length_toList, List.length_cons, List.length_nil]
    have := hkey.domain_lt
    omega
  · have := hkey.circuit_lt
    simp only [KeyFile.ofKey]
    omega
  · have hinput := KeyInput.parse_keyInputBytes key (by have := hkey.domain_lt; omega)
      hkey.logRows_lt hkey.logBits_lt
    simp only [KeyFile.key, KeyFile.ofKey, hinput, Relation.parse_encode hcompiled hfits]
    show (match (KeyInput.ofKey key).key? key.relation with
      | some key => pure key
      | _ => throw "the circuit digest or the frame does not have its length") = Except.ok key
    rw [KeyInput.key?_ofKey]
    rfl

/-- **Reading a key's file gives the key back, for a key whose binary circuit halo2 wrote**: the
count of its binary section is then a theorem (`Relation.WrittenCompiled.compiled`). -/
theorem key_of_exportKey_of_written {key : Key} (hkey : Exportable key)
    (hwritten : key.relation.WrittenCompiled) (hfits : key.relation.Fits) :
    ∃ file, KeyFile.parse (exportKey key) = some file ∧ file.key = .ok key :=
  key_of_exportKey hkey hwritten.compiled hfits

end PQZcash.Hinoki.Capture
