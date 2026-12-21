import PQZcash.Hinoki.Capture

/-!
# The key file

A Hinoki key holds the compiled circuit, which is far too large for a fixture: 292 MB for the
Recovery circuit. A fixture carries the key's two digests, and the key file, which halo2's
`HinokiKey::export_key` writes and nothing commits, carries what they hash:

```text
"hinoki key v1\n"
the length of the key digest's input, in 8 bytes, least significant first, then that input
the length of the circuit digest's input, in 8 bytes, least significant first, then that input
```

The key digest's input is the length of the transcript domain in 8 bytes, the domain, the circuit
digest, the base-two logarithms of the numbers of rows and of bits of the witness grid in one byte
each, and the 6-byte frame of the opening parameters. The circuit digest's input is the compiled
circuit, which starts with eight numbers of 8 bytes each: `CircuitHeader`.

This file reads a key file and compares it with a capture's key. It does not hash.
`KeyCapture.digestIsBlake3` (`PQZcash/Hinoki/Capture/Blake3.lean`) says that a capture's key
digest is the hash of the key that the capture records, which is the key digest's input, and each
fixture proves it. Nothing yet checks that the compiled circuit hashes to the circuit digest.

The specification, `writeups/PIOP.md` of halo2, gives neither this layout nor what the two digests
hash. So this file follows the Rust alone: `export_key` in
`halo2_proofs/src/plonk/hinoki/fingerprint/key.rs`, `key_digest` in
`halo2_proofs/src/plonk/hinoki/proof/mod.rs`, and `relation_digest` in
`halo2_proofs/src/plonk/hinoki/proof/keygen.rs`.
-/

namespace PQZcash.Hinoki.Capture

/-- The first bytes of a key file. -/
def keyFileMagic : ByteArray := "hinoki key v1\n".toUTF8

/-- The number that 8 bytes spell from `start`, least significant first, if there are 8. -/
def readU64 (bytes : ByteArray) (start : ℕ) : Option ℕ :=
  if start + 8 ≤ bytes.size then
    some <| (List.range 8).foldr (fun i acc => bytes[start + i]!.toNat + 256 * acc) 0
  else none

/-- Bytes in lowercase hexadecimal, as a capture spells them. -/
def hexOf (bytes : ByteArray) : String :=
  let digit (n : ℕ) : Char := "0123456789abcdef".toList.getD n '0'
  String.ofList <| bytes.toList.flatMap fun b => [digit (b.toNat / 16), digit (b.toNat % 16)]

/-- A key file: what the key digest hashes, and what the circuit digest hashes. -/
structure KeyFile where
  /-- What the key digest hashes. -/
  keyInput : ByteArray
  /-- What the circuit digest hashes: the compiled circuit. -/
  circuitInput : ByteArray

/-- Read a key file: the magic, then the two inputs behind their lengths, and nothing after. -/
def KeyFile.parse (bytes : ByteArray) : Option KeyFile := do
  let magic := keyFileMagic.size
  guard (bytes.extract 0 magic == keyFileMagic)
  let keyLength ← readU64 bytes magic
  let keyStart := magic + 8
  let circuitLength ← readU64 bytes (keyStart + keyLength)
  let circuitStart := keyStart + keyLength + 8
  guard (circuitStart + circuitLength == bytes.size)
  return ⟨bytes.extract keyStart (keyStart + keyLength),
    bytes.extract circuitStart (circuitStart + circuitLength)⟩

/-- What the key digest hashes, read. -/
structure KeyInput where
  /-- The transcript domain. -/
  domain : ByteArray
  /-- The circuit digest, 32 bytes. -/
  circuitDigest : ByteArray
  /-- The base-two logarithm of the number of rows of the witness grid. -/
  logRows : ℕ
  /-- The base-two logarithm of the number of bits of the witness grid. -/
  logBits : ℕ
  /-- The frame of the opening parameters, 6 bytes. -/
  frame : ByteArray

/-- Read the key digest's input: the domain behind its length, the circuit digest, the two
logarithms of the grid, and the frame, with nothing after. -/
def KeyInput.parse (bytes : ByteArray) : Option KeyInput := do
  let domainLength ← readU64 bytes 0
  let digestStart := 8 + domainLength
  guard (digestStart + 32 + 2 + 6 == bytes.size)
  return {
    domain := bytes.extract 8 digestStart
    circuitDigest := bytes.extract digestStart (digestStart + 32)
    logRows := bytes[digestStart + 32]!.toNat
    logBits := bytes[digestStart + 33]!.toNat
    frame := bytes.extract (digestStart + 34) bytes.size }

/-- **The key file's key is a capture's key**: the domain, the circuit digest, the grid and the
frame are the ones that the capture records. The capture's numbers of words and its flag for
compact proofs of work come from the compiled circuit, which this file reads only the head of, so
they are not compared. -/
def KeyInput.agrees (k : KeyInput) (key : KeyCapture) : Bool :=
  hexOf k.domain == key.domain && hexOf k.circuitDigest == key.circuitDigest
    && k.logRows == key.logRows && k.logBits == key.logBits && hexOf k.frame == key.beepFrame

/-- The eight numbers that the compiled circuit starts with. -/
structure CircuitHeader where
  /-- The number of witness bits. -/
  bits : ℕ
  /-- The number of rows of the Halo 2 circuit. -/
  rows : ℕ
  /-- The number of advice cells. -/
  advice : ℕ
  /-- The number of slots: ranges of witness bits that hold a value. -/
  slots : ℕ
  /-- The number of linear equations over the slots. -/
  equations : ℕ
  /-- The number of products. -/
  products : ℕ
  /-- The number of public cells that the equations read. -/
  publicCells : ℕ
  /-- The number of instance columns. -/
  instanceColumns : ℕ

/-- Read the eight numbers that the compiled circuit starts with. -/
def CircuitHeader.parse (bytes : ByteArray) : Option CircuitHeader := do
  return {
    bits := ← readU64 bytes 0, rows := ← readU64 bytes 8, advice := ← readU64 bytes 16
    slots := ← readU64 bytes 24, equations := ← readU64 bytes 32
    products := ← readU64 bytes 40
    publicCells := ← readU64 bytes 48, instanceColumns := ← readU64 bytes 56 }

/-- **The compiled circuit fits the capture**: it has one instance column for each column of the
capture's public inputs, and its witness bits fit in the capture's grid. -/
def CircuitHeader.agrees (h : CircuitHeader) (c : Capture) : Bool :=
  h.instanceColumns == c.publicInputs.length && h.bits ≤ 2 ^ c.key.logBits

end PQZcash.Hinoki.Capture
