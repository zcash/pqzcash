module

public import PQZcash.Hinoki.Capture.Key
public import PQZcash.Hinoki.Soundness.KeyConditions
public import PQZcash.Hinoki.Soundness.KeyConditions.Parse
meta import PQZcash.Hinoki.Capture.Key

@[expose] public section

/-!
# What reading a key from its bytes gives

`Capture.KeyFile.key` reads a key from the two strings of bytes of a key file: what the key
digest hashes, and the compiled circuit (`PQZcash/Hinoki/Capture/Key.lean`). The verifier's
soundness theorems take three computations on a key as hypotheses: that its domain is shorter
than `2 ^ 64` bytes, that every index of its relation is in range, and the check of its three
conditions (`Key.soundnessConditions`). A key that is read has the first two, and two of the
three conditions.

| What the theorems take | For a key that is read |
| --- | --- |
| the domain is shorter than `2 ^ 64` bytes | `KeyFile.length_domain_of_key` |
| every index of the relation is in range | `KeyFile.inRange_of_key` |
| every product has a form | `KeyFile.soundnessConditions_eq_of_key` |
| each query's first equation is even | `KeyFile.soundnessConditions_eq_of_key` |
| the bit sumcheck counts every slot's bits | not given: `Key.slotsCounted` stays |

## Why

The length of the domain is read from 8 bytes, so it is below `2 ^ 64`. The compiled circuit
is one that `Relation.parse` returned (`KeyFile.parse_of_key`), and `Relation.parse` checks the
indices and refuses a product with fewer than two forms and a query on an odd equation
(`PQZcash/Hinoki/Soundness/KeyConditions/Parse.lean`). So `Key.soundnessConditions`, which is
the three conditions together, is `Key.slotsCounted` for a key that is read.

## What the bytes do not fix of a key that is not read

`Relation.encode` writes the first bit and the bytes of the binary circuit, and not the eight
numbers that the reader counts in the bytes. So two keys can have the same bytes and the same
digests, and differ in a count: in the number of bits of the arithmetic witness, which the
layout of the BitZ reduction is derived from. For a key that is read the counts are those of
the bytes (`KeyFile.binary_of_key`). So the theorems for a key that is read
(`Composition.verify_soundness_read_prob_le`,
`Composition.Recovery.verify_soundness_read_prob_le_of_check`) are about the layout that the
key's bytes give, and the theorems that they follow from are about the layout of a key's
counts, whatever its bytes.

## What is proved, and what is not

Proved: the first four rows of the table, that the compiled circuit of a key that is read
passed every check of `Relation.read` (`KeyFile.checked_of_key`), among them that its binary
section is what the reader counts in its bytes, and that the degree of the gate sumcheck of a
key that is read is the one that halo2 computes (`KeyFile.gateDegree_of_key`).

Not proved: `Key.slotsCounted` for a key that is read. It compares the slots with the layout
that the key derives, and no reader checks it: halo2's compiler places every slot among the
counted bits, and no line of it tests that. It is computed for a key, as
`PQZcash/Hinoki/Fixtures/KeyCheck.lean` computes it for the Recovery key. The readers refuse a
shape that a type of halo2, a test, or the one place that makes the shape rules out, and the
slots are placed in many places. For a key without the condition the two verifiers differ,
which `PQZcash/Hinoki/Soundness/KeyConditions/Checks.lean` describes, and the theorems are not
about such a key.
-/

namespace PQZcash.Hinoki.Capture

/-! ## The length of the domain -/

/-- Digits below 256, read least significant first, spell a number below `256 ^ n` for `n` of
them. -/
theorem foldr_digits_lt (digit : ℕ → ℕ) (hdigit : ∀ i, digit i < 256) (indices : List ℕ) :
    indices.foldr (fun i acc => digit i + 256 * acc) 0 < 256 ^ indices.length := by
  induction indices with
  | nil => simp
  | cons i indices ih =>
    rw [List.foldr_cons, List.length_cons, pow_succ]
    have := hdigit i
    omega

/-- A number that `readU64` reads is below `2 ^ 64`: it is spelled by 8 bytes. -/
theorem readU64_lt {bytes : ByteArray} {start n : ℕ} (h : readU64 bytes start = some n) :
    n < 2 ^ 64 := by
  unfold readU64 at h
  split at h
  · rw [Option.some.injEq] at h
    rw [← h]
    exact foldr_digits_lt (fun i => bytes[start + i]!.toNat) (fun i => UInt8.toNat_lt _) _
  · exact absurd h (by simp)

/-- The loop of `ByteArray.toList` from the byte `i` adds one entry for each byte that is
left. -/
theorem length_toList_loop (bytes : ByteArray) (i : ℕ) (entries : List UInt8) :
    (ByteArray.toList.loop bytes i entries).length = entries.length + (bytes.size - i) := by
  induction hleft : bytes.size - i generalizing i entries with
  | zero =>
    rw [ByteArray.toList.loop]
    split
    · omega
    · rw [List.length_reverse, Nat.add_zero]
  | succ left ih =>
    rw [ByteArray.toList.loop]
    split
    · rw [ih _ _ (by omega), List.length_cons]
      omega
    · omega

/-- The list of the bytes of a byte array is as long as the array. -/
theorem length_toList (bytes : ByteArray) : bytes.toList.length = bytes.size := by
  rw [ByteArray.toList, length_toList_loop, List.length_nil, Nat.zero_add, Nat.sub_zero]

/-- The domain that `KeyInput.parse` reads is shorter than `2 ^ 64` bytes: its length is read
from 8 bytes, and the domain is at most that many bytes of the input. -/
theorem KeyInput.size_domain_lt {bytes : ByteArray} {input : KeyInput}
    (h : KeyInput.parse bytes = some input) : input.domain.size < 2 ^ 64 := by
  unfold KeyInput.parse at h
  cases hlength : readU64 bytes 0 with
  | none =>
    rw [hlength] at h
    exact absurd h (by simp)
  | some domainLength =>
    rw [hlength] at h
    have hlt := readU64_lt hlength
    by_cases hsize : 8 + domainLength + 32 + 2 + 6 = bytes.size
    · have hinput : input.domain = bytes.extract 8 (8 + domainLength) := by
        simp [guard, hsize] at h
        rw [← h]
      rw [hinput, ByteArray.size_extract]
      omega
    · exact absurd h (by simp [guard, hsize])

/-! ## The key of a key file -/

/-- The key that `KeyInput.key?` returns has the compiled circuit that it was given, and the
bytes of the input's domain. -/
theorem KeyInput.of_key? {input : KeyInput} {relation : Relation} {key : Key}
    (h : input.key? relation = some key) :
    key.relation = relation ∧ key.domain = input.domain.toList := by
  unfold KeyInput.key? at h
  obtain ⟨circuitDigest, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨frame, -, h⟩ := Option.map_eq_some_iff.mp h
  rw [← h]
  exact ⟨rfl, rfl⟩

/-- What `KeyFile.key` did to return a key: the key digest's input parsed, `Relation.parse`
returned the key's compiled circuit from the bytes of the circuit, and the key's domain is the
one that was read. -/
theorem KeyFile.of_key {file : KeyFile} {key : Key} (h : file.key = .ok key) :
    ∃ input, KeyInput.parse file.keyInput = some input
      ∧ Relation.parse file.circuitInput = .ok key.relation
      ∧ key.domain = input.domain.toList := by
  unfold KeyFile.key at h
  cases hinput : KeyInput.parse file.keyInput with
  | none =>
    rw [hinput] at h
    exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw])
  | some input =>
    rw [hinput] at h
    cases hrelation : Relation.parse file.circuitInput with
    | error message =>
      rw [hrelation] at h
      exact absurd h (by simp [bind, Except.bind])
    | ok relation =>
      rw [hrelation] at h
      dsimp only [bind, Except.bind] at h
      cases hkey : input.key? relation with
      | none =>
        rw [hkey] at h
        exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw])
      | some read =>
        rw [hkey] at h
        have hread : read = key := by simpa [pure, Except.pure] using h
        obtain ⟨hrel, hdomain⟩ := KeyInput.of_key? hkey
        rw [hread] at hrel hdomain
        exact ⟨input, rfl, by rw [hrel], hdomain⟩

/-- The compiled circuit of a key that is read is one that `Relation.parse` returned, from the
bytes of the circuit in the key file. -/
theorem KeyFile.parse_of_key {file : KeyFile} {key : Key} (h : file.key = .ok key) :
    Relation.parse file.circuitInput = .ok key.relation := by
  obtain ⟨input, -, hrelation, -⟩ := KeyFile.of_key h
  exact hrelation

/-- The domain of a key that is read is shorter than `2 ^ 64` bytes. With that the transcript
of an accepted start is valid (`Verifier.valid_of_start`), which the ties of the challenges
use. -/
theorem KeyFile.length_domain_of_key {file : KeyFile} {key : Key} (h : file.key = .ok key) :
    key.header.domain.length < 2 ^ 64 := by
  obtain ⟨input, hinput, -, hdomain⟩ := KeyFile.of_key h
  show key.domain.length < 2 ^ 64
  rw [hdomain, length_toList]
  exact KeyInput.size_domain_lt hinput

/-- Every index of the relation of a key that is read is in range: `Relation.parse` checks
it. -/
theorem KeyFile.inRange_of_key {file : KeyFile} {key : Key} (h : file.key = .ok key) :
    key.relation.inRange = true :=
  Pallas.Lookup.inRange_of_parse (KeyFile.parse_of_key h)

/-- **For a key that is read, the check of the conditions is the check of the slots.** Of the
three conditions of `Key.soundnessConditions`, `Relation.parse` gives two: every product has a
form, and the first equation of each query is even. What is left is whether the bit sumcheck
counts every bit of every slot, which is about the key's layout and is computed. -/
theorem KeyFile.soundnessConditions_eq_of_key {file : KeyFile} {key : Key}
    (h : file.key = .ok key) : key.soundnessConditions = key.slotsCounted := by
  have hparse := KeyFile.parse_of_key h
  rw [Key.soundnessConditions,
    (Relation.productsHaveForms_iff _).mpr (Pallas.productsHaveForms_of_parse hparse),
    (Relation.evenEquations_iff _).mpr (Pallas.Lookup.evenEquations_of_parse hparse),
    Bool.true_and, Bool.true_and]

/-- The compiled circuit of a key that is read passed every check of `Relation.read`: it has
none of the shapes that halo2 cannot build, and its binary section is counted in its own
bytes. -/
theorem KeyFile.checked_of_key {file : KeyFile} {key : Key} (h : file.key = .ok key) :
    Relation.Checked key.relation :=
  Relation.of_read (Relation.read_of_parse (KeyFile.parse_of_key h))

/-- **The binary section of a key that is read is what the reader gives for the section's own
first bit and bytes.** So the key's bytes fix the section's eight counts, which
`Relation.encode` does not write. One of them is the number of bits of the arithmetic witness,
which the key's layout of the BitZ reduction is derived from (`Key.bitz?`). A key that is not
read can have other counts with the same bytes and the same digests. -/
theorem KeyFile.binary_of_key {file : KeyFile} {key : Key} (h : file.key = .ok key)
    {binary : Relation.BinarySection} (hbinary : key.relation.binary = some binary) :
    Relation.BinarySection.ofBytes binary.start binary.bytes = some binary :=
  Relation.binary_of_parse (KeyFile.parse_of_key h) hbinary

/-- The degree of the gate sumcheck of a key that is read is the one that halo2 computes from
the same groups (`Relation.halo2GateDegree`). -/
theorem KeyFile.gateDegree_of_key {file : KeyFile} {key : Key} (h : file.key = .ok key) :
    key.relation.gateDegree = key.relation.halo2GateDegree :=
  Relation.gateDegree_eq_of_parse (KeyFile.parse_of_key h)

/-! ## A small key file

A key file with the small circuit of `PQZcash/Hinoki/Relation/Bytes.lean` and a domain of four
bytes. `#guard` evaluates the reader on it when this file is built, so the hypothesis that a
key is read is one that a key file meets. These are tests and prove nothing. -/

/-- A key file: the domain `"test"`, a circuit digest of zeros, a grid of `2 ^ 16` rows and
`2 ^ 22` bits, the frame of the Recovery key, and the small circuit. -/
def testKeyFile : KeyFile where
  keyInput := Relation.putU64 ByteArray.empty 4 ++ "test".toUTF8
    ++ ByteArray.mk (Array.replicate 32 0) ++ ByteArray.mk #[16, 22]
    ++ ByteArray.mk #[0xcf, 18, 4, 0x76, 3, 0x38]
  circuitInput := Relation.testRelation.encode

-- The key file is read, to a key with the domain, the grid and the small circuit.
#guard (testKeyFile.key.toOption.map fun key =>
  (key.domain, key.logRows, key.logBits, key.relation == Relation.testRelation))
    = some ("test".toUTF8.toList, 16, 22, true)

-- With a product of one form in the circuit, or with a byte less of the domain, it is not.
#guard (KeyFile.key { testKeyFile with
  circuitInput := ({ Relation.testRelation with
    products := #[{ equation := 0, forms := [[]], coefficient := 5 }] } : Relation).encode
  }).toOption.isNone
#guard (KeyFile.key { testKeyFile with
  keyInput := testKeyFile.keyInput.extract 0 (testKeyFile.keyInput.size - 1) }).toOption.isNone

end PQZcash.Hinoki.Capture
