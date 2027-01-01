module

public import PQZcash.Hinoki.Beep.Policy
public import PQZcash.Hinoki.Relation.Bytes
public import PQZcash.Hinoki.Verifier
meta import PQZcash.Hinoki.Beep.Policy

@[expose] public section

/-!
# The key

A Hinoki key, as a verifier holds one. `Key` is what the key's two digests hash: the transcript
domain, the witness grid and the frame of the opening parameters, with the compiled circuit in
the place of its digest's input. A key file holds exactly that
(`PQZcash/Hinoki/Capture/Key.lean`).

halo2's `HinokiKey` also holds the layouts that key generation derives. Here they are functions
of the key, which follow `HinokiKey::from_relation` in
`halo2_proofs/src/plonk/hinoki/proof/keygen.rs`:

* `Key.bitz?` is the layout of the BitZ reduction, and `Key.masks?` what the committed message
  holds after the witness (`PQZcash/Hinoki/Layout.lean`);
* `Key.policy?` is the policy of the opening (`PQZcash/Hinoki/Beep/Policy.lean`);
* `Key.proofShape?` is what the key fixes of the layout of a proof, and `Key.decodeProof?`
  decodes a proof for the key, as `from_bytes` does (`PQZcash/Hinoki/Proof.lean`).

## The verifier, to its first proof of work

`Key.start` is the first two stages of `verify_inner` in
`halo2_proofs/src/plonk/hinoki/proof/verifier.rs`: the public inputs are checked against what the
key declares (`Relation.acceptsInstance`), and then the circuit transcript absorbs its header and
the first proof of work is checked (`Verifier.start`). `Key.startOfBytes` decodes the proof for
the key first. `Key.statement_eq_of_start_eq` is the binding of `PQZcash/Hinoki/Verifier.lean`
for keys: a transcript that an accepted start leaves determines the statement and the
commitment. The stage after these two is in `PQZcash/Hinoki/Pallas.lean`.
`PQZcash/Hinoki/Fixtures/KeyCheck.lean` runs `Key.startOfBytes` for the Recovery key on every
recorded proof, and compares it with the run (`Capture.keyStartAgreesWith`).

## A key that key generation does not build

Key generation takes an opening profile, which a key does not carry whole. It carries the rows of
the grid and the frame, and those give the profile's part in the layouts back: the grid is the one
that the layout of the BitZ reduction widens to from the key's rows, and the policy is read from
the frame. Each of the functions here gives `none` for a key whose grid or whose frame is not what
key generation derives, or that key generation refuses. So a key with a shape is one whose
layouts are those of halo2's key.

## The circuit digest

A key holds the circuit digest and the compiled circuit, and the transcripts absorb the digest
only. `Key.bindsCircuit` says that the digest is the hash of the compiled circuit's bytes
(`Relation.digest`). It is computed, by hashing the whole circuit, and nothing proves it of a
key: the key check computes it for the Recovery key. For keys that have it,
`Key.digest_eq_of_start_eq` extends the binding of the start to the compiled circuit, up to a
collision of BLAKE3.

## What is checked

`§ The Recovery key` computes the shape of a key with the numbers of the Recovery key when this
file is built. `PQZcash/Hinoki/Fixtures/KeyCheck.lean` computes it from the Recovery key itself,
and decodes every recorded proof for it.
-/

namespace PQZcash.Hinoki

open CompElliptic.Fields.Pasta PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-- A Hinoki key (`HinokiKey`): what the key digest hashes, with the compiled circuit in the
place of the circuit digest's input. -/
structure Key where
  /-- The key's application domain. -/
  domain : List UInt8
  /-- The digest of the compiled circuit. -/
  circuitDigest : Digest
  /-- The base-two logarithm of the number of rows of the witness grid. -/
  logRows : ℕ
  /-- The base-two logarithm of the number of bits of the witness grid. -/
  logBits : ℕ
  /-- The frame of the opening parameters. -/
  frame : Vector UInt8 6
  /-- The compiled circuit. -/
  relation : Relation

namespace Key

/-- What the circuit transcript takes from the key. -/
def header (key : Key) : Verifier.KeyHeader where
  domain := key.domain
  circuitDigest := key.circuitDigest
  logRows := key.logRows
  frame := key.frame

/-- The grid that key generation starts from (`witness_shape`), with the key's rows: columns for
`2 ^ 20` bits at least, and for the witness bits. It is `none` if the rows alone are more, or if
key generation does not take the grid. -/
def firstGrid? (key : Key) : Option Grid :=
  let log := max (arity key.relation.bits) 20
  let grid : Grid := { logRows := key.logRows, logColumns := log - key.logRows }
  if key.logRows ≤ log ∧ grid.valid then some grid else none

/-- **The layout of the BitZ reduction of the key** (`Layout::with_opening`). It is `none` if a
slot does not split into limbs, if the reduction has no layout from the first grid, or if the
grid that the layout widens to is not the key's. -/
def bitz? (key : Key) : Option BitzLayout :=
  let r := key.relation
  if r.slotsSplit then
    (key.firstGrid?.bind fun grid =>
      BitzLayout.new? grid r.bits r.pallasLayout r.columnBits r.arithmeticBits).filter
        (·.grid.logBits = key.logBits)
  else none

/-- The layout of the BitZ reduction for a key is on the key's grid. -/
theorem logBits_of_bitz? {key : Key} {layout : BitzLayout} (h : key.bitz? = some layout) :
    layout.grid.logBits = key.logBits := by
  unfold Key.bitz? at h
  dsimp only at h
  split at h
  · simpa using (Option.filter_eq_some_iff.mp h).2
  · exact absurd h (by simp)

/-- What the committed message of the key holds after the witness (`BinaryMasks::new`). -/
def masks? (key : Key) : Option BinaryMasks :=
  key.bitz?.map fun layout => BinaryMasks.ofLayout layout key.relation.binaryArity

/-- The number of words that hold the witness and its masks (`data_words`). -/
def dataWords? (key : Key) : Option ℕ := key.masks?.map (·.committedWords)

/-- **The policy of the opening of the key** (`opening_policy`), read from the key's frame. It is
`none` if key generation writes another frame for these parameters, or refuses them. -/
def policy? (key : Key) : Option Beep.Policy :=
  key.bitz?.bind fun layout =>
    Beep.Policy.ofFrame? layout.grid.logWords
      (BinaryMasks.ofLayout layout key.relation.binaryArity).committedWords key.frame

/-- **What the key fixes of the layout of a proof**: the rounds of the bit sumcheck, the lengths
of the Pallas stream and of the BitZ reduction stream, and the lengths of the opening stream that
it takes (what `from_bytes` reads of a key in
`halo2_proofs/src/plonk/hinoki/proof/proof_encoding.rs`). -/
def proofShape? (key : Key) : Option ProofShape :=
  key.bitz?.bind fun layout =>
    let masks := BinaryMasks.ofLayout layout key.relation.binaryArity
    let lengths := masks.proofLengths layout key.relation.binaryGates key.relation.compactWork
    (Beep.Policy.ofFrame? layout.grid.logWords masks.committedWords key.frame).map fun policy =>
      { rounds := key.logBits
        pallas := key.relation.pallasLayout.proofLength
        reduction := lengths.reduction
        opening := policy.openingLengths lengths.openingPrefix }

/-- **Decode a proof for the key** (`from_bytes`): at the shape that the key fixes. -/
def decodeProof? (key : Key) (bytes : List UInt8) : Option Proof :=
  key.proofShape?.bind fun shape => Proof.decode? shape bytes

/-- **The bytes that decode for a key** are the encodings of the proofs that have the key's shape
and whose streams fit their lengths. -/
theorem decodeProof?_eq_some_iff {key : Key} {bytes : List UInt8} {p : Proof} :
    key.decodeProof? bytes = some p
      ↔ ∃ shape, key.proofShape? = some shape
        ∧ bytes = p.encode ∧ p.HasShape shape ∧ p.Encodable := by
  simp only [decodeProof?, Option.bind_eq_some_iff, Proof.decode?_eq_some_iff]

/-! ## The circuit digest -/

/-- **Whether the key's circuit digest is the digest of its compiled circuit**
(`Relation.digest`). The transcripts absorb the digest and not the circuit, so this is what ties
a transcript to the circuit that the verifier checks. Computing it hashes the whole compiled
circuit. -/
def bindsCircuit (key : Key) : Bool := key.circuitDigest == key.relation.digest

/-! ## The verifier, to its first proof of work -/

/-- **The first two stages of the verifier, for a key** (`verify_inner`, to `check_work`). The
public inputs are checked against what the key declares. Then the circuit transcript absorbs its
header, and the first proof of work is checked on the proof's nonce. The result is the transcript
that the next stage goes on from, or `none` if the key does not take the public inputs or the
proof of work is refused. -/
def start (key : Key) (publicInputs : List (List PallasBaseField)) (proof : Proof) :
    Blake3Comp (Option Transcript) :=
  if key.relation.acceptsInstance publicInputs then Verifier.start key.header publicInputs proof
  else Pure.pure none

/-- **What an accepted start for a key means**: the key takes the public inputs, and the start of
the verifier accepts on the key's header. -/
theorem of_start {O : blake3.Tables} {key : Key} {publicInputs : List (List PallasBaseField)}
    {proof : Proof} {t : Transcript} (h : (key.start publicInputs proof).runTables O = some t) :
    key.relation.acceptsInstance publicInputs = true
      ∧ (Verifier.start key.header publicInputs proof).runTables O = some t := by
  unfold start at h
  split at h
  · rename_i haccepts
    exact ⟨haccepts, h⟩
  · exact absurd h (by simp)

/-- **The verifier to its first proof of work, on the bytes of a proof**: the proof is decoded
for the key (`from_bytes`), and then the first two stages run. The result is the decoded proof
with the transcript, or `none` if the bytes do not decode or a stage refuses. -/
def startOfBytes (key : Key) (publicInputs : List (List PallasBaseField)) (bytes : List UInt8) :
    Blake3Comp (Option (Proof × Transcript)) :=
  match key.decodeProof? bytes with
  | some proof =>
    key.start publicInputs proof >>= fun transcript => Pure.pure (transcript.map (proof, ·))
  | none => Pure.pure none

/-- What `startOfBytes` computes, against fixed oracles: the decoding for the key, the key's check
of the public inputs, and the start of the verifier on the key's header. -/
theorem runTables_startOfBytes (O : blake3.Tables) (key : Key)
    (publicInputs : List (List PallasBaseField)) (bytes : List UInt8) :
    (key.startOfBytes publicInputs bytes).runTables O
      = (key.decodeProof? bytes).bind fun proof =>
        if key.relation.acceptsInstance publicInputs then
          ((Verifier.start key.header publicInputs proof).runTables O).map (proof, ·)
        else none := by
  unfold startOfBytes
  cases key.decodeProof? bytes with
  | none => rfl
  | some proof =>
    rw [Option.bind_some]
    show ((key.start publicInputs proof >>= fun transcript =>
      Pure.pure (transcript.map (proof, ·))) : Blake3Comp _).runTables O = _
    rw [runTables_bind, runTables_pure, start]
    split <;> rfl

/-- **What an accepted run on bytes means**: the bytes decode for the key to the proof, the key
takes the public inputs, and the start of the verifier accepts. -/
theorem of_startOfBytes {O : blake3.Tables} {key : Key}
    {publicInputs : List (List PallasBaseField)} {bytes : List UInt8} {proof : Proof}
    {t : Transcript} (h : (key.startOfBytes publicInputs bytes).runTables O = some (proof, t)) :
    key.decodeProof? bytes = some proof ∧ key.relation.acceptsInstance publicInputs = true
      ∧ (Verifier.start key.header publicInputs proof).runTables O = some t := by
  unfold startOfBytes at h
  split at h
  · rename_i decoded hdecoded
    rw [runTables_bind, runTables_pure, Option.map_eq_some_iff] at h
    obtain ⟨transcript, hstart, hpair⟩ := h
    rw [Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    exact ⟨hdecoded, of_start hstart⟩
  · exact absurd h (by simp)

/-- **Binding, for keys.** Two accepted starts that leave the same transcript are of the same
domain, circuit digest, rows and frame, the same public inputs, and the same commitment and nonce
(`Verifier.statement_eq_of_start_eq`). The number of rows is absorbed in 8 bytes, so it is
determined modulo `2 ^ 64`. -/
theorem statement_eq_of_start_eq {O : blake3.Tables} {key key' : Key}
    {publicInputs publicInputs' : List (List PallasBaseField)} {proof proof' : Proof}
    {t : Transcript} (h : (key.start publicInputs proof).runTables O = some t)
    (h' : (key'.start publicInputs' proof').runTables O = some t) :
    key.domain = key'.domain ∧ key.circuitDigest = key'.circuitDigest
      ∧ key.logRows % 2 ^ 64 = key'.logRows % 2 ^ 64 ∧ key.frame = key'.frame
      ∧ publicInputs = publicInputs' ∧ proof.root = proof'.root
      ∧ proof.mixerSeed = proof'.mixerSeed ∧ proof.bindingValues = proof'.bindingValues
      ∧ proof.nonce = proof'.nonce :=
  Verifier.statement_eq_of_start_eq (of_start h).2 (of_start h').2

/-- **Binding to the compiled circuit.** Two accepted starts that leave the same transcript, for
keys whose circuit digests are the digests of their compiled circuits, are for compiled circuits
with the same digest: with the same bytes, or with two strings of bytes that BLAKE3 hashes to
the same digest. -/
theorem digest_eq_of_start_eq {O : blake3.Tables} {key key' : Key}
    {publicInputs publicInputs' : List (List PallasBaseField)} {proof proof' : Proof}
    {t : Transcript} (hkey : key.bindsCircuit = true) (hkey' : key'.bindsCircuit = true)
    (h : (key.start publicInputs proof).runTables O = some t)
    (h' : (key'.start publicInputs' proof').runTables O = some t) :
    key.relation.digest = key'.relation.digest := by
  rw [bindsCircuit, beq_iff_eq] at hkey hkey'
  rw [← hkey, ← hkey']
  exact (statement_eq_of_start_eq h h').2.1

/-! ## The Recovery key

A key with the grid and the frame of the Recovery key, and with the numbers of its compiled
circuit that the layouts depend on (`testRecovery` in `PQZcash/Hinoki/Layout.lean`). `#guard`
evaluates what reads the key when the file is built, and the kernel checks the lengths of the
opening stream from the policy's few numbers. These are tests of an implementation's numbers. -/

/-- A key with the grid, the frame and the numbers of the Recovery key. -/
def testRecoveryKey : Key where
  domain := []
  circuitDigest := Vector.replicate 32 0
  logRows := 16
  logBits := 22
  frame := #v[0xcf, 18, 4, 0x76, 3, 0x38]
  relation := testRecovery

-- The witness and its masks take 30,231 words, which the Rust exporter writes in the key of
-- every capture.
#guard testRecoveryKey.dataWords? = some 30231

-- The policy is the one that the frame spells, over a message of `2 ^ 15` words.
#guard testRecoveryKey.policy?
  = Beep.Policy.new? 15 6 8 18 3 30231 (some { first := 14, second := 10 })

-- The shape of a proof: 22 rounds, a Pallas stream of 4,264 bytes, a BitZ reduction stream of
-- 11,306, and an opening stream of 21,904 bytes and from 92 to 811 hashes. A recorded proof has
-- these two lengths, and an opening stream of 45,040 bytes, which is 723 hashes.
#guard testRecoveryKey.proofShape? = some {
  rounds := 22
  pallas := 4264
  reduction := 11306
  opening := { fixed := 21904, minHashes := 92, maxHashes := 811 } }
#guard (testRecoveryKey.proofShape?.map (·.opening.takes 45040)) = some true

/-- The lengths of the opening stream, from the frame, the 30,231 words and the 3,584 bytes before
BEEP's part, which are what the layouts of `PQZcash/Hinoki/Layout.lean` give. -/
example :
    (Beep.Policy.ofFrame? 15 30231 #v[0xcf, 18, 4, 0x76, 3, 0x38]).map (·.openingLengths 3584)
      = some { fixed := 21904, minHashes := 92, maxHashes := 811 } := by
  decide +kernel

-- With a grid of `2 ^ 23` bits, the key has no shape: key generation gives this circuit `2 ^ 22`.
#guard ({ testRecoveryKey with logBits := 23 } : Key).proofShape?.isNone

-- With a frame for a message of `2 ^ 16` words, it has none either.
#guard ({ testRecoveryKey with frame := #v[0xd0, 18, 4, 0x76, 3, 0x38] } : Key).proofShape?.isNone

end Key

end PQZcash.Hinoki
