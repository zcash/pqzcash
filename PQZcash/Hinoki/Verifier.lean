module

public import CompElliptic.Fields.Pasta
public import PQZcash.Hinoki.Proof
public import PQZcash.Hinoki.Transcript
import all Init.Data.String.Defs

@[expose] public section

/-!
# The verifier

Hinoki's verifier as a function of the statement and of a decoded proof, in the model of
`PQZcash/Hinoki/`. It asks BLAKE3 through the oracles, so the statements about random oracles
apply to it, and `blake3Tables` runs it with BLAKE3 itself.

The Rust is `verify_inner` in `halo2_proofs/src/plonk/hinoki/proof/verifier.rs`, which runs seven
stages (`Capture.Stage`). The second is here: `Verifier.start`, the header of the circuit
transcript and its proof of work.

## The start

`writeups/PIOP.md`, "Witness commitment", lists what the circuit transcript absorbs first: the
key's domain, the digest of the relation, the number of rows, each column of public inputs behind
its length, the root, the opening frame, a tag, the mixer seed, the binding values, and a second
tag. `header` is that list. The verifier then checks a proof of work on the proof's nonce, and
refuses the proof if the check fails ("Pallas gates, lookups, and the bit sumcheck").

So every challenge of the circuit transcript comes after the statement and the commitment.
`history_of_start` gives the transcript that an accepted start leaves. `§ Binding` shows that
this transcript determines the statement, the commitment and the nonce
(`statement_eq_of_start_eq`), and that it is valid, so that `Transcript.sampleQuery_inj` applies
to a challenge that is sampled from it.

`§ A small run` runs the start in the kernel, on a small statement, and shows that each part of
the header changes its outcome.

## What is not here

The first stage refuses public inputs that the key does not take. It is
`Relation.acceptsInstance` (`PQZcash/Hinoki/Relation.lean`), which needs what the key's compiled
circuit declares of them. `start` does not call it: `KeyHeader` holds only the four values that
the transcript takes from the key, which `Key.header` gives (`PQZcash/Hinoki/Key.lean`). Before
both, the proof is decoded for the key, which is `Key.decodeProof?`. `Key.startOfBytes` is the
three together. The stages after the start are in files of their own, from
`PQZcash/Hinoki/Pallas.lean` on, and `book/src/formal-verification/verification-plan.md` says
which of them are written.
-/

namespace PQZcash.Hinoki

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields.Bytes PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Verifier

/-- What the circuit transcript takes from the key (`transcript` in
`halo2_proofs/src/plonk/hinoki/proof/mod.rs`). -/
structure KeyHeader where
  /-- The key's application domain. -/
  domain : List UInt8
  /-- The digest of the compiled relation. -/
  circuitDigest : Digest
  /-- The base-two logarithm of the number of rows of the witness grid. -/
  logRows : ℕ
  /-- The frame of the opening parameters. -/
  frame : Vector UInt8 6

/-- A public input as a message: the bytes of an element of the Pallas base field, which are its
least residue, least significant byte first (`to_repr`). There are 32 of them
(`length_cellBytes`). -/
def cellBytes (x : PallasBaseField) : List UInt8 := (ByteCodec.toBytes x).toList

/-- A public input is a message of 32 bytes. -/
theorem length_cellBytes (x : PallasBaseField) : (cellBytes x).length = 32 := by
  have h32 : bytesFor PALLAS_BASE_CARD = 32 := by decide
  rw [cellBytes, Vector.length_toList, ByteCodec.width_zmod, h32]

/-- The bytes of a public input that was read from bytes are those bytes: the codec of the Pallas
base field is canonical. -/
theorem cellBytes_of_ofBytesList? {bytes : List UInt8} {x : PallasBaseField}
    (h : ByteCodec.ofBytesList? bytes = some x) : cellBytes x = bytes :=
  canonical_zmod PALLAS_BASE_CARD bytes x h

/-- Two public inputs with the same bytes are the same. -/
theorem cellBytes_injective : Function.Injective cellBytes := fun _ _ h =>
  ByteCodec.toBytes_injective (Vector.toList_inj.mp h)

/-- The messages that the circuit transcript absorbs before its proof of work, in order
(`writeups/PIOP.md`, "Witness commitment"; `transcript` and `verify_inner` in
`halo2_proofs/src/plonk/hinoki/proof/`). A length and the number of rows are integers of 8
bytes. -/
def header (key : KeyHeader) (publicInputs : List (List PallasBaseField)) (proof : Proof) :
    List (List UInt8) :=
  [key.domain, key.circuitDigest.toList, encodeU64 key.logRows]
    ++ publicInputs.flatMap (fun column => encodeU64 column.length :: column.map cellBytes)
    ++ [proof.root.toList, key.frame.toList, "masked binary reduction v1".toUTF8.toList,
      proof.mixerSeed.toList, proof.bindingValues.toList,
      "Halo2 BitZ masked Akita bridge v1".toUTF8.toList]

/-- The circuit transcript when it has absorbed its header. -/
def circuitTranscript (key : KeyHeader) (publicInputs : List (List PallasBaseField))
    (proof : Proof) : Transcript :=
  (Transcript.new .circuitProof).absorbAll (header key publicInputs proof)

/-- **The start of the verifier.** The circuit transcript absorbs its header, and the first proof
of work is checked on the proof's nonce. The result is the transcript that the next stage goes on
from, or `none` if the proof of work is refused (`verify_inner`, up to `check_work`). -/
def start (key : KeyHeader) (publicInputs : List (List PallasBaseField)) (proof : Proof) :
    Blake3Comp (Option Transcript) :=
  (circuitTranscript key publicInputs proof).checkCircuitWork proof.nonce

/-- **What an accepted start leaves.** The transcript holds the header, then the 32 bytes that the
proof of work sampled, then the nonce. The hash of those 32 bytes with the nonce has 10 leading
zero bits. So the transcript starts with the statement and the commitment, whatever is absorbed
after. -/
theorem history_of_start {O : blake3.Tables} {key : KeyHeader}
    {publicInputs : List (List PallasBaseField)} {proof : Proof} {t : Transcript}
    (h : (start key publicInputs proof).runTables O = some t) :
    ∃ seed : Vector UInt8 32,
      t.context = .circuitProof
        ∧ t.history = (header key publicInputs proof).map .absorbed
          ++ [.sampled seed.toList, .absorbed (encodeU64 proof.nonce.toNat)]
        ∧ 10 ≤ Transcript.leadingZeros 4
          (O .transcript (Transcript.circuitWorkQuery seed proof.nonce)) := by
  obtain ⟨ht, -, hwork⟩ := Transcript.of_checkCircuitWork h
  refine ⟨(((circuitTranscript key publicInputs proof).sample 32).runTables O).1, ?_, ?_, hwork⟩
  · rw [ht]
    rfl
  · rw [ht, Transcript.history_absorb, Transcript.history_sample]
    simp [circuitTranscript, Transcript.absorbAll, Transcript.new]

/-! ## Binding

The header determines the statement and the commitment, and the transcript of an accepted start
determines the header. `Transcript.sampleQuery_inj` says that the query of a challenge determines
the transcript that it is sampled from, if the transcript is valid, and `valid_of_start` says that
the one of an accepted start is. So a challenge that is sampled after the start comes from one
statement, one commitment and one nonce only.

The number of rows is absorbed in 8 bytes, so it is determined modulo `2 ^ 64`. -/

/-- Every message of the header is the key's domain or is at most 33 bytes. -/
theorem length_le_of_mem_header {key : KeyHeader} {publicInputs : List (List PallasBaseField)}
    {proof : Proof} {message : List UInt8} (h : message ∈ header key publicInputs proof) :
    message = key.domain ∨ message.length ≤ 33 := by
  unfold header at h
  rw [List.mem_append, List.mem_append] at h
  rcases h with (hfront | hcolumns) | hback
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfront
    rcases hfront with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by rw [Vector.length_toList]; decide)
    · exact Or.inr (by rw [length_encodeU64]; decide)
  · obtain ⟨column, -, hmessage⟩ := List.mem_flatMap.mp hcolumns
    rcases List.mem_cons.mp hmessage with rfl | hcell
    · exact Or.inr (by rw [length_encodeU64]; decide)
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hcell
      exact Or.inr (by rw [length_cellBytes]; decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hback
    rcases hback with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (by rw [Vector.length_toList]; decide)
    · exact Or.inr (by rw [Vector.length_toList]; decide)
    · exact Or.inr (by decide +kernel)
    · exact Or.inr (by rw [Vector.length_toList]; decide)
    · exact Or.inr (by rw [Vector.length_toList]; decide)
    · exact Or.inr (by decide +kernel)

/-- **The transcript of an accepted start is valid**, if the key's domain is shorter than `2 ^ 64`
bytes. So `Transcript.sampleQuery_inj` applies to it: the query of a challenge that is sampled
from it determines it. -/
theorem valid_of_start {O : blake3.Tables} {key : KeyHeader}
    {publicInputs : List (List PallasBaseField)} {proof : Proof} {t : Transcript}
    (hdomain : key.domain.length < 2 ^ 64)
    (h : (start key publicInputs proof).runTables O = some t) : t.Valid := by
  obtain ⟨seed, -, hhistory, -⟩ := history_of_start h
  intro e he
  rw [hhistory, List.mem_append] at he
  rcases he with hheader | hlast
  · obtain ⟨message, hmessage, rfl⟩ := List.mem_map.mp hheader
    rcases length_le_of_mem_header hmessage with rfl | hshort
    · exact hdomain
    · exact lt_of_le_of_lt hshort (by norm_num)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlast
    rcases hlast with rfl | rfl
    · simp [Transcript.Entry.payload]
    · simp [Transcript.Entry.payload]

/-- The public inputs are determined by their messages: a length of 8 bytes starts each column,
and a public input is 32 bytes. -/
theorem columns_injective :
    ∀ {publicInputs publicInputs' : List (List PallasBaseField)},
      publicInputs.flatMap (fun column => encodeU64 column.length :: column.map cellBytes)
        = publicInputs'.flatMap (fun column => encodeU64 column.length :: column.map cellBytes) →
      publicInputs = publicInputs' := by
  -- The cells of a column, then the rest, determine the column: the rest is empty or starts
  -- with a message of 8 bytes, and a cell is 32.
  have hcells : ∀ (column column' : List PallasBaseField) (rest rest' : List (List UInt8)),
      (∀ m ∈ rest.head?, m.length = 8) → (∀ m ∈ rest'.head?, m.length = 8) →
      column.map cellBytes ++ rest = column'.map cellBytes ++ rest' →
      column = column' ∧ rest = rest' := by
    intro column
    induction column with
    | nil =>
      intro column' rest rest' hrest _ h
      cases column' with
      | nil => exact ⟨rfl, h⟩
      | cons x xs =>
        rw [List.map_nil, List.nil_append, List.map_cons, List.cons_append] at h
        have h8 := hrest (cellBytes x) (by rw [h]; rfl)
        rw [length_cellBytes] at h8
        exact absurd h8 (by decide)
    | cons x xs ih =>
      intro column' rest rest' hrest hrest' h
      cases column' with
      | nil =>
        rw [List.map_nil, List.nil_append, List.map_cons, List.cons_append] at h
        have h8 := hrest' (cellBytes x) (by rw [← h]; rfl)
        rw [length_cellBytes] at h8
        exact absurd h8 (by decide)
      | cons y ys =>
        rw [List.map_cons, List.cons_append, List.map_cons, List.cons_append,
          List.cons.injEq] at h
        obtain ⟨hxs, hrests⟩ := ih ys rest rest' hrest hrest' h.2
        exact ⟨by rw [cellBytes_injective h.1, hxs], hrests⟩
  have hhead : ∀ (publicInputs : List (List PallasBaseField)),
      ∀ m ∈ (publicInputs.flatMap
        (fun column => encodeU64 column.length :: column.map cellBytes)).head?,
        m.length = 8 := by
    intro publicInputs m hm
    cases publicInputs with
    | nil => simp at hm
    | cons column columns =>
      rw [List.flatMap_cons, List.cons_append, List.head?_cons, Option.mem_def,
        Option.some.injEq] at hm
      rw [← hm, length_encodeU64]
  intro publicInputs
  induction publicInputs with
  | nil =>
    intro publicInputs' h
    cases publicInputs' with
    | nil => rfl
    | cons column columns => simp at h
  | cons column columns ih =>
    intro publicInputs' h
    cases publicInputs' with
    | nil => simp at h
    | cons column' columns' =>
      rw [List.flatMap_cons, List.flatMap_cons, List.cons_append, List.cons_append,
        List.cons.injEq] at h
      obtain ⟨hcolumn, hrest⟩ := hcells column column' _ _ (hhead columns) (hhead columns') h.2
      rw [hcolumn, ih hrest]

/-- **The header determines the statement and the commitment.** Two headers that are the same
list of messages have the same domain, the same digest of the relation, the same opening frame,
the same public inputs, the same root, the same mixer seed and the same binding values. Their
numbers of rows agree modulo `2 ^ 64`, since the header has the number in 8 bytes. -/
theorem header_inj {key key' : KeyHeader} {publicInputs publicInputs' : List (List PallasBaseField)}
    {proof proof' : Proof} (h : header key publicInputs proof = header key' publicInputs' proof') :
    key.domain = key'.domain ∧ key.circuitDigest = key'.circuitDigest
      ∧ key.logRows % 2 ^ 64 = key'.logRows % 2 ^ 64 ∧ key.frame = key'.frame
      ∧ publicInputs = publicInputs' ∧ proof.root = proof'.root
      ∧ proof.mixerSeed = proof'.mixerSeed ∧ proof.bindingValues = proof'.bindingValues := by
  unfold header at h
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨hfront, hrest⟩ := List.append_inj h rfl
  obtain ⟨hcolumns, hback⟩ := List.append_inj' hrest rfl
  obtain ⟨hdomain, hfront⟩ := List.cons.inj hfront
  obtain ⟨hdigest, hfront⟩ := List.cons.inj hfront
  obtain ⟨hrows, -⟩ := List.cons.inj hfront
  obtain ⟨hroot, hback⟩ := List.cons.inj hback
  obtain ⟨hframe, hback⟩ := List.cons.inj hback
  obtain ⟨-, hback⟩ := List.cons.inj hback
  obtain ⟨hmixerSeed, hback⟩ := List.cons.inj hback
  obtain ⟨hbindingValues, -⟩ := List.cons.inj hback
  have hmod : key.logRows % 2 ^ 64 = key'.logRows % 2 ^ 64 := by
    have h8 := congrArg ofListLE hrows
    rw [encodeU64, encodeU64, ofListLE_toListLE, ofListLE_toListLE] at h8
    norm_num at h8 ⊢
    exact h8
  exact ⟨hdomain, Vector.toList_inj.mp hdigest, hmod, Vector.toList_inj.mp hframe,
    columns_injective hcolumns, Vector.toList_inj.mp hroot, Vector.toList_inj.mp hmixerSeed,
    Vector.toList_inj.mp hbindingValues⟩

/-- **Statement binding.** If two accepted starts leave the same transcript, then they are of the
same statement, the same commitment and the same nonce: the same domain, digest of the relation,
opening frame, public inputs, root, mixer seed and binding values, and numbers of rows that agree
modulo `2 ^ 64`. -/
theorem statement_eq_of_start_eq {O : blake3.Tables} {key key' : KeyHeader}
    {publicInputs publicInputs' : List (List PallasBaseField)} {proof proof' : Proof}
    {t : Transcript} (h : (start key publicInputs proof).runTables O = some t)
    (h' : (start key' publicInputs' proof').runTables O = some t) :
    key.domain = key'.domain ∧ key.circuitDigest = key'.circuitDigest
      ∧ key.logRows % 2 ^ 64 = key'.logRows % 2 ^ 64 ∧ key.frame = key'.frame
      ∧ publicInputs = publicInputs' ∧ proof.root = proof'.root
      ∧ proof.mixerSeed = proof'.mixerSeed ∧ proof.bindingValues = proof'.bindingValues
      ∧ proof.nonce = proof'.nonce := by
  obtain ⟨seed, -, hhistory, -⟩ := history_of_start h
  obtain ⟨seed', -, hhistory', -⟩ := history_of_start h'
  rw [hhistory] at hhistory'
  obtain ⟨hheaders, hlast⟩ := List.append_inj' hhistory' rfl
  have hheader := List.map_injective_iff.mpr
    (fun a b hab => by injection hab : Function.Injective Transcript.Entry.absorbed) hheaders
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := header_inj hheader
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  obtain ⟨-, hlast⟩ := List.cons.inj hlast
  obtain ⟨hnonce, -⟩ := List.cons.inj hlast
  have hnat := congrArg ofListLE (Transcript.Entry.absorbed.inj hnonce)
  rw [encodeU64, encodeU64, ofListLE_toListLE_of_lt (by have := proof.nonce.toNat_lt; omega),
    ofListLE_toListLE_of_lt (by have := proof'.nonce.toNat_lt; omega)] at hnat
  exact UInt64.toNat_inj.mp hnat

/-- Whether the start accepts, with BLAKE3 itself for the oracles. -/
def startAccepts (key : KeyHeader) (publicInputs : List (List PallasBaseField)) (proof : Proof) :
    Bool :=
  ((start key publicInputs proof).runTables blake3Tables).isSome

/-! ## A small run

The start on a small statement, with BLAKE3 for the oracles, checked by `decide +kernel`. It
accepts a nonce that passes the proof of work, and refuses the next one. It also refuses when any
one part of the header is changed, since the proof of work then hashes another sample: so each
part of the header is absorbed before the first challenge.

A changed header passes by chance with probability `2^-10`, and none of the nine here does. -/

/-- The key's part of the small run. -/
def testKey : KeyHeader where
  domain := "test".toUTF8.toList
  circuitDigest := Vector.replicate 32 4
  logRows := 3
  frame := Vector.replicate 6 5

/-- The public inputs of the small run: a column of two values and a column of one. -/
def testInputs : List (List PallasBaseField) := [[1, 2], [3]]

/-- The proof of the small run: `testProof` with a nonce that passes its proof of work. -/
def testStart : Proof := { testProof with nonce := 1450 }

/-- The start accepts the small run. -/
example : startAccepts testKey testInputs testStart = true := by decide +kernel

/-- It refuses the next nonce. -/
example : startAccepts testKey testInputs { testStart with nonce := 1451 } = false := by
  decide +kernel

/-- It refuses under another domain. -/
example :
    startAccepts { testKey with domain := "tesu".toUTF8.toList } testInputs testStart = false := by
  decide +kernel

/-- It refuses under another digest of the relation. -/
example :
    startAccepts { testKey with circuitDigest := Vector.replicate 32 6 } testInputs testStart
      = false := by
  decide +kernel

/-- It refuses for another number of rows. -/
example : startAccepts { testKey with logRows := 4 } testInputs testStart = false := by
  decide +kernel

/-- It refuses under another opening frame. -/
example :
    startAccepts { testKey with frame := Vector.replicate 6 7 } testInputs testStart = false := by
  decide +kernel

/-- It refuses with one public input changed. -/
example : startAccepts testKey [[1, 2], [4]] testStart = false := by decide +kernel

/-- It refuses with the same public inputs in columns of other lengths. -/
example : startAccepts testKey [[1], [2, 3]] testStart = false := by decide +kernel

/-- It refuses with another root. -/
example :
    startAccepts testKey testInputs { testStart with root := Vector.replicate 32 8 } = false := by
  decide +kernel

/-- It refuses with another mixer seed. -/
example :
    startAccepts testKey testInputs { testStart with mixerSeed := Vector.replicate 32 8 }
      = false := by
  decide +kernel

/-- It refuses with other binding values. -/
example :
    startAccepts testKey testInputs { testStart with bindingValues := Vector.replicate 32 8 }
      = false := by
  decide +kernel

end Verifier

end PQZcash.Hinoki
