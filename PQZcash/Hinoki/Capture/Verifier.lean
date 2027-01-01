module

public import PQZcash.Hinoki.Capture.Proof
public import PQZcash.Hinoki.Capture.Replay.Lemmas
public import PQZcash.Hinoki.Relation
public import PQZcash.Hinoki.Verifier

@[expose] public section

/-!
# The verifier on a capture

`PQZcash/Hinoki/Verifier.lean` has the start of the verifier: the header of the circuit
transcript, and its first proof of work. Here it is run on what a capture holds of a run of the
Rust verifier, and compared with what the run recorded.

`Capture.startAgrees` runs the start on the capture's key, public inputs and decoded proof, with
BLAKE3 for the oracles. It asks three things. The transcript that the start leaves has the bytes
that the Rust had hashed: the header, the sampled seed, and the nonce if the proof of work is
accepted. The work hash takes the input that the run records. And the proof of work is decided as
the Rust decided it. So the Lean verifier computes the start of the circuit transcript from the
statement and the proof, where `Capture.replays` follows the calls that a capture records.

No fixture runs this check. `startAgreesWith_of_replaysWith` derives it from what the fixtures
have of every run: the replay against BLAKE3, the binding of the circuit transcript to the
statement, and the decoding of the proof. The replay has, at the first proof of work, a transcript
whose bytes are the first bytes of the stream. `Capture.bindsCircuit` says that the stream starts
with the bytes of `Capture.circuitHeader`, which is the header that the verifier absorbs
(`header_eq_circuitHeader`). A valid transcript is determined by its bytes, so the transcript of
the replay is the verifier's, and what the replay checks of its proof of work holds of the
verifier's.

A run that the key's check of the public inputs refused has no circuit transcript, and no start
to compare. That check is the stage before the start, `Relation.acceptsInstance`, and
`Capture.instanceAgrees` compares it with the run: it takes the public inputs of every run that
got further, and refuses those of the run that stopped there.
-/

namespace PQZcash.Hinoki

open CompPoly CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Capture

/-- What the circuit transcript takes from the key of a capture, or `none` if the digest of the
relation is not 32 bytes or the opening frame is not 6. -/
def keyHeader? (c : Capture) : Option Verifier.KeyHeader :=
  (vectorOfList? 32 (unhex c.key.circuitDigest)).bind fun circuitDigest =>
    (vectorOfList? 6 (unhex c.key.beepFrame)).map fun frame =>
      { domain := unhex c.key.domain
        circuitDigest := circuitDigest
        logRows := c.key.logRows
        frame := frame }

/-- The public inputs of a capture as elements of the Pallas base field, column by column, or
`none` if a value is not canonical: its 32 bytes spell an integer that is not below the modulus.
Bytes at the end of a column that do not fill a value are left out, as `circuitHeader` leaves them
out, and `WellFormed` says that there are none. -/
def publicInputs? (c : Capture) : Option (List (List PallasBaseField)) :=
  c.publicInputs.mapM fun column => (chunks 32 (unhex column)).mapM ByteCodec.ofBytesList?

/-- **The verifier's check of the public inputs agrees with the run.** A key that declares `rule`
of its `columns` instance columns takes the public inputs of the capture exactly if the run got
past its first stage, which is that check in the Rust. A capture whose public inputs are not
canonical does not agree. -/
def instanceAgrees (c : Capture) (columns : ℕ) (rule : Relation.InstanceRule) : Bool :=
  match c.publicInputs? with
  | some publicInputs =>
    rule.accepts columns publicInputs == !(c.rejectedIn == some .publicInputs)
  | none => false

/-- Whether the start of the verifier, on a key's header, public inputs and a decoded proof,
does what the run did, for the oracles `O`. The transcript that it leaves has the first bytes of
the stream of the run's circuit transcript, where for a refused proof of work it is the
transcript with the sampled seed. The work hash takes the input that the run records. And the
proof of work is accepted exactly if the Rust accepted it. A run without a circuit transcript did
not get to its start, and nothing matches it. -/
def startMatches (c : Capture) (O : blake3.Tables) (key : Verifier.KeyHeader)
    (publicInputs : List (List PallasBaseField)) (proof : Proof) : Bool :=
  match c.transcript? .circuitProof with
  | some t =>
    match t.events.find? (!·.isAbsorb) with
    | some (.circuitWork _ input _ accepted) =>
      let sampled := ((Verifier.circuitTranscript key publicInputs proof).sample 32).runTables O
      let result := (Verifier.start key publicInputs proof).runTables O
      (Transcript.encode (result.getD sampled.2).history).isPrefixOf (unhex t.stream)
        && unhex? input == some (Transcript.circuitWorkQuery sampled.1 proof.nonce).2
        && result.isSome == accepted
    | _ => false
  | none => false

/-- **The start of the verifier agrees with the run**, for the oracles `O`. The start is run on
the capture's key, on its public inputs, and on its proof as decoded at the shape that its key
fixes, which is given, and it does what the run did (`startMatches`). -/
def startAgreesWith (c : Capture) (O : blake3.Tables) (shape : ProofShape) : Bool :=
  match c.keyHeader?, c.publicInputs?, c.decodedProof? shape with
  | some key, some publicInputs, some proof => c.startMatches O key publicInputs proof
  | _, _, _ => false

/-- **The start of the verifier agrees with the run**, with BLAKE3 for the oracles. -/
def startAgrees (c : Capture) (shape : ProofShape) : Bool :=
  c.startAgreesWith blake3Tables shape

/-- What the start needs of a capture besides its replay, which the kernel can check: the key's
digest and frame have their lengths, the public inputs are canonical, and the header of the
circuit transcript, with its frames, is shorter than `2 ^ 64` bytes. The last makes the transcript
valid, so that its bytes determine it. -/
def startReady (c : Capture) : Bool :=
  c.keyHeader?.isSome && c.publicInputs?.isSome
    && (c.transcript? .circuitProof).any fun t => decide (t.absorbedFirst.bytes < 2 ^ 64)

/-- If every entry of a list decodes, and re-encoding a decoded entry gives the pieces that
`pieces` gives for the entry, then the pieces of the decoded entries are those of the list. -/
private theorem flatMap_of_mapM {α β γ : Type} {decode : α → Option β} {encode : β → List γ}
    {pieces : α → List γ} (h : ∀ a b, decode a = some b → encode b = pieces a) :
    ∀ (as : List α) (bs : List β), as.mapM decode = some bs →
      bs.flatMap encode = as.flatMap pieces
  | [], bs, hm => by
    rw [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm
    rfl
  | a :: as, bs, hm => by
    rw [List.mapM_cons] at hm
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at hm
    obtain ⟨b, hb, rest, hrest, hcons⟩ := hm
    rw [Option.some.injEq] at hcons
    subst hcons
    rw [List.flatMap_cons, List.flatMap_cons, h a b hb, flatMap_of_mapM h as rest hrest]

/-- If every entry of a list decodes, and re-encoding a decoded entry gives the entry, then the
encodings of the decoded entries are the list. -/
private theorem map_of_mapM {α β : Type} {decode : α → Option β} {encode : β → α}
    (h : ∀ a b, decode a = some b → encode b = a) :
    ∀ (as : List α) (bs : List β), as.mapM decode = some bs → bs.map encode = as
  | [], bs, hm => by
    rw [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm
    rfl
  | a :: as, bs, hm => by
    rw [List.mapM_cons] at hm
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at hm
    obtain ⟨b, hb, rest, hrest, hcons⟩ := hm
    rw [Option.some.injEq] at hcons
    subst hcons
    rw [List.map_cons, h a b hb, map_of_mapM h as rest hrest]

/-- **The header that the verifier absorbs is `circuitHeader`.** For the key, the public inputs
and the decoded proof of a capture, `Verifier.header` is the list of messages that
`Capture.bindsCircuit` compares with the stream of the run. So that check, which holds of every
fixture, is about the header of the Lean verifier. -/
theorem header_eq_circuitHeader {c : Capture} {shape : ProofShape} {key : Verifier.KeyHeader}
    {publicInputs : List (List PallasBaseField)} {proof : Proof} (hkey : c.keyHeader? = some key)
    (hinputs : c.publicInputs? = some publicInputs)
    (hproof : c.decodedProof? shape = some proof) :
    Verifier.header key publicInputs proof = c.circuitHeader := by
  obtain ⟨hroot, hmixerSeed, hbindingValues, -⟩ := readers_of_decodedProof? hproof
  unfold keyHeader? at hkey
  rw [Option.bind_eq_some_iff] at hkey
  obtain ⟨circuitDigest, hdigest, hkey⟩ := hkey
  rw [Option.map_eq_some_iff] at hkey
  obtain ⟨frame, hframe, rfl⟩ := hkey
  have hcolumns : publicInputs.flatMap
      (fun column => encodeU64 column.length :: column.map Verifier.cellBytes)
      = c.publicInputs.flatMap (fun column =>
        let values := chunks 32 (unhex column)
        encodeU64 values.length :: values) := by
    refine flatMap_of_mapM (fun column values hvalues => ?_) c.publicInputs publicInputs hinputs
    have hmap : values.map Verifier.cellBytes = chunks 32 (unhex column) :=
      map_of_mapM (fun _ _ hx => Verifier.cellBytes_of_ofBytesList? hx) _ values hvalues
    have hlength : values.length = (chunks 32 (unhex column)).length := by
      rw [← hmap, List.length_map]
    show encodeU64 values.length :: values.map Verifier.cellBytes
      = encodeU64 (chunks 32 (unhex column)).length :: chunks 32 (unhex column)
    rw [hmap, hlength]
  rw [Verifier.header, circuitHeader, hcolumns, hroot, hmixerSeed, hbindingValues,
    toList_of_vectorOfList? hdigest, toList_of_vectorOfList? hframe]

/-- **The start of the verifier agrees with a run that replays.** If a capture replays against
`O`, its circuit transcript is bound to its statement, its proof decodes, and it is ready for the
start, then the start of the verifier agrees with the run for `O`. So the fact about the start
needs no run of its own: it follows from the three checks that a fixture has, and from
`startReady`, which the kernel checks. -/
theorem startAgreesWith_of_replaysWith {c : Capture} {O : blake3.Tables} {shape : ProofShape}
    (hreplays : c.replaysWith O = true) (hbinds : c.bindsStatement = true)
    (hdecodes : c.proofDecodes shape = true) (hready : c.startReady = true) :
    c.startAgreesWith O shape = true := by
  -- What the capture holds: a key, public inputs, a decoded proof, and a circuit transcript.
  rw [startReady, Bool.and_eq_true, Bool.and_eq_true] at hready
  obtain ⟨⟨hkeySome, hinputsSome⟩, hany⟩ := hready
  obtain ⟨key, hkey⟩ := Option.isSome_iff_exists.mp hkeySome
  obtain ⟨publicInputs, hinputs⟩ := Option.isSome_iff_exists.mp hinputsSome
  obtain ⟨proof, hproof⟩ := Option.isSome_iff_exists.mp hdecodes
  cases ht : c.transcript? .circuitProof with
  | none =>
    rw [ht] at hany
    exact absurd hany (by simp)
  | some t =>
    rw [ht] at hany
    have hsmall : t.absorbedFirst.bytes < 2 ^ 64 := by simpa using hany
    -- The circuit transcript starts with the header, and its first other call is the proof of
    -- work on the proof's nonce.
    rw [bindsStatement, Bool.and_eq_true, Bool.and_eq_true] at hbinds
    obtain ⟨⟨hcircuit, -⟩, -⟩ := hbinds
    rw [bindsCircuit, ht] at hcircuit
    simp only [Bool.and_eq_true] at hcircuit
    obtain ⟨-, ⟨⟨hstarts, -⟩, hbytes⟩, hevent⟩ := hcircuit
    cases hfind : t.events.find? (fun e => !e.isAbsorb) with
    | none =>
      rw [hfind] at hevent
      exact absurd hevent (by simp)
    | some event =>
      rw [hfind] at hevent
      cases event with
      | absorb len => exact absurd hevent (by simp)
      | absorbs len count => exact absurd hevent (by simp)
      | sample len => exact absurd hevent (by simp)
      | work bits nonce input hash accepted => exact absurd hevent (by simp)
      | circuitWork nonce input hash accepted =>
        obtain ⟨-, first, rest, hevents, hfirst⟩ := List.find?_eq_some_iff_append.mp hfind
        have hfirstAbsorb : ∀ e ∈ first, e.isAbsorb = true := fun e he => by
          simpa using hfirst e he
        -- The transcript replays, so there is a cursor at the proof of work.
        have hmem : t ∈ c.transcripts := List.mem_of_find?_eq_some ht
        have hdomain : t.domain = Context.circuitProof.string := by
          simpa using List.find?_some ht
        rw [replaysWith, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hreplays
        obtain ⟨⟨⟨-, htranscripts⟩, -⟩, -⟩ := hreplays
        have htreplays := List.all_eq_true.mp htranscripts t hmem
        rw [Bool.and_eq_true] at htreplays
        have hcontext : context? t.domain = some .circuitProof := by
          rw [hdomain]
          rfl
        obtain ⟨cursor, stepped, hcursor, hstep, hafter⟩ :=
          TranscriptCapture.step_of_replays htreplays.2 hcontext hevents
        obtain ⟨-, hhashed⟩ := Cursor.replayFrom_absorbs hfirstAbsorb hcursor
        obtain ⟨hstream, hcursorContext, -⟩ := Cursor.history_of_replayFrom hcursor
        obtain ⟨-, hlength, hprefix, hinput, hdecision, htranscript⟩ :=
          Cursor.of_step_circuitWork hstep
        have hstream' : cursor.stream = unhex t.stream := hstream
        -- The cursor has moved by the bytes of the header.
        have hfirstBytes : t.absorbedFirst.bytes = (first.map Event.absorbedBytes).sum :=
          TranscriptCapture.bytes_absorbedFirst hevents hfirstAbsorb rfl
        have hmoved : cursor.hashed = t.absorbedFirst.bytes := by
          rw [hhashed, hfirstBytes]
          simp
        -- The verifier's transcript before its proof of work has the bytes of the header.
        have hheader : Verifier.header key publicInputs proof = c.circuitHeader :=
          header_eq_circuitHeader hkey hinputs hproof
        have hstartBytes :
            Transcript.encode (Verifier.circuitTranscript key publicInputs proof).history
              = Transcript.encode (c.circuitHeader.map .absorbed) := by
          rw [Verifier.circuitTranscript, hheader]
          simp [Transcript.absorbAll, Transcript.new]
        have hstartPrefix :
            Transcript.encode (Verifier.circuitTranscript key publicInputs proof).history
              <+: unhex t.stream := by
          rw [hstartBytes]
          exact List.isPrefixOf_iff_prefix.mp hstarts
        have hstartLength :
            (Transcript.encode (Verifier.circuitTranscript key publicInputs proof).history).length
              = cursor.hashed := by
          rw [hstartBytes, Transcript.length_encode_absorbed, hmoved]
          exact (beq_iff_eq.mp hbytes).symm
        -- So does the transcript of the replay, which is then the verifier's.
        have hcursorPrefix : Transcript.encode cursor.transcript.history <+: unhex t.stream := by
          rw [← hstream']
          exact (List.prefix_append _ _).trans hprefix
        have hcursorLength :
            (Transcript.encode cursor.transcript.history).length = cursor.hashed := by
          rw [Transcript.sampleQuery, List.length_append, Transcript.length_samplePrefix] at hlength
          omega
        have hsame : Transcript.encode cursor.transcript.history
            = Transcript.encode (Verifier.circuitTranscript key publicInputs proof).history :=
          List.IsPrefix.eq_of_length
            (List.prefix_of_prefix_length_le hcursorPrefix hstartPrefix (by omega)) (by omega)
        have hquery : cursor.transcript.sampleQuery 32
            = (Verifier.circuitTranscript key publicInputs proof).sampleQuery 32 := by
          rw [Transcript.sampleQuery, Transcript.sampleQuery, hsame, hcursorContext]
          rfl
        have hequal : cursor.transcript = Verifier.circuitTranscript key publicInputs proof :=
          (Transcript.sampleQuery_inj
            (Transcript.valid_of_length_encode_lt (by rw [hcursorLength, hmoved]; exact hsmall))
            (Transcript.valid_of_length_encode_lt (by rw [hstartLength, hmoved]; exact hsmall))
            (by norm_num) (by norm_num) hquery).1
        -- The nonce of the event is the proof's.
        have hnonce : UInt64.ofNat nonce = proof.nonce := by
          obtain ⟨-, -, -, hreader, -⟩ := readers_of_decodedProof? hproof
          have hrecorded : nonce = c.nonce := by simpa using hevent
          rw [hrecorded, hreader]
          exact UInt64.ofNat_toNat
        -- What the replay checks of its proof of work is what the start has to agree on.
        rw [hequal, hnonce] at hinput hdecision htranscript
        rw [htranscript] at hafter
        unfold startAgreesWith
        simp only [hkey, hinputs, hproof]
        unfold startMatches
        simp only [ht, hfind]
        rw [Bool.and_eq_true, Bool.and_eq_true]
        exact ⟨⟨List.isPrefixOf_iff_prefix.mpr hafter, beq_iff_eq.mpr hinput⟩,
          beq_iff_eq.mpr hdecision⟩

end Capture

end PQZcash.Hinoki
