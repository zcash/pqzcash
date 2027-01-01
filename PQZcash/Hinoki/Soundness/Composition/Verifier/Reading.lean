module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Game
public import PQZcash.Hinoki.Soundness.Join.Opening.Verify

@[expose] public section

/-!
# The committed message, read before a challenge

The set of a challenge is a set for the committed message, and it has to be fixed before the
challenge is sampled. So the message is read from the log before the challenge's query. The
composition's message is read from the whole log of a run (`Beep.Join.messageOfBytes`). This
file relates the two, in the game that asks for the binding points first.

* `messageAt scales key before s` is the reading: the message of the opening
  (`Beep.Join.messageOfLog`) for the key's policy, by the log `before`, for the root, the seed
  and the binding evaluations that the state `s` holds (`commitment?`). It is a function of the
  log before a query and of the state that the query samples from, which is what the set of a
  class takes (`Way.ofStates`).
* `HoldsProof proof s` says that the state `s` holds the commitment of the proof: its root,
  its seed and its binding evaluations. `holdsProof_circuit` proves it for the circuit
  transcript after an accepted start, whatever follows, and `holdsProof_bitz` for the
  transcripts of the BitZ reduction and of the ring switch after their header. The headers hold
  the three themselves, so the chain of contexts is not used. The opening's transcript is in
  `PQZcash/Hinoki/Soundness/Composition/Verifier/Opening.lean` (`Opening.commitment_of_hasHeader`).
* `messageAt_eq_or_unstable`: take a sample of the game from a valid state that holds the
  proof's commitment, and the log of the game that asks for the binding points first, cut at
  that sample's entry. Then *either* the reading before the sample is the message of the whole
  log, *or* the Merkle extraction is unstable from the log before the sample
  (`Beep.Join.Unstable`). The ties of the stages take it so: a set that is fixed from the reading
  before the sample is the set of the message of the whole log.
* `messageAt_eq_or_unstable_entry` is the same for a cut at any entry of the log whose query
  is a sample from such a state or the query for its digest. A block behind a proof of work can
  be first touched by the work's query, after the digest's: the cut is then at the digest's
  query. `messageAt_eq_or_unstable_of_points` is the statement for any cut that the binding
  points are before.

## What is proved, and what is not

The statement holds for every key with a policy, every adversary and all oracles. The binding
points of the two readings are the same because the game asked for them before the sample
(`bindingPoints_before`), and the words are the same unless the extraction is unstable
(`Beep.Join.messageOf_append_or_unstable`).

Not proved here: the chance of an unstable extraction, which `events_of_unstable_entry` and
`pairEvents_le` bound (`PQZcash/Hinoki/Soundness/Composition/Verifier/Pairs.lean`), and that a state
which a stage samples a challenge from is one of the states above. The second is said by the tie of
each class, which names its state.
-/

namespace PQZcash.Hinoki.Composition

open CompElliptic.Fields.Pasta
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

variable {scales : ℕ}

/-! ## The reading -/

/-- **The committed message, read before a challenge**: the message of the opening for the
key's policy, by the log `before`, for the root, the seed and the binding evaluations that the
state `s` holds. It is the empty list for a key with no policy and for a state that holds no
commitment. -/
def messageAt (scales : ℕ) (key : Key) (before : blake3.Log) (s : Transcript) : List
    F128 :=
  match key.policy?, commitment? s with
  | some policy, some c =>
    Beep.Join.messageOfLog scales policy before c.root c.mixerSeed c.bindingValues
  | _, _ => []

/-- The state `s` holds the commitment of the proof: its root, its seed and its binding
evaluations. -/
def HoldsProof (proof : Proof) (s : Transcript) : Prop :=
  commitment? s = some ⟨proof.root, proof.mixerSeed, proof.bindingValues⟩

/-- The reading at a state that holds the proof's commitment is the message of the proof by
the log. -/
theorem messageAt_eq {key : Key} {policy : Beep.Policy} (hpolicy : key.policy? = some policy)
    {proof : Proof} {s : Transcript} (hholds : HoldsProof proof s) (before : blake3.Log) :
    messageAt scales key before s
      = Beep.Join.messageOfLog scales policy before proof.root proof.mixerSeed proof.bindingValues
          := by
  rw [messageAt, hpolicy, hholds]

/-! ## The states of three transcripts -/

/-- **The circuit transcript holds the proof's commitment** after an accepted start, whatever
follows. -/
theorem holdsProof_circuit {O : blake3.Tables} {key : Verifier.KeyHeader}
    {publicInputs : List (List Fp)} {proof : Proof} {t : Transcript}
    (h : (Verifier.start key publicInputs proof).runTables O = some t)
    (rest : List Transcript.Entry) : HoldsProof proof ⟨.circuitProof, t.history ++ rest⟩ := by
  obtain ⟨seed, -, hhistory, -⟩ := Verifier.history_of_start h
  rw [HoldsProof, hhistory, List.append_assoc]
  exact commitment?_circuit key publicInputs proof _

/-- **The transcripts of the BitZ reduction and of the ring switch hold the proof's
commitment** after their header, whatever follows. -/
theorem holdsProof_bitz {context : Context}
    (hcontext : context = .fp64Reduction ∨ context = .ringSwitch) (sampled : Vector UInt8 32)
    (proof : Proof) (grid : Grid) (frame : Vector UInt8 6) (compactWork : Bool)
    (rest : List Transcript.Entry) :
    HoldsProof proof
      ⟨context, (Bitz.header sampled proof grid frame compactWork).map .absorbed ++ rest⟩ :=
  commitment?_bitz hcontext sampled proof grid frame compactWork rest

/-! ## The reading before a query, and the message of the whole log -/

/-- **The reading before an entry is the message of the whole log, or the extraction is
unstable**, if the binding points are before the entry. Cut the log of the game that asks for
the binding points first at any entry, before which the two queries of the binding points of
the proof's root and seed have their entries. Then for a state that holds the proof's
commitment, *either* the message that the log before the entry gives the state is the message
that the whole log gives the bytes, *or* the Merkle extraction is unstable from the log before
the entry, for the proof's root. -/
theorem messageAt_eq_or_unstable_of_points {key : Key} {A : Adversary} {O : blake3.Tables}
    {policy : Beep.Policy} (hpolicy : key.policy? = some policy) {bytes : List UInt8}
    {proof : Proof} (hdecode : key.decodeProof? bytes = some proof) {s : Transcript}
    (hholds : HoldsProof proof s) {after before : blake3.Log}
    {e : Σ x : blake3.Query, blake3.range x.1}
    (hlog : (pointsFirst scales key A).logFrom O [] = after ++ e :: before)
    (hpoints : ∀ z ∈ (Beep.bindingPoints policy
        (Beep.Join.seededClaim proof.root proof.mixerSeed)).queries O, z ∈ before.keys) :
    messageAt scales key before s
        = Beep.Join.messageOfBytes scales key ((pointsFirst scales key A).logFrom O []) bytes
      ∨ Beep.Join.Unstable O before (after ++ [e]) proof.root := by
  have hanswers := ((pointsFirst scales key A).logFrom_spec O (log := []) fun _ he => by cases
      he).2.2
  rw [hlog] at hanswers
  have hold : ∀ e' ∈ before, O e'.1.1 e'.1.2 = e'.2 := fun e' he =>
    hanswers e' (List.mem_append_right _ (List.mem_cons_of_mem _ he))
  have hnew : ∀ e' ∈ after ++ [e], O e'.1.1 e'.1.2 = e'.2 := fun e' he => by
    rcases List.mem_append.mp he with he | he
    · exact hanswers e' (List.mem_append_left _ he)
    · rw [List.mem_singleton.mp he]
      exact hanswers e (List.mem_append_right _ List.mem_cons_self)
  have hsplit : after ++ e :: before = (after ++ [e]) ++ before := by
    rw [List.append_assoc, List.singleton_append]
  -- The binding points are in the log before the entry, so both readings have the run's.
  have hbefore : Beep.Join.pointsOf policy before proof.root proof.mixerSeed
      = ((Beep.bindingPoints policy
        (Beep.Join.seededClaim proof.root proof.mixerSeed)).runTables O).points :=
    Beep.Join.pointsOf_eq hold policy (Beep.Join.seededClaim proof.root proof.mixerSeed) hpoints
  have hwhole : Beep.Join.pointsOf policy ((after ++ [e]) ++ before) proof.root
        proof.mixerSeed
      = ((Beep.bindingPoints policy
        (Beep.Join.seededClaim proof.root proof.mixerSeed)).runTables O).points :=
    Beep.Join.pointsOf_eq (fun e' he => (List.mem_append.mp he).elim (hnew e') (hold e')) policy
      (Beep.Join.seededClaim proof.root proof.mixerSeed) fun z hz => by
        rw [List.keys_append]
        exact List.mem_append_right _ (hpoints z hz)
  rw [messageAt_eq hpolicy hholds, Beep.Join.messageOfBytes_eq hpolicy hdecode, hlog, hsplit,
    Beep.Join.messageOfLog, Beep.Join.messageOfLog, hbefore, hwhole]
  exact (Beep.Join.messageOf_append_or_unstable O hold hnew policy proof.root proof.mixerSeed _
    proof.bindingValues).imp Eq.symm id

/-- **The reading before a sample is the message of the whole log, or the extraction is
unstable.** Take a key with a policy, bytes that decode to a proof, and a sample of the game
from a valid state that holds the proof's commitment. Cut the log of the game that asks for
the binding points first at the entry of that sample. Then *either* the message that the log
before the sample gives the state is the message that the whole log gives the bytes, *or* the
Merkle extraction is unstable from the log before the sample, for the proof's root. -/
theorem messageAt_eq_or_unstable {key : Key} {A : Adversary} {O : blake3.Tables}
    {policy : Beep.Policy} (hpolicy : key.policy? = some policy) {bytes : List UInt8}
    {proof : Proof} (hdecode : key.decodeProof? bytes = some proof) {s : Transcript}
    (hs : s.Valid) {len : ℕ} (hlen : len < 2 ^ 64) (hholds : HoldsProof proof s)
    (hx : (⟨.transcript, s.sampleQuery len⟩ : blake3.Query) ∈ (game scales key A).queries O)
    {after before : blake3.Log}
    (hlog : (pointsFirst scales key A).logFrom O []
      = after ++ ⟨⟨.transcript, s.sampleQuery len⟩, O .transcript (s.sampleQuery len)⟩
        :: before) :
    messageAt scales key before s
        = Beep.Join.messageOfBytes scales key ((pointsFirst scales key A).logFrom O []) bytes
      ∨ Beep.Join.Unstable O before
        (after ++ [⟨⟨.transcript, s.sampleQuery len⟩, O .transcript (s.sampleQuery len)⟩])
        proof.root :=
  messageAt_eq_or_unstable_of_points hpolicy hdecode hholds hlog
    (bindingPoints_before hpolicy hs hlen hholds hx hlog)

/-- **The reading before any query that holds the commitment is the message of the whole log,
or the extraction is unstable.** As `messageAt_eq_or_unstable`, for a cut of the log at an
entry whose query is a sample from a valid state that holds the proof's commitment, or the
query for the digest of such a state, as a proof of work asks. -/
theorem messageAt_eq_or_unstable_entry {key : Key} {A : Adversary} {O : blake3.Tables}
    {policy : Beep.Policy} (hpolicy : key.policy? = some policy) {bytes : List UInt8}
    {proof : Proof} (hdecode : key.decodeProof? bytes = some proof) {s : Transcript}
    (hs : s.Valid) (hholds : HoldsProof proof s) {input : Context × List UInt8}
    (hinput : (∃ len, len < 2 ^ 64 ∧ input = s.sampleQuery len) ∨ input = s.digestQuery)
    {after before : blake3.Log} {r : Block}
    (hlog : (pointsFirst scales key A).logFrom O [] = after ++ ⟨⟨.transcript, input⟩, r⟩ ::
        before) :
    messageAt scales key before s
        = Beep.Join.messageOfBytes scales key ((pointsFirst scales key A).logFrom O []) bytes
      ∨ Beep.Join.Unstable O before (after ++ [⟨⟨.transcript, input⟩, r⟩]) proof.root :=
  messageAt_eq_or_unstable_of_points hpolicy hdecode hholds hlog
    (bindingPoints_before_entry hpolicy hs hholds hinput hlog)

end PQZcash.Hinoki.Composition
