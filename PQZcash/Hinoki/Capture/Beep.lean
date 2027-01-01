module

public import PQZcash.Hinoki.Beep.Opening
public import PQZcash.Hinoki.Capture.RingSwitch

@[expose] public section

/-!
# The BEEP opening, compared with a run

The seventh stage of Hinoki's verifier opens the packed claim that the ring switch leaves
(`PQZcash/Hinoki/Beep/Opening.lean`), and `Key.beepOfBytes` is the verifier through it, which is
the whole verifier. This file runs it for a key on a recorded run (`Capture.beepRun`), and
compares what its opening leaves with what the run records (`Capture.beepMatches`): the two
transcripts of the opening, the claim of each level, each Merkle check, and where a refused run
stopped.

## Where the packed claim comes from

The opening is run as the verifier runs it: on the packed claim that the ring switch computes
from the capture's public inputs and proof, and on the bytes that the ring switch leaves of the
proof's opening stream. Nothing of the claim is read from what the run records.

So every byte of the opening's transcript is derived: the frame, the weights of the data words,
which the ring switch gives, the weights of the pads, which the mixer gives, every challenge,
every nonce and every message that the opening reads from the proof, and the rows that it
reconstructs. A run that did not get to the opening has no opening to compare.

## The oracles

The opening's transcript of an accepted run hashes 883 KB, and a challenge or a proof of work
hashes all that it has absorbed so far: 216 times in that run. The key check runs the verifier
with BLAKE3 for the oracles, with the work of each recorded stream shared between its prefixes
(`Capture.sharingTables`), which changes no answer: `Capture.sharingTables_eq` says that the
functions are `blake3Tables`.

The specification, `writeups/PIOP.md` of halo2, does not say what a run records. The records
follow the Rust alone: `LevelClaim` and `OpeningCapture` in
`halo2_proofs/src/plonk/hinoki/fingerprint/`, which `prove_or_verify` fills in
`halo2_proofs/src/plonk/hinoki/pcs/beep/mod.rs`.
-/

namespace PQZcash.Hinoki

open CompPoly CompPoly.DelimitedCodec PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Capture

/-- **What the verifier for a key leaves at its end, on a run**, for the oracles `O`, with the
function `claimOf` for the claim of the BitZ reduction and the function `answer` for the binary
circuit: `Key.beepOfBytesUsing` on the capture's public inputs and on the bytes of its proof.
It is `none` if a stage before the masked Pallas reduction refuses, or if the capture's public
inputs do not decode, and the state of the exchange where that reduction was refused if it was.
If not, it is what the stages leave. -/
def beepRunUsing (c : Capture)
    (claimOf : BitzLayout → Bitz.Inputs → Bitz.Messages → Bitz.SumClaim)
    (answer : RingSwitch.Circuit → RingSwitch.Query → Fields.F128) (O : blake3.Tables)
    (key : Key) : Option (Except Pallas.Exchange Beep.Run) :=
  c.publicInputs?.bind fun publicInputs =>
    (key.beepOfBytesUsing claimOf answer publicInputs (unhex c.proof)).runTables O

/-- **What the verifier for a key leaves at its end, on a run**, for the oracles `O`:
`Key.beepOfBytes` on the capture's public inputs and on the bytes of its proof. -/
def beepRun (c : Capture) (O : blake3.Tables) (key : Key) :
    Option (Except Pallas.Exchange Beep.Run) :=
  c.beepRunUsing Bitz.claimOf RingSwitch.Circuit.answer O key

/-- The seventh stage's part of a run of the verifier: what the opening left, or where it was
refused, and `none` if the verifier did not get to the opening. -/
def openingOf (run : Option (Except Pallas.Exchange Beep.Run)) :
    Option (Except Beep.Refusal Beep.Output) :=
  match run with
  | some (.ok reached) => reached.opening
  | _ => none

/-- **Whether the claim of a level is the recorded one**: the root, the challenges of the folds,
the running claim, and the positions of the queries. -/
def levelMatches (recorded : LevelClaim) (level : Beep.LevelClaim) : Bool :=
  unhex? recorded.root == some level.root.toList
    && unhex? recorded.foldPoint == some (level.foldPoint.flatMap Bitz.fieldBytes)
    && unhex? recorded.claim == some (Bitz.fieldBytes level.claim)
    && recorded.positions == level.positions

/-- **Whether a Merkle check is the recorded one**: the root, the number of leaves, the positions,
the width of a row, every field element of the opened rows, the salts, the siblings, and what
the check decided. -/
def checkMatches (recorded : OpeningCapture) (check : Beep.Check) : Bool :=
  unhex? recorded.root == some check.root.toList
    && recorded.leaves == 2 ^ check.height
    && recorded.positions == check.opening.rows.map (·.position)
    && check.opening.rows.all (·.row.length == recorded.width)
    && unhex? recorded.rows
      == some (check.opening.rows.flatMap fun row => row.row.flatMap Bitz.fieldBytes)
    && unhex? recorded.salts == some (check.opening.rows.flatMap (·.salt.toList))
    && unhex? recorded.siblings == some (check.opening.siblings.flatMap (·.toList))
    && recorded.accepted == check.accepted

/-- **Whether what an exchange derived and decided is what the run records**: it got to the
queries of as many levels, with the recorded claims, and made as many Merkle checks, which are
the recorded ones. -/
def journalMatches (c : Capture) (e : Beep.Exchange) : Bool :=
  e.levels.length == c.claims.levels.length
    && (c.claims.levels.zip e.levels).all (fun (recorded, level) => levelMatches recorded level)
    && e.checks.length == c.openings.length
    && (c.openings.zip e.checks).all (fun (recorded, check) => checkMatches recorded check)

/-- **Whether a refusal is of the kind that the run records.** A run records a refused proof of
work as the last call of its transcript, and a refused Merkle check with the check, and it
stops at the first of either. A check that hashes nothing leaves no record of its own, so every
other reason of the Rust agrees with a run that has neither. A bound of the model is no reason
of the Rust: where it is met, the Rust went on. -/
def reasonMatches (c : Capture) (t : TranscriptCapture) (reason : Option Beep.Reason) : Bool :=
  match reason with
  | some .work => t.rejectsWork && c.openings.all (·.accepted)
  | some .merkle => !t.rejectsWork && c.openings.getLast?.any (!·.accepted)
  | some .bound | none => false
  | some _ => !t.rejectsWork && c.openings.all (·.accepted)

/-- **Whether what the opening leaves is what the run did.**

If the opening accepted, the Rust accepted the run. The opening's transcript and the transcript
of the witness binding have the bytes of the run's streams, all of them. The claims of the two
levels and the two Merkle checks are the recorded ones (`journalMatches`).

If the opening refused, the run was refused in that stage. The opening's transcript where it
stopped has all the bytes of the run's stream, and the transcript of the witness binding is the
run's, or is not there in either. The levels and the Merkle checks that it got to are the
recorded ones, and it stopped for a reason of the kind that the run records (`reasonMatches`).

If there is nothing to run, the run did not get to the opening. -/
def beepMatches (c : Capture) (run : Option (Except Beep.Refusal Beep.Output)) : Bool :=
  match run, c.transcript? .opening with
  | some (.ok output), some opening =>
    c.accepted
      && Transcript.encode output.exchange.transcript.history == unhex opening.stream
      && (c.transcript? .witnessBinding).any (fun binding =>
        Transcript.encode output.binding.transcript.history == unhex binding.stream)
      && c.journalMatches output.exchange
  | some (.error refusal), some opening =>
    c.rejectedIn == some .opening
      && Transcript.encode refusal.exchange.transcript.history == unhex opening.stream
      && (refusal.binding.map fun binding => Transcript.encode binding.transcript.history)
        == (c.transcript? .witnessBinding).map (unhex ·.stream)
      && c.journalMatches refusal.exchange
      && reasonMatches c opening refusal.exchange.reason
  | some _, none => false
  | none, _ => !c.entered .opening

/-- **The BEEP opening for a key agrees with the run**, for the oracles `O`: the verifier for
the key is run on the capture's public inputs and proof (`beepRun`), and what its opening leaves
is what the run did (`beepMatches`).

This names the comparison. The key check evaluates its two parts itself, since it compares the
one run with several changed captures too, and keeps what the runs ask of the binary circuit. -/
def beepAgreesWith (c : Capture) (O : blake3.Tables) (key : Key) : Bool :=
  c.beepMatches (openingOf (c.beepRun O key))

/-! ## One run for the seven stages

The key check runs the verifier once on a capture, and compares each stage's part of that run.
These say that the run is the verifier's, with the values that the key check keeps from one run
to the next, and that its parts are the runs of the stages before. -/

/-- **A run with values that were computed before is the run.** If the known claim of the BitZ
reduction is the verifier's claim of what it is known for, and each known value of the binary
circuit is the answer of the key's circuit to its question, then the run that takes them is the
verifier's run. -/
theorem beepRunUsing_answerWith (c : Capture) (O : blake3.Tables) (key : Key)
    {known : Option Bitz.Known} {answers : List RingSwitch.Answer}
    (hknown : ∀ k, known = some k → k.claim = Bitz.claimOf k.layout k.inputs k.messages)
    (hanswers : ∀ setup circuit, key.ringSwitchSetup? = some setup →
      setup.circuit = some circuit → ∀ found ∈ answers, found.value = circuit.answer found.query) :
    c.beepRunUsing (Bitz.claimOfWith known) (RingSwitch.Circuit.answerWith answers) O key
      = c.beepRun O key := by
  unfold beepRun beepRunUsing Key.beepOfBytesUsing Key.ringSwitchOfBytesUsing
  rw [Bitz.claimOfWith_eq hknown, Key.ringSwitchUsing_answerWith key hanswers]
  rfl

/-- The sixth stage's part of a run of the verifier is the run through the sixth stage. So a
program that has the one need not run the other. -/
theorem ringSwitchRun_eq_map_beepRun (c : Capture) (O : blake3.Tables) (key : Key) :
    c.ringSwitchRun O key = (c.beepRun O key).map fun result => result.map (·.through) := by
  unfold ringSwitchRun ringSwitchRunUsing beepRun beepRunUsing
  cases c.publicInputs? with
  | none => rfl
  | some publicInputs =>
    have hrun : (key.beepOfBytesUsing Bitz.claimOf RingSwitch.Circuit.answer publicInputs
        (unhex c.proof)).runTables O
        = (key.beepOfBytes publicInputs (unhex c.proof)).runTables O := rfl
    have hswitch : (key.ringSwitchOfBytesUsing Bitz.claimOf RingSwitch.Circuit.answer
        publicInputs (unhex c.proof)).runTables O
        = (key.ringSwitchOfBytes publicInputs (unhex c.proof)).runTables O := rfl
    rw [Option.bind_some, Option.bind_some, hrun, hswitch, Key.runTables_beepOfBytes,
      Option.map_map]
    cases (key.ringSwitchOfBytes publicInputs (unhex c.proof)).runTables O with
    | none => rfl
    | some result =>
      cases result with
      | error exchange => rfl
      | ok through => rfl

/-- **The run of the verifier on a capture accepted exactly if the verifier accepts the
capture's proof**, for the capture's public inputs. -/
theorem accepted_beepRun (c : Capture) (O : blake3.Tables) (key : Key) :
    Beep.accepted (c.beepRun O key) = true
      ↔ ∃ publicInputs, c.publicInputs? = some publicInputs
        ∧ (key.verify publicInputs (unhex c.proof)).runTables O = true := by
  unfold beepRun beepRunUsing
  cases c.publicInputs? with
  | none => simp [Beep.accepted]
  | some publicInputs =>
    have hrun : (key.beepOfBytesUsing Bitz.claimOf RingSwitch.Circuit.answer publicInputs
        (unhex c.proof)).runTables O
        = (key.beepOfBytes publicInputs (unhex c.proof)).runTables O := rfl
    rw [Option.bind_some, hrun]
    simp [Key.runTables_verify]

end Capture

end PQZcash.Hinoki
