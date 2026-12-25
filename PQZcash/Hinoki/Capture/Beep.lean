import PQZcash.Hinoki.Beep.Opening
import PQZcash.Hinoki.Capture.Blake3
import PQZcash.Hinoki.Capture.Key
import PQZcash.Hinoki.Capture.RingSwitch

/-!
# The BEEP opening, compared with a run

The seventh stage of Hinoki's verifier opens the packed claim that the ring switch leaves
(`PQZcash/Hinoki/Beep/Opening.lean`). This file runs that stage for a key on a recorded run, and
compares what it leaves with what the run records: the two transcripts of the opening, the claim
of each level, each Merkle check, and where a refused run stopped.

## Where the packed claim comes from

The stage before the opening, the ring switch, is not joined to it here. So the packed claim is
read from the recorded run (`Capture.packedClaim?`), and so is the place where the opening's
part of the proof starts, from the key's layout (`Key.openingPrefix?`):

* the root, the context and the target are those of the recorded packed claim;
* the mixer seed and the binding evaluations are the proof's;
* the weights are the last ones, one for each data word, that the recorded transcript of the
  opening absorbed after its header (`Capture.openedWeights`).

A run that records no packed claim did not get to the opening, and has nothing to run.

So the comparison of the opening's transcript is of two kinds. The weights of the data words
are read from the recorded stream and absorbed again, which compares that part of the stream
with itself: nothing here rederives them. Everything else in the stream is derived: the frame,
the weights of the pads, which the mixer gives, every challenge, every nonce and every message
that the opening reads from the proof, and the rows that it reconstructs.

## The oracles

The opening's transcript of an accepted run hashes 883 KB, and a challenge or a proof of work
hashes all that it has absorbed so far: 216 times in that run. The key check runs the stage
with BLAKE3 for the oracles, with the work of each recorded stream shared between its prefixes
(`Capture.sharingTables`), which changes no answer: `Capture.beepRunShared_eq` says that it is
the run against `blake3Tables`.

The specification, `writeups/PIOP.md` of halo2, does not say what a run records. The records
follow the Rust alone: `LevelClaim` and `OpeningCapture` in
`halo2_proofs/src/plonk/hinoki/fingerprint/`, which `prove_or_verify` fills in
`halo2_proofs/src/plonk/hinoki/pcs/beep/mod.rs`.
-/

namespace PQZcash.Hinoki

open CompPoly CompPoly.DelimitedCodec PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Capture

/-- **The packed claim that a run records**, for the run's decoded proof. The root, the context
and the target are the recorded claim's, the mixer seed and the binding evaluations are the
proof's, and the weights are the last ones that the recorded transcript of the opening absorbed
after its header, as many as the recorded claim has. It is `none` if the run records no packed
claim, or if a part of it does not have its length. -/
def packedClaim? (c : Capture) (proof : Proof) : Option Beep.PackedClaim :=
  c.claims.packed.bind fun packed =>
    ((unhex? packed.root).bind (vectorOfList? 32)).bind fun root =>
      ((unhex? packed.context).bind (vectorOfList? 32)).bind fun context =>
        (unhex? packed.target).bind fun target =>
          let weights := c.openedWeights
          if target.length = 16 ∧ packed.weights ≤ weights.length
              ∧ weights.all (·.length == 16) then
            some
              { root := root
                mixerSeed := proof.mixerSeed
                bindingValues := proof.bindingValues
                context := context
                weights := ((weights.drop (weights.length - packed.weights)).map f128).toArray
                target := f128 target }
          else none

/-- **What the opening for a key leaves on a run**, for the oracles `O` and within bounds:
`Key.beepOpeningWithin` on the packed claim that the run records and on the bytes of the proof's
opening stream after the part of the stages before. It is `none` if the run records no packed
claim, if its proof does not decode for the key, or if the key has no layout or no policy. If
not, it is what the opening leaves, or the state where it was refused. -/
def beepRunWithin (c : Capture) (bounds : Beep.Bounds) (O : blake3.Tables) (key : Key) :
    Option (Except Beep.Refusal Beep.Output) :=
  (key.decodeProof? (unhex c.proof)).bind fun proof =>
    (c.packedClaim? proof).bind fun claim =>
      key.openingPrefix?.bind fun before =>
        (key.beepOpeningWithin bounds claim (proof.opening.drop before)).runTables O

/-- **What the opening for a key leaves on a run**, for the oracles `O`: within the verifier's
bounds. -/
def beepRun (c : Capture) (O : blake3.Tables) (key : Key) :
    Option (Except Beep.Refusal Beep.Output) :=
  c.beepRunWithin Beep.bounds O key

/-- What the opening for a key leaves on a run, with BLAKE3 for the oracles, computed with the
work of each recorded stream shared between its prefixes. -/
def beepRunShared (c : Capture) (key : Key) : Option (Except Beep.Refusal Beep.Output) :=
  c.beepRun (sharingTables c.sharedStreams) key

/-- **The run with the shared work is the run with BLAKE3 for the oracles.** -/
theorem beepRunShared_eq (c : Capture) (key : Key) :
    c.beepRunShared key = c.beepRun blake3Tables key := by
  rw [beepRunShared, sharingTables_eq]

/-- **Whether the claim of a level is the recorded one**: the root, the challenges of the folds,
the running claim, and the positions of the queries. -/
def levelMatches (recorded : LevelClaim) (level : Beep.LevelClaim) : Bool :=
  unhex? recorded.root == some level.root.toList
    && unhex? recorded.foldPoint == some (level.foldPoint.flatMap Beep.fieldBytes)
    && unhex? recorded.claim == some (Beep.fieldBytes level.claim)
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
      == some (check.opening.rows.flatMap fun row => row.row.flatMap Beep.fieldBytes)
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

/-- **The BEEP opening for a key agrees with the run**, with BLAKE3 for the oracles: the stage
is run on the packed claim that the run records (`beepRunShared`), and what it leaves is what the
run did (`beepMatches`).

This names the comparison. The key check evaluates its two parts itself, since it compares the
one run with several changed captures too. -/
def beepAgrees (c : Capture) (key : Key) : Bool := c.beepMatches (c.beepRunShared key)

end Capture

end PQZcash.Hinoki
