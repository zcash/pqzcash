module

public import PQZcash.Hinoki.Capture.Blake3
public import PQZcash.Hinoki.Capture.Replay
public import PQZcash.Hinoki.Fixtures.Recovery.Honest.Fixture
meta import PQZcash.Hinoki.Capture.Blake3
meta import PQZcash.Hinoki.Fixtures.Recovery.Honest.Fixture

@[expose] public section

/-!
# The checks refuse changes to the accepted run

`Capture.replays` and `Capture.bindsStatement` hold of the capture in `Fixture.lean`. A check that
held of every capture would say nothing, so these tests change the capture in one place, and the
check then fails. The changes here are to the parts that only a full run has: the Merkle checks, the
chain of contexts, the seeds of the expanded streams, the binary and the batched claim, and the
parts that an accepted run must have. One changes the model and not the capture: with another
context string for the nodes of the Merkle trees, the checks against BLAKE3 fail. Another leaves out
the hash of an opened row, which `hashesAreBlake3` refuses. `RejectedWork/Negative.lean` changes the
circuit transcript, and `RejectedRingSwitch/Negative.lean` the reductions and the claims.
-/

namespace PQZcash.Hinoki.Fixtures.Recovery.Honest

open PQZcash.Hinoki PQZcash.Hinoki.Capture

-- With one digit of a sibling changed, the model hashes other nodes than the Rust did, so neither
-- Merkle check replays.
#guard
  (capture.openings.map fun o =>
    ({ o with siblings := flipDigit o.siblings 0 }).replays capture.answers.tables) =
      [false, false]

-- With one digit of an opened row changed, the model hashes another leaf than the Rust did.
#guard
  (capture.openings.map fun o =>
    ({ o with rows := flipDigit o.rows 0 }).replays capture.answers.tables) =
      [false, false]

-- A Merkle check that the model accepts does not replay as a rejected one.
#guard
  (capture.openings.map fun o =>
    ({ o with accepted := false }).replays capture.answers.tables) = [false, false]

-- Under another context string for the inner nodes of the Merkle trees, with every hash computed by
-- BLAKE3, neither Merkle check replays: the model's nodes are not the run's. So the checks depend
-- on the string.
#guard
  (capture.openings.map fun o =>
    o.replays (tablesWithNodeString "Halo2 BitZ codeword Merkle node v2")) =
      [false, false]

-- With the salt and the hash of the last opened row of the first Merkle check left out, an opened
-- row has no hash, and the recorded hashes are not accepted. A string of the capture has two digits
-- for each byte.
#guard
  ({ capture with openings := capture.openings.modifyHead fun o =>
      { o with
        salts := String.ofList (o.salts.toList.take (o.salts.length - 64))
        leafHashes := String.ofList (o.leafHashes.toList.take (o.leafHashes.length - 64)) }
    }).hashesAreBlake3 = false

/-- The capture with one digit of the packed claim's context changed. -/
def changedContext : Capture :=
  let claims : Claims := capture.claims
  let packed : Option PackedClaim := claims.packed.map fun (packed : PackedClaim) =>
    { packed with context := flipDigit packed.context 0 }
  { capture with claims := { claims with packed := packed } }

-- With another context in the packed claim, the opening is not bound to the ring switch.
#guard changedContext.bindsOpening = false

-- With another root in the proof, the circuit transcript does not start as the statement says.
#guard
  ({ capture with proof := flipDigit capture.proof 0 }).bindsCircuit = false

-- With another root in the proof, the transcripts of the opening do not start with the proof's root
-- either.
#guard
  ({ capture with proof := flipDigit capture.proof 0 }).bindsOpening = false

-- With another seed, the mixer does not expand the seed that the proof carries.
#guard
  ({ capture with
      mixer := capture.mixer.map fun (mixer : ExpansionCapture) =>
        { mixer with seed := flipDigit mixer.seed 0 } }).bindsOpening = false

-- With another seed, the binding weights do not expand what the ring switch sampled for them.
#guard
  ({ capture with
      bindingWeights := capture.bindingWeights.map fun (weights : ExpansionCapture) =>
        { weights with seed := flipDigit weights.seed 0 } }).bindsOpening = false

/-- The capture with only the first 100 bytes of its proof. -/
def shortProof : Capture :=
  { capture with proof := String.ofList (capture.proof.toList.take 200) }

-- A proof that stops short of a value has no such value, so no statement about the value holds of a
-- short proof by default. The first field element of the Pallas reduction is past the first 100
-- bytes.
#guard shortProof.firstPallasElement? = none

-- Nor has the short proof a first column of the bit sumcheck.
#guard shortProof.firstColumn? = none

-- Nor has it the BitZ reduction's part.
#guard shortProof.reductionStream?.isNone = true

/-- The accepted capture without the stream of its mask mixer. -/
def missingMixer : Capture := { capture with mixer := none }

/-- An accepted run expanded the mixer of the opening's mask, so a capture without it does not
agree. The check that the mixer expands the proof's seed has nothing to check there, and would
pass it. -/
theorem missing_mixer_not_agrees : missingMixer.stagesAgree = false := by decide +kernel

/-- The accepted capture without its last transcript, the one of the witness binding. -/
def missingWitnessBinding : Capture := { capture with transcripts := capture.transcripts.take 4 }

/-- An accepted run made the transcript of the witness binding, so a capture without it does not
agree. -/
theorem missing_witness_binding_not_agrees : missingWitnessBinding.stagesAgree = false := by
  decide +kernel

/-- The accepted capture without the claims of its levels and without their Merkle checks. -/
def missingLevels : Capture :=
  let claims : Claims := capture.claims
  { capture with claims := { claims with levels := [] }, openings := [] }

/-- An accepted run has a level, so a capture with none does not agree. -/
theorem missing_levels_not_agree : missingLevels.stagesAgree = false := by decide +kernel

/-- The capture with one digit of entry 5 of the first column table changed. Entry 5 is not
sampled, so only the evaluation tells. -/
def changedColumn : Capture :=
  let claims : Claims := capture.claims
  let change (claim : SumClaim) : SumClaim :=
    { claim with terms := claim.terms.modifyHead fun term =>
      { term with columns :=
        { term.columns with entries := term.columns.entries.map (flipDigit · (32 * 5)) } } }
  { capture with claims := { claims with arithmetic := claims.arithmetic.map change } }

-- A table held in full whose entries are not those of its fingerprint does not agree.
#guard changedColumn.tablesAgree = false

/-- The capture with its three sum claims changed, each by its own function. -/
def withSumClaims (arithmetic binary batched : SumClaim → SumClaim) : Capture :=
  let claims : Claims := capture.claims
  { capture with claims := { claims with
      arithmetic := claims.arithmetic.map arithmetic
      binary := claims.binary.map binary
      batched := claims.batched.map batched } }

-- An evaluation of the arithmetic claim that is not the evaluation of its terms does not agree.
#guard
  (withSumClaims (fun claim => { claim with evaluation := flipDigit claim.evaluation 0 }) id
    id).tablesAgree = false

-- The fixture holds no entries of a row table to check its fingerprint against. The fingerprint
-- still enters the evaluation of the arithmetic claim, so a changed one does not agree.
#guard
  (withSumClaims (fun claim => { claim with terms := claim.terms.modifyHead fun term =>
    { term with rows := { term.rows with evaluation := flipDigit term.rows.evaluation 0 } } })
    id id).tablesAgree = false

-- A point with coordinates for the rows alone is not one for the grid, so nothing agrees at it.
#guard
  ({ capture with
      tablePoint := String.ofList (capture.tablePoint.toList.take (32 * 16)) }).tablesAgree =
    false

-- With another evaluation of the binary claim, the batched claim is not the sum.
#guard
  (withSumClaims id (fun claim => { claim with evaluation := flipDigit claim.evaluation 0 })
    id).batchAgrees = false

-- With another target of the batched claim, it is not the sum.
#guard
  (withSumClaims id id fun claim =>
    { claim with target := flipDigit claim.target 0 }).batchAgrees = false

-- With another mask weight in the batched claim, it is not the sum.
#guard
  (withSumClaims id id fun claim =>
    { claim with maskWeights := flipDigit claim.maskWeights 0 }).batchAgrees = false

-- The binary claim has no table, so a batched claim with one more term than the arithmetic claim is
-- not the sum.
#guard
  (withSumClaims id id fun claim =>
    { claim with terms := claim.terms ++ claim.terms.take 1 }).batchAgrees = false

-- With another target of the arithmetic claim, the ring switch did not absorb the two targets one
-- after the other, so it sampled no challenge to batch them with.
#guard
  (withSumClaims (fun claim => { claim with target := flipDigit claim.target 0 }) id
    id).batchAgrees = false

-- Without the binary claim, the batched claim would have to be the arithmetic one, and it is not.
#guard
  (let claims : Claims := capture.claims
   ({ capture with claims := { claims with binary := none } } : Capture)).batchAgrees =
    false

end PQZcash.Hinoki.Fixtures.Recovery.Honest
