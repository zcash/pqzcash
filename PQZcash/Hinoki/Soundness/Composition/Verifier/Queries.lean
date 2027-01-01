module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Stages

@[expose] public section

/-!
# The queries of an accepted verifier

A challenge of a stage is tied to the log of the game by the query that sampled it, which is a
query of that stage's run. This file says that the queries of an accepted verifier are the
queries of its stages, one stage after another, so that a query of a stage is a query of the
verifier, and of the game.

* `Stages.Run.queries_verify`: for the stages of an accepted run, the queries of `Key.verify`
  are those of the start, of the masked Pallas reduction, of the bit sumcheck, of the BitZ
  reduction, of the ring switch and of the opening, in that order, each stage on what the stage
  before it left.

## What is proved

The equation of the two lists of queries, for the verifier's own definitions and any oracles.
Nothing here is about soundness.
-/

namespace PQZcash.Hinoki.Composition

open CompElliptic.Fields.Pasta
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

variable {scales : ℕ}

/-- **The queries of an accepted verifier are those of its stages**, in the order of the
stages, each on what the stage before it left. -/
theorem Stages.Run.queries_verify {O : blake3.Tables} {key : Key}
    {publicInputs : List (List Fp)} {bytes : List UInt8} {s : Stages}
    (h : s.Run O key scales publicInputs bytes) :
    (key.verifyWithin (SamplingLimits.reading scales) publicInputs bytes).queries O
      = (Verifier.start key.header publicInputs s.proof).queries O
        ++ (key.pallasReduction publicInputs s.proof s.start).queries O
        ++ (key.bitSumcheck s.pallas.batch.words s.proof s.pallas.transcript).queries O
        ++ (key.bitzReduction s.pallas.claim s.bits.terminal s.proof
          s.bits.transcript).queries O
        ++ (key.ringSwitch s.reduction s.proof).queries O
        ++ (key.beepOpeningWithin (SamplingLimits.reading scales).opening s.switched.packed
          s.switched.rest).queries O := by
  -- The run on bytes through each stage, and its queries, from the start on.
  have hstart : (key.startOfBytes publicInputs bytes).runTables O = some (s.proof, s.start) := by
    rw [Key.runTables_startOfBytes, h.decodes, Option.bind_some]
    simp only [h.takes, ↓reduceIte, h.starts, Option.map_some]
  have hstartQueries : (key.startOfBytes publicInputs bytes).queries O
      = (Verifier.start key.header publicInputs s.proof).queries O := by
    unfold Key.startOfBytes
    rw [h.decodes]
    show ((key.start publicInputs s.proof >>= fun transcript =>
      Pure.pure (transcript.map (s.proof, ·))) : Blake3Comp _).queries O = _
    rw [queries_bind, queries_pure, List.append_nil, Key.start]
    simp only [h.takes, ↓reduceIte]
  have hpallas : (key.pallasOfBytes publicInputs bytes).runTables O
      = some (.ok (s.proof, s.pallas)) := by
    rw [Key.runTables_pallasOfBytes, hstart, Option.map_some]
    dsimp only
    rw [h.pallas]
    rfl
  have hpallasQueries : (key.pallasOfBytes publicInputs bytes).queries O
      = (Verifier.start key.header publicInputs s.proof).queries O
        ++ (key.pallasReduction publicInputs s.proof s.start).queries O := by
    unfold Key.pallasOfBytes
    rw [queries_bind, hstart, hstartQueries]
    show _ ++ ((key.pallasReduction publicInputs s.proof s.start >>= fun result =>
      Pure.pure (some (result.map (s.proof, ·)))) : Blake3Comp _).queries O = _
    rw [queries_bind, queries_pure, List.append_nil]
  have hbits : (key.bitSumcheckOfBytes publicInputs bytes).runTables O
      = some (.ok { proof := s.proof, pallas := s.pallas, bits := .ok s.bits }) := by
    rw [Key.runTables_bitSumcheckOfBytes, hpallas, Option.map_some]
    simp only [Except.map, h.bits]
  have hbitsQueries : (key.bitSumcheckOfBytes publicInputs bytes).queries O
      = (Verifier.start key.header publicInputs s.proof).queries O
        ++ (key.pallasReduction publicInputs s.proof s.start).queries O
        ++ (key.bitSumcheck s.pallas.batch.words s.proof s.pallas.transcript).queries O := by
    unfold Key.bitSumcheckOfBytes
    rw [queries_bind, hpallas, hpallasQueries]
    show _ ++ ((key.bitSumcheck s.pallas.batch.words s.proof s.pallas.transcript >>= fun bits =>
      Pure.pure (some (.ok { proof := s.proof, pallas := s.pallas, bits := bits })))
        : Blake3Comp (Option (Except Pallas.Exchange BitSumcheck.Run))).queries O = _
    rw [queries_bind, queries_pure, List.append_nil]
  have hbitz : (key.bitzOfBytes publicInputs bytes).runTables O
      = some (.ok { through := { proof := s.proof, pallas := s.pallas, bits := .ok s.bits }
                    reduction := some (.ok s.reduction) }) := by
    rw [Key.runTables_bitzOfBytes, hbits, Option.map_some]
    simp only [Except.map, h.reduction]
  have hbitzQueries : (key.bitzOfBytes publicInputs bytes).queries O
      = (Verifier.start key.header publicInputs s.proof).queries O
        ++ (key.pallasReduction publicInputs s.proof s.start).queries O
        ++ (key.bitSumcheck s.pallas.batch.words s.proof s.pallas.transcript).queries O
        ++ (key.bitzReduction s.pallas.claim s.bits.terminal s.proof
          s.bits.transcript).queries O := by
    unfold Key.bitzOfBytes Key.bitzOfBytesUsing
    rw [queries_bind, hbits, hbitsQueries]
    dsimp only
    rw [queries_bind, queries_pure, List.append_nil]
    rfl
  have hswitch : (key.ringSwitchOfBytes publicInputs bytes).runTables O
      = some (.ok { through := { through := { proof := s.proof, pallas := s.pallas,
                                              bits := .ok s.bits }
                                 reduction := some (.ok s.reduction) }
                    switch := some (.ok s.switched) }) := by
    rw [Key.runTables_ringSwitchOfBytes, hbitz, Option.map_some]
    simp only [Except.map, h.switched]
  have hswitchQueries : (key.ringSwitchOfBytes publicInputs bytes).queries O
      = (Verifier.start key.header publicInputs s.proof).queries O
        ++ (key.pallasReduction publicInputs s.proof s.start).queries O
        ++ (key.bitSumcheck s.pallas.batch.words s.proof s.pallas.transcript).queries O
        ++ (key.bitzReduction s.pallas.claim s.bits.terminal s.proof
          s.bits.transcript).queries O
        ++ (key.ringSwitch s.reduction s.proof).queries O := by
    unfold Key.ringSwitchOfBytes Key.ringSwitchOfBytesUsing
    have hsame : (key.bitzOfBytesUsing Bitz.claimOf publicInputs bytes)
        = key.bitzOfBytes publicInputs bytes := rfl
    rw [queries_bind, hsame, hbitz, hbitzQueries]
    dsimp only
    rw [queries_bind, queries_pure, List.append_nil]
    rfl
  unfold Key.verifyWithin Key.beepOfBytesWithin
  have hsame : key.ringSwitchOfBytesWithin (SamplingLimits.reading scales) publicInputs bytes
      = key.ringSwitchOfBytes publicInputs bytes := rfl
  rw [queries_bind, queries_pure, List.append_nil, queries_bind, hsame, hswitch, hswitchQueries]
  dsimp only
  rw [queries_bind, queries_pure, List.append_nil]

end PQZcash.Hinoki.Composition
