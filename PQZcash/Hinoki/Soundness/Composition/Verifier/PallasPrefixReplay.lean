module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasBatch
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasReplay

@[expose] public section

/-!
# The parts of the masked Pallas exchange before its challenges replay

The steps that `PallasAt` names (the exchange before a challenge of the gate sumcheck, of the
projection, of the batch of the forms, and of the check of the products in one batch) replay
from their history and read a start of the Pallas stream (`PallasReplays`). The proofs follow
those of `Recorded` in `PallasNamed.lean`, `PallasBatched.lean`, `PallasGate.lean`,
`PallasEnds.lean` and `PallasBatch.lean`.
-/

namespace PQZcash.Hinoki.Composition

open CompElliptic.Fields.Pasta
open Pallas (Affine Exchange)

/-- The masked coefficients of a round replay. -/
theorem pallasReplays_gateMessages (r : Relation) : PallasReplays (gateMessages r) := by
  unfold gateMessages
  pallas_replays

/-- A round of the gate sumcheck replays. -/
theorem pallasReplays_gateRound (r : Relation) (state : Affine × Array Fp) :
    PallasReplays (gateRound r state) := by
  unfold gateRound
  refine (pallasReplays_gateMessages r).bind fun _ => ?_
  pallas_replays

/-- The first rounds of the gate sumcheck replay. -/
theorem pallasReplays_gateRoundsBefore (r : Relation) (claim : Affine) (i : ℕ) :
    PallasReplays (gateRoundsBefore r claim i) :=
  PallasReplays.forIn _ (fun _ state => pallasReplays_gateRound r state) _

/-- The exchange of the gate sumcheck before the challenge of a round replays. -/
theorem pallasReplays_gateRoundPrefix (r : Relation) (claim : Affine) (i : ℕ) :
    PallasReplays (gateRoundPrefix r claim i) :=
  (pallasReplays_gateRoundsBefore r claim i).bind fun _ =>
    (pallasReplays_gateMessages r).bind fun _ => PallasReplays.pure _

/-- **The exchange before the challenge of a round of the gate sumcheck replays.** -/
theorem pallasReplays_gatePrefix (r : Relation) (i : ℕ) (batch : Pallas.Batch) :
    PallasReplays (gatePrefix r i batch) :=
  pallasReplays_message.bind fun _ => pallasReplays_gateRoundPrefix r _ i

/-- **The exchange before the challenge of the projection replays.** -/
theorem pallasReplays_projectionPrefix (r : Relation) (batch : Pallas.Batch) :
    PallasReplays (projectionPrefix r batch) :=
  pallasReplays_message.bind fun _ =>
    (pallasReplays_gateRounds r _).bind fun _ => PallasReplays.pure _

/-- **The exchange before its last challenge replays.** -/
theorem pallasReplays_formsPrefix (r : Relation) (batch : Pallas.Batch) :
    PallasReplays (formsPrefix r batch) :=
  (pallasReplays_projectionPrefix r batch).bind fun _ =>
    pallasReplays_grind.bind fun _ =>
      pallasReplays_finishPrefix.bind fun _ => PallasReplays.pure _

/-- The first coordinates of the mix of the batch replay. -/
theorem pallasReplays_batchMix (n : ℕ) : PallasReplays (batchMix n) := by
  unfold batchMix
  pallas_replays

/-- A round of the batch's sumcheck replays. -/
theorem pallasReplays_batchRound (layout : PallasLayout) (round : ℕ)
    (state : Affine × Array Fp) : PallasReplays (batchRound layout round state) := by
  unfold batchRound
  pallas_replays

/-- The first rounds of the batch's sumcheck replay. -/
theorem pallasReplays_batchRoundsBefore (layout : PallasLayout) (claim : Affine) (i : ℕ) :
    PallasReplays (batchRoundsBefore layout claim i) :=
  PallasReplays.forIn _ (fun round state => pallasReplays_batchRound layout round state) _

/-- The exchange of the batch's sumcheck before the challenge of a round replays. -/
theorem pallasReplays_batchRoundPrefix (layout : PallasLayout) (claim : Affine) (i : ℕ) :
    PallasReplays (batchRoundPrefix layout claim i) := by
  unfold batchRoundPrefix
  refine (pallasReplays_batchRoundsBefore layout claim i).bind fun _ => ?_
  pallas_replays

/-- The exchange of the check before the challenge of a round replays. -/
theorem pallasReplays_batchRoundPart (layout : PallasLayout) (i : ℕ) :
    PallasReplays (batchRoundPart layout i) :=
  (pallasReplays_batchMix _).bind fun _ => (pallasReplays_batchRoundPrefix _ _ _).bind fun _ =>
    PallasReplays.pure _

/-- **The exchange before a part of the check of the products in one batch replays**, if the
part does. -/
theorem pallasReplays_batchPrefix {α : Type} (r : Relation) {part : Pallas.Step α}
    (hpart : PallasReplays part) (batch : Pallas.Batch) :
    PallasReplays (batchPrefix r part batch) :=
  pallasReplays_message.bind fun _ => (pallasReplays_gateRounds r _).bind fun _ =>
    pallasReplays_grind.bind fun _ => hpart

end PQZcash.Hinoki.Composition
