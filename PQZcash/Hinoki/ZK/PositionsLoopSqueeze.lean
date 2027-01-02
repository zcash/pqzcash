module

public import PQZcash.Hinoki.ZK.PositionsLoop
public import PQZcash.Hinoki.ZK.SqueezeRounds

@[expose] public section

/-!
# One round for each squeeze, with loops, over BLAKE2s

`SqueezeRounds.lean` turns a game whose challenge of a round is a group of coins into a game
with one round for each squeeze. `PositionsLoop.lean` lets the second and third stage of a
hashed prover end with a loop of squeezes. This file composes the two.

The game of the groups `G` has a wide challenge of `k` blocks in each round. Its rounds are in
three stages, with the widths `ws₁`, `ws₂` and `ws₃`: round `i` squeezes `ws i` blocks. The
width of the last round of the second and of the third stage is the cap of its loop. The
hashed prover is `loopProver₃` of the game of the squeezes `G.squeeze halt ws`: one hash call
for each squeeze, an empty message between the squeezes of one round, and the chains of the
second and third stage stopped by `d₂` and `d₃`.

## The interactive statement

The endpoints ask for a statement about the game of the groups `G`: what is kept of one interleaved
attempt of `G`, of `ws.length` rounds, is within `εint` of the simulator.
`stageView_splitView_unflag` relates the view of the squeezes, cut in stages, to the view of the
groups.

## The state of the prover

The state has a state of `G`, a wide challenge for each round (`SqueezeRounds.lean`) and a tape for
each of the two loops (`PositionsLoop.lean`), all uniform. The prover completes what it squeezed by
them. Nothing here says that `G` does not read them. That the hashed prover of the Recovery proof
does not read them is proved in `ShadowFreeWork.lean` (`workProver₃_sameRuns_rust`). The endpoint
without shadow blocks is in `RecoveryRomWorkPlain.lean`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

/-- **A reader that does not read the flags reads the same from the view of the squeezes for
every stop.** -/
theorem stageView_splitView_unflag {M Z V : Type} {k : ℕ}
    (toView : List ((Option M × Bool) × Block) → List ((Option M × Bool) × Block) →
      List ((Option M × Bool) × Block) → Z → V)
    (hto : ∀ t₁ t₂ t₃ z, toView (t₁.map Rounds.unflag) (t₂.map Rounds.unflag)
      (t₃.map Rounds.unflag) z = toView t₁ t₂ t₃ z)
    (halt : List (M × (Fin k → Block)) → Bool) (ws : List ℕ) (n₁ n₂ : ℕ)
    (v : Rounds.View M (Fin k → Block) Z) :
    stageView toView n₁ n₂ (Rounds.splitView (fun _ => false) ws v) =
      stageView toView n₁ n₂ (Rounds.splitView halt ws v) := by
  unfold stageView Rounds.splitView
  rw [← Rounds.splitRounds_map_unflag halt ws [] [] v.1, ← List.map_take, ← List.map_drop,
    ← List.map_drop, ← List.map_take]
  exact hto _ _ _ _

end PQZcash.Hinoki.ZK
