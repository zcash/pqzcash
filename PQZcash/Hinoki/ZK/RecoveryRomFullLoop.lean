module

public import PQZcash.Hinoki.ZK.Blake2sChainsBridge
public import PQZcash.Hinoki.ZK.PositionsLoopSqueeze
public import PQZcash.Hinoki.ZK.SaltSeedBlake2s

@[expose] public section

/-!
# The hashed prover with loops, in the format of a layout by rules

`loopProver₃` (`PositionsLoop.lean`) is a prover of `blake2sFormat₃`, which has one context.
`rulesLoopProver₃` is `rulesProver₃` with the same columns, messages and positions, for any rules
of the transcript. The two have the same view, by `rfl`, and the comparison of the loop
(`openView_loop_forget_eq`) and the bridge from the interleaved game
(`hint₃_of_interleaved_of_view`) read a prover through its view only.

## The empty message between two squeezes

A round of the game of the squeezes that is not the first of its group has no message, and its
encoding is the empty list. A round of a layout absorbs the messages `L.frame` of the encoding. For
a layout with `L.frame [] = []` such a round absorbs nothing, as in the Rust
(`transcript/mod.rs:81-83`). For a layout that frames the empty list as one message it absorbs an
empty message. The answer of the oracle is a block of 32 bytes for every length.

## What is not covered

No proof-of-work query. The loops have a cap. The state of the prover has uniform blocks that it
does not squeeze, as in `PositionsLoopSqueeze.lean`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

/-! ## The prover with the loop, in the format of a layout by rules -/

section Loop

variable {M Z Ω : Type} {h₁ h₂ : ℕ} (R : Rules₃)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : M → List UInt8)
  (opened₁R : List (M × Block) → List (M × Block) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (openedR : List (M × Block) → List (M × Block) → List (M × Block) → Z →
    Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (rowR : List (M × Block) → List (M × Block) → List (M × Block) → Z →
    Fin (2 ^ h₁ + 2 ^ h₂) → List F128)
  (G : Rounds.Prover Ω Block M Z) (rows₁ : Ω → Fin (2 ^ h₁) → List F128)
  (rows₂ : Ω → List Block → Fin (2 ^ h₂) → List F128) (n₁ n₂ n₃ : ℕ) {Aux β : Type}

/-- The hashed prover whose second and third stage end with a loop, in the format of a layout
by rules: `rulesProver₃` with the columns, messages and positions of `loopProver₃`. Its state is
the state of `G` and a shadow tape for each of the two stages. -/
def rulesLoopProver₃ :
    FSProver₃ (blake2sLayoutFormat₃ (R.layout h₁ h₂) paths₁ paths₂)
      (Ω × (Fin n₂ → Block) × (Fin n₃ → Block)) :=
  rulesProver₃ R h₁ h₂ paths₁ paths₂ (fun ω => rows₁ ω.1) (fun ω b₁ => rows₂ ω.1 b₁)
    (fun ω bs => ser (G.msg ω.1 bs))
    (fun ω (b₁ bs : List Block) => ser (G.msg ω.1 (b₁ ++ bs)))
    (fun ω (b₁ b₂ bs : List Block) => headMsg serO ser G ω.1 (b₁ ++ completeTape ω.2.1 b₂) bs)
    (fun ω (b₁ b₂ : List Block) =>
      opened₁R (G.rounds ω.1 [] b₁) (G.rounds ω.1 b₁ (completeTape ω.2.1 b₂)))
    (fun ω (b₁ b₂ b₃ : List Block) =>
      openedR (G.rounds ω.1 [] b₁) (G.rounds ω.1 b₁ (completeTape ω.2.1 b₂))
        (G.rounds ω.1 (b₁ ++ completeTape ω.2.1 b₂) (completeTape ω.2.2 b₃))
        (G.last ω.1 (b₁ ++ completeTape ω.2.1 b₂ ++ completeTape ω.2.2 b₃)))

end Loop

end PQZcash.Hinoki.ZK
