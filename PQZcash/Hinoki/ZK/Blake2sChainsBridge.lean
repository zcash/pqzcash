module

public import PQZcash.Hinoki.ZK.Blake2sChains
public import PQZcash.Hinoki.ZK.Blake2sOpenBridge

@[expose] public section

/-!
# The hashed prover of a game in rounds, for a transcript layout by rules

`Blake2sOpenBridge.lean` has the hashed prover of a prover in rounds over `blake2sFormat₃`: one
context and one list of steps. `rulesRoundsProver₃` is `rulesProver₃` (`Blake2sChains.lean`) for the
same columns and encoded messages, in the format of any layout by rules (`Rules₃`). Its view is the
view of `blake2sRoundsProver₃`, by `rfl`. The game in rounds, the encodings `ser` and `serO`, the
readers and the view `blake2sStageView` are those of `Blake2sOpenBridge.lean`: they do not read the
layout.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

section Prover

variable {M Z Ω : Type} {h₁ h₂ : ℕ} (R : Rules₃)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : M → List UInt8)
  (opened₁R : List (M × Block) → List (M × Block) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (openedR : List (M × Block) → List (M × Block) → List (M × Block) → Z →
    Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (rowR : List (M × Block) → List (M × Block) → List (M × Block) → Z →
    Fin (2 ^ h₁ + 2 ^ h₂) → List F128)
  (G : Rounds.Prover Ω Block M Z) (rows₁ : Ω → Fin (2 ^ h₁) → List F128)
  (rows₂ : Ω → List Block → Fin (2 ^ h₂) → List F128) {Aux β : Type}

/-- The hashed prover with an early opening of a prover in rounds, in the format of a layout by
rules: `rulesProver₃` with the columns `rows₁` and `rows₂`, the encoded messages of `G`, and the
positions that `opened₁R` and `openedR` read from its rounds. -/
def rulesRoundsProver₃ : FSProver₃ (blake2sLayoutFormat₃ (R.layout h₁ h₂) paths₁ paths₂) Ω :=
  rulesProver₃ R h₁ h₂ paths₁ paths₂ rows₁ rows₂ (fun ω bs => ser (G.msg ω bs))
    (fun ω (b₁ bs : List Block) => ser (G.msg ω (b₁ ++ bs)))
    (fun ω (b₁ b₂ bs : List Block) => headMsg serO ser G ω (b₁ ++ b₂) bs)
    (fun ω (b₁ b₂ : List Block) => opened₁R (G.rounds ω [] b₁) (G.rounds ω b₁ b₂))
    (fun ω (b₁ b₂ b₃ : List Block) => openedR (G.rounds ω [] b₁) (G.rounds ω b₁ b₂)
      (G.rounds ω (b₁ ++ b₂) b₃) (G.last ω (b₁ ++ b₂ ++ b₃)))

end Prover

end PQZcash.Hinoki.ZK
