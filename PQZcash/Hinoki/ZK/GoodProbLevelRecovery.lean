module

public import PQZcash.Hinoki.ZK.GoodProbAssembled
public import PQZcash.Hinoki.ZK.GoodProbLevelNovel

@[expose] public section

/-!
# The positions at which the part of level 1 without a coin fails

`coinFreeBad β S N₀ N₁` is the set of the opened positions at which `CoinFree` fails for all
the singles of the opened positions of level 0: the part of `Level.Good` at level 1 that
reads no field coin. It depends on the basis, the placement and the positions only.

The public check `Prune.goodCheckPruned` tests fewer singles, and its set
`Prune.coinFreeBadPruned` (`PruneComplete.lean`) is contained in `coinFreeBad`. So the bound
`CoinFreeBound.recovery_coinFreeBad_prob_le` on `coinFreeBad` is a bound for it. The bounds on
how often the check fails are in `PruneComplete.lean` and `PruneStruct.lean`. This file is
part of the completeness of the retry policy and says nothing about hiding.
-/

namespace PQZcash.Hinoki.ZK.GoodProb

open PQZcash.Oracle PQZcash.Fields LinearMap Module Level Disclosures LayoutS GoodCheck
  NovelCoins Novel
open scoped ENNReal

section Defs

variable {B : Type*} [Field B] (β : ℕ → B) {G : Geometry}

/-- The opened positions at which the part of `Level.Good` at level 1 that reads no field
coin fails. -/
def coinFreeBad (S : Placement G) (N₀ N₁ : ℕ) :
    Set (PosSet N₀ G.queries₀ × PosSet N₁ G.queries₁) :=
  {s | ¬ CoinFree (lowFinal S) (rows₁ β G (posOf β s.2)) (fixedSingles β G (posOf β s.1))}

end Defs

end PQZcash.Hinoki.ZK.GoodProb
