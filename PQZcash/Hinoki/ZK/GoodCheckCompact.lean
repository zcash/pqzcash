module

public import PQZcash.Hinoki.ZK.CompactS
public import PQZcash.Hinoki.ZK.PruneCheck

@[expose] public section

/-!
# The computable test as the late check of the placement S

`CompactS.checkOf` is the public check of the compact game: `Prune.goodCheckPruned` at the coins
of the frame and the extended weights of the query. `goodCheckPruned` is the test
`GoodCheck.goodCheck` with one change: the singles of level 1 whose value functional is an
opened column of level 1 are dropped before the rank test (`PruneCheck.lean`). This file says
nothing about how often the check passes.
-/

namespace PQZcash.Hinoki.ZK.CompactS

open PQZcash.Oracle LinearMap Module Fold Peel Level Disclosures LayoutS Interactive

variable {B : Type*} [Field B] [DecidableEq B] {G : Geometry} {Hd OC : Type*}
  {S : Placement G} {ι Pub : Type*} [Fintype ι] [DecidableEq ι]

/-- The public check of the placement S on a final public state: `Prune.goodCheckPruned` at the
coins that the frame `F` reads from the header and the coins of the opening, for the extended
weights of the query. -/
def checkOf (D : DataLayout S ι) (F : Frame B G Hd OC) (ℓ : Pub → Dual B (ι → B)) :
    Hd → (Fin G.pins → B) → Hd × Pub × OC → Bool :=
  fun hd _ v => Prune.goodCheckPruned S (F.coins hd v.2.2) (D.extend (ℓ v.2.1))

end PQZcash.Hinoki.ZK.CompactS
