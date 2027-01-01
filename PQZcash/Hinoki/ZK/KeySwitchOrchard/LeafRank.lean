module

public import PQZcash.Hinoki.ZK.LeafRankMembers
public import PQZcash.Hinoki.ZK.KeySwitchOrchard.Opening

@[expose] public section

/-!
# The rank of a closed column of the first tree, at the Orchard key switch

`LeafRankMembers.lean` states the room condition `LeafRoom` and proves from it, for any geometry
and placement, a lower bound on the rank of a closed column of level 0 modulo the view and a
bound on a guess of that column. This file gives `LeafRoom` at the opening of the Orchard key
switch (`KeySwitchOrchard/Opening.lean`) and states the two consequences there. The first tree
has no salts. No proof of a general theorem is repeated.

The room is `queries₀ + pins + deep₀[0] + 1 = 37 + 2 + 3 + 1 = 43` of the 80 cube coefficients
of a lane of level 0.

The rank bound holds for all coins, at a position that is not opened, for query weights that
vanish on the cube words. It is linear algebra about the pads, not a hiding statement. The
geometry is a literal copied from a key probe.
-/

namespace PQZcash.Hinoki.ZK.LeafRank

open PQZcash.Oracle PQZcash.Fields LinearMap Module Submodule Level Disclosures LayoutS Novel
  NovelCoins GoodProb Fibre
open scoped ENNReal


/-- **The room at the Orchard key switch**: 43 of 80. The opened positions, the binding
points, the DEEP points of the first round and one closed position fit on the cube of a lane. -/
theorem keySwitchOrchard_leafRoom : LeafRoom Geometry.keySwitchOrchard keySwitchOrchardS where
  lanes₀ := rfl
  cube_first := keySwitchOrchardS_cube_first
  room := by decide
  pair := by decide
  size := by decide

/-- **At the Orchard key switch, a closed column of level 0 has rank at least `8 -
coinHits` modulo the view.** `LeafRoom.leaf_rank_capstone` at this opening, with the view itself for
`A`. -/
theorem keySwitchOrchard_leaf_rank_capstone (raw : Raw F128 Geometry.keySwitchOrchard)
    (ℓ' : Dual F128 (Words F128 Geometry.keySwitchOrchard))
    (hℓ' : ∀ v ∈ cubeWords keySwitchOrchardS, ℓ' v = 0) (x : F128) (hx : ∀ a, raw.pos₀ a ≠ x) :
    8 ≤ coinHits raw ⟨0, by decide⟩ x +
      finrank F128 ↥((ker (view (novelCoins beta128 raw) ℓ' ∘ₗ P keySwitchOrchardS)).map
        (columnAt beta128 x ∘ₗ P keySwitchOrchardS)) :=
  keySwitchOrchard_leafRoom.leaf_rank_capstone raw ℓ' hℓ' ⟨0, by decide⟩ rfl x hx _ inf_le_left

/-- **At the Orchard key switch, a guess of a closed column of level 0 from the view of
the compact game is right with probability at most `|F128| ^ -(8 - j)`**, relative to an event `E`
of the view on which `x` is closed and at most `j` field coins fall on `x`. It is
`LeafRoom.leaf_guess_prob_le` at this opening. -/
theorem keySwitchOrchard_leaf_guess_prob_le
    (J₀ : Words F128 Geometry.keySwitchOrchard →ₗ[F128] (Fin Geometry.keySwitchOrchard.pins → F128))
    (raw : (Fin Geometry.keySwitchOrchard.pins → F128) → Raw F128 Geometry.keySwitchOrchard)
    (hJ : ∀ h, J (novelCoins beta128 (raw h)) = J₀)
    (ℓ' : (Fin Geometry.keySwitchOrchard.pins → F128) →
      Dual F128 (Words F128 Geometry.keySwitchOrchard))
    (hℓ' : ∀ h, ∀ v ∈ cubeWords keySwitchOrchardS, ℓ' h v = 0) (x : F128) (j : ℕ)
    (E : (Fin Geometry.keySwitchOrchard.pins → F128) ×
      (Fin Geometry.keySwitchOrchard.laterCount → F128) → Prop)
    (hE : ∀ ω, E ω →
      (∀ a, (raw ω.1).pos₀ a ≠ x) ∧ coinHits (raw ω.1) ⟨0, by decide⟩ x ≤ j)
    (w₀ : Words F128 Geometry.keySwitchOrchard)
    (g : (Fin Geometry.keySwitchOrchard.pins → F128) ×
      (Fin Geometry.keySwitchOrchard.laterCount → F128) → Tab Geometry.keySwitchOrchard.lanes₀ F128)
          :
    (uniform (keySwitchOrchardS.PadIdx → F128)).toOuterMeasure
        {p | E (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
            (P keySwitchOrchardS) w₀ p) ∧
          columnAt beta128 x (w₀ + P keySwitchOrchardS p) =
            g (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
              (P keySwitchOrchardS) w₀ p)} ≤
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ (8 - j) *
        (uniform (keySwitchOrchardS.PadIdx → F128)).toOuterMeasure
          {p | E (stagedView J₀ (fun h => LmapC (novelCoins beta128 (raw h)) (ℓ' h))
            (P keySwitchOrchardS) w₀ p)} :=
  keySwitchOrchard_leafRoom.leaf_guess_prob_le J₀ raw hJ ℓ' hℓ' ⟨0, by decide⟩ rfl x j E hE w₀ g

end PQZcash.Hinoki.ZK.LeafRank
