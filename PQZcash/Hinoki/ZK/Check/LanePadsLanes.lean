module

public import PQZcash.Hinoki.ZK.Check.LanePads
public import PQZcash.Hinoki.ZK.LayoutSFamilyLanes

@[expose] public section

/-!
# Exact coverage for a member of the family without block pads, for any number of lanes at level 1

`Check/LanePads.lean` proves `ExactCoverageRare` with no excepted pattern for every placement S
with no block-pad block and the conditions `CheckRoom₀`. Its statements take any geometry, so
they hold for 16 lanes at level 1 as they stand. This file states them for a member of the
family of `LayoutSFamilyLanes.lean`, where the two hypotheses are conditions on numbers.

## Results

For a member `A` of `LayoutS.FamilyL G` whose lane-pad blocks run up to the last final word
(`A.laneEnd = G.finalWords`):

* `FamilyL.checkRoom₀`: `CheckRoom₀` from the conditions on the numbers of the geometry and
  the cube blocks of the member.
* `FamilyL.exactCoverageRare_lanePads`: `ExactCoverageRare` with the empty set of excepted
  patterns and the bound `level₀Bound G`.
* `FamilyL.checkFailsRare_exact_lanePads`: the exact check fails with probability at most
  `level₀Bound G`.

## What is assumed and what is not covered

`A.laneEnd = G.finalWords` is the hypothesis. The condition `slots` of the member then says that
the home blocks have a slot for the pad of every lane of every later block:
`2 ^ lanes₁ · (finalWords - (cube + home)) ≤ 15 · 2 ^ lanes₁ · home`. No opening of
`KeyOpeningWide.lean` has it: the fixed placement gives each of them block-pad blocks. So this
file proves coverage for no production key with 16 lanes at level 1.

These are statements about coverage at fixed coins and about how often a test passes. None is a
hiding statement.
-/

namespace PQZcash.Hinoki.ZK.LayoutS.FamilyL

open PQZcash.Oracle PQZcash.Fields Disclosures LayoutS GoodProb Novel Recovery

open scoped ENNReal

attribute [local instance] zmodModule128

variable {G : Geometry} (A : FamilyL G) {N₀ : ℕ}

/-- **The conditions `CheckRoom₀` of a member, from its numbers.** `hf`: there is a final word.
`hw`: the positions of the words have field elements of the basis. `hr`, `hq`: the cube of
`2 ^ lanes₁ · cube` coefficients of a lane holds the opened lanes, the binding points and the
DEEP points of every round of level 0. `hd`: the first round of level 0 has a DEEP point. `hN`,
`hs`: the size of the tree of level 0. -/
theorem checkRoom₀ (hf : 0 < G.finalWords)
    (hw : 2 ^ (G.lanes₀ + G.lanes₁) * G.finalWords ≤ 2 ^ 128)
    (hr : Room G.queries₀ (2 ^ G.lanes₁ * A.cube) G.deep₀ G.pins 0)
    (hq : G.queries₀ + G.pins ≤ 2 ^ G.lanes₁ * A.cube)
    (hd : ∀ k : Fin G.lanes₀, (k : ℕ) = 0 → 0 < G.deep₀ k) (hN : G.queries₀ ≤ N₀)
    (hs : N₀ ≤ 2 ^ 128) : CheckRoom₀ G A.placement N₀ where
  lanes₀ := by rw [A.lanes₀]; norm_num
  final_pos := hf
  words := hw
  cube_first := A.cube_first
  room₀ := hr
  queries_pins := hq
  deep_first := hd
  queries₀_le := hN
  size₀ := hs

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Exact coverage holds at every pattern of opened positions for a member without block
pads**, outside an event of the field coins of probability at most `level₀Bound G`. `hA`: the
lane-pad blocks run up to the last final word. `R`: the conditions `CheckRoom₀`. `hi`: the two
binding points of `HeaderBad` are different ones. This is `exactCoverageRare_lanePads` at the
placement of the member, for any number of lanes at level 1. -/
theorem exactCoverageRare_lanePads (hA : A.laneEnd = G.finalWords)
    (R : CheckRoom₀ G A.placement N₀) (D : LayoutS.DataLayout A.placement ι) (N₁ : ℕ)
    (i₀ i₁ : Fin G.pins) (hi : i₀ ≠ i₁) :
    ExactCoverageRare D beta128 N₀ N₁ i₀ i₁ ∅ (level₀Bound G) :=
  Recovery.exactCoverageRare_lanePads (A.blockBlocks_eq_zero_iff.mpr hA) R D N₁ i₀ i₁ hi

/-- **The exact check rarely fails at a member without block pads**: the bound `CheckFailsRare`
holds for `PublicCheck.exact` with `level₀Bound G`, field coins only. -/
theorem checkFailsRare_exact_lanePads (hA : A.laneEnd = G.finalWords)
    (R : CheckRoom₀ G A.placement N₀) (D : LayoutS.DataLayout A.placement ι) (N₁ : ℕ)
    (hN₁ : G.queries₁ ≤ N₁) (i₀ i₁ : Fin G.pins) (hi : i₀ ≠ i₁) :
    CheckFailsRare (chk := PublicCheck.exact A.placement) D beta128 N₀ N₁ R.queries₀_le hN₁
      i₀ i₁ (level₀Bound G) :=
  Recovery.checkFailsRare_exact_lanePads (A.blockBlocks_eq_zero_iff.mpr hA) R D N₁ hN₁ i₀ i₁ hi

end PQZcash.Hinoki.ZK.LayoutS.FamilyL
