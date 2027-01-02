module

public import PQZcash.Hinoki.ZK.Check.LanePads
public import PQZcash.Hinoki.ZK.KeyOpeningWide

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

## A member with 16 lanes at level 1 that has the hypothesis: a what-if, not a production key

The hypothesis is not empty at 16 lanes. `FamilyL.whatIfPayment2` is a member with
`(C, H, m₁) = (5, 16, 258)` on `Geometry.whatIfPayment2`, the geometry of the payment of 2 notes
with 258 final words in place of 249: the 237 data blocks of that key, the 5 cube blocks, and 16
home blocks in place of 7, the least number with a home slot for 16 pads of each data block
(`16 · 237 ≤ 240 · H`).

* `whatIfPayment2_checkRoom₀`, `whatIfPayment2_level₀Bound`.
* `whatIfPayment2_exactCoverageRare`: `ExactCoverageRare` with no excepted pattern and the bound
  `57 / 2 ^ 128 + 30 * 66048 / 2 ^ 128`.

**This is not the placement of the production key, and no key of the Rust has it.** Its pad
region is 21 blocks, 5376 words, where the Rust has 3072. Its 258 blocks are 66048 words, more
than the `2 ^ 16` packed words of the production key. Its queries and DEEP counts are those
measured at the production key, not the policy evaluated again at 258 final words. It shows that
the two statements above apply to a member with 16 lanes and numbers of that size, and what the
bound is there.

## What is assumed and what is not covered

`A.laneEnd = G.finalWords` is the hypothesis. The condition `slots` of the member then says that
the home blocks have a slot for the pad of every lane of every later block:
`2 ^ lanes₁ · (finalWords - (cube + home)) ≤ 15 · 2 ^ lanes₁ · home`. No opening of
`KeyOpeningWide.lean` has it: the fixed placement gives each of them block-pad blocks. So this
file proves coverage for no production key with 16 lanes at level 1. The only member with 16
lanes at level 1 in the library that has the hypothesis is the what-if above.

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
placement of the member, for any number of lanes at level 1. With 16 lanes at level 1 the
library has one member with `hA`, the what-if `FamilyL.whatIfPayment2`; no opening of a
production key with 16 lanes has it. -/
theorem exactCoverageRare_lanePads (hA : A.laneEnd = G.finalWords)
    (R : CheckRoom₀ G A.placement N₀) (D : LayoutS.DataLayout A.placement ι) (N₁ : ℕ)
    (i₀ i₁ : Fin G.pins) (hi : i₀ ≠ i₁) :
    ExactCoverageRare D beta128 N₀ N₁ i₀ i₁ ∅ (level₀Bound G) :=
  Recovery.exactCoverageRare_lanePads (A.blockBlocks_eq_zero_iff.mpr hA) R D N₁ i₀ i₁ hi

/-- **The exact check rarely fails at a member without block pads**: the bound `CheckFailsRare`
holds for `PublicCheck.exact` with `level₀Bound G`, field coins only. It is
`Recovery.checkFailsRare_exact_lanePads` at the placement of the member, stated beside
`exactCoverageRare_lanePads` as `Check/LanePads.lean` states the two; no declaration of the
library uses it. -/
theorem checkFailsRare_exact_lanePads (hA : A.laneEnd = G.finalWords)
    (R : CheckRoom₀ G A.placement N₀) (D : LayoutS.DataLayout A.placement ι) (N₁ : ℕ)
    (hN₁ : G.queries₁ ≤ N₁) (i₀ i₁ : Fin G.pins) (hi : i₀ ≠ i₁) :
    CheckFailsRare (chk := PublicCheck.exact A.placement) D beta128 N₀ N₁ R.queries₀_le hN₁
      i₀ i₁ (level₀Bound G) :=
  Recovery.checkFailsRare_exact_lanePads (A.blockBlocks_eq_zero_iff.mpr hA) R D N₁ hN₁ i₀ i₁ hi

end PQZcash.Hinoki.ZK.LayoutS.FamilyL

/-! ## The what-if member with 16 lanes at level 1 -/

namespace PQZcash.Hinoki.ZK

open PQZcash.Fields Disclosures LayoutS GoodProb NovelCoins Recovery

open scoped ENNReal

/-- **A what-if geometry, not that of a production key**: the geometry of the payment of 2 notes
with 258 final words in place of 249, the number that 16 home blocks in place of 7 would give.
The queries and DEEP counts are those of `Geometry.payment2`; the policy is not evaluated again
at this number of final words. -/
def Disclosures.Geometry.whatIfPayment2 : Geometry :=
  { Geometry.payment2 with finalWords := 258 }

/-- **A what-if member, not the placement of a production key**: 5 cube blocks, 16 home blocks
and lane pads on all the 237 data blocks, `(C, H, m₁) = (5, 16, 258)`. The Rust's fixed
placement at the payment of 2 notes is `FamilyL.payment2`, `(5, 7, 88)`, with 161 block-pad
blocks. -/
def LayoutS.FamilyL.whatIfPayment2 : FamilyL Geometry.whatIfPayment2 where
  lanes₀ := rfl
  cube := 5
  home := 16
  laneEnd := 258
  cube_home_le := by decide
  laneEnd_le := by decide
  slots := by decide

/-- The what-if member has the conditions of the test of level 0, with a tree of `2 ^ 18`
positions at level 0. The cube of a lane has `16 · 5 = 80` coefficients, and the opened lanes,
the binding points and the DEEP points of level 0 are those of `Geometry.payment2`: `51` of `80`
at the last round. -/
theorem whatIfPayment2_checkRoom₀ :
    CheckRoom₀ Geometry.whatIfPayment2 FamilyL.whatIfPayment2.placement (2 ^ 18) :=
  FamilyL.whatIfPayment2.checkRoom₀ (by decide) (by decide)
    ⟨by decide, by decide, by decide, by decide, trivial⟩ (by decide) (by decide) (by decide)
    (by decide)

/-- The bound of the test of level 0 at the what-if geometry: `57` for the scalars and
`30 · 66048` for the words, over `2 ^ 128`. -/
theorem whatIfPayment2_level₀Bound :
    level₀Bound Geometry.whatIfPayment2 = 57 / 2 ^ 128 + 30 * 66048 / 2 ^ 128 := by
  have e : h2Count Geometry.whatIfPayment2.deep₀ 0 *
      (2 ^ Geometry.whatIfPayment2.lanes₀ *
        (2 ^ Geometry.whatIfPayment2.lanes₁ * Geometry.whatIfPayment2.finalWords)) =
      30 * 66048 := by
    decide
  have e' : scalarCount Geometry.whatIfPayment2 = 57 := by decide
  rw [level₀Bound, e', e]
  norm_num

/-- **Exact coverage at every pattern of opened positions for the what-if member, 16 lanes at
both levels**, outside an event of the field coins of probability at most
`57 / 2 ^ 128 + 30 * 66048 / 2 ^ 128`. This is `FamilyL.exactCoverageRare_lanePads` at a member
with 16 lanes at level 1 and no block-pad block. It is not a statement about the payment key of
the Rust, whose placement has 161 block-pad blocks, and it is not a hiding statement. -/
theorem whatIfPayment2_exactCoverageRare {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : LayoutS.DataLayout FamilyL.whatIfPayment2.placement ι) :
    ExactCoverageRare D Novel.beta128 (2 ^ 18) (2 ^ 16) ⟨0, by decide⟩ ⟨1, by decide⟩ ∅
      (57 / 2 ^ 128 + 30 * 66048 / 2 ^ 128) :=
  whatIfPayment2_level₀Bound ▸
    FamilyL.whatIfPayment2.exactCoverageRare_lanePads rfl whatIfPayment2_checkRoom₀ D (2 ^ 16)
      _ _ (by decide)

end PQZcash.Hinoki.ZK
