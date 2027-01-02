module

public import PQZcash.Hinoki.ZK.Check.GoodProbAssembled
public import PQZcash.Hinoki.ZK.KeyOpeningSwitch
public import PQZcash.Hinoki.ZK.LanePadsCover

@[expose] public section

/-!
# Exact coverage for every pattern of positions, for a placement S without block pads

`LanePadsCover.lean` proves that a placement S with no block-pad block covers the data whenever
the predicate `LanePads.GoodS₀` of level 0 holds. This file bounds how often its test
`LanePads.level₀Check` fails, and so proves the statement `ExactCoverageRare` for these
placements with the empty set of excepted patterns.

## Results

For a geometry and placement with `GoodProb.CheckRoom₀`, the basis `beta128`, binding points
outside `HeaderBad` and the bound `level₀Bound G`, the sum of two terms of field coins over
`2 ^ 128`:

* `LanePads.level₀Check_fail_posOf_pins_prob_le`: for **every** pair of sets of opened
  positions, the test of level 0 fails with probability at most `level₀Bound G` over the
  uniform field coins.
* `exactCoverageRare_lanePads`: if the placement has no block-pad block,
  `ExactCoverageRare D beta128 N₀ N₁ i₀ i₁ ∅ (level₀Bound G)` holds. No pattern of positions
  is excepted.
* `PublicCheck.level₀`: the test of level 0 as a public check of such a placement.
  `checkFailsRare_level₀` and `checkFailsRare_exact_lanePads` are the bounds `CheckFailsRare`
  for it and for the exact check.
* `CheckFailsRare.exact_of_check`: the exact check inherits the bound of any public check.

## Why no pattern is excepted

The bound on the pruned check has a term for the positions because its test of level 1 can fail
on a pattern for every draw of the field coins (`Prune.coinFreeBadPruned`). The test of level 0
has no such pattern. Its rank part `GoodProb.h2Check` reads the opened positions of level 0
through their points, which are distinct for every pattern, and its bound
`GoodProb.h2Check_fail_pins_prob_le` holds for every family of distinct points. The room it
needs is in the cube: `CheckRoom₀.room₀` and `queries_pins`.

## What is assumed

`CheckRoom₀` has the conditions of `GoodProb.CheckRoomHalf` that the test of level 0 reads. It
has no condition on level 1: neither `RoomL` nor `RoomH` is used. The binding points are
outside `HeaderBad`, as in every bound on a check.

These are statements about how often a test is passed and about coverage at fixed coins. None
is a hiding statement.
-/

namespace PQZcash.Hinoki.ZK.GoodProb

open PQZcash.Fields Disclosures LayoutS

open scoped ENNReal

/-- **The conditions on sizes that the test of level 0 reads**, for a geometry `G`, a placement
`S` and a tree of `N₀` positions at level 0. They are the fields of `CheckRoomHalf` without the
room condition of level 1, the DEEP points of the round before the last, and the size of the
tree of level 1. -/
structure CheckRoom₀ (G : Geometry) (S : Placement G) (N₀ : ℕ) : Prop where
  /-- Level 0 has at least three rounds. -/
  lanes₀ : 3 ≤ G.lanes₀
  /-- There is a final word. -/
  final_pos : 0 < G.finalWords
  /-- The positions of the physical words have field elements of the basis. -/
  words : 2 ^ (G.lanes₀ + G.lanes₁) * G.finalWords ≤ 2 ^ 128
  /-- The cube blocks are the first blocks of the final index. -/
  cube_first : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ)
  /-- The cube holds the opened lanes, the binding points and the DEEP points of every round
  of level 0. -/
  room₀ : Room G.queries₀ (2 ^ G.lanes₁ * S.cubeBlocks) G.deep₀ G.pins 0
  /-- The cube has a coefficient for each opened position of level 0 and each binding point. -/
  queries_pins : G.queries₀ + G.pins ≤ 2 ^ G.lanes₁ * S.cubeBlocks
  /-- The first round of level 0 has a DEEP point. -/
  deep_first : ∀ k : Fin G.lanes₀, (k : ℕ) = 0 → 0 < G.deep₀ k
  /-- The first tree has at least as many positions as level 0 opens. -/
  queries₀_le : G.queries₀ ≤ N₀
  /-- The positions of the first tree fit the field. -/
  size₀ : N₀ ≤ 2 ^ 128

/-- `CheckRoomHalf` gives `CheckRoom₀`: it has every condition of level 0. -/
theorem CheckRoomHalf.level₀ {G : Geometry} {S : Placement G} {N₀ N₁ : ℕ}
    (R : CheckRoomHalf G S N₀ N₁) : CheckRoom₀ G S N₀ where
  lanes₀ := R.lanes₀
  final_pos := R.final_pos
  words := R.words
  cube_first := R.cube_first
  room₀ := R.room₀
  queries_pins := R.queries_pins
  deep_first := R.deep_first
  queries₀_le := R.queries₀_le
  size₀ := R.size₀

/-- `CheckRoomL` gives `CheckRoom₀`: it has every condition of level 0. `CheckRoomL` does not fix
the number of lanes at level 1, so this is the form for the openings with 16 lanes there
(`KeyOpeningWideRoom.lean`). -/
theorem CheckRoomL.level₀ {G : Geometry} {S : Placement G} {N₀ N₁ d : ℕ}
    (R : CheckRoomL G S N₀ N₁ d) : CheckRoom₀ G S N₀ where
  lanes₀ := R.lanes₀
  final_pos := by have := R.finalWords_pos; omega
  words := R.words
  cube_first := R.cube_first
  room₀ := R.room₀
  queries_pins := R.queries_pins
  deep_first := R.deep_first
  queries₀_le := R.queries₀_le
  size₀ := R.size₀

/-- Level 0 has at most `128` rounds, the side condition of `h2Check_fail_pins_prob_le`. As
`CheckRoomHalf.lanes₀_le`. -/
theorem CheckRoom₀.lanes₀_le {G : Geometry} {S : Placement G} {N₀ : ℕ}
    (R : CheckRoom₀ G S N₀) : G.lanes₀ ≤ 128 := by
  have h : 2 ^ G.lanes₀ ≤ 2 ^ 128 :=
    calc 2 ^ G.lanes₀ ≤ 2 ^ (G.lanes₀ + G.lanes₁) * G.finalWords :=
          (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)).trans
            (Nat.le_mul_of_pos_right _ R.final_pos)
      _ ≤ 2 ^ 128 := R.words
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h

/-- The bound on the failure of the test of level 0 over the field coins: `scalarCount G` for
its scalar tests and `h2Count G.deep₀ 0` times the number of physical words for its rank test,
over `2 ^ 128`. These are the first two coin terms of the bounds on the pruned check. -/
noncomputable def level₀Bound (G : Geometry) : ℝ≥0∞ :=
  (scalarCount G : ℝ≥0∞) / 2 ^ 128 +
    ((h2Count G.deep₀ 0 * (2 ^ G.lanes₀ * (2 ^ G.lanes₁ * G.finalWords)) : ℕ) : ℝ≥0∞) / 2 ^ 128

end PQZcash.Hinoki.ZK.GoodProb

namespace PQZcash.Hinoki.ZK.LanePads

open PQZcash.Oracle PQZcash.Fields Disclosures LayoutS GoodCheck NovelCoins Novel GoodProb

open scoped ENNReal

attribute [local instance] zmodModule128

variable {G : Geometry} {S : Placement G} {N₀ N₁ : ℕ}

/-- **The test of level 0 fails with probability at most `level₀Bound G` over the field coins,
at every pattern of opened positions.** For a geometry and placement with `CheckRoom₀`, binding
points `z` outside `HeaderBad` and any pair `s` of sets of positions. `hi`: the two binding
points of `HeaderBad` are different ones. The union of `scalarCheck_fail_pins_prob_le` and
`h2Check_fail_pins_prob_le`. This is completeness. -/
theorem level₀Check_fail_posOf_pins_prob_le (R : CheckRoom₀ G S N₀) (i₀ i₁ : Fin G.pins)
    (hi : i₀ ≠ i₁) (z : Fin G.pins → F128)
    (hz : ¬ HeaderBad beta128 N₀ G.lanes₀ i₀ i₁ z)
    (s : PosSet N₀ G.queries₀ × PosSet N₁ G.queries₁) :
    (uniform (FieldIdx G → F128)).toOuterMeasure
        {f | level₀Check S
          (novelCoins beta128 (rawOf (withPins z f) (posOf beta128 s.1) (posOf beta128 s.2))) =
            false} ≤ level₀Bound G := by
  have h3 := R.lanes₀
  have hinj := injective_of_not_headerBad hz
  have hscalar := scalarCheck_fail_pins_prob_le beta128 (G.lanes₀ - 3) (by omega) i₀ i₁
    ⟨0, R.deep_first _ rfl⟩ z (hinj.ne hi) (mul_ne_one_of_not_headerBad hz)
    (posOf beta128 s.1) (posOf beta128 s.2)
  have hrank := h2Check_fail_pins_prob_le beta128 S linearIndependent_beta128 R.lanes₀_le
    R.words R.cube_first R.room₀ R.queries_pins (posOf beta128 s.1) (posOf beta128 s.2) z
    (injective_elim_posOf beta128 linearIndependent_beta128 R.size₀ s.1 z hinj _
      (pow_ne_bitsPoint_of_not_headerBad hz))
  rw [mul_inv_card_F128] at hscalar hrank
  refine (prob_mono _ fun f hf => ?_).trans (prob_union_le_add _ hscalar hrank)
  have hf' : (scalarCheck (novelCoins beta128
      (rawOf (withPins z f) (posOf beta128 s.1) (posOf beta128 s.2))) &&
    h2Check S (novelCoins beta128
      (rawOf (withPins z f) (posOf beta128 s.1) (posOf beta128 s.2)))) = false := hf
  rw [Bool.and_eq_false_iff] at hf'
  exact hf'

end PQZcash.Hinoki.ZK.LanePads

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Oracle PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS GoodCheck
  NovelCoins GoodProb Novel

open scoped ENNReal

attribute [local instance] zmodModule128

/-- The test of level 0 as a public check, for a placement `S` with no block-pad block (`hS`):
`LanePads.level₀Check` at the coins of the opening. It does not read the query weights. It
implies coverage by `LanePads.coversS_lanePads`. -/
@[instance_reducible]
def PublicCheck.level₀ {G : Geometry} (S : Placement G) (hS : S.blockBlocks = 0) :
    PublicCheck S where
  chk _ κ _ := LanePads.level₀Check S κ
  covers D κ ℓ h := LanePads.coversS_lanePads hS D κ ℓ (LanePads.goodS₀_of_level₀Check S κ h)

section Rare

variable {G : Geometry} {S : Placement G} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The exact check fails at most as often as any public check.** A bound `CheckFailsRare`
for a `PublicCheck` is a bound `CheckFailsRare` for `PublicCheck.exact`, because the exact
check passes whenever the other does (`PublicCheck.chk_le_exact`). -/
theorem CheckFailsRare.exact_of_check [chk : PublicCheck S] {D : LayoutS.DataLayout S ι}
    {β : ℕ → F128} {N₀ N₁ : ℕ} {hN₀ : G.queries₀ ≤ N₀} {hN₁ : G.queries₁ ≤ N₁}
    {i₀ i₁ : Fin G.pins} {ε : ℝ≥0∞} (h : CheckFailsRare D β N₀ N₁ hN₀ hN₁ i₀ i₁ ε) :
    CheckFailsRare (chk := PublicCheck.exact S) D β N₀ N₁ hN₀ hN₁ i₀ i₁ ε := by
  intro ℓ z hz
  refine (prob_mono _ fun raw hraw => ?_).trans (h ℓ z hz)
  rcases hraw with hraw | hraw
  · refine Or.inl ?_
    by_contra hne
    exact absurd (hraw.symm.trans (chk.chk_le_exact D _ ℓ ((Bool.not_eq_false _).mp hne)))
      Bool.false_ne_true
  · exact Or.inr hraw

variable {N₀ : ℕ}

/-- **Exact coverage holds at every pattern of opened positions, outside an event of the field
coins of probability at most `level₀Bound G`, for a placement S with no block-pad block.** This
is `ExactCoverageRare` with the empty set of excepted patterns, for the basis `beta128` and a
geometry and placement with `CheckRoom₀`. `hS`: no block-pad block. `hi`: the two binding
points of `HeaderBad` are different ones.

Outside the event the test `LanePads.level₀Check` passes, so `LanePads.GoodS₀` holds, and then
the pads cover the data (`LanePads.coversS_lanePads`) and `H0'` holds. -/
theorem exactCoverageRare_lanePads (hS : S.blockBlocks = 0) (R : CheckRoom₀ G S N₀)
    (D : LayoutS.DataLayout S ι) (N₁ : ℕ) (i₀ i₁ : Fin G.pins) (hi : i₀ ≠ i₁) :
    ExactCoverageRare D beta128 N₀ N₁ i₀ i₁ ∅ (level₀Bound G) := by
  intro ℓ z hz s _
  refine (prob_mono _ fun f hf => ?_).trans
    (LanePads.level₀Check_fail_posOf_pins_prob_le R i₀ i₁ hi z hz s)
  by_contra hne
  have hg := LanePads.goodS₀_of_level₀Check S _ ((Bool.not_eq_false _).mp hne)
  exact hf.elim (fun h => h (LanePads.coversS_lanePads hS D _ ℓ hg)) fun h => h hg.1

/-- **The test of level 0 rarely fails.** For a placement with no block-pad block and
`CheckRoom₀`, the bound `CheckFailsRare` holds for `PublicCheck.level₀` with `level₀Bound G`:
field coins only, no term for the positions. -/
theorem checkFailsRare_level₀ (hS : S.blockBlocks = 0) (R : CheckRoom₀ G S N₀)
    (D : LayoutS.DataLayout S ι) (N₁ : ℕ) (hN₁ : G.queries₁ ≤ N₁) (i₀ i₁ : Fin G.pins)
    (hi : i₀ ≠ i₁) :
    CheckFailsRare (chk := PublicCheck.level₀ S hS) D beta128 N₀ N₁ R.queries₀_le hN₁ i₀ i₁
      (level₀Bound G) := by
  intro ℓ z hz
  have h := coinLawPins_prob_le beta128 N₀ N₁ R.queries₀_le hN₁ z
    {raw | LanePads.level₀Check S (novelCoins beta128 raw) = false ∨
      ¬ H0' (novelCoins beta128 raw)} ∅ (ε := level₀Bound G) fun s _ =>
    (prob_mono _ fun f hf => by
      by_contra hne
      have hck := (Bool.not_eq_false _).mp hne
      exact hf.elim (fun h => absurd (h.symm.trans hck) Bool.false_ne_true)
        fun h => h (LanePads.goodS₀_of_level₀Check S _ hck).1).trans
      (LanePads.level₀Check_fail_posOf_pins_prob_le R i₀ i₁ hi z hz s)
  rwa [MeasureTheory.measure_empty, zero_add] at h

/-- **The exact check rarely fails at a placement with no block-pad block.** The bound
`CheckFailsRare` holds for `PublicCheck.exact` with `level₀Bound G`, by
`CheckFailsRare.exact_of_check` from `checkFailsRare_level₀`. -/
theorem checkFailsRare_exact_lanePads (hS : S.blockBlocks = 0) (R : CheckRoom₀ G S N₀)
    (D : LayoutS.DataLayout S ι) (N₁ : ℕ) (hN₁ : G.queries₁ ≤ N₁) (i₀ i₁ : Fin G.pins)
    (hi : i₀ ≠ i₁) :
    CheckFailsRare (chk := PublicCheck.exact S) D beta128 N₀ N₁ R.queries₀_le hN₁ i₀ i₁
      (level₀Bound G) :=
  CheckFailsRare.exact_of_check (chk := PublicCheck.level₀ S hS)
    (checkFailsRare_level₀ hS R D N₁ hN₁ i₀ i₁ hi)

end Rare

end PQZcash.Hinoki.ZK.Recovery
