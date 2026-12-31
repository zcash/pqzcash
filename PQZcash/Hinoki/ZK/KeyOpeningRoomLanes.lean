module

public import PQZcash.Hinoki.ZK.Check.LanePads
public import PQZcash.Hinoki.ZK.KeyOpeningComplete
public import PQZcash.Hinoki.ZK.PruneStructLanes

@[expose] public section

/-!
# The room conditions and the bounds of completeness, for any number of lanes at level 1

`GoodProb.CheckRoom` (`KeyOpeningRoom.lean`) collects the conditions on sizes under which the
bounds on the pruned check hold, and `KeyOpeningComplete.lean` proves those bounds from it. One
of its fields is `G.lanes₁ = 3`, so it is false for the openings with 16 lanes at level 1.

That field is read in four places, and none needs the number three:

* twice as the bound `G.lanes₁ < 128` on the rounds of level 1, which follows from `words`;
* once as `d ≤ 2 ^ (128 - G.lanes₁)`, which follows from `words` and `low_le`;
* once in the bound with two tiers, for the number of pairs of lanes of level 1 and for the
  fact that a value of level 0 equal to a column on the reached vectors is equal to it
  everywhere. The second is proved for three and for four rounds (`PruneStructLanes.lean`).

This file states the conditions without that field (`CheckRoomL`) and proves the same bounds.

## Results

For a geometry and placement with `CheckRoomL`, over `F128` with the basis `beta128`:

* `Prune.checkRoomL_level₁CheckPruned_fail_prob_le`,
  `Prune.checkRoomL_goodCheckPruned_fail_pins_struct_prob_le`: the statements of
  `checkRoom_level₁CheckPruned_fail_prob_le` and
  `checkRoom_goodCheckPruned_fail_pins_struct_prob_le`, word for word.
* `Prune.checkRoomL_coinFreeBadPruned_prob_le`: the bound
  `queries₀ · queries₁ / (N₁ + 1 - queries₁)` on the positions.
* `Prune.checkRoomL_coinFreeBadPruned_tier2_prob_le`: the bound with two tiers, with the number
  `w` of pairs of lanes of level 1 and the fact `hfull` as hypotheses.
  `Prune.checkRoomL_coinFreeBadPruned_tier2_four_prob_le` is its case for 16 lanes at level 1,
  with `w = 120` and no hypothesis left.
* `CheckRoom.toL`: `CheckRoom` gives `CheckRoomL`. `CheckRoomL.level₀`: `CheckRoomL` gives the
  conditions `CheckRoom₀` of the test of level 0.

## What is not covered

These are bounds on how often a sufficient test fails. They are not hiding statements and they
are not the rate of the check. The condition `room₁` counts every single of level 0 as fixed at
every round, as `CheckRoom` does; the count by halves of `CheckRoomHalf` is not restated here.
-/

namespace PQZcash.Hinoki.ZK.GoodProb

open PQZcash.Fields LinearMap Module Level Disclosures LayoutS

/-- **The conditions on sizes under which the bounds of completeness hold, for any number of
lanes at level 1.** The fields of `CheckRoom` without `G.lanes₁ = 3`. -/
structure CheckRoomL (G : Geometry) (S : Placement G) (N₀ N₁ d : ℕ) : Prop where
  /-- Level 0 has at least three rounds. -/
  lanes₀ : 3 ≤ G.lanes₀
  /-- The positions of the words of the model, the occupied prefix of the message, have field
  elements of the basis. -/
  words : 2 ^ (G.lanes₀ + G.lanes₁) * G.finalWords ≤ 2 ^ 128
  /-- The cube blocks are the first blocks of the final index. -/
  cube_first : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ)
  /-- Level 0: the cube holds the opened lanes, the binding points and the DEEP points of
  every round. -/
  room₀ : Room G.queries₀ (2 ^ G.lanes₁ * S.cubeBlocks) G.deep₀ G.pins 0
  queries_pins : G.queries₀ + G.pins ≤ 2 ^ G.lanes₁ * S.cubeBlocks
  /-- The first round of level 0 has a DEEP point. -/
  deep_first : ∀ k : Fin G.lanes₀, (k : ℕ) = 0 → 0 < G.deep₀ k
  /-- The round of level 0 before the last has two DEEP points. -/
  deep_fold : ∀ k : Fin G.lanes₀, (k : ℕ) + 2 = G.lanes₀ → 2 ≤ G.deep₀ k
  /-- Level 1: the blocks before the block pads hold the opened lanes, the singles of level 0
  and the points of every round. -/
  room₁ : ∀ k : Fin G.lanes₀, (k : ℕ) + 1 = G.lanes₀ →
    RoomL G.queries₁ (S.cubeBlocks + S.homeBlocks + S.laneBlocks) G.queries₀ G.deep₁
      (G.switchPins + G.deep₀ k)
  /-- The pads reach the final vectors supported on the first `d` coordinates. -/
  low : ∀ u : Final F128 G, (∀ i : Fin G.finalWords, d ≤ (i : ℕ) → u i = 0) → u ∈ lowFinal S
  low_le : d ≤ G.finalWords
  queries_low : G.queries₀ + G.queries₁ ≤ d
  queries₀ : 2 ≤ G.queries₀
  queries₁ : 2 ≤ G.queries₁
  queries₀_le : G.queries₀ ≤ N₀
  queries₁_le : G.queries₁ ≤ N₁
  size₀ : N₀ ≤ 2 ^ 128
  size₁ : N₁ ≤ 2 ^ 128

/-- `CheckRoom` gives `CheckRoomL`: it has every field of it. -/
theorem CheckRoom.toL {G : Geometry} {S : Placement G} {N₀ N₁ d : ℕ}
    (R : CheckRoom G S N₀ N₁ d) : CheckRoomL G S N₀ N₁ d where
  lanes₀ := R.lanes₀
  words := R.words
  cube_first := R.cube_first
  room₀ := R.room₀
  queries_pins := R.queries_pins
  deep_first := R.deep_first
  deep_fold := R.deep_fold
  room₁ := R.room₁
  low := R.low
  low_le := R.low_le
  queries_low := R.queries_low
  queries₀ := R.queries₀
  queries₁ := R.queries₁
  queries₀_le := R.queries₀_le
  queries₁_le := R.queries₁_le
  size₀ := R.size₀
  size₁ := R.size₁

namespace CheckRoomL

variable {G : Geometry} {S : Placement G} {N₀ N₁ d : ℕ}

/-- At least four low coordinates: two opened positions at each level fit in them. -/
theorem low_pos (R : CheckRoomL G S N₀ N₁ d) : 4 ≤ d := by
  have := R.queries_low
  have := R.queries₀
  have := R.queries₁
  omega

/-- At least four final words, since the low coordinates are among them. -/
theorem finalWords_pos (R : CheckRoomL G S N₀ N₁ d) : 4 ≤ G.finalWords :=
  R.low_pos.trans R.low_le

/-- The two levels have at most `128` rounds together: the positions of the words are field
elements of the basis (`words`). -/
theorem lanes_le (R : CheckRoomL G S N₀ N₁ d) : G.lanes₀ + G.lanes₁ ≤ 128 := by
  have h : 2 ^ (G.lanes₀ + G.lanes₁) ≤ 2 ^ 128 :=
    (Nat.le_mul_of_pos_right _ (by have := R.finalWords_pos; omega)).trans R.words
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h

/-- Level 0 has at most `128` rounds. -/
theorem lanes₀_le (R : CheckRoomL G S N₀ N₁ d) : G.lanes₀ ≤ 128 :=
  (Nat.le_add_right _ _).trans R.lanes_le

/-- Level 1 has fewer than `128` rounds. This replaces the field `lanes₁` of `CheckRoom` where it
was read as a bound. -/
theorem lanes₁_lt (R : CheckRoomL G S N₀ N₁ d) : G.lanes₁ < 128 := by
  have := R.lanes_le
  have := R.lanes₀
  omega

/-- The words of level 1 have field elements of the basis. -/
theorem words₁ (R : CheckRoomL G S N₀ N₁ d) : 2 ^ (G.lanes₁ + 1) * G.finalWords ≤ 2 ^ 128 :=
  (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by have := R.lanes₀; omega))).trans
    R.words

/-- The low coordinates have field elements of the basis twisted `lanes₁` times. -/
theorem low_le_pow (R : CheckRoomL G S N₀ N₁ d) : d ≤ 2 ^ (128 - G.lanes₁) := by
  have hl := R.lanes₁_lt
  have e : (2 : ℕ) ^ 128 = 2 ^ G.lanes₁ * 2 ^ (128 - G.lanes₁) := by
    rw [← pow_add]
    congr 1
    omega
  have h1 : 2 ^ G.lanes₁ * d ≤ 2 ^ G.lanes₁ * 2 ^ (128 - G.lanes₁) := by
    rw [← e]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (Nat.le_succ _)) R.low_le).trans R.words₁
  exact Nat.le_of_mul_le_mul_left h1 (Nat.two_pow_pos _)

/-- `CheckRoomL` gives the conditions `CheckRoom₀` that the test of level 0 reads. -/
theorem level₀ (R : CheckRoomL G S N₀ N₁ d) : CheckRoom₀ G S N₀ where
  lanes₀ := R.lanes₀
  final_pos := by have := R.finalWords_pos; omega
  words := R.words
  cube_first := R.cube_first
  room₀ := R.room₀
  queries_pins := R.queries_pins
  deep_first := R.deep_first
  queries₀_le := R.queries₀_le
  size₀ := R.size₀

end CheckRoomL

end PQZcash.Hinoki.ZK.GoodProb

namespace PQZcash.Hinoki.ZK.Prune

open PQZcash.Oracle PQZcash.Fields LinearMap Module Level Disclosures LayoutS Novel NovelCoins
  NovelRows GoodProb GoodCheck CoinFreeBound

open scoped ENNReal

attribute [local instance] zmodModule128

section Any

variable {G : Geometry} {S : Placement G} {N₀ N₁ d : ℕ}

/-- **The pruned test of level 1 fails with probability at most `(4 + goodCount …) / 2 ^ 128`
over the field coins, given its part without a coin** (`hcf`, for the pruned singles), for the
basis `beta128` and every geometry and placement with `CheckRoomL`. `k` is the last round of
level 0. This is completeness. -/
theorem checkRoomL_level₁CheckPruned_fail_prob_le (R : CheckRoomL G S N₀ N₁ d)
    (k : Fin G.lanes₀) (hk : (k : ℕ) + 1 = G.lanes₀) (ℓ' : Dual F128 (Words F128 G))
    (z : Fin G.pins → F128) (p₀ : Fin G.queries₀ → F128) (p₁ : Fin G.queries₁ → F128)
    (hcf : CoinFree (lowFinal S) (rows₁ beta128 G p₁)
      (prune (rows₁ beta128 G p₁) (fixedSingles beta128 G p₀))) :
    (uniform (FieldIdx G → F128)).toOuterMeasure
        {f | level₁CheckPruned S (novelCoins beta128 (rawOf (withPins z f) p₀ p₁)) ℓ' =
          false} ≤
      ((4 + goodCount (2 ^ (G.lanes₁ + 1) * G.finalWords) (2 ^ G.lanes₁) G.queries₀ G.deep₁
        (G.switchPins + G.deep₀ k) : ℕ) : ℝ≥0∞) / 2 ^ 128 := by
  have h3 := R.lanes₀
  have hk₂ : ((⟨G.lanes₀ - 2, by omega⟩ : Fin G.lanes₀) : ℕ) + 2 = G.lanes₀ := by
    change G.lanes₀ - 2 + 2 = G.lanes₀
    omega
  have hdeep := R.deep_fold _ hk₂
  have h := level₁CheckPruned_fail_prob_le beta128 linearIndependent_beta128
    R.lanes₁_lt R.words₁ S ℓ' z p₀ p₁ ⟨G.lanes₀ - 2, by omega⟩ k hk₂ hk
    (by change G.lanes₀ - 2 ≠ 0; omega) (fun i => ⟨i, by omega⟩)
    (fun i j hij => Fin.ext (Fin.mk.inj hij)) hcf (R.room₁ k hk)
  rwa [mul_inv_card_F128] at h

/-- **Completeness of the pruned check for one header, for every geometry and placement with
`CheckRoomL`.** For binding points `z` outside `HeaderBad` and a set `Struct` of positions that
contains `coinFreeBadPruned`, under `coinLawPins` the pruned check fails with probability at
most `Pr[Struct]` plus three coin terms over `2 ^ 128`: `scalarCount G`, `h2Count G.deep₀ 0`
times the number of words of the model, and the count of level 1.

Named assumptions: `R`, the conditions on sizes. `hk`, `k` is the last round of level 0.
`hi`, the two binding points of `HeaderBad` are different ones. `hz`. `hcf`. -/
theorem checkRoomL_goodCheckPruned_fail_pins_struct_prob_le (R : CheckRoomL G S N₀ N₁ d)
    (k : Fin G.lanes₀) (hk : (k : ℕ) + 1 = G.lanes₀) (i₀ i₁ : Fin G.pins) (hi : i₀ ≠ i₁)
    (ℓ' : Dual F128 (Words F128 G)) (z : Fin G.pins → F128)
    (hz : ¬ HeaderBad beta128 N₀ G.lanes₀ i₀ i₁ z)
    (Struct : Set (PosSet N₀ G.queries₀ × PosSet N₁ G.queries₁))
    (hcf : coinFreeBadPruned beta128 S N₀ N₁ ⊆ Struct) :
    (coinLawPins beta128 N₀ N₁ R.queries₀_le R.queries₁_le z).toOuterMeasure
        {raw | goodCheckPruned S (novelCoins beta128 raw) ℓ' = false} ≤
      (patternLaw N₀ N₁ R.queries₀_le R.queries₁_le).toOuterMeasure Struct +
        ((scalarCount G : ℝ≥0∞) / 2 ^ 128 +
          (((h2Count G.deep₀ 0 * (2 ^ G.lanes₀ * (2 ^ G.lanes₁ * G.finalWords)) : ℕ) : ℝ≥0∞) /
              2 ^ 128 +
            ((4 + goodCount (2 ^ (G.lanes₁ + 1) * G.finalWords) (2 ^ G.lanes₁) G.queries₀
              G.deep₁ (G.switchPins + G.deep₀ k) : ℕ) : ℝ≥0∞) / 2 ^ 128)) := by
  have h3 := R.lanes₀
  have hinj := injective_of_not_headerBad hz
  have h := goodCheckPruned_fail_pins_prob_le beta128 N₀ N₁ R.queries₀_le R.queries₁_le S ℓ'
    (G.lanes₀ - 3) (by omega) i₀ i₁ ⟨0, R.deep_first _ rfl⟩ z (hinj.ne hi)
    (mul_ne_one_of_not_headerBad hz) Struct fun s hs =>
      rankCheckPruned_fail_posOf_pins_prob_le beta128 S linearIndependent_beta128 R.lanes₀_le
        R.words R.cube_first R.room₀ R.queries_pins R.size₀ ℓ' z hinj
        (pow_ne_bitsPoint_of_not_headerBad hz) s
        (checkRoomL_level₁CheckPruned_fail_prob_le R k hk ℓ' z _ _
          (not_not.mp fun hbad => hs (hcf hbad)))
  rwa [mul_inv_card_F128, mul_inv_card_F128] at h

/-- **The part of `Level.Good` at level 1 without a coin fails for the pruned singles with
probability at most `queries₀ · queries₁ / (N₁ + 1 - queries₁)`** over the opened positions,
for every geometry and placement with `CheckRoomL`. No hypothesis on the positions. -/
theorem checkRoomL_coinFreeBadPruned_prob_le (R : CheckRoomL G S N₀ N₁ d) :
    (patternLaw N₀ N₁ R.queries₀_le R.queries₁_le).toOuterMeasure
        (coinFreeBadPruned beta128 S N₀ N₁) ≤
      ((G.queries₀ * G.queries₁ : ℕ) : ℝ≥0∞) / ((N₁ + 1 - G.queries₁ : ℕ) : ℝ≥0∞) :=
  (prob_mono _ (coinFreeBadPruned_subset beta128 S _ _)).trans
    (coinFreeBad_prob_le beta128 S linearIndependent_beta128 (d := d)
      R.lanes₁_lt R.low_le_pow R.low_le
      (by have := R.finalWords_pos; omega) R.low N₀ N₁ R.queries₀_le R.queries₁_le R.size₁
      (by have := R.queries₁; omega) R.queries_low)

/-- **The bound with two tiers on the part of `Level.Good` at level 1 without a coin, for every
geometry and placement with `CheckRoomL`**: the bound of `pairBad` plus the product of the
probability of two positions of level 0 in one block of `2 ^ lanes₁` and the bound of
`checkRoomL_coinFreeBadPruned_prob_le`. `hnb`: `nb` such blocks contain the positions of level
0. `hw`: a block has at most `w` pairs. `hfull`: a value of level 0 equal to a column of level 1
on the reached vectors is equal to it everywhere. No hypothesis on the positions. -/
theorem checkRoomL_coinFreeBadPruned_tier2_prob_le (R : CheckRoomL G S N₀ N₁ d)
    (hL2 : 2 ≤ G.lanes₁) {nb w : ℕ} (hnb : N₀ ≤ 2 ^ G.lanes₁ * nb)
    (hw : ((Finset.range (2 ^ G.lanes₁) ×ˢ Finset.range (2 ^ G.lanes₁)).filter
      fun y => y.1 < y.2).card ≤ w)
    (hfull : ∀ x y : F128,
      (typeVal beta128 G.lanes₁ G.finalWords y).domRestrict (lowFinal S) =
          (typeVal beta128 0 G.finalWords x).domRestrict (lowFinal S) →
        typeVal beta128 G.lanes₁ G.finalWords y = typeVal beta128 0 G.finalWords x) :
    (patternLaw N₀ N₁ R.queries₀_le R.queries₁_le).toOuterMeasure
        (coinFreeBadPruned beta128 S N₀ N₁) ≤
      (((G.queries₀.choose 2 * (G.queries₁ * (G.queries₁ - 1)) : ℕ) : ℝ≥0∞) /
            (((N₁ + 1 - G.queries₁) * (N₁ + 2 - G.queries₁) : ℕ) : ℝ≥0∞) +
          (G.queries₀ : ℝ≥0∞) * (((1 * (G.queries₁ * (G.queries₁ - 1)) : ℕ) : ℝ≥0∞) /
            (((N₁ + 1 - G.queries₁) * (N₁ + 2 - G.queries₁) : ℕ) : ℝ≥0∞))) +
        ((nb * w * (G.queries₀ * (G.queries₀ - 1)) : ℕ) : ℝ≥0∞) /
            (((N₀ + 1 - G.queries₀) * (N₀ + 2 - G.queries₀) : ℕ) : ℝ≥0∞) *
          (((G.queries₀ * G.queries₁ : ℕ) : ℝ≥0∞) / ((N₁ + 1 - G.queries₁ : ℕ) : ℝ≥0∞)) :=
  coinFreeBadPruned_tier2_prob_le beta128 S linearIndependent_beta128 (d := d)
    hL2 R.lanes₁_lt R.low_le_pow R.low_le
    (by have := R.finalWords_pos; omega) R.low N₀ N₁ R.queries₀_le R.queries₁_le R.size₀ R.size₁
    R.queries₀ R.queries₁ R.queries_low (nb := nb) (w := w) hnb hw hfull

/-- **The bound with two tiers for 16 lanes at level 1.** `hnb`: `nb` blocks of sixteen contain
the positions of level 0. A block has `120` pairs. The fact `hfull` is
`beta128_value_eq_row_full_four`. No hypothesis on the positions. -/
theorem checkRoomL_coinFreeBadPruned_tier2_four_prob_le (R : CheckRoomL G S N₀ N₁ d)
    (hl : G.lanes₁ = 4) {nb : ℕ} (hnb : N₀ ≤ 2 ^ G.lanes₁ * nb) :
    (patternLaw N₀ N₁ R.queries₀_le R.queries₁_le).toOuterMeasure
        (coinFreeBadPruned beta128 S N₀ N₁) ≤
      (((G.queries₀.choose 2 * (G.queries₁ * (G.queries₁ - 1)) : ℕ) : ℝ≥0∞) /
            (((N₁ + 1 - G.queries₁) * (N₁ + 2 - G.queries₁) : ℕ) : ℝ≥0∞) +
          (G.queries₀ : ℝ≥0∞) * (((1 * (G.queries₁ * (G.queries₁ - 1)) : ℕ) : ℝ≥0∞) /
            (((N₁ + 1 - G.queries₁) * (N₁ + 2 - G.queries₁) : ℕ) : ℝ≥0∞))) +
        ((nb * 120 * (G.queries₀ * (G.queries₀ - 1)) : ℕ) : ℝ≥0∞) /
            (((N₀ + 1 - G.queries₀) * (N₀ + 2 - G.queries₀) : ℕ) : ℝ≥0∞) *
          (((G.queries₀ * G.queries₁ : ℕ) : ℝ≥0∞) / ((N₁ + 1 - G.queries₁ : ℕ) : ℝ≥0∞)) :=
  checkRoomL_coinFreeBadPruned_tier2_prob_le R (by omega) hnb (by rw [hl]; decide)
    (beta128_value_eq_row_full_four S hl (by have := R.low_pos; omega) R.low_le R.low)

end Any

end PQZcash.Hinoki.ZK.Prune
