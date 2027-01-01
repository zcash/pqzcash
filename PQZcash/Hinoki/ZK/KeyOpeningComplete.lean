module

public import PQZcash.Hinoki.ZK.PruneStructAny
public import PQZcash.Hinoki.ZK.GoodProbExtra
public import PQZcash.Hinoki.ZK.KeyOpeningRoom

@[expose] public section

/-!
# Completeness of the pruned check for one header, for the opening of any key

`PruneComplete.lean` and `PruneStruct.lean` bound how often the public check
`Prune.goodCheckPruned` rejects an honest attempt, at the Recovery geometry of `2 ^ 15` words.
The lemmas under those bounds take any geometry and placement. This file composes them once,
under the conditions `GoodProb.CheckRoom` of `KeyOpeningRoom.lean`, and evaluates the result at
the four Recovery keys of `KeyOpening.lean`, with the fixed placement.

This is statement 2 of three that are kept apart: completeness of the retry policy. It says
nothing about hiding (`KeyOpeningHiding.lean`) and nothing about the hashed prover.

**The check here is the pruned check without the zero-coin rule.** Every event of this file is
`{raw | goodCheckPruned … = false}`. The designed prover also rejects an attempt in which a
fold challenge or a batching scalar is zero (`CompactS.zeroBad`); that adds
`h0ExtraCount G / 2 ^ 128` (`Prune.goodCheckPruned_h0_fail_pins_prob_le`, `GoodProbRom.lean`):
`62`, `65`, `68` and `65` over `2 ^ 128` at the four keys (`KeyOpeningRoom.lean`).

## For every geometry and placement with `CheckRoom`

Each bound is proved once, from the conditions `GoodProb.CheckRoomL` that do not fix the number
of lanes at level 1 (`checkRoomL_…`), and the statement for `CheckRoom` is its case through
`CheckRoom.toL`. The bound with two tiers reads the number of lanes in two places, the number
`w` of pairs of lanes of level 1 and the fact `hfull` of `PruneStructAny.lean`; they are
hypotheses of `checkRoomL_coinFreeBadPruned_tier2_prob_le`, discharged for 8 lanes (`w = 28`,
below) and for 16 lanes (`w = 120`, `checkRoomL_coinFreeBadPruned_tier2_four_prob_le`). The
statements on what `Prune.prune` drops are for `CheckRoom` only.

For binding points `z` outside `HeaderBad`, under `coinLawPins`:

* `checkRoom_goodCheckPruned_fail_pins_struct_prob_le`: the check fails with probability at
  most `Pr[Struct] + (scalarCount + h2Count · words + 4 + goodCount) / 2 ^ 128`, for every set
  `Struct` of positions that contains `coinFreeBadPruned`.
* `checkRoom_coinFreeBadPruned_prob_le`: `coinFreeBadPruned` has probability at most
  `queries₀ · queries₁ / (N₁ + 1 - queries₁)`. No hypothesis on the positions.
* `checkRoom_coinFreeBadPruned_tier2_prob_le`: the smaller bound of `PruneStruct.lean`, with
  `28` pairs in a block of eight positions.
* `checkRoom_exists_pruned_iff`, `checkRoom_structLow_exists_pruned`: `Prune.prune` drops a
  single exactly on the patterns `lowPairs`, which contain `structLow`.

## At a key

| | `joinSplit2` | `orchardRecovery` | `saplingRecovery` | `joinSplit5` |
| --- | --- | --- | --- | --- |
| trees | `2 ^ 18`, `2 ^ 17` | `2 ^ 18`, `2 ^ 17` | `2 ^ 18`, `2 ^ 17` | `2 ^ 19`, `2 ^ 18` |
| level 0, over `2 ^ 128` | `30 · 34048` | `30 · 37632` | `30 · 55040` | `30 · 72448` |
| level 1, over `2 ^ 128` | `98040` | `122460` | `179045` | `235612` |
| first bound | `800 / 131048` | `858 / 131047` | `1008 / 131045` | `858 / 262119` |
| second bound | `100 / 10 ^ 6` | `114 / 10 ^ 6` | `159 / 10 ^ 6` | `29 / 10 ^ 6` |
| `extraWide` | `72 / 10 ^ 12` | `80 / 10 ^ 12` | `101 / 10 ^ 12` | `10 / 10 ^ 12` |

The scalar term is `57 / 2 ^ 128` at all four keys.
The level-0 term uses the `128 * finalWords` words of the occupied prefix. The level-1 term
uses `finalWords` through the table of level 1. The first and second bounds are on `coinFreeBadPruned`, the positions at
which the part of level 1 without a coin fails. `extraWide` is the family of patterns that
`CoinFreeIndepPruned` would leave; its bound is the number the conditional bounds of
`KeyOpeningRomComplete.lean` would use.

The theorems are `joinSplit2_…`, `orchardRecovery_…`, `saplingRecovery_…` and `joinSplit5_…`
with the names of the `recovery_…` theorems of `2 ^ 15`. The two `example`s at the end prove the
statements of `recovery_goodCheckPruned_fail_pins_struct_prob_le` and
`recovery_coinFreeBadPruned_prob_le` word for word from the general theorems.

## What is not covered

These are proved upper bounds, not the rate of the check: the dominant term is a bound on the
positions at which the part of level 1 without a coin fails, and no smaller bound is proved at
any key. `CoinFreeIndepPruned` is a hypothesis per key, not proved at any, and not used here.
The key switch has no bound here: `CheckRoom` is false there (`keySwitch_not_checkRoom`);
`KeyOpeningSwitch.lean` bounds every term of its check but the positions, and
`KeyOpeningSwitchDegree.lean` bounds the positions by another count.
-/

namespace PQZcash.Hinoki.ZK.Prune

open PQZcash.Oracle PQZcash.Fields LinearMap Module Level Disclosures LayoutS Novel NovelCoins
  NovelRows GoodProb GoodCheck CoinFreeBound

open scoped ENNReal

attribute [local instance] zmodModule128

/-! ## Any geometry and placement -/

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

/-- **The pruned test of level 1 fails with probability at most `(4 + goodCount …) / 2 ^ 128`
over the field coins, given its part without a coin** (`hcf`, for the pruned singles), for the
basis `beta128` and every geometry and placement with `CheckRoom`. `k` is the last round of
level 0. This is completeness. -/
theorem checkRoom_level₁CheckPruned_fail_prob_le (R : CheckRoom G S N₀ N₁ d)
    (k : Fin G.lanes₀) (hk : (k : ℕ) + 1 = G.lanes₀) (ℓ' : Dual F128 (Words F128 G))
    (z : Fin G.pins → F128) (p₀ : Fin G.queries₀ → F128) (p₁ : Fin G.queries₁ → F128)
    (hcf : CoinFree (lowFinal S) (rows₁ beta128 G p₁)
      (prune (rows₁ beta128 G p₁) (fixedSingles beta128 G p₀))) :
    (uniform (FieldIdx G → F128)).toOuterMeasure
        {f | level₁CheckPruned S (novelCoins beta128 (rawOf (withPins z f) p₀ p₁)) ℓ' =
          false} ≤
      ((4 + goodCount (2 ^ (G.lanes₁ + 1) * G.finalWords) (2 ^ G.lanes₁) G.queries₀ G.deep₁
        (G.switchPins + G.deep₀ k) : ℕ) : ℝ≥0∞) / 2 ^ 128 :=
  checkRoomL_level₁CheckPruned_fail_prob_le R.toL k hk ℓ' z p₀ p₁ hcf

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

/-- **Completeness of the pruned check for one header, for every geometry and placement with
`CheckRoom`.** For binding points `z` outside `HeaderBad` and a set `Struct` of positions that
contains `coinFreeBadPruned`, under `coinLawPins` the pruned check fails with probability at
most `Pr[Struct]` plus three coin terms over `2 ^ 128`: `scalarCount G`,
`h2Count G.deep₀ 0` times the number of words of the model (the occupied prefix of the message,
`128 * G.finalWords`), and the count of level 1.

Named assumptions: `R`, the conditions on sizes. `hk`, `k` is the last round of level 0.
`hi`, the two binding points of `HeaderBad` are different ones. `hz`. `hcf`. -/
theorem checkRoom_goodCheckPruned_fail_pins_struct_prob_le (R : CheckRoom G S N₀ N₁ d)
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
              G.deep₁ (G.switchPins + G.deep₀ k) : ℕ) : ℝ≥0∞) / 2 ^ 128)) :=
  checkRoomL_goodCheckPruned_fail_pins_struct_prob_le R.toL k hk i₀ i₁ hi ℓ' z hz Struct hcf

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

/-- **The part of `Level.Good` at level 1 without a coin fails for the pruned singles with
probability at most `queries₀ · queries₁ / (N₁ + 1 - queries₁)`** over the opened positions,
for every geometry and placement with `CheckRoom`. No hypothesis on the positions. Pruning does
not improve this bound. -/
theorem checkRoom_coinFreeBadPruned_prob_le (R : CheckRoom G S N₀ N₁ d) :
    (patternLaw N₀ N₁ R.queries₀_le R.queries₁_le).toOuterMeasure
        (coinFreeBadPruned beta128 S N₀ N₁) ≤
      ((G.queries₀ * G.queries₁ : ℕ) : ℝ≥0∞) / ((N₁ + 1 - G.queries₁ : ℕ) : ℝ≥0∞) :=
  checkRoomL_coinFreeBadPruned_prob_le R.toL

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
  -- The 120 pairs are counted by the kernel: evaluating the filter over the 256 pairs in the
  -- elaborator passes the default recursion limit.
  checkRoomL_coinFreeBadPruned_tier2_prob_le R (by omega) hnb (by rw [hl]; decide +kernel)
    (beta128_value_eq_row_full_four S hl (by have := R.low_pos; omega) R.low_le R.low)

/-- **The part of `Level.Good` at level 1 without a coin fails for the pruned singles with
probability at most the bound of `pairBad` plus the product of the probability of two positions
of level 0 in one block of eight and the bound of `checkRoom_coinFreeBadPruned_prob_le`**, for
every geometry and placement with `CheckRoom`. `hnb`: `nb` blocks of eight contain the
positions of level 0. A block has `28` pairs. No hypothesis on the positions. -/
theorem checkRoom_coinFreeBadPruned_tier2_prob_le (R : CheckRoom G S N₀ N₁ d) {nb : ℕ}
    (hnb : N₀ ≤ 2 ^ G.lanes₁ * nb) :
    (patternLaw N₀ N₁ R.queries₀_le R.queries₁_le).toOuterMeasure
        (coinFreeBadPruned beta128 S N₀ N₁) ≤
      (((G.queries₀.choose 2 * (G.queries₁ * (G.queries₁ - 1)) : ℕ) : ℝ≥0∞) /
            (((N₁ + 1 - G.queries₁) * (N₁ + 2 - G.queries₁) : ℕ) : ℝ≥0∞) +
          (G.queries₀ : ℝ≥0∞) * (((1 * (G.queries₁ * (G.queries₁ - 1)) : ℕ) : ℝ≥0∞) /
            (((N₁ + 1 - G.queries₁) * (N₁ + 2 - G.queries₁) : ℕ) : ℝ≥0∞))) +
        ((nb * 28 * (G.queries₀ * (G.queries₀ - 1)) : ℕ) : ℝ≥0∞) /
            (((N₀ + 1 - G.queries₀) * (N₀ + 2 - G.queries₀) : ℕ) : ℝ≥0∞) *
          (((G.queries₀ * G.queries₁ : ℕ) : ℝ≥0∞) / ((N₁ + 1 - G.queries₁ : ℕ) : ℝ≥0∞)) :=
  checkRoomL_coinFreeBadPruned_tier2_prob_le R.toL (by rw [R.lanes₁]; norm_num) hnb
    (by rw [R.lanes₁]; decide)
    (beta128_value_eq_row_full S R.lanes₁ (by have := R.low_pos; omega) R.low_le R.low)

/-- **`Prune.prune` drops the single of an opened position of level 0 exactly on the patterns
of `lowPairs`**, for every geometry and placement with `CheckRoom`. -/
theorem checkRoom_exists_pruned_iff (R : CheckRoom G S N₀ N₁ d)
    (s : PosSet N₀ G.queries₀ × PosSet N₁ G.queries₁) :
    (∃ a, shiftPoint beta128 0 G.lanes₁ G.finalWords (posOf beta128 s.1 a) ∉
      prune (rows₁ beta128 G (posOf beta128 s.2))
        (fixedSingles beta128 G (posOf beta128 s.1))) ↔
      s ∈ lowPairs G N₀ N₁ :=
  beta128_exists_pruned_iff S R.lanes₁ (by have := R.low_pos; omega) R.low_le R.low R.size₀
    R.size₁ s

/-- **Every pattern of `structLow` has a single of level 0 that `Prune.prune` drops**, for
every geometry and placement with `CheckRoom`. So the family of patterns at which the check
without pruning fails is not a term of these bounds at any size. -/
theorem checkRoom_structLow_exists_pruned (R : CheckRoom G S N₀ N₁ d)
    (s : PosSet N₀ G.queries₀ × PosSet N₁ G.queries₁) (hs : s ∈ structLow G N₀ N₁) :
    ∃ a, shiftPoint beta128 0 G.lanes₁ G.finalWords (posOf beta128 s.1 a) ∉
      prune (rows₁ beta128 G (posOf beta128 s.2))
        (fixedSingles beta128 G (posOf beta128 s.1)) :=
  (checkRoom_exists_pruned_iff R s).mpr (structLow_subset_lowPairs _ _ _ hs)

end Any

/-! ## IronwoodJoinSplit with two inputs -/

section JoinSplit2

/-- **Completeness of the pruned check at IronwoodJoinSplit with two inputs for one header.** For
binding points `z` outside `HeaderBad` and a set `Struct` of positions that contains
`coinFreeBadPruned`, under `coinLawPins` the pruned check fails with probability at most
`Pr[Struct] + 57 / 2 ^ 128 + 30 · 34048 / 2 ^ 128 + 98040 / 2 ^ 128`. The trees have `2 ^ 18` and
`2 ^ 17` positions, and `34048` is the number of words of the model, the occupied prefix. -/
theorem joinSplit2_goodCheckPruned_fail_pins_struct_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.joinSplit2))
    (z : Fin Geometry.joinSplit2.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 18) Geometry.joinSplit2.lanes₀ ⟨0, by decide⟩
      ⟨1, by decide⟩ z)
    (Struct : Set (PosSet (2 ^ 18) Geometry.joinSplit2.queries₀ ×
      PosSet (2 ^ 17) Geometry.joinSplit2.queries₁))
    (hcf : coinFreeBadPruned beta128 joinSplit2S (2 ^ 18) (2 ^ 17) ⊆ Struct) :
    (coinLawPins beta128 (2 ^ 18) (2 ^ 17) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned joinSplit2S (novelCoins beta128 raw) ℓ' = false} ≤
      (patternLaw (2 ^ 18) (2 ^ 17) (by decide) (by decide)).toOuterMeasure Struct +
        (57 / 2 ^ 128 + (30 * 34048 / 2 ^ 128 + 98040 / 2 ^ 128)) := by
  have h := checkRoom_goodCheckPruned_fail_pins_struct_prob_le joinSplit2_checkRoom
    ⟨3, by decide⟩ rfl ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ℓ' z hz Struct hcf
  have e₃ : h2Count Geometry.joinSplit2.deep₀ 0 *
      (2 ^ Geometry.joinSplit2.lanes₀ * (2 ^ Geometry.joinSplit2.lanes₁ *
        Geometry.joinSplit2.finalWords)) = 30 * 34048 := by
    rw [joinSplit2_h2Count_zero]
    rfl
  rw [joinSplit2_scalarCount, e₃, joinSplit2_goodCount] at h
  refine h.trans_eq ?_
  norm_num

/-- **At IronwoodJoinSplit with two inputs the part of `Level.Good` at level 1 without a coin fails
for the pruned singles with probability at most `800 / 131048`** (about `6.10 / 10 ^ 3`) over the
opened positions: `32 · 25` over `2 ^ 17 - 24`. No hypothesis on the positions. -/
theorem joinSplit2_coinFreeBadPruned_prob_le :
    (patternLaw (G := Geometry.joinSplit2) (2 ^ 18) (2 ^ 17) (by decide)
        (by decide)).toOuterMeasure
        (coinFreeBadPruned beta128 joinSplit2S (2 ^ 18) (2 ^ 17)) ≤
      800 / 131048 := by
  refine (checkRoom_coinFreeBadPruned_prob_le joinSplit2_checkRoom).trans_eq ?_
  have e1 : Geometry.joinSplit2.queries₀ * Geometry.joinSplit2.queries₁ = 800 := by decide
  have e2 : 2 ^ 17 + 1 - Geometry.joinSplit2.queries₁ = 131048 := by decide
  rw [e1, e2]
  norm_num

/-- **At IronwoodJoinSplit with two inputs the part of `Level.Good` at level 1 without a coin fails
for the pruned singles with probability at most `297600 / 17173709352 + 32 · (600 / 17173709352)`
for two columns closed together or a value that needs two columns, plus
`910163968 / 68703486882 · (800 / 131048)` for two positions of level 0 in one block of eight.** It
is `checkRoom_coinFreeBadPruned_tier2_prob_le` with `2 ^ 15` blocks. No hypothesis:
`CoinFreeIndepPruned` is not assumed. -/
theorem joinSplit2_coinFreeBadPruned_tier2_split_prob_le :
    (patternLaw (G := Geometry.joinSplit2) (2 ^ 18) (2 ^ 17) (by decide)
        (by decide)).toOuterMeasure
        (coinFreeBadPruned beta128 joinSplit2S (2 ^ 18) (2 ^ 17)) ≤
      (297600 / 17173709352 + 32 * (600 / 17173709352)) +
        910163968 / 68703486882 * (800 / 131048) := by
  have h := checkRoom_coinFreeBadPruned_tier2_prob_le joinSplit2_checkRoom (nb := 2 ^ 15)
    (by decide)
  refine h.trans_eq ?_
  have e₀ : Geometry.joinSplit2.queries₀ = 32 := by decide
  have e₁ : Geometry.joinSplit2.queries₁ = 25 := by decide
  have n1 : Nat.choose 32 2 * (25 * (25 - 1)) = 297600 := by decide
  have n2 : 1 * (25 * (25 - 1)) = 600 := by decide
  have n3 : (2 ^ 17 + 1 - 25) * (2 ^ 17 + 2 - 25) = 17173709352 := by decide
  have n4 : 2 ^ 15 * 28 * (32 * (32 - 1)) = 910163968 := by decide
  have n5 : (2 ^ 18 + 1 - 32) * (2 ^ 18 + 2 - 32) = 68703486882 := by decide
  have n6 : 32 * 25 = 800 := by decide
  have n7 : 2 ^ 17 + 1 - 25 = 131048 := by decide
  rw [e₀, e₁, n1, n2, n3, n4, n5, n6, n7]
  norm_num

set_option exponentiation.threshold 512 in
/-- **At IronwoodJoinSplit with two inputs the part of `Level.Good` at level 1 without a coin fails
for the pruned singles with probability at most `100 / 10 ^ 6`** over the opened positions. No
hypothesis. The value of the bound of `joinSplit2_coinFreeBadPruned_tier2_split_prob_le` is about
`9.932 / 10 ^ 5`. -/
theorem joinSplit2_coinFreeBadPruned_tier2_prob_le :
    (patternLaw (G := Geometry.joinSplit2) (2 ^ 18) (2 ^ 17) (by decide)
        (by decide)).toOuterMeasure
        (coinFreeBadPruned beta128 joinSplit2S (2 ^ 18) (2 ^ 17)) ≤
      100 / 10 ^ 6 := by
  refine joinSplit2_coinFreeBadPruned_tier2_split_prob_le.trans ?_
  have hc : (100 : ℝ≥0∞) / 10 ^ 6 ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

/-- **The pruned check at IronwoodJoinSplit with two inputs fails with probability at most
`800 / 131048 + 57 / 2 ^ 128 + 30 · 34048 / 2 ^ 128 + 98040 / 2 ^ 128` for one header**, for
binding points `z` outside `HeaderBad`, under `coinLawPins`. No hypothesis on the positions. This is
a proved upper bound, not the rate of the check. -/
theorem joinSplit2_goodCheckPruned_fail_pins_free_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.joinSplit2))
    (z : Fin Geometry.joinSplit2.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 18) Geometry.joinSplit2.lanes₀ ⟨0, by decide⟩
      ⟨1, by decide⟩ z) :
    (coinLawPins beta128 (2 ^ 18) (2 ^ 17) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned joinSplit2S (novelCoins beta128 raw) ℓ' = false} ≤
      800 / 131048 + (57 / 2 ^ 128 + (30 * 34048 / 2 ^ 128 + 98040 / 2 ^ 128)) :=
  (joinSplit2_goodCheckPruned_fail_pins_struct_prob_le ℓ' z hz _ subset_rfl).trans
    (add_le_add_left joinSplit2_coinFreeBadPruned_prob_le _)

/-- **The pruned check at IronwoodJoinSplit with two inputs fails with probability at most
`100 / 10 ^ 6 + 57 / 2 ^ 128 + 30 · 34048 / 2 ^ 128 + 98040 / 2 ^ 128` for one header**, for
binding points `z` outside `HeaderBad`, under `coinLawPins`. No hypothesis on the positions. This is
a proved upper bound, not the rate of the check; no measurement and no conditional bound is carried
over from `2 ^ 15` words. -/
theorem joinSplit2_goodCheckPruned_fail_pins_tier2_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.joinSplit2))
    (z : Fin Geometry.joinSplit2.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 18) Geometry.joinSplit2.lanes₀ ⟨0, by decide⟩
      ⟨1, by decide⟩ z) :
    (coinLawPins beta128 (2 ^ 18) (2 ^ 17) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned joinSplit2S (novelCoins beta128 raw) ℓ' = false} ≤
      100 / 10 ^ 6 + (57 / 2 ^ 128 + (30 * 34048 / 2 ^ 128 + 98040 / 2 ^ 128)) :=
  (joinSplit2_goodCheckPruned_fail_pins_struct_prob_le ℓ' z hz _ subset_rfl).trans
    (add_le_add_left joinSplit2_coinFreeBadPruned_tier2_prob_le _)

/-- The sum of `wideBoundReal` over the blocks `1, …, 5` at IronwoodJoinSplit with two inputs. -/
theorem joinSplit2_wideBoundReal_sum_le :
    ∑ k ∈ Finset.range 5, wideBoundReal 3 (32 / 2 ^ 18) (25 / 2 ^ 17) (k + 1) ≤
      72 / 10 ^ 12 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wideBoundReal]
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

/-- **At IronwoodJoinSplit with two inputs the patterns `extraWide` of the blocks `1, …, 5` have
probability at most `72 / 10 ^ 12`** (about `7.11 / 10 ^ 11`), under `patternLaw` with `2 ^ 18` and
`2 ^ 17` positions. This is the number that `CoinFreeIndepPruned` would give; that hypothesis is not
proved at this key. -/
theorem joinSplit2_extraWide_prob_le :
    (patternLaw (G := Geometry.joinSplit2) (2 ^ 18) (2 ^ 17) (by decide)
        (by decide)).toOuterMeasure (extraWide Geometry.joinSplit2 (2 ^ 18) (2 ^ 17) 5) ≤
      72 / 10 ^ 12 := by
  refine (extraWide_prob_le Geometry.joinSplit2 (2 ^ 18) (2 ^ 17) (by decide) (by decide)
    5).trans ?_
  have e₀ : ((Geometry.joinSplit2.queries₀ : ℝ≥0∞) / ((2 ^ 18 : ℕ) : ℝ≥0∞)) =
      ENNReal.ofReal (32 / 2 ^ 18) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num [Geometry.joinSplit2]
  have e₁ : ((Geometry.joinSplit2.queries₁ : ℝ≥0∞) / ((2 ^ 17 : ℕ) : ℝ≥0∞)) =
      ENNReal.ofReal (25 / 2 ^ 17) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num [Geometry.joinSplit2]
  have e₂ : ((72 / 10 ^ 12 : ℝ≥0∞)) = ENNReal.ofReal (72 / 10 ^ 12) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [e₀, e₁, e₂]
  simp only [wideBound_ofReal _ (by positivity : (0 : ℝ) ≤ 32 / 2 ^ 18)
    (by positivity : (0 : ℝ) ≤ 25 / 2 ^ 17)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ =>
    wideBoundReal_nonneg _ (by positivity) (by positivity) _]
  exact ENNReal.ofReal_le_ofReal joinSplit2_wideBoundReal_sum_le

end JoinSplit2

/-! ## OrchardRecovery -/

section OrchardRecovery

/-- **Completeness of the pruned check at OrchardRecovery for one header.** For binding points `z`
outside `HeaderBad` and a set `Struct` of positions that contains `coinFreeBadPruned`, under
`coinLawPins` the pruned check fails with probability at most
`Pr[Struct] + 57 / 2 ^ 128 + 30 · 37632 / 2 ^ 128 + 122460 / 2 ^ 128`. The trees have `2 ^ 18` and
`2 ^ 17` positions, and `37632` is the number of words of the model, the occupied prefix. -/
theorem orchardRecovery_goodCheckPruned_fail_pins_struct_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.orchardRecovery))
    (z : Fin Geometry.orchardRecovery.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 18) Geometry.orchardRecovery.lanes₀ ⟨0, by decide⟩
      ⟨1, by decide⟩ z)
    (Struct : Set (PosSet (2 ^ 18) Geometry.orchardRecovery.queries₀ ×
      PosSet (2 ^ 17) Geometry.orchardRecovery.queries₁))
    (hcf : coinFreeBadPruned beta128 orchardRecoveryS (2 ^ 18) (2 ^ 17) ⊆ Struct) :
    (coinLawPins beta128 (2 ^ 18) (2 ^ 17) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned orchardRecoveryS (novelCoins beta128 raw) ℓ' = false} ≤
      (patternLaw (2 ^ 18) (2 ^ 17) (by decide) (by decide)).toOuterMeasure Struct +
        (57 / 2 ^ 128 + (30 * 37632 / 2 ^ 128 + 122460 / 2 ^ 128)) := by
  have h := checkRoom_goodCheckPruned_fail_pins_struct_prob_le orchardRecovery_checkRoom
    ⟨3, by decide⟩ rfl ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ℓ' z hz Struct hcf
  have e₃ : h2Count Geometry.orchardRecovery.deep₀ 0 *
      (2 ^ Geometry.orchardRecovery.lanes₀ * (2 ^ Geometry.orchardRecovery.lanes₁ *
        Geometry.orchardRecovery.finalWords)) = 30 * 37632 := by
    rw [orchardRecovery_h2Count_zero]
    rfl
  rw [orchardRecovery_scalarCount, e₃, orchardRecovery_goodCount] at h
  refine h.trans_eq ?_
  norm_num

/-- **At OrchardRecovery the part of `Level.Good` at level 1 without a coin fails for the pruned
singles with probability at most `858 / 131047`** (about `6.55 / 10 ^ 3`) over the opened positions:
`33 · 26` over `2 ^ 17 - 25`. No hypothesis on the positions. -/
theorem orchardRecovery_coinFreeBadPruned_prob_le :
    (patternLaw (G := Geometry.orchardRecovery) (2 ^ 18) (2 ^ 17) (by decide)
        (by decide)).toOuterMeasure
        (coinFreeBadPruned beta128 orchardRecoveryS (2 ^ 18) (2 ^ 17)) ≤
      858 / 131047 := by
  refine (checkRoom_coinFreeBadPruned_prob_le orchardRecovery_checkRoom).trans_eq ?_
  have e1 : Geometry.orchardRecovery.queries₀ * Geometry.orchardRecovery.queries₁ = 858 := by decide
  have e2 : 2 ^ 17 + 1 - Geometry.orchardRecovery.queries₁ = 131047 := by decide
  rw [e1, e2]
  norm_num

/-- **At OrchardRecovery the part of `Level.Good` at level 1 without a coin fails for the pruned
singles with probability at most `343200 / 17173447256 + 33 · (650 / 17173447256)` for two columns
closed together or a value that needs two columns, plus
`968884224 / 68702962656 · (858 / 131047)` for two positions of level 0 in one block of eight.** It
is `checkRoom_coinFreeBadPruned_tier2_prob_le` with `2 ^ 15` blocks. No hypothesis:
`CoinFreeIndepPruned` is not assumed. -/
theorem orchardRecovery_coinFreeBadPruned_tier2_split_prob_le :
    (patternLaw (G := Geometry.orchardRecovery) (2 ^ 18) (2 ^ 17) (by decide)
        (by decide)).toOuterMeasure
        (coinFreeBadPruned beta128 orchardRecoveryS (2 ^ 18) (2 ^ 17)) ≤
      (343200 / 17173447256 + 33 * (650 / 17173447256)) +
        968884224 / 68702962656 * (858 / 131047) := by
  have h := checkRoom_coinFreeBadPruned_tier2_prob_le orchardRecovery_checkRoom (nb := 2 ^ 15)
    (by decide)
  refine h.trans_eq ?_
  have e₀ : Geometry.orchardRecovery.queries₀ = 33 := by decide
  have e₁ : Geometry.orchardRecovery.queries₁ = 26 := by decide
  have n1 : Nat.choose 33 2 * (26 * (26 - 1)) = 343200 := by decide
  have n2 : 1 * (26 * (26 - 1)) = 650 := by decide
  have n3 : (2 ^ 17 + 1 - 26) * (2 ^ 17 + 2 - 26) = 17173447256 := by decide
  have n4 : 2 ^ 15 * 28 * (33 * (33 - 1)) = 968884224 := by decide
  have n5 : (2 ^ 18 + 1 - 33) * (2 ^ 18 + 2 - 33) = 68702962656 := by decide
  have n6 : 33 * 26 = 858 := by decide
  have n7 : 2 ^ 17 + 1 - 26 = 131047 := by decide
  rw [e₀, e₁, n1, n2, n3, n4, n5, n6, n7]
  norm_num

set_option exponentiation.threshold 512 in
/-- **At OrchardRecovery the part of `Level.Good` at level 1 without a coin fails for the pruned
singles with probability at most `114 / 10 ^ 6`** over the opened positions. No hypothesis. The
value of the bound of `orchardRecovery_coinFreeBadPruned_tier2_split_prob_le` is about
`1.136 / 10 ^ 4`. -/
theorem orchardRecovery_coinFreeBadPruned_tier2_prob_le :
    (patternLaw (G := Geometry.orchardRecovery) (2 ^ 18) (2 ^ 17) (by decide)
        (by decide)).toOuterMeasure
        (coinFreeBadPruned beta128 orchardRecoveryS (2 ^ 18) (2 ^ 17)) ≤
      114 / 10 ^ 6 := by
  refine orchardRecovery_coinFreeBadPruned_tier2_split_prob_le.trans ?_
  have hc : (114 : ℝ≥0∞) / 10 ^ 6 ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

/-- **The pruned check at OrchardRecovery fails with probability at most
`858 / 131047 + 57 / 2 ^ 128 + 30 · 37632 / 2 ^ 128 + 122460 / 2 ^ 128` for one header**, for
binding points `z` outside `HeaderBad`, under `coinLawPins`. No hypothesis on the positions. This is
a proved upper bound, not the rate of the check. -/
theorem orchardRecovery_goodCheckPruned_fail_pins_free_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.orchardRecovery))
    (z : Fin Geometry.orchardRecovery.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 18) Geometry.orchardRecovery.lanes₀ ⟨0, by decide⟩
      ⟨1, by decide⟩ z) :
    (coinLawPins beta128 (2 ^ 18) (2 ^ 17) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned orchardRecoveryS (novelCoins beta128 raw) ℓ' = false} ≤
      858 / 131047 + (57 / 2 ^ 128 + (30 * 37632 / 2 ^ 128 + 122460 / 2 ^ 128)) :=
  (orchardRecovery_goodCheckPruned_fail_pins_struct_prob_le ℓ' z hz _ subset_rfl).trans
    (add_le_add_left orchardRecovery_coinFreeBadPruned_prob_le _)

/-- **The pruned check at OrchardRecovery fails with probability at most
`114 / 10 ^ 6 + 57 / 2 ^ 128 + 30 · 37632 / 2 ^ 128 + 122460 / 2 ^ 128` for one header**, for
binding points `z` outside `HeaderBad`, under `coinLawPins`. No hypothesis on the positions. This is
a proved upper bound, not the rate of the check; no measurement and no conditional bound is carried
over from `2 ^ 15` words. -/
theorem orchardRecovery_goodCheckPruned_fail_pins_tier2_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.orchardRecovery))
    (z : Fin Geometry.orchardRecovery.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 18) Geometry.orchardRecovery.lanes₀ ⟨0, by decide⟩
      ⟨1, by decide⟩ z) :
    (coinLawPins beta128 (2 ^ 18) (2 ^ 17) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned orchardRecoveryS (novelCoins beta128 raw) ℓ' = false} ≤
      114 / 10 ^ 6 + (57 / 2 ^ 128 + (30 * 37632 / 2 ^ 128 + 122460 / 2 ^ 128)) :=
  (orchardRecovery_goodCheckPruned_fail_pins_struct_prob_le ℓ' z hz _ subset_rfl).trans
    (add_le_add_left orchardRecovery_coinFreeBadPruned_tier2_prob_le _)

/-- The sum of `wideBoundReal` over the blocks `1, …, 5` at OrchardRecovery. -/
theorem orchardRecovery_wideBoundReal_sum_le :
    ∑ k ∈ Finset.range 5, wideBoundReal 3 (33 / 2 ^ 18) (26 / 2 ^ 17) (k + 1) ≤
      80 / 10 ^ 12 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wideBoundReal]
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

/-- **At OrchardRecovery the patterns `extraWide` of the blocks `1, …, 5` have probability at most
`80 / 10 ^ 12`** (about `7.93 / 10 ^ 11`), under `patternLaw` with `2 ^ 18` and `2 ^ 17` positions.
This is the number that `CoinFreeIndepPruned` would give; that hypothesis is not proved at this key.
-/
theorem orchardRecovery_extraWide_prob_le :
    (patternLaw (G := Geometry.orchardRecovery) (2 ^ 18) (2 ^ 17) (by decide)
        (by decide)).toOuterMeasure (extraWide Geometry.orchardRecovery (2 ^ 18) (2 ^ 17) 5) ≤
      80 / 10 ^ 12 := by
  refine (extraWide_prob_le Geometry.orchardRecovery (2 ^ 18) (2 ^ 17) (by decide) (by decide)
    5).trans ?_
  have e₀ : ((Geometry.orchardRecovery.queries₀ : ℝ≥0∞) / ((2 ^ 18 : ℕ) : ℝ≥0∞)) =
      ENNReal.ofReal (33 / 2 ^ 18) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num [Geometry.orchardRecovery]
  have e₁ : ((Geometry.orchardRecovery.queries₁ : ℝ≥0∞) / ((2 ^ 17 : ℕ) : ℝ≥0∞)) =
      ENNReal.ofReal (26 / 2 ^ 17) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num [Geometry.orchardRecovery]
  have e₂ : ((80 / 10 ^ 12 : ℝ≥0∞)) = ENNReal.ofReal (80 / 10 ^ 12) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [e₀, e₁, e₂]
  simp only [wideBound_ofReal _ (by positivity : (0 : ℝ) ≤ 33 / 2 ^ 18)
    (by positivity : (0 : ℝ) ≤ 26 / 2 ^ 17)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ =>
    wideBoundReal_nonneg _ (by positivity) (by positivity) _]
  exact ENNReal.ofReal_le_ofReal orchardRecovery_wideBoundReal_sum_le

end OrchardRecovery

/-! ## SaplingRecovery -/

section SaplingRecovery

/-- **Completeness of the pruned check at SaplingRecovery for one header.** For binding points `z`
outside `HeaderBad` and a set `Struct` of positions that contains `coinFreeBadPruned`, under
`coinLawPins` the pruned check fails with probability at most
`Pr[Struct] + 57 / 2 ^ 128 + 30 · 55040 / 2 ^ 128 + 179045 / 2 ^ 128`. The trees have `2 ^ 18` and
`2 ^ 17` positions, and `55040` is the number of words of the model, the occupied prefix. -/
theorem saplingRecovery_goodCheckPruned_fail_pins_struct_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.saplingRecovery))
    (z : Fin Geometry.saplingRecovery.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 18) Geometry.saplingRecovery.lanes₀ ⟨0, by decide⟩
      ⟨1, by decide⟩ z)
    (Struct : Set (PosSet (2 ^ 18) Geometry.saplingRecovery.queries₀ ×
      PosSet (2 ^ 17) Geometry.saplingRecovery.queries₁))
    (hcf : coinFreeBadPruned beta128 saplingRecoveryS (2 ^ 18) (2 ^ 17) ⊆ Struct) :
    (coinLawPins beta128 (2 ^ 18) (2 ^ 17) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned saplingRecoveryS (novelCoins beta128 raw) ℓ' = false} ≤
      (patternLaw (2 ^ 18) (2 ^ 17) (by decide) (by decide)).toOuterMeasure Struct +
        (57 / 2 ^ 128 + (30 * 55040 / 2 ^ 128 + 179045 / 2 ^ 128)) := by
  have h := checkRoom_goodCheckPruned_fail_pins_struct_prob_le saplingRecovery_checkRoom
    ⟨3, by decide⟩ rfl ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ℓ' z hz Struct hcf
  have e₃ : h2Count Geometry.saplingRecovery.deep₀ 0 *
      (2 ^ Geometry.saplingRecovery.lanes₀ * (2 ^ Geometry.saplingRecovery.lanes₁ *
        Geometry.saplingRecovery.finalWords)) = 30 * 55040 := by
    rw [saplingRecovery_h2Count_zero]
    rfl
  rw [saplingRecovery_scalarCount, e₃, saplingRecovery_goodCount] at h
  refine h.trans_eq ?_
  norm_num

/-- **At SaplingRecovery the part of `Level.Good` at level 1 without a coin fails for the pruned
singles with probability at most `1008 / 131045`** (about `7.69 / 10 ^ 3`) over the opened
positions: `36 · 28` over `2 ^ 17 - 27`. No hypothesis on the positions. -/
theorem saplingRecovery_coinFreeBadPruned_prob_le :
    (patternLaw (G := Geometry.saplingRecovery) (2 ^ 18) (2 ^ 17) (by decide)
        (by decide)).toOuterMeasure
        (coinFreeBadPruned beta128 saplingRecoveryS (2 ^ 18) (2 ^ 17)) ≤
      1008 / 131045 := by
  refine (checkRoom_coinFreeBadPruned_prob_le saplingRecovery_checkRoom).trans_eq ?_
  have e1 : Geometry.saplingRecovery.queries₀ * Geometry.saplingRecovery.queries₁ = 1008 := by
    decide
  have e2 : 2 ^ 17 + 1 - Geometry.saplingRecovery.queries₁ = 131045 := by decide
  rw [e1, e2]
  norm_num

/-- **At SaplingRecovery the part of `Level.Good` at level 1 without a coin fails for the pruned
singles with probability at most `476280 / 17172923070 + 36 · (756 / 17172923070)` for two columns
closed together or a value that needs two columns, plus
`1156055040 / 68701389990 · (1008 / 131045)` for two positions of level 0 in one block of eight.**
It is `checkRoom_coinFreeBadPruned_tier2_prob_le` with `2 ^ 15` blocks. No hypothesis:
`CoinFreeIndepPruned` is not assumed. -/
theorem saplingRecovery_coinFreeBadPruned_tier2_split_prob_le :
    (patternLaw (G := Geometry.saplingRecovery) (2 ^ 18) (2 ^ 17) (by decide)
        (by decide)).toOuterMeasure
        (coinFreeBadPruned beta128 saplingRecoveryS (2 ^ 18) (2 ^ 17)) ≤
      (476280 / 17172923070 + 36 * (756 / 17172923070)) +
        1156055040 / 68701389990 * (1008 / 131045) := by
  have h := checkRoom_coinFreeBadPruned_tier2_prob_le saplingRecovery_checkRoom (nb := 2 ^ 15)
    (by decide)
  refine h.trans_eq ?_
  have e₀ : Geometry.saplingRecovery.queries₀ = 36 := by decide
  have e₁ : Geometry.saplingRecovery.queries₁ = 28 := by decide
  have n1 : Nat.choose 36 2 * (28 * (28 - 1)) = 476280 := by decide
  have n2 : 1 * (28 * (28 - 1)) = 756 := by decide
  have n3 : (2 ^ 17 + 1 - 28) * (2 ^ 17 + 2 - 28) = 17172923070 := by decide
  have n4 : 2 ^ 15 * 28 * (36 * (36 - 1)) = 1156055040 := by decide
  have n5 : (2 ^ 18 + 1 - 36) * (2 ^ 18 + 2 - 36) = 68701389990 := by decide
  have n6 : 36 * 28 = 1008 := by decide
  have n7 : 2 ^ 17 + 1 - 28 = 131045 := by decide
  rw [e₀, e₁, n1, n2, n3, n4, n5, n6, n7]
  norm_num

set_option exponentiation.threshold 512 in
/-- **At SaplingRecovery the part of `Level.Good` at level 1 without a coin fails for the pruned
singles with probability at most `159 / 10 ^ 6`** over the opened positions. No hypothesis. The
value of the bound of `saplingRecovery_coinFreeBadPruned_tier2_split_prob_le` is about
`1.588 / 10 ^ 4`. -/
theorem saplingRecovery_coinFreeBadPruned_tier2_prob_le :
    (patternLaw (G := Geometry.saplingRecovery) (2 ^ 18) (2 ^ 17) (by decide)
        (by decide)).toOuterMeasure
        (coinFreeBadPruned beta128 saplingRecoveryS (2 ^ 18) (2 ^ 17)) ≤
      159 / 10 ^ 6 := by
  refine saplingRecovery_coinFreeBadPruned_tier2_split_prob_le.trans ?_
  have hc : (159 : ℝ≥0∞) / 10 ^ 6 ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

/-- **The pruned check at SaplingRecovery fails with probability at most
`1008 / 131045 + 57 / 2 ^ 128 + 30 · 55040 / 2 ^ 128 + 179045 / 2 ^ 128` for one header**, for
binding points `z` outside `HeaderBad`, under `coinLawPins`. No hypothesis on the positions. This is
a proved upper bound, not the rate of the check. -/
theorem saplingRecovery_goodCheckPruned_fail_pins_free_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.saplingRecovery))
    (z : Fin Geometry.saplingRecovery.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 18) Geometry.saplingRecovery.lanes₀ ⟨0, by decide⟩
      ⟨1, by decide⟩ z) :
    (coinLawPins beta128 (2 ^ 18) (2 ^ 17) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned saplingRecoveryS (novelCoins beta128 raw) ℓ' = false} ≤
      1008 / 131045 + (57 / 2 ^ 128 + (30 * 55040 / 2 ^ 128 + 179045 / 2 ^ 128)) :=
  (saplingRecovery_goodCheckPruned_fail_pins_struct_prob_le ℓ' z hz _ subset_rfl).trans
    (add_le_add_left saplingRecovery_coinFreeBadPruned_prob_le _)

/-- **The pruned check at SaplingRecovery fails with probability at most
`159 / 10 ^ 6 + 57 / 2 ^ 128 + 30 · 55040 / 2 ^ 128 + 179045 / 2 ^ 128` for one header**, for
binding points `z` outside `HeaderBad`, under `coinLawPins`. No hypothesis on the positions. This is
a proved upper bound, not the rate of the check; no measurement and no conditional bound is carried
over from `2 ^ 15` words. -/
theorem saplingRecovery_goodCheckPruned_fail_pins_tier2_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.saplingRecovery))
    (z : Fin Geometry.saplingRecovery.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 18) Geometry.saplingRecovery.lanes₀ ⟨0, by decide⟩
      ⟨1, by decide⟩ z) :
    (coinLawPins beta128 (2 ^ 18) (2 ^ 17) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned saplingRecoveryS (novelCoins beta128 raw) ℓ' = false} ≤
      159 / 10 ^ 6 + (57 / 2 ^ 128 + (30 * 55040 / 2 ^ 128 + 179045 / 2 ^ 128)) :=
  (saplingRecovery_goodCheckPruned_fail_pins_struct_prob_le ℓ' z hz _ subset_rfl).trans
    (add_le_add_left saplingRecovery_coinFreeBadPruned_tier2_prob_le _)

/-- The sum of `wideBoundReal` over the blocks `1, …, 5` at SaplingRecovery. -/
theorem saplingRecovery_wideBoundReal_sum_le :
    ∑ k ∈ Finset.range 5, wideBoundReal 3 (36 / 2 ^ 18) (28 / 2 ^ 17) (k + 1) ≤
      101 / 10 ^ 12 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wideBoundReal]
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

/-- **At SaplingRecovery the patterns `extraWide` of the blocks `1, …, 5` have probability at most
`101 / 10 ^ 12`** (about `1.003 / 10 ^ 10`), under `patternLaw` with `2 ^ 18` and `2 ^ 17`
positions.
This is the number that `CoinFreeIndepPruned` would give; that hypothesis is not proved at this key.
-/
theorem saplingRecovery_extraWide_prob_le :
    (patternLaw (G := Geometry.saplingRecovery) (2 ^ 18) (2 ^ 17) (by decide)
        (by decide)).toOuterMeasure (extraWide Geometry.saplingRecovery (2 ^ 18) (2 ^ 17) 5) ≤
      101 / 10 ^ 12 := by
  refine (extraWide_prob_le Geometry.saplingRecovery (2 ^ 18) (2 ^ 17) (by decide) (by decide)
    5).trans ?_
  have e₀ : ((Geometry.saplingRecovery.queries₀ : ℝ≥0∞) / ((2 ^ 18 : ℕ) : ℝ≥0∞)) =
      ENNReal.ofReal (36 / 2 ^ 18) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num [Geometry.saplingRecovery]
  have e₁ : ((Geometry.saplingRecovery.queries₁ : ℝ≥0∞) / ((2 ^ 17 : ℕ) : ℝ≥0∞)) =
      ENNReal.ofReal (28 / 2 ^ 17) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num [Geometry.saplingRecovery]
  have e₂ : ((101 / 10 ^ 12 : ℝ≥0∞)) = ENNReal.ofReal (101 / 10 ^ 12) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [e₀, e₁, e₂]
  simp only [wideBound_ofReal _ (by positivity : (0 : ℝ) ≤ 36 / 2 ^ 18)
    (by positivity : (0 : ℝ) ≤ 28 / 2 ^ 17)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ =>
    wideBoundReal_nonneg _ (by positivity) (by positivity) _]
  exact ENNReal.ofReal_le_ofReal saplingRecovery_wideBoundReal_sum_le

end SaplingRecovery

/-! ## IronwoodJoinSplit with five inputs -/

section JoinSplit5

/-- **Completeness of the pruned check at IronwoodJoinSplit with five inputs for one header.** For
binding points `z` outside `HeaderBad` and a set `Struct` of positions that contains
`coinFreeBadPruned`, under `coinLawPins` the pruned check fails with probability at most
`Pr[Struct] + 57 / 2 ^ 128 + 30 · 72448 / 2 ^ 128 + 235612 / 2 ^ 128`. The trees have `2 ^ 19` and
`2 ^ 18` positions, and `72448` is the number of words of the model, the occupied prefix. -/
theorem joinSplit5_goodCheckPruned_fail_pins_struct_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.joinSplit5))
    (z : Fin Geometry.joinSplit5.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 19) Geometry.joinSplit5.lanes₀ ⟨0, by decide⟩
      ⟨1, by decide⟩ z)
    (Struct : Set (PosSet (2 ^ 19) Geometry.joinSplit5.queries₀ ×
      PosSet (2 ^ 18) Geometry.joinSplit5.queries₁))
    (hcf : coinFreeBadPruned beta128 joinSplit5S (2 ^ 19) (2 ^ 18) ⊆ Struct) :
    (coinLawPins beta128 (2 ^ 19) (2 ^ 18) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned joinSplit5S (novelCoins beta128 raw) ℓ' = false} ≤
      (patternLaw (2 ^ 19) (2 ^ 18) (by decide) (by decide)).toOuterMeasure Struct +
        (57 / 2 ^ 128 + (30 * 72448 / 2 ^ 128 + 235612 / 2 ^ 128)) := by
  have h := checkRoom_goodCheckPruned_fail_pins_struct_prob_le joinSplit5_checkRoom
    ⟨3, by decide⟩ rfl ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ℓ' z hz Struct hcf
  have e₃ : h2Count Geometry.joinSplit5.deep₀ 0 *
      (2 ^ Geometry.joinSplit5.lanes₀ * (2 ^ Geometry.joinSplit5.lanes₁ *
        Geometry.joinSplit5.finalWords)) = 30 * 72448 := by
    rw [joinSplit5_h2Count_zero]
    rfl
  rw [joinSplit5_scalarCount, e₃, joinSplit5_goodCount] at h
  refine h.trans_eq ?_
  norm_num

/-- **At IronwoodJoinSplit with five inputs the part of `Level.Good` at level 1 without a coin fails
for the pruned singles with probability at most `858 / 262119`** (about `3.27 / 10 ^ 3`) over the
opened positions: `33 · 26` over `2 ^ 18 - 25`. No hypothesis on the positions. -/
theorem joinSplit5_coinFreeBadPruned_prob_le :
    (patternLaw (G := Geometry.joinSplit5) (2 ^ 19) (2 ^ 18) (by decide)
        (by decide)).toOuterMeasure
        (coinFreeBadPruned beta128 joinSplit5S (2 ^ 19) (2 ^ 18)) ≤
      858 / 262119 := by
  refine (checkRoom_coinFreeBadPruned_prob_le joinSplit5_checkRoom).trans_eq ?_
  have e1 : Geometry.joinSplit5.queries₀ * Geometry.joinSplit5.queries₁ = 858 := by decide
  have e2 : 2 ^ 18 + 1 - Geometry.joinSplit5.queries₁ = 262119 := by decide
  rw [e1, e2]
  norm_num

/-- **At IronwoodJoinSplit with five inputs the part of `Level.Good` at level 1 without a coin fails
for the pruned singles with probability at most `343200 / 68706632280 + 33 · (650 / 68706632280)`
for two columns closed together or a value that needs two columns, plus
`1937768448 / 274844877792 · (858 / 262119)` for two positions of level 0 in one block of eight.**
It is `checkRoom_coinFreeBadPruned_tier2_prob_le` with `2 ^ 16` blocks. No hypothesis:
`CoinFreeIndepPruned` is not assumed. -/
theorem joinSplit5_coinFreeBadPruned_tier2_split_prob_le :
    (patternLaw (G := Geometry.joinSplit5) (2 ^ 19) (2 ^ 18) (by decide)
        (by decide)).toOuterMeasure
        (coinFreeBadPruned beta128 joinSplit5S (2 ^ 19) (2 ^ 18)) ≤
      (343200 / 68706632280 + 33 * (650 / 68706632280)) +
        1937768448 / 274844877792 * (858 / 262119) := by
  have h := checkRoom_coinFreeBadPruned_tier2_prob_le joinSplit5_checkRoom (nb := 2 ^ 16)
    (by decide)
  refine h.trans_eq ?_
  have e₀ : Geometry.joinSplit5.queries₀ = 33 := by decide
  have e₁ : Geometry.joinSplit5.queries₁ = 26 := by decide
  have n1 : Nat.choose 33 2 * (26 * (26 - 1)) = 343200 := by decide
  have n2 : 1 * (26 * (26 - 1)) = 650 := by decide
  have n3 : (2 ^ 18 + 1 - 26) * (2 ^ 18 + 2 - 26) = 68706632280 := by decide
  have n4 : 2 ^ 16 * 28 * (33 * (33 - 1)) = 1937768448 := by decide
  have n5 : (2 ^ 19 + 1 - 33) * (2 ^ 19 + 2 - 33) = 274844877792 := by decide
  have n6 : 33 * 26 = 858 := by decide
  have n7 : 2 ^ 18 + 1 - 26 = 262119 := by decide
  rw [e₀, e₁, n1, n2, n3, n4, n5, n6, n7]
  norm_num

set_option exponentiation.threshold 512 in
/-- **At IronwoodJoinSplit with five inputs the part of `Level.Good` at level 1 without a coin fails
for the pruned singles with probability at most `29 / 10 ^ 6`** over the opened positions. No
hypothesis. The value of the bound of `joinSplit5_coinFreeBadPruned_tier2_split_prob_le` is about
`2.839 / 10 ^ 5`. -/
theorem joinSplit5_coinFreeBadPruned_tier2_prob_le :
    (patternLaw (G := Geometry.joinSplit5) (2 ^ 19) (2 ^ 18) (by decide)
        (by decide)).toOuterMeasure
        (coinFreeBadPruned beta128 joinSplit5S (2 ^ 19) (2 ^ 18)) ≤
      29 / 10 ^ 6 := by
  refine joinSplit5_coinFreeBadPruned_tier2_split_prob_le.trans ?_
  have hc : (29 : ℝ≥0∞) / 10 ^ 6 ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

/-- **The pruned check at IronwoodJoinSplit with five inputs fails with probability at most
`858 / 262119 + 57 / 2 ^ 128 + 30 · 72448 / 2 ^ 128 + 235612 / 2 ^ 128` for one header**, for
binding points `z` outside `HeaderBad`, under `coinLawPins`. No hypothesis on the positions. This is
a proved upper bound, not the rate of the check. -/
theorem joinSplit5_goodCheckPruned_fail_pins_free_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.joinSplit5))
    (z : Fin Geometry.joinSplit5.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 19) Geometry.joinSplit5.lanes₀ ⟨0, by decide⟩
      ⟨1, by decide⟩ z) :
    (coinLawPins beta128 (2 ^ 19) (2 ^ 18) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned joinSplit5S (novelCoins beta128 raw) ℓ' = false} ≤
      858 / 262119 + (57 / 2 ^ 128 + (30 * 72448 / 2 ^ 128 + 235612 / 2 ^ 128)) :=
  (joinSplit5_goodCheckPruned_fail_pins_struct_prob_le ℓ' z hz _ subset_rfl).trans
    (add_le_add_left joinSplit5_coinFreeBadPruned_prob_le _)

/-- **The pruned check at IronwoodJoinSplit with five inputs fails with probability at most
`29 / 10 ^ 6 + 57 / 2 ^ 128 + 30 · 72448 / 2 ^ 128 + 235612 / 2 ^ 128` for one header**, for binding
points `z` outside `HeaderBad`, under `coinLawPins`. No hypothesis on the positions. This is a
proved upper bound, not the rate of the check; no measurement and no conditional bound is carried
over from `2 ^ 15` words. -/
theorem joinSplit5_goodCheckPruned_fail_pins_tier2_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.joinSplit5))
    (z : Fin Geometry.joinSplit5.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 19) Geometry.joinSplit5.lanes₀ ⟨0, by decide⟩
      ⟨1, by decide⟩ z) :
    (coinLawPins beta128 (2 ^ 19) (2 ^ 18) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned joinSplit5S (novelCoins beta128 raw) ℓ' = false} ≤
      29 / 10 ^ 6 + (57 / 2 ^ 128 + (30 * 72448 / 2 ^ 128 + 235612 / 2 ^ 128)) :=
  (joinSplit5_goodCheckPruned_fail_pins_struct_prob_le ℓ' z hz _ subset_rfl).trans
    (add_le_add_left joinSplit5_coinFreeBadPruned_tier2_prob_le _)

/-- The sum of `wideBoundReal` over the blocks `1, …, 5` at IronwoodJoinSplit with five inputs. -/
theorem joinSplit5_wideBoundReal_sum_le :
    ∑ k ∈ Finset.range 5, wideBoundReal 3 (33 / 2 ^ 19) (26 / 2 ^ 18) (k + 1) ≤
      10 / 10 ^ 12 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wideBoundReal]
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

/-- **At IronwoodJoinSplit with five inputs the patterns `extraWide` of the blocks `1, …, 5` have
probability at most `10 / 10 ^ 12`** (about `9.91 / 10 ^ 12`), under `patternLaw` with `2 ^ 19` and
`2 ^ 18` positions. This is the number that `CoinFreeIndepPruned` would give; that hypothesis is not
proved at this key. -/
theorem joinSplit5_extraWide_prob_le :
    (patternLaw (G := Geometry.joinSplit5) (2 ^ 19) (2 ^ 18) (by decide)
        (by decide)).toOuterMeasure (extraWide Geometry.joinSplit5 (2 ^ 19) (2 ^ 18) 5) ≤
      10 / 10 ^ 12 := by
  refine (extraWide_prob_le Geometry.joinSplit5 (2 ^ 19) (2 ^ 18) (by decide) (by decide)
    5).trans ?_
  have e₀ : ((Geometry.joinSplit5.queries₀ : ℝ≥0∞) / ((2 ^ 19 : ℕ) : ℝ≥0∞)) =
      ENNReal.ofReal (33 / 2 ^ 19) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num [Geometry.joinSplit5]
  have e₁ : ((Geometry.joinSplit5.queries₁ : ℝ≥0∞) / ((2 ^ 18 : ℕ) : ℝ≥0∞)) =
      ENNReal.ofReal (26 / 2 ^ 18) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num [Geometry.joinSplit5]
  have e₂ : ((10 / 10 ^ 12 : ℝ≥0∞)) = ENNReal.ofReal (10 / 10 ^ 12) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [e₀, e₁, e₂]
  simp only [wideBound_ofReal _ (by positivity : (0 : ℝ) ≤ 33 / 2 ^ 19)
    (by positivity : (0 : ℝ) ≤ 26 / 2 ^ 18)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ =>
    wideBoundReal_nonneg _ (by positivity) (by positivity) _]
  exact ENNReal.ofReal_le_ofReal joinSplit5_wideBoundReal_sum_le

end JoinSplit5

/-! ## `2 ^ 15` words: the general theorem gives the existing statement -/

/-- The statement of `recovery_goodCheckPruned_fail_pins_struct_prob_le`, word for word, from
`checkRoom_goodCheckPruned_fail_pins_struct_prob_le` at `recovery15_checkRoom`. -/
example
    (ℓ' : Dual F128 (Words F128 Geometry.recovery)) (z : Fin Geometry.recovery.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 17) Geometry.recovery.lanes₀ ⟨0, by decide⟩ ⟨1, by decide⟩ z)
    (Struct : Set (PosSet (2 ^ 17) Geometry.recovery.queries₀ ×
      PosSet (2 ^ 16) Geometry.recovery.queries₁))
    (hcf : coinFreeBadPruned beta128 recoveryS (2 ^ 17) (2 ^ 16) ⊆ Struct) :
    (coinLawPins beta128 (2 ^ 17) (2 ^ 16) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned recoveryS (novelCoins beta128 raw) ℓ' = false} ≤
      (patternLaw (2 ^ 17) (2 ^ 16) (by decide) (by decide)).toOuterMeasure Struct +
        (74 / 2 ^ 128 + (57 * 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128)) := by
  have h := checkRoom_goodCheckPruned_fail_pins_struct_prob_le recovery15_checkRoom
    ⟨3, by decide⟩ rfl ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ℓ' z hz Struct hcf
  have e₂ : scalarCount Geometry.recovery = 74 := by decide
  have e₃ : h2Count Geometry.recovery.deep₀ 0 *
      (2 ^ Geometry.recovery.lanes₀ * (2 ^ Geometry.recovery.lanes₁ *
        Geometry.recovery.finalWords)) = 57 * 2 ^ 15 := by
    rw [recovery_h2Count_zero]
    rfl
  have e₄ : 4 + goodCount (2 ^ (Geometry.recovery.lanes₁ + 1) * Geometry.recovery.finalWords)
      (2 ^ Geometry.recovery.lanes₁) Geometry.recovery.queries₀ Geometry.recovery.deep₁
      (Geometry.recovery.switchPins + Geometry.recovery.deep₀ ⟨3, by decide⟩) = 155822 := by
    decide
  rw [e₂, e₃, e₄] at h
  refine h.trans_eq ?_
  norm_num

/-- The statement of `recovery_coinFreeBadPruned_prob_le`, word for word, from
`checkRoom_coinFreeBadPruned_prob_le` at `recovery15_checkRoom`. -/
example :
    (patternLaw (G := Geometry.recovery) (2 ^ 17) (2 ^ 16) (by decide)
        (by decide)).toOuterMeasure (coinFreeBadPruned beta128 recoveryS (2 ^ 17) (2 ^ 16)) ≤
      1036 / 65509 := by
  refine (checkRoom_coinFreeBadPruned_prob_le recovery15_checkRoom).trans_eq ?_
  have e1 : Geometry.recovery.queries₀ * Geometry.recovery.queries₁ = 1036 := by decide
  have e2 : 2 ^ 16 + 1 - Geometry.recovery.queries₁ = 65509 := by decide
  rw [e1, e2]
  norm_num

end PQZcash.Hinoki.ZK.Prune
