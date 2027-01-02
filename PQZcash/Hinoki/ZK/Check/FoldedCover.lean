module

public import PQZcash.Hinoki.ZK.Check.KeySwitchFree
public import PQZcash.Hinoki.ZK.Check.LanePadsFamily
public import PQZcash.Hinoki.ZK.CoinFreeCoincide
public import PQZcash.Hinoki.ZK.FoldedCover
public import PQZcash.Hinoki.ZK.LeafViewEndpoints
public import PQZcash.Hinoki.ZK.RustDecoder

@[expose] public section

/-!
# Folded coverage for every pattern of positions, for a placement S without block pads

`FoldedCover.lean` proves that a placement S with no block-pad block covers the data against the
pins, the later disclosures **and the whole message of level 1** whenever the predicate
`LanePads.GoodS₀` of level 0 holds. `Check/LanePads.lean` bounds how often the test of that
predicate fails, for every pattern of opened positions. This file joins the two.

## Results

* `FoldedCoverageRare`: the statement `ExactCoverageRare` for the view with the folded message.
  `FoldedCoverageRare.exactCoverageRare`: it implies `ExactCoverageRare`. A named result: no
  proof of the library uses it.
* `foldedCoverageRare_lanePads`: for a placement with no block-pad block and `CheckRoom₀`,
  `FoldedCoverageRare D beta128 N₀ N₁ i₀ i₁ ∅ (level₀Bound G)`. No pattern of positions is
  excepted, and the bound is the one of coverage without the folded message.
* `FoldedCoverageRare.bareColumns_law_ne_prob_le`: outside that event of the field coins, the
  pins, the later disclosures and the columns of the second tree at all positions have a joint
  law that is the same for any two data with the same claim.
* `Release.keySwitch_foldedCoverageRare`, `Release.keySwitch_bareColumns_law_ne_prob_le`: at the
  key switch authorization, with `η = 57 / 2 ^ 128 + 30 * 6784 / 2 ^ 128`.
* `Release.keySwitch_bareColumn_value_prob_le`, `Release.keySwitch_bareColumn_pair_prob_le`:
  with nothing conditioned on, a column of the second tree at the key switch has a fixed value,
  and two columns are equal, with probability at most `|F128| ^ -8`. They take any column code
  and a premise on it (`hj`: the code reads something at the position; `hjj`: it reads
  different functionals at the two positions).
* `RustDecoder.rustCode_ev₁_ne_zero`, `RustDecoder.rustCode_ev₁_injective`: the two premises
  hold for the column code of the decoder, `RustDecoder.rustCode` at `beta128`. They are here
  and not beside `rustCode` because the second uses `LeafView.bitsPoint_fin_injective`, which
  is proved after the decoder.
* `Release.keySwitch_rustColumn_value_prob_le`, `Release.keySwitch_rustColumn_pair_prob_le`: the
  two bounds at the key switch for that code, with no premise on the code left.
* `FamilyL.foldedCoverageRare_lanePads`, `whatIfPayment2_foldedCoverageRare`: for a member of
  the family with lane pads up to the last final word, 8 or 16 lanes at level 1, and at the
  what-if member with 16 lanes (`57 / 2 ^ 128 + 30 * 66048 / 2 ^ 128`).

## What the general-position condition is

`notes/second-tree-salt.md` states folded coverage under a condition (G0) on the field coins and
measures that it is needed: a hand-made tape with equal binding points and equal DEEP points
fails. In the library the condition is `LayoutS.Level0ForcedRel`, and the predicate `GoodS₀`
implies it. So the exceptional coins are inside the event that the test of level 0 fails, and
its bound `level₀Bound G` holds for every pattern of opened positions. Equal binding points are
in `HeaderBad`, which the statements exclude, as every bound on a check does.

## What is not claimed

These are statements about coverage at fixed coins, about how often a test passes, and about
the law of linear functions of a word with uniform pads. None is a statement about a game, a
hash or the random-oracle model: every game of the library hashes the second tree with salts.
The other profiles have block-pad blocks, and nothing here applies to them. The Rust at
common `a71b2fe4` salts the second tree.
-/

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Oracle PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS GoodCheck
  NovelCoins GoodProb Novel

open scoped ENNReal

attribute [local instance] zmodModule128

section Rare

variable {G : Geometry} {S : Placement G} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Folded coverage holds for every pattern of opened positions outside a small event of the
field coins.** The statement `ExactCoverageRare` with the whole message of level 1 in the view
(`LanePads.foldedView`): for every weight functional `ℓ`, all binding points `z` outside
`HeaderBad` and every pair `s` of sets of opened positions outside `Struct`, over the uniform
field coins of the opening, with probability at most `η` the pads fail to cover the data
against the pins, the later disclosures and the folded message, or `H0'` fails.

It is proved for every placement with no block-pad block and `CheckRoom₀`, with `Struct = ∅`
(`foldedCoverageRare_lanePads`). It is not proved for a placement with block-pad blocks, and
the measurements of `notes/second-tree-salt.md` §3.5 find that folded coverage fails there:
the folded message is not hidden as a whole. -/
def FoldedCoverageRare (D : LayoutS.DataLayout S ι) (β : ℕ → F128) (N₀ N₁ : ℕ)
    (i₀ i₁ : Fin G.pins) (Struct : Set (PosSet N₀ G.queries₀ × PosSet N₁ G.queries₁))
    (η : ℝ≥0∞) : Prop :=
  ∀ (ℓ : Module.Dual F128 (ι → F128)) (z : Fin G.pins → F128),
    ¬ HeaderBad β N₀ G.lanes₀ i₀ i₁ z → ∀ s, s ∉ Struct →
      (uniform (FieldIdx G → F128)).toOuterMeasure
        {f | ¬ Covers ℓ D.E (P S)
              (LanePads.foldedView
                (novelCoins β (rawOf (withPins z f) (posOf β s.1) (posOf β s.2))) (D.extend ℓ)) ∨
            ¬ H0' (novelCoins β (rawOf (withPins z f) (posOf β s.1) (posOf β s.2)))} ≤ η

variable {N₀ N₁ : ℕ}

/-- Folded coverage implies coverage: `FoldedCoverageRare` gives `ExactCoverageRare` with the
same excepted patterns and the same bound. -/
theorem FoldedCoverageRare.exactCoverageRare {D : LayoutS.DataLayout S ι} {β : ℕ → F128}
    {i₀ i₁ : Fin G.pins} {Struct : Set (PosSet N₀ G.queries₀ × PosSet N₁ G.queries₁)}
    {η : ℝ≥0∞} (h : FoldedCoverageRare D β N₀ N₁ i₀ i₁ Struct η) :
    ExactCoverageRare D β N₀ N₁ i₀ i₁ Struct η := by
  intro ℓ z hz s hs
  refine (prob_mono _ fun f hf => ?_).trans (h ℓ z hz s hs)
  rcases hf with hf | hf
  · exact Or.inl fun hc => hf (hc.of_ker_le fun w _ hw => congrArg Prod.fst hw)
  · exact Or.inr hf

/-- **Folded coverage holds at every pattern of opened positions, outside an event of the field
coins of probability at most `level₀Bound G`, for a placement S with no block-pad block.** This
is `FoldedCoverageRare` with the empty set of excepted patterns, for the basis `beta128` and a
geometry and placement with `CheckRoom₀`. `hS`: no block-pad block. `hi`: the two binding
points of `HeaderBad` are different ones.

Outside the event the test `LanePads.level₀Check` passes, so `LanePads.GoodS₀` holds, and then
the pads cover the data against the view with the folded message (`LanePads.coversS_folded`)
and `H0'` holds. The bound is that of `exactCoverageRare_lanePads`: the folded message costs
nothing. Block-pad keys are not covered. -/
theorem foldedCoverageRare_lanePads (hS : S.blockBlocks = 0) (R : CheckRoom₀ G S N₀)
    (D : LayoutS.DataLayout S ι) (N₁ : ℕ) (i₀ i₁ : Fin G.pins) (hi : i₀ ≠ i₁) :
    FoldedCoverageRare D beta128 N₀ N₁ i₀ i₁ ∅ (level₀Bound G) := by
  intro ℓ z hz s _
  refine (prob_mono _ fun f hf => ?_).trans
    (LanePads.level₀Check_fail_posOf_pins_prob_le R i₀ i₁ hi z hz s)
  by_contra hne
  have hg := LanePads.goodS₀_of_level₀Check S _ ((Bool.not_eq_false _).mp hne)
  exact hf.elim (fun h => h (LanePads.coversS_folded hS D _ ℓ hg)) fun h => h hg.1

/-- **Outside a small event of the field coins, the sent values and every leaf input of an
unsalted second tree have a law that does not depend on the data.** Under `FoldedCoverageRare`
with `η`, for every weight functional `ℓ`, all binding points `z` outside `HeaderBad`, every
pair `s` of sets of opened positions outside `Struct` and every column code `K`: over the
uniform field coins of the opening, with probability at most `η` there are two data `d`, `d'`
with the same claim for which the joint law, over uniform pads, of the pins, the later
disclosures and the columns `K.column₁` of the second tree at all positions differs.

No salt of the second tree occurs. The statement is about linear functions of a word at fixed
coins: no hash is applied and no game is played, and the coins are drawn independently of the
word, not computed from the transcript. -/
theorem FoldedCoverageRare.bareColumns_law_ne_prob_le {D : LayoutS.DataLayout S ι}
    {β : ℕ → F128} {i₀ i₁ : Fin G.pins}
    {Struct : Set (PosSet N₀ G.queries₀ × PosSet N₁ G.queries₁)} {η : ℝ≥0∞}
    (h : FoldedCoverageRare D β N₀ N₁ i₀ i₁ Struct η) {Hd OC : Type*} {m₁ m₂ : ℕ}
    (K : ColumnCode F128 G Hd OC m₁ m₂) (ℓ : Module.Dual F128 (ι → F128))
    (z : Fin G.pins → F128) (hz : ¬ HeaderBad β N₀ G.lanes₀ i₀ i₁ z)
    (s : PosSet N₀ G.queries₀ × PosSet N₁ G.queries₁) (hs : s ∉ Struct) :
    (uniform (FieldIdx G → F128)).toOuterMeasure
        {f | ∃ d d' : ι → F128, ℓ d = ℓ d' ∧
          (uniform (S.PadIdx → F128)).map (fun p =>
            (J (novelCoins β (rawOf (withPins z f) (posOf β s.1) (posOf β s.2)))
                (D.E d + P S p),
              Lmap (novelCoins β (rawOf (withPins z f) (posOf β s.1) (posOf β s.2)))
                (D.extend ℓ) (D.E d + P S p),
              fun j => K.column₁
                (fold₀ (novelCoins β (rawOf (withPins z f) (posOf β s.1) (posOf β s.2)))
                  (D.E d + P S p)) j)) ≠
          (uniform (S.PadIdx → F128)).map (fun p =>
            (J (novelCoins β (rawOf (withPins z f) (posOf β s.1) (posOf β s.2)))
                (D.E d' + P S p),
              Lmap (novelCoins β (rawOf (withPins z f) (posOf β s.1) (posOf β s.2)))
                (D.extend ℓ) (D.E d' + P S p),
              fun j => K.column₁
                (fold₀ (novelCoins β (rawOf (withPins z f) (posOf β s.1) (posOf β s.2)))
                  (D.E d' + P S p)) j))} ≤ η := by
  refine (prob_mono _ fun f hf => ?_).trans (h ℓ z hz s hs)
  obtain ⟨d, d', hd, hne⟩ := hf
  exact Or.inl fun hc => hne (LanePads.bareColumns_law_eq_of_covers K D _ ℓ hc hd)

end Rare

end PQZcash.Hinoki.ZK.Recovery

namespace PQZcash.Hinoki.ZK.LayoutS.FamilyL

open PQZcash.Fields Disclosures GoodProb NovelCoins Recovery Novel

open scoped ENNReal

variable {G : Geometry} (A : FamilyL G) {N₀ : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Folded coverage holds at every pattern of opened positions for a member without block
pads**, outside an event of the field coins of probability at most `level₀Bound G`. `hA`: the
lane-pad blocks run up to the last final word. `R`: the conditions `CheckRoom₀`. It is
`Recovery.foldedCoverageRare_lanePads` at the placement of the member, for any number of lanes
at level 1. No opening of a production key with 16 lanes at level 1 has `hA`. -/
theorem foldedCoverageRare_lanePads (hA : A.laneEnd = G.finalWords)
    (R : CheckRoom₀ G A.placement N₀) (D : LayoutS.DataLayout A.placement ι) (N₁ : ℕ)
    (i₀ i₁ : Fin G.pins) (hi : i₀ ≠ i₁) :
    FoldedCoverageRare D beta128 N₀ N₁ i₀ i₁ ∅ (level₀Bound G) :=
  Recovery.foldedCoverageRare_lanePads (A.blockBlocks_eq_zero_iff.mpr hA) R D N₁ i₀ i₁ hi

end PQZcash.Hinoki.ZK.LayoutS.FamilyL

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Fields Disclosures LayoutS GoodProb NovelCoins Recovery CompactS

open scoped ENNReal

/-- **Folded coverage at every pattern of opened positions for the what-if member, 16 lanes at
both levels**, outside an event of the field coins of probability at most
`57 / 2 ^ 128 + 30 * 66048 / 2 ^ 128`. `FamilyL.foldedCoverageRare_lanePads` at the member with
16 lanes at level 1 and no block-pad block. It is not a statement about the payment key of the
Rust, whose placement has 161 block-pad blocks, and it is not a hiding statement. -/
theorem whatIfPayment2_foldedCoverageRare {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : LayoutS.DataLayout FamilyL.whatIfPayment2.placement ι) :
    FoldedCoverageRare D Novel.beta128 (2 ^ 18) (2 ^ 16) ⟨0, by decide⟩ ⟨1, by decide⟩ ∅
      (57 / 2 ^ 128 + 30 * 66048 / 2 ^ 128) :=
  whatIfPayment2_level₀Bound ▸
    FamilyL.whatIfPayment2.foldedCoverageRare_lanePads rfl whatIfPayment2_checkRoom₀ D (2 ^ 16)
      _ _ (by decide)

namespace Release

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **At the key switch folded coverage holds for every pattern of opened positions.** For
every layout of the data, every weight functional, all binding points outside `HeaderBad` and
every pair of sets of opened positions: over the uniform field coins of the opening, the pads
fail to cover the data against the pins, the later disclosures **and the whole message of
level 1** (all `8 * 53` cells), or `H0'` fails, with probability at most
`57 / 2 ^ 128 + 30 * 6784 / 2 ^ 128`. This is `FoldedCoverageRare` with no excepted pattern,
from `foldedCoverageRare_lanePads`, and the bound is that of `keySwitch_exactCoverageRare`.

The other profiles have block-pad blocks and are not covered. This is coverage at fixed
coins, not a statement about a game with an unsalted second tree. -/
theorem keySwitch_foldedCoverageRare (D : LayoutS.DataLayout keySwitchS ι) :
    FoldedCoverageRare D Novel.beta128 (2 ^ 13) (2 ^ 13) ⟨0, by decide⟩ ⟨1, by decide⟩ ∅
      (57 / 2 ^ 128 + 30 * 6784 / 2 ^ 128) :=
  keySwitch_level₀Bound ▸ foldedCoverageRare_lanePads keySwitchS_blockBlocks keySwitch_checkRoom₀
    D (2 ^ 13) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)

/-- **At the key switch, outside an event of the field coins of probability at most
`57 / 2 ^ 128 + 30 * 6784 / 2 ^ 128`, the sent values and every leaf input of an unsalted second
tree have a law that does not depend on the data.** For every layout of the data, every weight
functional `ℓ`, all binding points outside `HeaderBad`, every pair `s` of sets of opened
positions and every column code `K`: with at most that probability over the uniform field coins
there are two data with the same claim for which the joint law, over uniform pads, of the pins,
the later disclosures and the columns `K.column₁` of the second tree at all positions differs.
`FoldedCoverageRare.bareColumns_law_ne_prob_le` at `keySwitch_foldedCoverageRare`.

No salt of the second tree occurs. No hash is applied and no game is played: the games of the
library, and the Rust at common `a71b2fe4`, salt the second tree. -/
theorem keySwitch_bareColumns_law_ne_prob_le (D : LayoutS.DataLayout keySwitchS ι)
    {Hd OC : Type*} {m₁ m₂ : ℕ} (K : ColumnCode F128 Geometry.keySwitch Hd OC m₁ m₂)
    (ℓ : Module.Dual F128 (ι → F128)) (z : Fin Geometry.keySwitch.pins → F128)
    (hz : ¬ HeaderBad Novel.beta128 (2 ^ 13) Geometry.keySwitch.lanes₀ ⟨0, by decide⟩
      ⟨1, by decide⟩ z)
    (s : PosSet (2 ^ 13) Geometry.keySwitch.queries₀ × PosSet (2 ^ 13)
      Geometry.keySwitch.queries₁) :
    (uniform (FieldIdx Geometry.keySwitch → F128)).toOuterMeasure
        {f | ∃ d d' : ι → F128, ℓ d = ℓ d' ∧
          (uniform (keySwitchS.PadIdx → F128)).map (fun p =>
            (J (novelCoins Novel.beta128 (rawOf (withPins z f) (posOf Novel.beta128 s.1)
                (posOf Novel.beta128 s.2))) (D.E d + P keySwitchS p),
              Lmap (novelCoins Novel.beta128 (rawOf (withPins z f) (posOf Novel.beta128 s.1)
                (posOf Novel.beta128 s.2))) (D.extend ℓ) (D.E d + P keySwitchS p),
              fun j => K.column₁
                (fold₀ (novelCoins Novel.beta128 (rawOf (withPins z f)
                  (posOf Novel.beta128 s.1) (posOf Novel.beta128 s.2)))
                  (D.E d + P keySwitchS p)) j)) ≠
          (uniform (keySwitchS.PadIdx → F128)).map (fun p =>
            (J (novelCoins Novel.beta128 (rawOf (withPins z f) (posOf Novel.beta128 s.1)
                (posOf Novel.beta128 s.2))) (D.E d' + P keySwitchS p),
              Lmap (novelCoins Novel.beta128 (rawOf (withPins z f) (posOf Novel.beta128 s.1)
                (posOf Novel.beta128 s.2))) (D.extend ℓ) (D.E d' + P keySwitchS p),
              fun j => K.column₁
                (fold₀ (novelCoins Novel.beta128 (rawOf (withPins z f)
                  (posOf Novel.beta128 s.1) (posOf Novel.beta128 s.2)))
                  (D.E d' + P keySwitchS p)) j))} ≤
      57 / 2 ^ 128 + 30 * 6784 / 2 ^ 128 :=
  (keySwitch_foldedCoverageRare D).bareColumns_law_ne_prob_le K ℓ z hz s (Set.notMem_empty s)

/-- **At the key switch, with nothing conditioned on, a column of the second tree has a fixed
value with probability at most `|F128| ^ -8`**, for coins with nonzero fold challenges of
level 0 (`hx`), a position at which the code reads something (`hj`), fixed data and uniform
pads. `LanePads.bareColumn_value_prob_le` with 8 lanes at level 1. It is the entropy of one
leaf input of an unsalted second tree of an attempt of which nothing is shown, not a bound
given the view. `keySwitch_rustColumn_value_prob_le` is the case of the decoder's code, where
`hj` is a theorem. -/
theorem keySwitch_bareColumn_value_prob_le (κ : Coins F128 Geometry.keySwitch)
    (hx : ∏ k, κ.x₀ k ≠ 0) {Hd OC : Type*} {m₁ m₂ : ℕ}
    (K : ColumnCode F128 Geometry.keySwitch Hd OC m₁ m₂) (j : Fin m₂) (hj : K.ev₁ j ≠ 0)
    (w₀ : Words F128 Geometry.keySwitch) (y : List F128) :
    (uniform (keySwitchS.PadIdx → F128)).toOuterMeasure
        {p | K.column₁ (fold₀ κ (w₀ + P keySwitchS p)) j = y} ≤
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 8 := by
  have e : 2 ^ Geometry.keySwitch.lanes₁ = 8 := by decide
  have h := LanePads.bareColumn_value_prob_le keySwitchS keySwitchS_blockBlocks κ hx K j hj w₀ y
  rwa [e] at h

/-- **At the key switch, with nothing conditioned on, the columns of the second tree at two
positions are equal with probability at most `|F128| ^ -8`**, when the code reads different
functionals at the two positions (`hjj`). `LanePads.bareColumn_pair_prob_le` with 8 lanes at
level 1. `keySwitch_rustColumn_pair_prob_le` is the case of the decoder's code, where `hjj` is
a theorem. -/
theorem keySwitch_bareColumn_pair_prob_le (κ : Coins F128 Geometry.keySwitch)
    (hx : ∏ k, κ.x₀ k ≠ 0) {Hd OC : Type*} {m₁ m₂ : ℕ}
    (K : ColumnCode F128 Geometry.keySwitch Hd OC m₁ m₂) {j j' : Fin m₂}
    (hjj : K.ev₁ j ≠ K.ev₁ j') (w₀ : Words F128 Geometry.keySwitch) :
    (uniform (keySwitchS.PadIdx → F128)).toOuterMeasure
        {p | K.column₁ (fold₀ κ (w₀ + P keySwitchS p)) j =
          K.column₁ (fold₀ κ (w₀ + P keySwitchS p)) j'} ≤
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 8 := by
  have e : 2 ^ Geometry.keySwitch.lanes₁ = 8 := by decide
  have h := LanePads.bareColumn_pair_prob_le keySwitchS keySwitchS_blockBlocks κ hx K hjj w₀
  rwa [e] at h

end Release

/-! ## The two premises on the code, for the column code of the decoder -/

namespace RustDecoder

open CoinFreeBound NovelCoins Novel

variable {G : Geometry} {k : ℕ} [NeZero k] {Hd : Type} (h₁ h₂ K₀ K₁ : ℕ)
  (hq₀ : G.queries₀ ≤ 2 ^ h₁) (hq₁ : G.queries₁ ≤ 2 ^ h₂)

/-- **The column code of the decoder reads something at every position of the second tree**:
the premise `hj` of `LanePads.bareColumn_value_prob_le` for `rustCode` at `beta128`, when there
is a final word. Symbol `j` of the encoding of a final message has coefficient `1` on the
first final word. -/
theorem rustCode_ev₁_ne_zero (hF : 0 < G.finalWords) (j : Fin (2 ^ h₂)) :
    (rustCode (Hd := Hd) (k := k) (G := G) beta128 h₁ h₂ K₀ K₁ hq₀ hq₁).ev₁ j ≠ 0 := by
  intro h
  have e := LinearMap.congr_fun h (Pi.single ⟨0, hF⟩ 1)
  change typeVal beta128 0 G.finalWords _ (Pi.single ⟨0, hF⟩ 1) = 0 at e
  rw [typeVal_single] at e
  simp [xVal] at e

/-- **The column code of the decoder reads different functionals at different positions of the
second tree**: the premise `hjj` of `LanePads.bareColumn_pair_prob_le` for `rustCode` at
`beta128`, when there are two final words and the tree has at most `2 ^ 128` positions (`hh`).
The coefficient of symbol `j` on the second final word is the field element of index `j` over
a nonzero constant, and the field elements of different indices below `2 ^ 128` differ
(`LeafView.bitsPoint_fin_injective`). -/
theorem rustCode_ev₁_injective (hF : 1 < G.finalWords) (hh : h₂ ≤ 128) {j j' : Fin (2 ^ h₂)}
    (hne : j ≠ j') :
    (rustCode (Hd := Hd) (k := k) (G := G) beta128 h₁ h₂ K₀ K₁ hq₀ hq₁).ev₁ j ≠
      (rustCode (Hd := Hd) (k := k) (G := G) beta128 h₁ h₂ K₀ K₁ hq₀ hq₁).ev₁ j' := by
  intro h
  have e := LinearMap.congr_fun h (Pi.single ⟨1, hF⟩ 1)
  change typeVal beta128 0 G.finalWords _ (Pi.single ⟨1, hF⟩ 1) =
    typeVal beta128 0 G.finalWords _ (Pi.single ⟨1, hF⟩ 1) at e
  rw [typeVal_single, typeVal_single] at e
  have hb : sVal beta128 0 (beta128 0) ≠ 0 := sVal_beta128_ne_zero (by norm_num)
  simp only [xVal, shatVal] at e
  simp [sVal] at e hb
  exact hne (LeafView.bitsPoint_fin_injective beta128 h₂ linearIndependent_beta128 hh
    (by simpa [hb] using e))

end RustDecoder

namespace Release

open RustDecoder Novel

variable {k : ℕ} [NeZero k] {Hd : Type} (h₁ h₂ K₀ K₁ : ℕ)
  (hq₀ : Geometry.keySwitch.queries₀ ≤ 2 ^ h₁) (hq₁ : Geometry.keySwitch.queries₁ ≤ 2 ^ h₂)

/-- **At the key switch, with nothing conditioned on, a column of the second tree of the
decoder's code has a fixed value with probability at most `|F128| ^ -8`**, for coins with
nonzero fold challenges of level 0 (`hx`), fixed data and uniform pads.
`keySwitch_bareColumn_value_prob_le` for `RustDecoder.rustCode` at `beta128`, with its premise
on the code discharged by `rustCode_ev₁_ne_zero`. No premise on the code is left. The scope is
unchanged: one column of an attempt of which nothing is shown, no hash and no game. -/
theorem keySwitch_rustColumn_value_prob_le (κ : Coins F128 Geometry.keySwitch)
    (hx : ∏ i, κ.x₀ i ≠ 0) (j : Fin (2 ^ h₂)) (w₀ : Words F128 Geometry.keySwitch)
    (y : List F128) :
    (uniform (keySwitchS.PadIdx → F128)).toOuterMeasure
        {p | (rustCode (Hd := Hd) (k := k) (G := Geometry.keySwitch) beta128 h₁ h₂ K₀ K₁ hq₀
            hq₁).column₁ (fold₀ κ (w₀ + P keySwitchS p)) j = y} ≤
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 8 :=
  keySwitch_bareColumn_value_prob_le κ hx _ j
    (rustCode_ev₁_ne_zero h₁ h₂ K₀ K₁ hq₀ hq₁ (by decide) j) w₀ y

/-- **At the key switch, with nothing conditioned on, the columns of the second tree of the
decoder's code at two different positions are equal with probability at most `|F128| ^ -8`**,
for a tree of at most `2 ^ 128` positions (`hh`). `keySwitch_bareColumn_pair_prob_le` for
`RustDecoder.rustCode` at `beta128`, with its premise on the code discharged by
`rustCode_ev₁_injective`. No premise on the code is left. -/
theorem keySwitch_rustColumn_pair_prob_le (hh : h₂ ≤ 128) (κ : Coins F128 Geometry.keySwitch)
    (hx : ∏ i, κ.x₀ i ≠ 0) {j j' : Fin (2 ^ h₂)} (hne : j ≠ j')
    (w₀ : Words F128 Geometry.keySwitch) :
    (uniform (keySwitchS.PadIdx → F128)).toOuterMeasure
        {p | (rustCode (Hd := Hd) (k := k) (G := Geometry.keySwitch) beta128 h₁ h₂ K₀ K₁ hq₀
            hq₁).column₁ (fold₀ κ (w₀ + P keySwitchS p)) j =
          (rustCode (Hd := Hd) (k := k) (G := Geometry.keySwitch) beta128 h₁ h₂ K₀ K₁ hq₀
            hq₁).column₁ (fold₀ κ (w₀ + P keySwitchS p)) j'} ≤
      ((Fintype.card F128 : ℝ≥0∞)⁻¹) ^ 8 :=
  keySwitch_bareColumn_pair_prob_le κ hx _
    (rustCode_ev₁_injective h₁ h₂ K₀ K₁ hq₀ hq₁ (by decide) hh hne) w₀

end Release

end PQZcash.Hinoki.ZK
