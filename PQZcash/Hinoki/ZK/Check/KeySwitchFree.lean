module

public import PQZcash.Hinoki.ZK.Check.LanePads
public import PQZcash.Hinoki.ZK.Check.Release

@[expose] public section

/-!
# One publication at the key switch, with no charge for the positions

`Check/Release.lean` compares one publication at the key switch authorization with the simulator
of the game that checks exact coverage, and charges `2601 / 10 ^ 4`. Of that, `13 / 50` bounds
the patterns of opened positions on which the pruned rank test of level 1 fails. It is a bound
on the failure of a sufficient test, not on a failure of coverage.

The fixed placement at the key switch has no block-pad block: every block after the 10 cube
and 14 home blocks, up to the last of the 53 occupied blocks, is a lane-pad block with a copied
pad for each lane of level 1 (`keySwitchS_blockBlocks`). So coverage follows from the predicate
of level 0 (`LanePads.coversS_lanePads`). Its test reads the opened positions of level 0 only
through their points, and the bound on its failure holds for every pattern of positions
(`Check/LanePads.lean`). This file instantiates those results at the key switch.

## Results

* `keySwitch_exactCoverageRare`: `ExactCoverageRare` at the key switch for every layout of the
  data, with the empty set of excepted patterns and `η = 57 / 2 ^ 128 + 30 * 6784 / 2 ^ 128`.
* `keySwitch_level₀_checkFailsRare`, `keySwitch_exact_checkFailsRare_lanePads`: the bounds
  `CheckFailsRare` with that `η`, for the test of level 0 and for the exact check.
* `keySwitchKey_release_exact_lanePads_finite_security`: one publication against the game that
  checks exact coverage is within `2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152` of its simulator.
* `keySwitchKey_release_level₀_finite_security`: the same against the game that runs the test
  of level 0, a computable test.

## What the bound is made of

`2 / 10 ^ 30` is the bound of `keySwitchKey_profile_exhaustion_chk_prob_le` on one reference
attempt that publishes no proof, with no term for the positions: the field coins of the test,
binding points in `HeaderBad`, a zero coin of `H0`, the pin solve, the caps of the searches and
the stops of the step list. The two terms `1 / 2 ^ 152` are the oracle terms of the reference
game, once for hiding and once inside the rejection estimate.

## What is not proved

These are statements about the model prover with a public check, transferred to a one-attempt
release through `Release.simulation` under the premise `agree`. The exact check is a classical
decision and no program runs it. Nothing here is a statement about an execution of the Rust
prover, and `agree` is proved for no release. The other four profiles have block-pad blocks, and
nothing here applies to them.
-/

namespace PQZcash.Hinoki.ZK.Release
open PQZcash.Oracle
open scoped ENNReal

open Recovery PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks
  RustDecoder Recovery.FinalInstance CompElliptic.Fields.Pasta GoodProb NovelCoins

section KeySwitch

/-- The fixed placement at the key switch has no block-pad block: its lane-pad blocks run up to
the last of the 53 occupied blocks. -/
theorem keySwitchS_blockBlocks : keySwitchS.blockBlocks = 0 := rfl

/-- **The conditions `CheckRoom₀` hold at the key switch**, for a tree of `2 ^ 13` positions at
level 0. They are part of `keySwitch_checkRoomHalf`. -/
theorem keySwitch_checkRoom₀ : CheckRoom₀ Geometry.keySwitch keySwitchS (2 ^ 13) :=
  Prune.keySwitch_checkRoomHalf.level₀

/-- At the key switch the bound of the test of level 0 is
`57 / 2 ^ 128 + 30 * 6784 / 2 ^ 128`: `57` scalar conditions, and `30` functionals with a coin
at each of the `6784` words of the occupied prefix. -/
theorem keySwitch_level₀Bound :
    level₀Bound Geometry.keySwitch = 57 / 2 ^ 128 + 30 * 6784 / 2 ^ 128 := by
  have e : h2Count Geometry.keySwitch.deep₀ 0 *
      (2 ^ Geometry.keySwitch.lanes₀ * (2 ^ Geometry.keySwitch.lanes₁ *
        Geometry.keySwitch.finalWords)) = 30 * 6784 := by
    rw [keySwitch_h2Count_zero]
    rfl
  rw [level₀Bound, keySwitch_scalarCount, e]
  norm_num

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **At the key switch exact coverage holds for every pattern of opened positions.** For every
layout of the data, every weight functional, all binding points outside `HeaderBad` and every
pair of sets of opened positions: over the uniform field coins of the opening, the pads fail to
cover the data or `H0'` fails with probability at most `57 / 2 ^ 128 + 30 * 6784 / 2 ^ 128`.
This is `ExactCoverageRare` with no excepted pattern, from `exactCoverageRare_lanePads`. -/
theorem keySwitch_exactCoverageRare (D : LayoutS.DataLayout keySwitchS ι) :
    ExactCoverageRare D Novel.beta128 (2 ^ 13) (2 ^ 13) ⟨0, by decide⟩ ⟨1, by decide⟩ ∅
      (57 / 2 ^ 128 + 30 * 6784 / 2 ^ 128) :=
  keySwitch_level₀Bound ▸ exactCoverageRare_lanePads keySwitchS_blockBlocks keySwitch_checkRoom₀
    D (2 ^ 13) ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)

/-- **The test of level 0 at the key switch fails with probability at most
`57 / 2 ^ 128 + 30 * 6784 / 2 ^ 128`** under `coinLawPins`, for every layout of the data. There
is no term for the positions. -/
theorem keySwitch_level₀_checkFailsRare (D : LayoutS.DataLayout keySwitchS ι) :
    CheckFailsRare (chk := PublicCheck.level₀ keySwitchS keySwitchS_blockBlocks) D Novel.beta128
      (2 ^ 13) (2 ^ 13) keySwitch_queries₀_le keySwitch_queries₁_le ⟨0, by decide⟩ ⟨1, by decide⟩
      (57 / 2 ^ 128 + 30 * 6784 / 2 ^ 128) :=
  keySwitch_level₀Bound ▸ checkFailsRare_level₀ keySwitchS_blockBlocks keySwitch_checkRoom₀ D
    (2 ^ 13) keySwitch_queries₁_le ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)

/-- **The exact check at the key switch fails with probability at most
`57 / 2 ^ 128 + 30 * 6784 / 2 ^ 128`** under `coinLawPins`, for every layout of the data:
`keySwitch_exact_checkFailsRare` without its `13 / 50` for the positions and without the coin
term of level 1. -/
theorem keySwitch_exact_checkFailsRare_lanePads (D : LayoutS.DataLayout keySwitchS ι) :
    CheckFailsRare (chk := PublicCheck.exact keySwitchS) D Novel.beta128 (2 ^ 13) (2 ^ 13)
      keySwitch_queries₀_le keySwitch_queries₁_le ⟨0, by decide⟩ ⟨1, by decide⟩
      (57 / 2 ^ 128 + 30 * 6784 / 2 ^ 128) :=
  CheckFailsRare.exact_of_check
    (chk := PublicCheck.level₀ keySwitchS keySwitchS_blockBlocks)
    (keySwitch_level₀_checkFailsRare D)

/-- The bound of the test of level 0 at the key switch in the form that
`keySwitchKey_release_rare_chk_finite_security` reads, with `pS = 0`. The coin term `17957` of
level 1 is slack. -/
theorem keySwitch_level₀Bound_le :
    (57 / 2 ^ 128 + 30 * 6784 / 2 ^ 128 : ℝ≥0∞) ≤
      0 + (57 / 2 ^ 128 + (30 * 6784 / 2 ^ 128 + 17957 / 2 ^ 128)) := by
  rw [zero_add]
  exact add_le_add le_rfl le_self_add

end KeySwitch

section KeySwitchKey

variable {Stmt Wit HC Hd : Type} {header : Stmt → HC → Hd} (slackBits : ℕ)
  (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitch) (fq2 : Block → Fp64.Fq2) (Why : Type)
  (coord : F128 → Fin 128 → F128) (basis dual : Fin 128 → F128) (rho : F128) (g : F128ˣ)
  (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    (Fin 11 → PallasBaseField) → Gate PallasBaseField)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    List (Event (Profile.keySwitchKey slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- **One attempt at the key switch authorization against the game that checks exact coverage,
with no charge for the positions.** The reference game rejects an attempt only when the pads
fail to cover the data, when a coin of `H0` is zero, or when a step of the model prover stops.
The release `actual` is within `2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152` of its simulator. It is
`keySwitchKey_release_rare_chk_finite_security` with `pS = 0`, from
`keySwitch_exact_checkFailsRare_lanePads`: at the key switch the pads cover the data at every
pattern of opened positions, outside an event of the field coins.

The hypotheses are those of `keySwitchKey_release_exact_finite_security`, whose bound is
`2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152`. `agree` compares the release with the reference
game of the exact check and is proved for no release. The exact check is a classical decision.
This is a statement about the model, not about an execution of the Rust prover. -/
theorem keySwitchKey_release_exact_lanePads_finite_security
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 55)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 16 * 2 ^ 14)
    (hshape : ∀ cx, (circuit cx).WellFormed 17)
    (hread : ∀ cx, (circuit cx).Below 357248)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 20) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 11 → PallasBaseField,
        gateSum [2] 11
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 614 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {actual : PMF (Option γ)}
    (agree : Agrees actual
      (keySwitchKeyProfileRealGameChk (chk := PublicCheck.exact keySwitchS)
        slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (keySwitchKeyProfileSimGameChk (chk := PublicCheck.exact keySwitchS)
        slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        x 1 pre post)
      (2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  (keySwitchKey_release_rare_chk_finite_security (chk := PublicCheck.exact keySwitchS)
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
      hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hpre hpost hQ₁ hQ₃ (pS := 0)
      (CheckFailsRare.mono (chk := PublicCheck.exact keySwitchS)
        (keySwitch_exact_checkFailsRare_lanePads _) keySwitch_level₀Bound_le) agree).mono
    (le_of_eq (by rw [zero_add]))

/-- **One attempt at the key switch authorization against the game that runs the test of
level 0.** The reference game runs `LanePads.level₀Check`, a computable test of the coins of
level 0, in place of the pruned check: it has no rank test at level 1. The release `actual` is
within `2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152` of its simulator, from
`keySwitch_level₀_checkFailsRare`.

The hypotheses are those of `keySwitchKey_release_chk_finite_security`. `agree` compares the
release with the reference game of this test. That game publishes on fewer runs than the game
of the exact check, so `agree` asks for agreement on fewer runs than in
`keySwitchKey_release_exact_lanePads_finite_security`. This is a statement about the model, not
about an execution of the Rust prover. -/
theorem keySwitchKey_release_level₀_finite_security
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 55)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 16 * 2 ^ 14)
    (hshape : ∀ cx, (circuit cx).WellFormed 17)
    (hread : ∀ cx, (circuit cx).Below 357248)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 20) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 11 → PallasBaseField,
        gateSum [2] 11
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 614 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {actual : PMF (Option γ)}
    (agree : Agrees actual
      (keySwitchKeyProfileRealGameChk
        (chk := PublicCheck.level₀ keySwitchS keySwitchS_blockBlocks)
        slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (keySwitchKeyProfileSimGameChk
        (chk := PublicCheck.level₀ keySwitchS keySwitchS_blockBlocks)
        slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        x 1 pre post)
      (2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  (keySwitchKey_release_rare_chk_finite_security
      (chk := PublicCheck.level₀ keySwitchS keySwitchS_blockBlocks)
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
      hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hpre hpost hQ₁ hQ₃ (pS := 0)
      (CheckFailsRare.mono (chk := PublicCheck.level₀ keySwitchS keySwitchS_blockBlocks)
        (keySwitch_level₀_checkFailsRare _) keySwitch_level₀Bound_le) agree).mono
    (le_of_eq (by rw [zero_add]))

end KeySwitchKey

end PQZcash.Hinoki.ZK.Release
