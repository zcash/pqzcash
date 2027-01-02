module
public import PQZcash.Hinoki.TraceRefinement.Internal.ComposedCheck
public import PQZcash.Hinoki.ZK.Check.KeySwitchFree

@[expose] public section

/-!
# One key switch publication of a byte prover, with no charge for the positions

`ComposedCheck.lean` composes `Matches` for a byte prover with the release bounds of the
reference game of a `PublicCheck`. At the exact check its bound for the key switch authorization
that does not assume `ExactCoverageRare` is `2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152`; the
circuit record, `Satisfies x w`, the query budgets and `Matches` remain hypotheses. This file
does the same with the bounds of `Check/KeySwitchFree.lean`, which have no term for the opened
positions.

## Results

At the fixed header, abort type and truncating serializers of `ReleaseInstances.lean`, from a
circuit record, `Satisfies x w`, the observer's query budgets and `Matches` for the byte prover,
the observer's law is within `2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152` of the simulator:

* `keySwitchKey_publication_exact_lanePads_finite_security_of_facts`: at the exact check.
* `keySwitchKey_publication_level₀_finite_security_of_facts`: at the test of level 0
  (`PublicCheck.level₀`), a computable test.

## What is not shown

`Matches` stays a hypothesis and is proved for no byte prover. At the exact check it asks for
byte agreement on every oracle table on which the pads cover the data and no other stop occurs.
The circuit record is proved for no circuit of Hinoki. Nothing here is a statement about the
Rust prover.
-/

namespace PQZcash.Hinoki.TraceRefinement.Internal.Fixed
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Hinoki.ZK
open PQZcash.Hinoki.ZK.Release
open PQZcash.Hinoki.ZK.Recovery PQZcash.Fields PQZcash.Hinoki.ZK.Schedule
  PQZcash.Hinoki.ZK.LayoutS PQZcash.Hinoki.ZK.Disclosures PQZcash.Hinoki.ZK.Interactive
  PQZcash.Hinoki.ZK.CompactS PQZcash.Hinoki.ZK.Checks PQZcash.Hinoki.ZK.RustDecoder
  PQZcash.Hinoki.ZK.Recovery.FinalInstance CompElliptic.Fields.Pasta
  PQZcash.Hinoki.ZK.GoodProb PQZcash.Hinoki.ZK.NovelCoins
open scoped ENNReal

section Fixed

variable {Stmt Wit : Type} (slackBits : ℕ) (fq2 : Block → Fp64.Fq2)
  (coord : F128 → Fin 128 → F128) (basis dual : Fin 128 → F128) (rho : F128) (g : F128ˣ)
  (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)

/-- **One key switch authorization publication by a byte prover, against the reference game that
checks exact coverage, with no charge for the positions.** At the fixed choices of
`ReleaseInstances.lean`, if the byte prover matches the attempt of the exact check (`Matches`),
the observer's law against it is within `2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152` of the
simulator of the exact check. It is `keySwitchKey_publication_rare_chk_finite_security_of_facts`
with `pS = 0`, from `keySwitch_exact_checkFailsRare_lanePads`.

The hypotheses are those of `keySwitchKey_publication_exact_finite_security_of_facts`, whose
bound is `2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152`: the circuit record `facts`,
`Satisfies x w`, the observer's query budgets and `Matches`. The exact check is a classical
decision, so the simulator is a law, not a program. This is a statement about the model; it
says nothing about the Rust prover. -/
theorem keySwitchKey_publication_exact_lanePads_finite_security_of_facts
    (limbs : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) → List Limb)
    (gate : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      (Fin 11 → PallasBaseField) → Gate PallasBaseField)
    (circuit : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) → Circuit F128)
    (gateWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      List F128 → ℕ → F128)
    (bindWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      List (Event (Profile.keySwitchKey slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
    (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128)
      (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
    (stmt head : List (List UInt8))
    (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
    (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
    (frame : List UInt8 → List (List UInt8))
    {Satisfies : Stmt → Wit → Prop}
    (facts : KeySwitchKeyCircuitFacts Satisfies coord basis dual rho data slots limbs gate circuit)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyAttemptChk (chk := PublicCheck.exact keySwitchS) slackBits (unitReading
      Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate circuit
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) Satisfies x w).Ω → Digest →
      Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyAttemptChk (chk := PublicCheck.exact keySwitchS) slackBits (unitReading
      Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate circuit
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) Satisfies x w).Matches prover
      grp) :
    EventClose
      ((keySwitchKeyAttemptChk (chk := PublicCheck.exact keySwitchS) slackBits (unitReading Stmt
        Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate circuit gateWeight
        bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr)
        (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) Satisfies x w).bytesLaw pre prover post)
      (keySwitchKeyProfileSimGameChk (chk := PublicCheck.exact keySwitchS) slackBits (unitReading
        Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate circuit
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) x 1 pre
        (encodedPost grp post))
      (2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  (keySwitchKey_publication_rare_chk_finite_security_of_facts
    (chk := PublicCheck.exact keySwitchS) slackBits fq2 coord basis dual rho g data slots limbs
    gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
    facts hw hpre hpost hQ₁ hQ₃ (pS := 0)
    (CheckFailsRare.mono (chk := PublicCheck.exact keySwitchS)
      (keySwitch_exact_checkFailsRare_lanePads _) keySwitch_level₀Bound_le)
    grp prover hmatch).mono (le_of_eq (by rw [zero_add]))

/-- **One key switch authorization publication by a byte prover, against the reference game that
runs the test of level 0.** As
`keySwitchKey_publication_exact_lanePads_finite_security_of_facts` with the check
`PublicCheck.level₀`, the computable test `LanePads.level₀Check` of the coins of level 0. The
bound is the same, from `keySwitch_level₀_checkFailsRare`. `Matches` is for the attempt of this
test, which publishes on fewer runs than the attempt of the exact check. This is a statement
about the model; it says nothing about the Rust prover. -/
theorem keySwitchKey_publication_level₀_finite_security_of_facts
    (limbs : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) → List Limb)
    (gate : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      (Fin 11 → PallasBaseField) → Gate PallasBaseField)
    (circuit : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) → Circuit F128)
    (gateWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      List F128 → ℕ → F128)
    (bindWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      List (Event (Profile.keySwitchKey slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
    (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128)
      (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
    (stmt head : List (List UInt8))
    (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
    (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
    (frame : List UInt8 → List (List UInt8))
    {Satisfies : Stmt → Wit → Prop}
    (facts : KeySwitchKeyCircuitFacts Satisfies coord basis dual rho data slots limbs gate circuit)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyAttemptChk
      (chk := PublicCheck.level₀ keySwitchS keySwitchS_blockBlocks) slackBits (unitReading
      Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate circuit
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) Satisfies x w).Ω → Digest →
      Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyAttemptChk
      (chk := PublicCheck.level₀ keySwitchS keySwitchS_blockBlocks) slackBits (unitReading
      Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate circuit
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) Satisfies x w).Matches prover
      grp) :
    EventClose
      ((keySwitchKeyAttemptChk
        (chk := PublicCheck.level₀ keySwitchS keySwitchS_blockBlocks) slackBits (unitReading Stmt
        Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate circuit gateWeight
        bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr)
        (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) Satisfies x w).bytesLaw pre prover post)
      (keySwitchKeyProfileSimGameChk
        (chk := PublicCheck.level₀ keySwitchS keySwitchS_blockBlocks) slackBits (unitReading
        Stmt Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate circuit
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) x 1 pre
        (encodedPost grp post))
      (2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  (keySwitchKey_publication_rare_chk_finite_security_of_facts
    (chk := PublicCheck.level₀ keySwitchS keySwitchS_blockBlocks) slackBits fq2 coord basis dual
    rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr
    hdrO₁ hdrO₂ frame facts hw hpre hpost hQ₁ hQ₃ (pS := 0)
    (CheckFailsRare.mono (chk := PublicCheck.level₀ keySwitchS keySwitchS_blockBlocks)
      (keySwitch_level₀_checkFailsRare _) keySwitch_level₀Bound_le)
    grp prover hmatch).mono (le_of_eq (by rw [zero_add]))

end Fixed

end PQZcash.Hinoki.TraceRefinement.Internal.Fixed
