module
public import PQZcash.Hinoki.TraceRefinement.Internal.Composed
public import PQZcash.Hinoki.ZK.Check.ReleaseRustOrder

@[expose] public section

/-!
# One publication of a byte prover, against the reference game of a public check

`Composed.lean` composes `agrees_of_publications` with the release bounds of the reference game
that runs the pruned check. This file does the same for the reference game of a `PublicCheck`
(`RecoveryRom.lean`), for JoinSplit2 at the Rust's Pallas pad order (`joinSplit2RustOrder`) and
for the key switch authorization, whose Rust order is the order of the draws.

## Objects

* `joinSplit2RustAttemptChk`, `keySwitchKeyAttemptChk`: the data of one seeded attempt of the
  games `joinSplit2OrderRealGameChk` at `joinSplit2RustOrder` and `keySwitchKeyProfileRealGameChk`,
  read off the game definitions by unification as in `Composed.lean`. The equations
  `joinSplit2RustAttemptChk_game`, `keySwitchKeyAttemptChk_game` state that the game at one
  attempt is the checked game of the attempt. At `PublicCheck.pruned` the attempts are those of
  `Composed.lean` (`joinSplit2RustAttemptChk_pruned`, `keySwitchKeyAttemptChk_pruned`).
* `joinSplit2RustAttemptChk_agrees`, `keySwitchKeyAttemptChk_agrees`: `Matches` for a byte
  prover gives the `Agrees` premise of the release bounds of `Check/`.

## Results

At the fixed header, abort type and truncating serializers of `ReleaseInstances.lean`, from a
circuit record, `Satisfies x w`, the observer's query budgets and `Matches` for the byte prover:

* `*_chk_finite_security_of_facts`: for every `PublicCheck`, the error is the probability that
  the reference attempt publishes no proof, plus the oracle term.
* `*_rare_chk_finite_security_of_facts`: for every `PublicCheck`, from a bound `CheckFailsRare`
  on its test.
* `*_exact_finite_security_of_facts`: at the exact check, with the constants of
  `Composed.lean` (`101 / 10 ^ 6` and `2601 / 10 ^ 4`). For the key switch authorization
  `ComposedFree.lean` has `2 / 10 ^ 30` in place of `2601 / 10 ^ 4`.
* `*_exact_coverage_finite_security_of_facts`: **CONDITIONAL** on the statement
  `ExactCoverageRare` (open with a small bound at JoinSplit2; proved at the key switch
  authorization, where `ComposedFree.lean` gives the bound without it), with error `pS + η` plus
  the stop and oracle terms.

## What changes in the premise

`Matches` is stated for the attempt of the check. Its public check is `Decoder.goodChk`; at the
exact check that check passes on every view on which the pruned test passes and possibly on more
(`PublicCheck.chk_le_exact`), so the reference game publishes on more runs and `Matches` asks
the byte prover to agree with the model on more oracle tables. The exact check is a classical
decision of a public predicate: its reference game and its simulator are laws, not programs.
The simulator still reads only the statement and public parameters.

## What is not shown

`Matches` stays a hypothesis and is proved for no byte prover. The circuit records are proved for
no circuit of Hinoki. `ExactCoverageRare` is not proved for JoinSplit2 with a small bound. At the
key switch authorization it is proved (`Release.keySwitch_exactCoverageRare`), and
`ComposedFree.lean` states the publication bounds without a charge for the positions. That
`joinSplit2RustOrder` is the Rust's order is a reading of the Rust, not a theorem. Nothing here
is a statement about the Rust prover.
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

section JoinSplit2

variable {Stmt Wit HC Hd : Type} {header : Stmt → HC → Hd} (slackBits : ℕ)
  (R₀ : HeaderReading Stmt HC Hd header Geometry.joinSplit2) (fq2 : Block → Fp64.Fq2) (Why : Type)
  (coord : F128 → Fin 128 → F128) (basis dual : Fin 128 → F128) (rho : F128) (g : F128ˣ)
  (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) →
    (Fin 15 → PallasBaseField) → Gate PallasBaseField)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128) →
    List (Event (Profile.joinSplit2 slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.joinSplit2.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

section Chk

variable [chk : PublicCheck joinSplit2S]

/-- The attempt of `joinSplit2OrderRealGameChk` at `joinSplit2RustOrder` for the check of a
`PublicCheck`, with the equation that identifies the game at one attempt with its checked game.
`joinSplit2RustAttemptSpec` with `Decoder.goodChk` in place of `Decoder.good`; the fields are read
off the unfolded game definition by unification (`SeededAttempt.game_mk`). -/
noncomputable def joinSplit2RustAttemptChkSpec (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) :
    {A : SeededAttempt 18 17 paths₁ paths₂ // ∀ {Aux γ : Type} (pre : Blake2sComp Aux)
      (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ),
      joinSplit2OrderRealGameChk slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis
        dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies x w 1 pre post = A.game pre post} := by
  unfold joinSplit2OrderRealGameChk joinSplit2PallasOrderRealGameChk joinSplit2RealGameChk
    keyPlainRealGameChk
  exact ⟨⟨_, _, _, _, _, _⟩, fun pre post => SeededAttempt.game_mk _ _ _ _ pre post⟩

/-- The model attempt of `joinSplit2OrderRealGameChk` at `joinSplit2RustOrder` for the check of a
`PublicCheck`: prover, squeeze rules, public check `Decoder.goodChk` and coin law.
`joinSplit2RustAttempt` with the check as a parameter. -/
noncomputable def joinSplit2RustAttemptChk (Satisfies : Stmt → Wit → Prop) (x : Stmt) (w : Wit) :
    SeededAttempt 18 17 paths₁ paths₂ :=
  (joinSplit2RustAttemptChkSpec slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate
    circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame Satisfies x
    w).1

/-- At one attempt `joinSplit2OrderRealGameChk` at `joinSplit2RustOrder` is the checked game of
`joinSplit2RustAttemptChk`. -/
theorem joinSplit2RustAttemptChk_game (Satisfies : Stmt → Wit → Prop) (x : Stmt) (w : Wit)
    {Aux γ : Type} (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    joinSplit2OrderRealGameChk slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis dual
      rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr
      hdrO₁ hdrO₂ frame Satisfies x w 1 pre post =
      (joinSplit2RustAttemptChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w).game pre post :=
  (joinSplit2RustAttemptChkSpec slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate
    circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame Satisfies x
    w).2 pre post

/-- `Matches` for the attempt of the check gives the `Agrees` premise of the release bounds of
`Check/`: the law of the observer that sees the byte prover's bytes agrees with the marked
reference game whose observer sees the model proof encoded under `grp`. `SeededAttempt.agrees`
read through `joinSplit2RustAttemptChk_game`. -/
theorem joinSplit2RustAttemptChk_agrees (Satisfies : Stmt → Wit → Prop) (x : Stmt) (w : Wit)
    {Aux γ : Type} (pre : Blake2sComp Aux) (grp : Grouping)
    (prover : (joinSplit2RustAttemptChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w).Ω → Digest → Blake2sComp (Option ByteArray))
    (post : Option ByteArray → Aux → Blake2sComp γ)
    (hmatch : (joinSplit2RustAttemptChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w).Matches prover grp) :
    Agrees
      ((joinSplit2RustAttemptChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w).bytesLaw pre prover post)
      (joinSplit2OrderRealGameChk slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis
        dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies x w 1 pre (mark (encodedPost grp post))) := by
  rw [joinSplit2RustAttemptChk_game]
  exact SeededAttempt.agrees _ pre prover post grp hmatch

end Chk

/-- At the pruned check the attempt of the check is `joinSplit2RustAttempt` of `Composed.lean`. -/
theorem joinSplit2RustAttemptChk_pruned (Satisfies : Stmt → Wit → Prop) (x : Stmt) (w : Wit) :
    joinSplit2RustAttemptChk (chk := PublicCheck.pruned joinSplit2S) slackBits R₀ fq2 Why coord
      basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO
      stmt head hdr hdrO₁ hdrO₂ frame Satisfies x w =
      joinSplit2RustAttempt slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w :=
  rfl

end JoinSplit2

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
  (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

section Chk

variable [chk : PublicCheck keySwitchS]

/-- The attempt of `keySwitchKeyProfileRealGameChk` for the check of a `PublicCheck`, with the
equation that identifies the game at one attempt with its checked game. `keySwitchKeyAttemptSpec`
with `Decoder.goodChk` in place of `Decoder.good`; the fields are read off the unfolded game
definition by unification (`SeededAttempt.game_mk`). -/
noncomputable def keySwitchKeyAttemptChkSpec (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) :
    {A : SeededAttempt 13 13 paths₁ paths₂ // ∀ {Aux γ : Type} (pre : Blake2sComp Aux)
      (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ),
      keySwitchKeyProfileRealGameChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w 1 pre post = A.game pre post} := by
  unfold keySwitchKeyProfileRealGameChk keySwitchPallasRealGameChk keySwitchRealGameChk
    keyPlainRealGameChk
  exact ⟨⟨_, _, _, _, _, _⟩, fun pre post => SeededAttempt.game_mk _ _ _ _ pre post⟩

/-- The model attempt of `keySwitchKeyProfileRealGameChk` for the check of a `PublicCheck`: prover,
squeeze rules, public check `Decoder.goodChk` and coin law. `keySwitchKeyAttempt` with the check as
a parameter. -/
noncomputable def keySwitchKeyAttemptChk (Satisfies : Stmt → Wit → Prop) (x : Stmt) (w : Wit) :
    SeededAttempt 13 13 paths₁ paths₂ :=
  (keySwitchKeyAttemptChkSpec slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate
    circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame Satisfies x
    w).1

/-- At one attempt `keySwitchKeyProfileRealGameChk` is the checked game of `keySwitchKeyAttemptChk`.
-/
theorem keySwitchKeyAttemptChk_game (Satisfies : Stmt → Wit → Prop) (x : Stmt) (w : Wit)
    {Aux γ : Type} (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    keySwitchKeyProfileRealGameChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate
      circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame Satisfies
      x w 1 pre post =
      (keySwitchKeyAttemptChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w).game pre post :=
  (keySwitchKeyAttemptChkSpec slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate
    circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame Satisfies x
    w).2 pre post

/-- `Matches` for the attempt of the check gives the `Agrees` premise of the release bounds of
`Check/`: the law of the observer that sees the byte prover's bytes agrees with the marked
reference game whose observer sees the model proof encoded under `grp`. `SeededAttempt.agrees`
read through `keySwitchKeyAttemptChk_game`. -/
theorem keySwitchKeyAttemptChk_agrees (Satisfies : Stmt → Wit → Prop) (x : Stmt) (w : Wit)
    {Aux γ : Type} (pre : Blake2sComp Aux) (grp : Grouping)
    (prover : (keySwitchKeyAttemptChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w).Ω → Digest → Blake2sComp (Option ByteArray))
    (post : Option ByteArray → Aux → Blake2sComp γ)
    (hmatch : (keySwitchKeyAttemptChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w).Matches prover grp) :
    Agrees
      ((keySwitchKeyAttemptChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w).bytesLaw pre prover post)
      (keySwitchKeyProfileRealGameChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w 1 pre (mark (encodedPost grp post))) := by
  rw [keySwitchKeyAttemptChk_game]
  exact SeededAttempt.agrees _ pre prover post grp hmatch

end Chk

/-- At the pruned check the attempt of the check is `keySwitchKeyAttempt` of `Composed.lean`. -/
theorem keySwitchKeyAttemptChk_pruned (Satisfies : Stmt → Wit → Prop) (x : Stmt) (w : Wit) :
    keySwitchKeyAttemptChk (chk := PublicCheck.pruned keySwitchS) slackBits R₀ fq2 Why coord basis
      dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt
      head hdr hdrO₁ hdrO₂ frame Satisfies x w =
      keySwitchKeyAttempt slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate circuit
        gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame Satisfies x w
        :=
  rfl

end KeySwitchKey

/-! ## At the fixed choices of `ReleaseInstances.lean` -/

section Fixed

variable {Stmt Wit : Type} (slackBits : ℕ) (fq2 : Block → Fp64.Fq2)
  (coord : F128 → Fin 128 → F128) (basis dual : Fin 128 → F128) (rho : F128) (g : F128ˣ)
  (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)

variable [chk : PublicCheck joinSplit2S] in
/-- **One JS2 publication by a byte prover at the Rust's Pallas pad order, against the reference
game of a `PublicCheck`.** At the fixed choices of `ReleaseInstances.lean`, if the byte prover
matches the attempt of the check (`Matches`), the observer's law against it is within the
probability that the reference attempt publishes no proof, plus `1 / 2 ^ 149`, of the simulator of
that check, whose observer sees the simulated proof encoded under `grp`.
`joinSplit2_rust_publication_finite_security_of_facts` with the check as a parameter.

The hypotheses left are the circuit record `facts` (proved for no circuit of Hinoki),
`Satisfies x w`, the observer's query budgets and `Matches`. `Matches` is for the attempt of the
check: a check that passes more often makes the reference game publish on more runs, and `Matches`
then asks for byte agreement on more oracle tables. This is a statement about the model and a byte
prover that matches it; it says nothing about the Rust prover. -/
theorem joinSplit2_rust_publication_chk_finite_security_of_facts
    (limbs : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) → List Limb)
    (gate : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) →
      (Fin 15 → PallasBaseField) → Gate PallasBaseField)
    (circuit : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) → Circuit F128)
    (gateWeight : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) →
      List F128 → ℕ → F128)
    (bindWeight : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) →
      List (Event (Profile.joinSplit2 slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
    (ser serO : RoundMsg (Fin Geometry.joinSplit2.pins → F128)
      (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
    (stmt head : List (List UInt8))
    (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
    (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
    (frame : List UInt8 → List (List UInt8))
    {Satisfies : Stmt → Wit → Prop}
    (facts : JoinSplit2CircuitFacts Satisfies coord basis dual rho data slots limbs gate circuit)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (joinSplit2RustAttemptChk slackBits (unitReading Stmt Geometry.joinSplit2) fq2 Unit
      coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
      (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
      (capHdrO hdrO₂) (capFrame frame) Satisfies x w).Ω → Digest → Blake2sComp (Option ByteArray))
    (hmatch : (joinSplit2RustAttemptChk slackBits (unitReading Stmt Geometry.joinSplit2) fq2 Unit
      coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
      (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
      (capHdrO hdrO₂) (capFrame frame) Satisfies x w).Matches prover grp) :
    EventClose
      ((joinSplit2RustAttemptChk slackBits (unitReading Stmt Geometry.joinSplit2) fq2 Unit coord
        basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
        (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
        (capHdrO hdrO₂) (capFrame frame) Satisfies x w).bytesLaw pre prover post)
      (joinSplit2OrderSimGameChk slackBits (joinSplit2RustOrder slackBits) (unitReading Stmt
        Geometry.joinSplit2) fq2 Unit coord basis dual rho g data slots limbs gate circuit
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) x 1 pre
        (encodedPost grp post))
      (((joinSplit2RustAttemptChk slackBits (unitReading Stmt Geometry.joinSplit2) fq2 Unit coord
        basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
        (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
        (capHdrO hdrO₂) (capFrame frame) Satisfies x w).game pre
          fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} +
        1 / 2 ^ 149) := by
  rw [← joinSplit2RustAttemptChk_game]
  exact joinSplit2_rust_release_chk_finite_security slackBits (unitReading Stmt Geometry.joinSplit2)
    fq2 Unit coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁
    paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
    (capHdrO hdrO₂) (capFrame frame)
    facts.D facts.hslot facts.hpos facts.hwidth facts.hlen
    facts.hlimb facts.hshape facts.hread facts.hcirc facts.hrel
    (unitReading_hall Stmt Geometry.joinSplit2) (fun _ => cap_length_lt _)
    (fun _ => cap_length_lt _) (show 0 + 716 ≤ 2 ^ 16 by norm_num) (capAll_length_lt stmt)
    (capAll_length_lt head) (fun _ _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _)
    (fun _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _) hw hpre
    (encodedPost_queryBound grp hpost) hQ₁ hQ₃
    (joinSplit2RustAttemptChk_agrees slackBits (unitReading Stmt Geometry.joinSplit2) fq2 Unit coord
      basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
      (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
      (capHdrO hdrO₂) (capFrame frame) Satisfies x w pre grp prover post hmatch)

variable [chk : PublicCheck joinSplit2S] in
/-- **One JS2 publication by a byte prover at the Rust's Pallas pad order, from a bound on the test
of a `PublicCheck`.** If under the model law of the coins the test fails or `H0'` fails with
probability at most `pS` plus the terms of the field coins (`hrare`), the observer's law against a
byte prover that matches the attempt of the check is within
`pS + 2 / 10 ^ 30 + 1 / 2 ^ 149 + 1 / 2 ^ 149` of the simulator of that check.
`joinSplit2_rust_release_rare_chk_finite_security` composed with `Matches`. The other hypotheses are
those of `joinSplit2_rust_publication_chk_finite_security_of_facts`. This is a statement about the
model; it says nothing about the Rust prover. -/
theorem joinSplit2_rust_publication_rare_chk_finite_security_of_facts
    (limbs : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) → List Limb)
    (gate : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) →
      (Fin 15 → PallasBaseField) → Gate PallasBaseField)
    (circuit : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) → Circuit F128)
    (gateWeight : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) →
      List F128 → ℕ → F128)
    (bindWeight : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) →
      List (Event (Profile.joinSplit2 slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
    (ser serO : RoundMsg (Fin Geometry.joinSplit2.pins → F128)
      (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
    (stmt head : List (List UInt8))
    (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
    (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
    (frame : List UInt8 → List (List UInt8))
    {Satisfies : Stmt → Wit → Prop}
    (facts : JoinSplit2CircuitFacts Satisfies coord basis dual rho data slots limbs gate circuit)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {pS : ℝ≥0∞}
    (hrare : CheckFailsRare (joinSplit2Layout (Profile.joinSplit2 slackBits) 30047
      (joinSplit2_dataBlocks slackBits))
      Novel.beta128 (2 ^ 18) (2 ^ 17) joinSplit2_queries₀_le joinSplit2_queries₁_le ⟨0, by decide⟩
      ⟨1, by decide⟩ (pS + (57 / 2 ^ 128 + (30 * 34048 / 2 ^ 128 + 98040 / 2 ^ 128))))
    (grp : Grouping)
    (prover : (joinSplit2RustAttemptChk slackBits (unitReading Stmt Geometry.joinSplit2) fq2 Unit
      coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
      (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
      (capHdrO hdrO₂) (capFrame frame) Satisfies x w).Ω → Digest → Blake2sComp (Option ByteArray))
    (hmatch : (joinSplit2RustAttemptChk slackBits (unitReading Stmt Geometry.joinSplit2) fq2 Unit
      coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
      (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
      (capHdrO hdrO₂) (capFrame frame) Satisfies x w).Matches prover grp) :
    EventClose
      ((joinSplit2RustAttemptChk slackBits (unitReading Stmt Geometry.joinSplit2) fq2 Unit coord
        basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
        (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
        (capHdrO hdrO₂) (capFrame frame) Satisfies x w).bytesLaw pre prover post)
      (joinSplit2OrderSimGameChk slackBits (joinSplit2RustOrder slackBits) (unitReading Stmt
        Geometry.joinSplit2) fq2 Unit coord basis dual rho g data slots limbs gate circuit
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) x 1 pre
        (encodedPost grp post))
      (pS + 2 / 10 ^ 30 + 1 / 2 ^ 149 + 1 / 2 ^ 149) :=
  joinSplit2_rust_release_rare_chk_finite_security slackBits (unitReading Stmt Geometry.joinSplit2)
    fq2 Unit coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁
    paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
    (capHdrO hdrO₂) (capFrame frame)
    facts.D facts.hslot facts.hpos facts.hwidth facts.hlen
    facts.hlimb facts.hshape facts.hread facts.hcirc facts.hrel
    (unitReading_hall Stmt Geometry.joinSplit2) (fun _ => cap_length_lt _)
    (fun _ => cap_length_lt _) (show 0 + 716 ≤ 2 ^ 16 by norm_num) (capAll_length_lt stmt)
    (capAll_length_lt head) (fun _ _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _)
    (fun _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _) hw hpre
    (encodedPost_queryBound grp hpost) hQ₁ hQ₃ hrare
    (joinSplit2RustAttemptChk_agrees slackBits (unitReading Stmt Geometry.joinSplit2) fq2 Unit coord
      basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
      (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
      (capHdrO hdrO₂) (capFrame frame) Satisfies x w pre grp prover post hmatch)

/-- **One JS2 publication by a byte prover at the Rust's Pallas pad order, against the reference
game that checks exact coverage.** At the fixed choices of `ReleaseInstances.lean`, if the byte
prover matches the attempt of the exact check (`Matches`), the observer's law against it is within
`101 / 10 ^ 6 + 1 / 2 ^ 149 + 1 / 2 ^ 149` of the simulator of the exact check: the bound of
`joinSplit2_rust_publication_finite_security_of_facts`, without `ExactCoverageRare`; the
circuit record, `Satisfies x w`, the query budgets and `Matches` remain hypotheses.

What changes against `joinSplit2_rust_publication_finite_security_of_facts`: the reference game
rejects only when the pads fail to cover the data, when a coin of `H0` is zero, or when a step of
the model prover stops. It publishes on every run on which the game of the pruned test publishes and
possibly on more, so `Matches` asks for byte agreement on more oracle tables. The exact check is a
classical decision of a public predicate, so the simulator is a law, not a program; it reads only
public values. The other hypotheses are those of
`joinSplit2_rust_publication_finite_security_of_facts`. This is a statement about the model; it says
nothing about the Rust prover. -/
theorem joinSplit2_rust_publication_exact_finite_security_of_facts
    (limbs : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) → List Limb)
    (gate : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) →
      (Fin 15 → PallasBaseField) → Gate PallasBaseField)
    (circuit : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) → Circuit F128)
    (gateWeight : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) →
      List F128 → ℕ → F128)
    (bindWeight : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) →
      List (Event (Profile.joinSplit2 slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
    (ser serO : RoundMsg (Fin Geometry.joinSplit2.pins → F128)
      (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
    (stmt head : List (List UInt8))
    (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
    (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
    (frame : List UInt8 → List (List UInt8))
    {Satisfies : Stmt → Wit → Prop}
    (facts : JoinSplit2CircuitFacts Satisfies coord basis dual rho data slots limbs gate circuit)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (joinSplit2RustAttemptChk (chk := PublicCheck.exact joinSplit2S) slackBits
      (unitReading Stmt Geometry.joinSplit2) fq2 Unit coord basis dual rho g data slots limbs gate
      circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
      (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) Satisfies x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (joinSplit2RustAttemptChk (chk := PublicCheck.exact joinSplit2S) slackBits
      (unitReading Stmt Geometry.joinSplit2) fq2 Unit coord basis dual rho g data slots limbs gate
      circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
      (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) Satisfies x
      w).Matches prover grp) :
    EventClose
      ((joinSplit2RustAttemptChk (chk := PublicCheck.exact joinSplit2S) slackBits (unitReading Stmt
        Geometry.joinSplit2) fq2 Unit coord basis dual rho g data slots limbs gate circuit
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) Satisfies x w).bytesLaw pre
        prover post)
      (joinSplit2OrderSimGameChk (chk := PublicCheck.exact joinSplit2S) slackBits
        (joinSplit2RustOrder slackBits) (unitReading Stmt Geometry.joinSplit2) fq2 Unit coord basis
        dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ (capSer ser)
        (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂)
        (capFrame frame) x 1 pre (encodedPost grp post))
      (101 / 10 ^ 6 + 1 / 2 ^ 149 + 1 / 2 ^ 149) :=
  joinSplit2_rust_release_exact_finite_security slackBits (unitReading Stmt Geometry.joinSplit2) fq2
    Unit coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
    (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
    (capHdrO hdrO₂) (capFrame frame)
    facts.D facts.hslot facts.hpos facts.hwidth facts.hlen
    facts.hlimb facts.hshape facts.hread facts.hcirc facts.hrel
    (unitReading_hall Stmt Geometry.joinSplit2) (fun _ => cap_length_lt _)
    (fun _ => cap_length_lt _) (show 0 + 716 ≤ 2 ^ 16 by norm_num) (capAll_length_lt stmt)
    (capAll_length_lt head) (fun _ _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _)
    (fun _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _) hw hpre
    (encodedPost_queryBound grp hpost) hQ₁ hQ₃
    (joinSplit2RustAttemptChk_agrees (chk := PublicCheck.exact joinSplit2S) slackBits (unitReading
      Stmt Geometry.joinSplit2) fq2 Unit coord basis dual rho g data slots limbs gate circuit
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) Satisfies x w pre grp prover
      post hmatch)

/-- **CONDITIONAL on the open statement `ExactCoverageRare`. One JS2 publication by a byte prover at
the Rust's Pallas pad order, against the reference game that checks exact coverage, with
error `pS + η + …`.** Suppose that outside a set `Struct` of patterns of opened positions, exact
coverage or `H0'` fails with probability at most `η` over the field coins (`hcov`), and that the
positions are in `Struct` with probability at most `pS` (`hstruct`). Then the observer's law
against a byte prover that matches the attempt of the exact check is within
`pS + η + 2 / 10 ^ 30 + 1 / 2 ^ 149 + 1 / 2 ^ 149` of the simulator of the exact check. `hcov` is a
hypothesis and is proved for no small `pS + η`; if it is false this theorem says nothing. The other
hypotheses are those of `joinSplit2_rust_publication_exact_finite_security_of_facts`, which is the
statement without `hcov`. This is a statement about the model; it says nothing about the Rust
prover. -/
theorem joinSplit2_rust_publication_exact_coverage_finite_security_of_facts
    (limbs : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) → List Limb)
    (gate : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) →
      (Fin 15 → PallasBaseField) → Gate PallasBaseField)
    (circuit : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) → Circuit F128)
    (gateWeight : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) →
      List F128 → ℕ → F128)
    (bindWeight : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) →
      List (Event (Profile.joinSplit2 slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
    (ser serO : RoundMsg (Fin Geometry.joinSplit2.pins → F128)
      (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
    (stmt head : List (List UInt8))
    (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
    (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
    (frame : List UInt8 → List (List UInt8))
    {Satisfies : Stmt → Wit → Prop}
    (facts : JoinSplit2CircuitFacts Satisfies coord basis dual rho data slots limbs gate circuit)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {Struct : Set (PosSet (2 ^ 18) Geometry.joinSplit2.queries₀ × PosSet (2 ^ 17)
        Geometry.joinSplit2.queries₁)}
    {η pS : ℝ≥0∞}
    (hcov : ExactCoverageRare (joinSplit2Layout (Profile.joinSplit2 slackBits) 30047
      (joinSplit2_dataBlocks slackBits))
      Novel.beta128 (2 ^ 18) (2 ^ 17) ⟨0, by decide⟩ ⟨1, by decide⟩ Struct η)
    (hstruct : (patternLaw (2 ^ 18) (2 ^ 17) joinSplit2_queries₀_le
      joinSplit2_queries₁_le).toOuterMeasure
      Struct ≤ pS)
    (grp : Grouping)
    (prover : (joinSplit2RustAttemptChk (chk := PublicCheck.exact joinSplit2S) slackBits
      (unitReading Stmt Geometry.joinSplit2) fq2 Unit coord basis dual rho g data slots limbs gate
      circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
      (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) Satisfies x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (joinSplit2RustAttemptChk (chk := PublicCheck.exact joinSplit2S) slackBits
      (unitReading Stmt Geometry.joinSplit2) fq2 Unit coord basis dual rho g data slots limbs gate
      circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
      (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) Satisfies x
      w).Matches prover grp) :
    EventClose
      ((joinSplit2RustAttemptChk (chk := PublicCheck.exact joinSplit2S) slackBits (unitReading Stmt
        Geometry.joinSplit2) fq2 Unit coord basis dual rho g data slots limbs gate circuit
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) Satisfies x w).bytesLaw pre
        prover post)
      (joinSplit2OrderSimGameChk (chk := PublicCheck.exact joinSplit2S) slackBits
        (joinSplit2RustOrder slackBits) (unitReading Stmt Geometry.joinSplit2) fq2 Unit coord basis
        dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ (capSer ser)
        (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂)
        (capFrame frame) x 1 pre (encodedPost grp post))
      (pS + η + 2 / 10 ^ 30 + 1 / 2 ^ 149 + 1 / 2 ^ 149) :=
  joinSplit2_rust_release_exact_coverage_finite_security slackBits (unitReading Stmt
    Geometry.joinSplit2) fq2 Unit coord basis dual rho g data slots limbs gate circuit gateWeight
    bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr)
    (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame)
    facts.D facts.hslot facts.hpos facts.hwidth facts.hlen
    facts.hlimb facts.hshape facts.hread facts.hcirc facts.hrel
    (unitReading_hall Stmt Geometry.joinSplit2) (fun _ => cap_length_lt _)
    (fun _ => cap_length_lt _) (show 0 + 716 ≤ 2 ^ 16 by norm_num) (capAll_length_lt stmt)
    (capAll_length_lt head) (fun _ _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _)
    (fun _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _) hw hpre
    (encodedPost_queryBound grp hpost) hQ₁ hQ₃ hcov hstruct
    (joinSplit2RustAttemptChk_agrees (chk := PublicCheck.exact joinSplit2S) slackBits (unitReading
      Stmt Geometry.joinSplit2) fq2 Unit coord basis dual rho g data slots limbs gate circuit
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) Satisfies x w pre grp prover
      post hmatch)

variable [chk : PublicCheck keySwitchS] in
/-- **One key switch authorization publication by a byte prover, against the reference game of a
`PublicCheck`.** At the fixed choices of `ReleaseInstances.lean`, if the byte prover matches the
attempt of the check (`Matches`), the observer's law against it is within the probability that the
reference attempt publishes no proof, plus `1 / 2 ^ 152`, of the simulator of that check, whose
observer sees the simulated proof encoded under `grp`.
`keySwitchKey_publication_finite_security_of_facts` with the check as a parameter.

The hypotheses left are the circuit record `facts` (proved for no circuit of Hinoki),
`Satisfies x w`, the observer's query budgets and `Matches`. `Matches` is for the attempt of the
check: a check that passes more often makes the reference game publish on more runs, and `Matches`
then asks for byte agreement on more oracle tables. This is a statement about the model and a byte
prover that matches it; it says nothing about the Rust prover. -/
theorem keySwitchKey_publication_chk_finite_security_of_facts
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
    (prover : (keySwitchKeyAttemptChk slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit coord
      basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
      (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
      (capHdrO hdrO₂) (capFrame frame) Satisfies x w).Ω → Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyAttemptChk slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit coord
      basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
      (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
      (capHdrO hdrO₂) (capFrame frame) Satisfies x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyAttemptChk slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis
        dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ (capSer ser)
        (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂)
        (capFrame frame) Satisfies x w).bytesLaw pre prover post)
      (keySwitchKeyProfileSimGameChk slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit coord
        basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
        (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
        (capHdrO hdrO₂) (capFrame frame) x 1 pre (encodedPost grp post))
      (((keySwitchKeyAttemptChk slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis
        dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ (capSer ser)
        (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂)
        (capFrame frame) Satisfies x w).game pre
          fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} +
        1 / 2 ^ 152) := by
  rw [← keySwitchKeyAttemptChk_game]
  exact keySwitchKey_release_chk_finite_security slackBits (unitReading Stmt Geometry.keySwitch) fq2
    Unit coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
    (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
    (capHdrO hdrO₂) (capFrame frame)
    facts.D facts.hslot facts.hpos facts.hwidth facts.hlen
    facts.hlimb facts.hshape facts.hread facts.hcirc facts.hrel
    (unitReading_hall Stmt Geometry.keySwitch) (fun _ => cap_length_lt _)
    (fun _ => cap_length_lt _) (show 0 + 614 ≤ 2 ^ 16 by norm_num) (capAll_length_lt stmt)
    (capAll_length_lt head) (fun _ _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _)
    (fun _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _) hw hpre
    (encodedPost_queryBound grp hpost) hQ₁ hQ₃
    (keySwitchKeyAttemptChk_agrees slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit coord
      basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
      (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
      (capHdrO hdrO₂) (capFrame frame) Satisfies x w pre grp prover post hmatch)

variable [chk : PublicCheck keySwitchS] in
/-- **One key switch authorization publication by a byte prover, from a bound on the test of a
`PublicCheck`.** If under the model law of the coins the test fails or `H0'` fails with probability
at most `pS` plus the terms of the field coins (`hrare`), the observer's law against a byte prover
that matches the attempt of the check is within `pS + 2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152` of
the simulator of that check. `keySwitchKey_release_rare_chk_finite_security` composed with
`Matches`. The other hypotheses are those of
`keySwitchKey_publication_chk_finite_security_of_facts`. This is a statement about the model; it
says nothing about the Rust prover. -/
theorem keySwitchKey_publication_rare_chk_finite_security_of_facts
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
    {pS : ℝ≥0∞}
    (hrare : CheckFailsRare (keySwitchLayout (Profile.keySwitchKey slackBits) 2941
      (keySwitchKey_words_le slackBits))
      Novel.beta128 (2 ^ 13) (2 ^ 13) keySwitch_queries₀_le keySwitch_queries₁_le ⟨0, by decide⟩
      ⟨1, by decide⟩ (pS + (57 / 2 ^ 128 + (30 * 6784 / 2 ^ 128 + 17957 / 2 ^ 128))))
    (grp : Grouping)
    (prover : (keySwitchKeyAttemptChk slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit coord
      basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
      (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
      (capHdrO hdrO₂) (capFrame frame) Satisfies x w).Ω → Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyAttemptChk slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit coord
      basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
      (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
      (capHdrO hdrO₂) (capFrame frame) Satisfies x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyAttemptChk slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit coord basis
        dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ (capSer ser)
        (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂)
        (capFrame frame) Satisfies x w).bytesLaw pre prover post)
      (keySwitchKeyProfileSimGameChk slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit coord
        basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
        (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
        (capHdrO hdrO₂) (capFrame frame) x 1 pre (encodedPost grp post))
      (pS + 2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_release_rare_chk_finite_security slackBits (unitReading Stmt Geometry.keySwitch) fq2
    Unit coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
    (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
    (capHdrO hdrO₂) (capFrame frame)
    facts.D facts.hslot facts.hpos facts.hwidth facts.hlen
    facts.hlimb facts.hshape facts.hread facts.hcirc facts.hrel
    (unitReading_hall Stmt Geometry.keySwitch) (fun _ => cap_length_lt _)
    (fun _ => cap_length_lt _) (show 0 + 614 ≤ 2 ^ 16 by norm_num) (capAll_length_lt stmt)
    (capAll_length_lt head) (fun _ _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _)
    (fun _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _) hw hpre
    (encodedPost_queryBound grp hpost) hQ₁ hQ₃ hrare
    (keySwitchKeyAttemptChk_agrees slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit coord
      basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
      (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
      (capHdrO hdrO₂) (capFrame frame) Satisfies x w pre grp prover post hmatch)

/-- **One key switch authorization publication by a byte prover, against the reference game that
checks exact coverage.** At the fixed choices of `ReleaseInstances.lean`, if the byte prover matches
the attempt of the exact check (`Matches`), the observer's law against it is within
`2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152` of the simulator of the exact check: the bound of
`keySwitchKey_publication_finite_security_of_facts`, without `ExactCoverageRare`; the
circuit record, `Satisfies x w`, the query budgets and `Matches` remain hypotheses.

What changes against `keySwitchKey_publication_finite_security_of_facts`: the reference game rejects
only when the pads fail to cover the data, when a coin of `H0` is zero, or when a step of the model
prover stops. It publishes on every run on which the game of the pruned test publishes and possibly
on more, so `Matches` asks for byte agreement on more oracle tables. The exact check is a classical
decision of a public predicate, so the simulator is a law, not a program; it reads only public
values. The other hypotheses are those of `keySwitchKey_publication_finite_security_of_facts`.
`keySwitchKey_publication_exact_lanePads_finite_security_of_facts` (`ComposedFree.lean`) improves
the bound to `2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152` under the same hypotheses. This is a
statement about the model; it says nothing about the Rust prover. -/
theorem keySwitchKey_publication_exact_finite_security_of_facts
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
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_release_exact_finite_security slackBits (unitReading Stmt Geometry.keySwitch) fq2
    Unit coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
    (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
    (capHdrO hdrO₂) (capFrame frame)
    facts.D facts.hslot facts.hpos facts.hwidth facts.hlen
    facts.hlimb facts.hshape facts.hread facts.hcirc facts.hrel
    (unitReading_hall Stmt Geometry.keySwitch) (fun _ => cap_length_lt _)
    (fun _ => cap_length_lt _) (show 0 + 614 ≤ 2 ^ 16 by norm_num) (capAll_length_lt stmt)
    (capAll_length_lt head) (fun _ _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _)
    (fun _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _) hw hpre
    (encodedPost_queryBound grp hpost) hQ₁ hQ₃
    (keySwitchKeyAttemptChk_agrees (chk := PublicCheck.exact keySwitchS) slackBits (unitReading Stmt
      Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate circuit gateWeight
      bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr)
      (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) Satisfies x w pre grp prover post hmatch)

/-- **CONDITIONAL on the statement `ExactCoverageRare`. One key switch authorization
publication by a byte prover, against the reference game that checks exact coverage, with
error `pS + η + …`.** Suppose that outside a set `Struct` of patterns of opened positions, exact
coverage or `H0'` fails with probability at most `η` over the field coins (`hcov`), and that the
positions are in `Struct` with probability at most `pS` (`hstruct`). Then the observer's law
against a byte prover that matches the attempt of the exact check is within
`pS + η + 2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152` of the simulator of the exact check. `hcov` is a
hypothesis; if it is false this theorem says nothing. It is proved for `Struct = ∅`, and
`keySwitchKey_publication_exact_lanePads_finite_security_of_facts` (`ComposedFree.lean`) is the
statement without `hcov` and without the term `η`. The other hypotheses are those of
`keySwitchKey_publication_exact_finite_security_of_facts`. This is a statement about the model; it
says nothing about the Rust prover. -/
theorem keySwitchKey_publication_exact_coverage_finite_security_of_facts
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
    {Struct : Set (PosSet (2 ^ 13) Geometry.keySwitch.queries₀ × PosSet (2 ^ 13)
        Geometry.keySwitch.queries₁)}
    {η pS : ℝ≥0∞}
    (hcov : ExactCoverageRare (keySwitchLayout (Profile.keySwitchKey slackBits) 2941
      (keySwitchKey_words_le slackBits))
      Novel.beta128 (2 ^ 13) (2 ^ 13) ⟨0, by decide⟩ ⟨1, by decide⟩ Struct η)
    (hstruct : (patternLaw (2 ^ 13) (2 ^ 13) keySwitch_queries₀_le
      keySwitch_queries₁_le).toOuterMeasure
      Struct ≤ pS)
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
      (pS + η + 2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_release_exact_coverage_finite_security slackBits (unitReading Stmt
    Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate circuit gateWeight
    bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr)
    (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame)
    facts.D facts.hslot facts.hpos facts.hwidth facts.hlen
    facts.hlimb facts.hshape facts.hread facts.hcirc facts.hrel
    (unitReading_hall Stmt Geometry.keySwitch) (fun _ => cap_length_lt _)
    (fun _ => cap_length_lt _) (show 0 + 614 ≤ 2 ^ 16 by norm_num) (capAll_length_lt stmt)
    (capAll_length_lt head) (fun _ _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _)
    (fun _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _) hw hpre
    (encodedPost_queryBound grp hpost) hQ₁ hQ₃ hcov hstruct
    (keySwitchKeyAttemptChk_agrees (chk := PublicCheck.exact keySwitchS) slackBits (unitReading Stmt
      Geometry.keySwitch) fq2 Unit coord basis dual rho g data slots limbs gate circuit gateWeight
      bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr)
      (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) Satisfies x w pre grp prover post hmatch)

end Fixed

end PQZcash.Hinoki.TraceRefinement.Internal.Fixed
