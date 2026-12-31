module
public import PQZcash.Hinoki.TraceRefinement.Internal.Publication
public import PQZcash.Hinoki.ZK.ReleaseInstances

@[expose] public section

/-!
# One publication of a byte prover, from the release bounds

`agrees_of_publications` (`Publication.lean`) turns `MatchesPublication` for a byte prover into
the `Agrees` premise of the one-publication bounds. This file composes the two for the JS2
profile at the Rust's Pallas pad order (`joinSplit2_rust_release_finite_security`) and for the
key switch authorization (`keySwitchKey_release_finite_security`). The conclusion is about the
law of the observer that sees the byte prover's output, compared with the simulator game in
which the observer sees the simulated proof encoded under the same grouping.

## Objects

* `SeededAttempt`: the data of one seeded attempt of the model (`checked` in
  `Publication.lean`): the prover state space, the layout, the prover, the squeeze rules, the
  public check and the law of the prover's coins.
* `joinSplit2RustAttempt`, `keySwitchKeyAttempt`: these data for the two profile games. They are
  read off the game definitions by unification, and `joinSplit2RustAttempt_game`,
  `keySwitchKeyAttempt_game` state that the profile game at one attempt is the checked game of
  the attempt.
* `SeededAttempt.bytesLaw`: the law of the observer's answer when the byte prover publishes.
* `encodedPost`: the observer of the simulator game, which receives the model proof encoded to
  bytes by `encodeObservation` under the grouping.

## Results

* `joinSplit2_rust_publication_finite_security`, `keySwitchKey_publication_finite_security`: the
  composition, with every hypothesis of the release bounds kept.
* `joinSplit2_rust_publication_finite_security_of_facts`,
  `keySwitchKey_publication_finite_security_of_facts`: the same at the fixed header, abort type and
  truncating serializers of `ReleaseInstances.lean`. The hypotheses left are a circuit-facts
  record, `Satisfies x w`, the observer's query budgets and `Matches` for the byte prover.

## What is not shown

`MatchesPublication` stays a hypothesis, and it is proved for no byte prover. It asks the byte
prover to publish the model's proof on every table on which the model succeeds, so in effect
to make the model's oracle queries. This file does not compare the model's transcript with the
Rust's; at a step where they differ, a byte prover that follows the Rust transcript does not
satisfy it.
-/

namespace PQZcash.Hinoki.TraceRefinement.Internal.Fixed
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Hinoki.ZK
open PQZcash.Hinoki.ZK.Release
open PQZcash.Hinoki.ZK.Recovery PQZcash.Fields PQZcash.Hinoki.ZK.Schedule
  PQZcash.Hinoki.ZK.LayoutS PQZcash.Hinoki.ZK.Disclosures PQZcash.Hinoki.ZK.Interactive
  PQZcash.Hinoki.ZK.CompactS PQZcash.Hinoki.ZK.Checks PQZcash.Hinoki.ZK.RustDecoder
  PQZcash.Hinoki.ZK.Recovery.FinalInstance CompElliptic.Fields.Pasta
open scoped ENNReal

/-- The data of one seeded attempt of the model: what `MatchesPublication` and the checked game
of `Publication.lean` are stated over. -/
structure SeededAttempt (h₁ h₂ : ℕ)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest) where
  /-- The prover's coins. -/
  Ω : Type
  /-- The layout of the three oracle steps. -/
  lay : Layout₃ h₁ h₂
  /-- The model prover. -/
  P : FSProver₃ (blake2sLayoutFormat₃ lay paths₁ paths₂) Ω
  /-- The squeeze rules. -/
  S : OpenRules Ω Block
  /-- The public check. -/
  good : Blake2sView₃ h₁ h₂ → Bool
  /-- The law of the prover's coins. -/
  μ : PMF Ω

namespace SeededAttempt

variable {h₁ h₂ : ℕ}
  {paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest}
  (A : SeededAttempt h₁ h₂ paths₁ paths₂) {Aux γ : Type}

/-- The checked game of `A` with one attempt: `checked` of `Publication.lean`. -/
noncomputable def game (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  fsPlainSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest) plainLeafBytes plainSeedInput
    (saltBlocks h₂) (plainSaltExpand h₂) (plainLayoutProver A.P) A.S 1 A.μ A.good pre post

/-- The law of the observer's answer when the byte prover `prover` runs on the coins of `A` and
a fresh salt seed, between the observer's two phases. -/
noncomputable def bytesLaw (pre : Blake2sComp Aux)
    (prover : A.Ω → Digest → Blake2sComp (Option ByteArray))
    (post : Option ByteArray → Aux → Blake2sComp γ) : PMF (Option γ) :=
  (prodLaw A.μ (uniform Digest)).bind fun r =>
    ((bytesObserver pre prover post r).runRandom []).map fun y => some y.1

/-- The checked game of an attempt given by its fields. Used to read the fields of an attempt
off a game definition by first-order unification. -/
theorem game_mk {Ω : Type} {lay : Layout₃ h₁ h₂}
    (P : FSProver₃ (blake2sLayoutFormat₃ lay paths₁ paths₂) Ω) (S : OpenRules Ω Block)
    (good : Blake2sView₃ h₁ h₂ → Bool) (μ : PMF Ω) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    fsPlainSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest) plainLeafBytes plainSeedInput
        (saltBlocks h₂) (plainSaltExpand h₂) (plainLayoutProver P) S 1 μ good pre post =
      (SeededAttempt.mk Ω lay P S good μ).game pre post :=
  rfl

/-- `MatchesPublication` for the data of `A`. Its satisfiability, alone or jointly with the
circuit record, is not shown (see `MatchesPublication`). -/
abbrev Matches (prover : A.Ω → Digest → Blake2sComp (Option ByteArray)) (grp : Grouping) :
    Prop :=
  MatchesPublication A.P A.S A.good A.μ prover grp

end SeededAttempt

/-- The observer of the simulator game: it receives the model proof encoded to bytes under the
grouping `grp`, and `none` when there is no proof or the encoding fails. -/
def encodedPost {Aux γ : Type} (grp : Grouping) (post : Option ByteArray → Aux → Blake2sComp γ)
    (o : Option Blake2sPlainProof₃) (a : Aux) : Blake2sComp γ :=
  post (o.bind fun y => encodeObservation (grp.apply y)) a

/-- `agrees_of_publications` for the data of an attempt. -/
theorem SeededAttempt.agrees {h₁ h₂ : ℕ}
    {paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest}
    (A : SeededAttempt h₁ h₂ paths₁ paths₂) {Aux γ : Type} (pre : Blake2sComp Aux)
    (prover : A.Ω → Digest → Blake2sComp (Option ByteArray))
    (post : Option ByteArray → Aux → Blake2sComp γ) (grp : Grouping)
    (hmatch : A.Matches prover grp) :
    Agrees (A.bytesLaw pre prover post) (A.game pre (mark (encodedPost grp post))) :=
  agrees_of_publications A.P A.S A.good A.μ pre prover post grp hmatch

/-- If the encoded post-observer obeys the query budget of `post`, so does the observer of the
simulator game. -/
theorem encodedPost_queryBound {Aux γ : Type} (grp : Grouping)
    {post : Option ByteArray → Aux → Blake2sComp γ} {q : Blake2sOracle → ℕ}
    (hpost : ∀ o aux, (post o aux).QueryBound q) :
    ∀ o aux, (encodedPost grp post o aux).QueryBound q :=
  fun _ aux => hpost _ aux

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

/-- The attempt of `joinSplit2OrderRealGame` at `joinSplit2RustOrder`, with the equation that
identifies the game at one attempt with its checked game. The fields are read off the unfolded
game definition by unification (`SeededAttempt.game_mk`): the prover is `workProver₃`, the rules
`weaveRules`, the check `workGood` and the coin law a `PMF.map` of the prover's tape law. -/
noncomputable def joinSplit2RustAttemptSpec (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) :
    {A : SeededAttempt 18 17 paths₁ paths₂ // ∀ {Aux γ : Type} (pre : Blake2sComp Aux)
      (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ),
      joinSplit2OrderRealGame slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis
        dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies x w 1 pre post = A.game pre post} := by
  unfold joinSplit2OrderRealGame joinSplit2PallasOrderRealGame joinSplit2RealGame
    keyPlainRealGame
  exact ⟨⟨_, _, _, _, _, _⟩, fun pre post => SeededAttempt.game_mk _ _ _ _ pre post⟩

/-- The model attempt of the JS2 game at the Rust's Pallas pad order: prover, squeeze rules,
public check and coin law of `joinSplit2OrderRealGame` at `joinSplit2RustOrder`. -/
noncomputable def joinSplit2RustAttempt (Satisfies : Stmt → Wit → Prop) (x : Stmt) (w : Wit) :
    SeededAttempt 18 17 paths₁ paths₂ :=
  (joinSplit2RustAttemptSpec slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate
    circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
    Satisfies x w).1

/-- At one attempt the JS2 game at the Rust order is the checked game of
`joinSplit2RustAttempt`. -/
theorem joinSplit2RustAttempt_game (Satisfies : Stmt → Wit → Prop) (x : Stmt) (w : Wit)
    {Aux γ : Type} (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    joinSplit2OrderRealGame slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis dual
      rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr
      hdrO₁ hdrO₂ frame Satisfies x w 1 pre post =
      (joinSplit2RustAttempt slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w).game pre post :=
  (joinSplit2RustAttemptSpec slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate
    circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
    Satisfies x w).2 pre post

/-- One JS2 publication by a byte prover, at the Rust's Pallas pad order. If the byte prover
`prover` publishes, on every supported draw and every oracle table on which the model attempt
succeeds, the encoding of the model's proof under the grouping `grp` (`Matches`), then the
observer's law against it is within `101 / 10 ^ 6 + 2 / 2 ^ 149` of the simulator game, whose
observer sees the simulated proof encoded under `grp`. The other hypotheses are those of
`joinSplit2_rust_release_finite_security`. This is a statement about the model and a byte prover
that matches it; it says nothing about the Rust prover unless `Matches` is shown for it. -/
theorem joinSplit2_rust_publication_finite_security
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 58)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 37 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 21)
    (hread : ∀ cx, (circuit cx).Below 3792256)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 22) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
        (Fin Geometry.joinSplit2.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 15 → PallasBaseField,
        gateSum [2, 3, 4, 5, 3] 15
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 716 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (joinSplit2RustAttempt slackBits R₀ fq2 Why coord basis dual rho g data slots
      limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂
      frame Satisfies x w).Ω → Digest → Blake2sComp (Option ByteArray))
    (hmatch : (joinSplit2RustAttempt slackBits R₀ fq2 Why coord basis dual rho g data slots
      limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂
      frame Satisfies x w).Matches prover grp) :
    EventClose
      ((joinSplit2RustAttempt slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w).bytesLaw pre prover post)
      (joinSplit2OrderSimGame slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis
        dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt
        head hdr hdrO₁ hdrO₂ frame x 1 pre (encodedPost grp post))
      (101 / 10 ^ 6 + 1 / 2 ^ 149 + 1 / 2 ^ 149) := by
  have agree := SeededAttempt.agrees _ pre prover post grp hmatch
  rw [← joinSplit2RustAttempt_game] at agree
  exact joinSplit2_rust_release_finite_security slackBits R₀ fq2 Why coord basis dual rho g data
    slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
    hdrO₂ frame D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn hstmt
    hhead hhdr hhdrO₁ hhdrO₂ hframe hw hpre (encodedPost_queryBound grp hpost) hQ₁ hQ₃ agree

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

/-- The attempt of `keySwitchKeyProfileRealGame`, with the equation that identifies the game at
one attempt with its checked game. The fields are read off the unfolded game definition by
unification (`SeededAttempt.game_mk`), as for `joinSplit2RustAttemptSpec`. -/
noncomputable def keySwitchKeyAttemptSpec (Satisfies : Stmt → Wit → Prop) (x : Stmt) (w : Wit) :
    {A : SeededAttempt 13 13 paths₁ paths₂ // ∀ {Aux γ : Type} (pre : Blake2sComp Aux)
      (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ),
      keySwitchKeyProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w 1 pre post = A.game pre post} := by
  unfold keySwitchKeyProfileRealGame keySwitchPallasRealGame keySwitchRealGame keyPlainRealGame
  exact ⟨⟨_, _, _, _, _, _⟩, fun pre post => SeededAttempt.game_mk _ _ _ _ pre post⟩

/-- The model attempt of the key switch authorization game: prover, squeeze rules, public check
and coin law of `keySwitchKeyProfileRealGame`. Its Pallas pad order is the Rust's
(`keySwitchKey_rustOrder`). -/
noncomputable def keySwitchKeyAttempt (Satisfies : Stmt → Wit → Prop) (x : Stmt) (w : Wit) :
    SeededAttempt 13 13 paths₁ paths₂ :=
  (keySwitchKeyAttemptSpec slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate
    circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
    Satisfies x w).1

/-- At one attempt the key switch authorization game is the checked game of
`keySwitchKeyAttempt`. -/
theorem keySwitchKeyAttempt_game (Satisfies : Stmt → Wit → Prop) (x : Stmt) (w : Wit)
    {Aux γ : Type} (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    keySwitchKeyProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate
      circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w 1 pre post =
      (keySwitchKeyAttempt slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w).game pre post :=
  (keySwitchKeyAttemptSpec slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate
    circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
    Satisfies x w).2 pre post

/-- One key switch authorization publication by a byte prover. If the byte prover `prover`
publishes, on every supported draw and every oracle table on which the model attempt succeeds,
the encoding of the model's proof under the grouping `grp` (`Matches`), then the observer's law
against it is within `2601 / 10 ^ 4 + 2 / 2 ^ 152` of the simulator game, whose observer sees the
simulated proof encoded under `grp`. `2601 / 10 ^ 4` is the model's probability that one attempt
publishes nothing, so the bound is weak. The other hypotheses are those of
`keySwitchKey_release_finite_security`. This is a statement about the model and a byte prover that
matches it; it says nothing about the Rust prover unless `Matches` is shown for it. -/
theorem keySwitchKey_publication_finite_security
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
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyAttempt slackBits R₀ fq2 Why coord basis dual rho g data slots
      limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂
      frame Satisfies x w).Ω → Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyAttempt slackBits R₀ fq2 Why coord basis dual rho g data slots
      limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂
      frame Satisfies x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyAttempt slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w).bytesLaw pre prover post)
      (keySwitchKeyProfileSimGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        x 1 pre (encodedPost grp post))
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) := by
  have agree := SeededAttempt.agrees _ pre prover post grp hmatch
  rw [← keySwitchKeyAttempt_game] at agree
  exact keySwitchKey_release_finite_security slackBits R₀ fq2 Why coord basis dual rho g data
    slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
    hdrO₂ frame D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn hstmt
    hhead hhdr hhdrO₁ hhdrO₂ hframe hw hpre (encodedPost_queryBound grp hpost) hQ₁ hQ₃ agree

end KeySwitchKey

/-! ## At the fixed choices of `ReleaseInstances.lean` -/

section Fixed

variable {Stmt Wit : Type} (slackBits : ℕ) (fq2 : Block → Fp64.Fq2)
  (coord : F128 → Fin 128 → F128) (basis dual : Fin 128 → F128) (rho : F128) (g : F128ˣ)
  (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)

/-- One JS2 publication by a byte prover at the Rust's Pallas pad order, at the fixed choices of
`ReleaseInstances.lean`: header `unitReading`, `Why := Unit`, and serializers, header items and
framing cut to `2 ^ 64 - 1` bytes by `cap`. The hypotheses left are the circuit record `facts`,
`Satisfies x w`, the observer's query budgets and `Matches` for the byte prover. The bound is that
of `joinSplit2_rust_publication_finite_security`.

`Matches` is stated for the attempt with the cut serializers; on a message of `2 ^ 64` bytes or
more they differ from `ser`, and nothing here shows that honest messages are shorter. The
circuit record is proved for no circuit of Hinoki. This is a statement about the model; it says
nothing about the Rust prover unless `Matches` is shown for it. -/
theorem joinSplit2_rust_publication_finite_security_of_facts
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
    (prover : (joinSplit2RustAttempt slackBits (unitReading Stmt Geometry.joinSplit2) fq2 Unit
      coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
      (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
      (capHdrO hdrO₂) (capFrame frame) Satisfies x w).Ω → Digest → Blake2sComp (Option ByteArray))
    (hmatch : (joinSplit2RustAttempt slackBits (unitReading Stmt Geometry.joinSplit2) fq2 Unit
      coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
      (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
      (capHdrO hdrO₂) (capFrame frame) Satisfies x w).Matches prover grp) :
    EventClose
      ((joinSplit2RustAttempt slackBits (unitReading Stmt Geometry.joinSplit2) fq2 Unit coord
        basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
        (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
        (capHdrO hdrO₂) (capFrame frame) Satisfies x w).bytesLaw pre prover post)
      (joinSplit2OrderSimGame slackBits (joinSplit2RustOrder slackBits)
        (unitReading Stmt Geometry.joinSplit2) fq2 Unit coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
        (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) x 1 pre
        (encodedPost grp post))
      (101 / 10 ^ 6 + 1 / 2 ^ 149 + 1 / 2 ^ 149) :=
  joinSplit2_rust_publication_finite_security slackBits (unitReading Stmt Geometry.joinSplit2) fq2
    Unit coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
    (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
    (capHdrO hdrO₂) (capFrame frame) facts.D facts.hslot facts.hpos facts.hwidth facts.hlen
    facts.hlimb facts.hshape facts.hread facts.hcirc facts.hrel
    (unitReading_hall Stmt Geometry.joinSplit2) (fun _ => cap_length_lt _)
    (fun _ => cap_length_lt _) (show 0 + 716 ≤ 2 ^ 16 by norm_num) (capAll_length_lt stmt)
    (capAll_length_lt head) (fun _ _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _)
    (fun _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _) hw hpre hpost hQ₁ hQ₃ grp
    prover hmatch

/-- One key switch authorization publication by a byte prover, at the fixed choices of
`ReleaseInstances.lean`: header `unitReading`, `Why := Unit`, and serializers, header items and
framing cut to `2 ^ 64 - 1` bytes by `cap`. The hypotheses left are the circuit record `facts`,
`Satisfies x w`, the observer's query budgets and `Matches` for the byte prover. The bound is that
of `keySwitchKey_publication_finite_security`; its first term `2601 / 10 ^ 4` makes it weak.

`Matches` is stated for the attempt with the cut serializers; on a message of `2 ^ 64` bytes or
more they differ from `ser`, and nothing here shows that honest messages are shorter. The
circuit record is proved for no circuit of Hinoki. This is a statement about the model; it says
nothing about the Rust prover unless `Matches` is shown for it. -/
theorem keySwitchKey_publication_finite_security_of_facts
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
    (facts : KeySwitchKeyCircuitFacts Satisfies coord basis dual rho data slots limbs gate
      circuit)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyAttempt slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit
      coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
      (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
      (capHdrO hdrO₂) (capFrame frame) Satisfies x w).Ω → Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyAttempt slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit
      coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
      (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
      (capHdrO hdrO₂) (capFrame frame) Satisfies x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyAttempt slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit coord
        basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
        (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
        (capHdrO hdrO₂) (capFrame frame) Satisfies x w).bytesLaw pre prover post)
      (keySwitchKeyProfileSimGame slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit coord
        basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
        (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
        (capHdrO hdrO₂) (capFrame frame) x 1 pre (encodedPost grp post))
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_publication_finite_security slackBits (unitReading Stmt Geometry.keySwitch) fq2
    Unit coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
    (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
    (capHdrO hdrO₂) (capFrame frame) facts.D facts.hslot facts.hpos facts.hwidth facts.hlen
    facts.hlimb facts.hshape facts.hread facts.hcirc facts.hrel
    (unitReading_hall Stmt Geometry.keySwitch) (fun _ => cap_length_lt _)
    (fun _ => cap_length_lt _) (show 0 + 614 ≤ 2 ^ 16 by norm_num) (capAll_length_lt stmt)
    (capAll_length_lt head) (fun _ _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _)
    (fun _ _ => capAll_length_lt _) (fun _ _ => capAll_length_lt _) hw hpre hpost hQ₁ hQ₃ grp
    prover hmatch

end Fixed

end PQZcash.Hinoki.TraceRefinement.Internal.Fixed
