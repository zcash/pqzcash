module

public import PQZcash.Hinoki.ZK.Release
public import PQZcash.Hinoki.ZK.Check.KeyProfilesRomComplete
public import PQZcash.Hinoki.ZK.Check.KeyProfilesSwitchDegree

@[expose] public section

/-!
# One publication, charged with the failure of exact coverage

`Release.lean` compares one publication to the simulator of the game that runs the pruned rank
test, and charges every rejection of that test: `101 / 10 ^ 6` for JoinSplit2 and
`2601 / 10 ^ 4` for the key switch authorization. This file does the same against the reference
game of a `PublicCheck` (`RecoveryRom.lean`). For `PublicCheck.exact` that game rejects only
when the pads fail to cover the data, when a coin of `H0` is zero, or when a step of the model
prover stops.

For each of the two profiles:

* `*_release_chk_finite_security`: the error is the probability that the reference attempt
  rejects, plus the oracle term.
* `*_release_rare_chk_finite_security`: the same from a bound `CheckFailsRare` on the test.
* `*_release_exact_finite_security`: the exact check, with the constants of `Release.lean`.
* `*_release_exact_coverage_finite_security`: **conditional** on the open statement
  `ExactCoverageRare`, with error `pS + η` plus the stop and oracle terms.

## What changes in the premise

The premise `agree` compares the release to the reference game of the check, as in
`Release.lean`. With the exact check the reference game publishes on more runs than the game
of the pruned test, so `agree` asks for agreement on more runs. No reference game here is run
by the implementation, and the exact check is not computable.

## What is not proved

`ExactCoverageRare` is not proved for JoinSplit2 with a small bound. The theorems for the
exact check in this file that do not assume `ExactCoverageRare` have the constants of
`Release.lean`, not smaller ones. For the key switch authorization `Check/KeySwitchFree.lean`
proves `ExactCoverageRare` with no excepted pattern and states the release bound without the
charge for the positions.
-/

namespace PQZcash.Hinoki.ZK.Release
open PQZcash.Oracle
open scoped ENNReal

/-- The two marginals of a marked run. Erasing the mark gives the run with the observer `post`;
reading the mark gives the run that reports whether a proof was published. It is the private
lemma `marginals` of `Release.lean`. -/
theorem mark_marginals {Aux γ Ω Out : Type} (coins : PMF Ω) (pre : Blake2sComp Aux)
    (challenge : Ω → ProgComp blake2s Out) (decode : Out → Option Blake2sPlainProof₃)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    let run := coins.bind fun r => twoPhase pre (challenge r) fun o a => mark post (decode o) a
    run.map (Option.map Prod.snd) =
      (coins.bind fun r => twoPhase pre (challenge r) fun o a => post (decode o) a) ∧
    run.map (Option.map Prod.fst) =
      (coins.bind fun r => twoPhase pre (challenge r) fun o _ =>
        MultiOracleComp.pure (decode o).isSome) := by
  dsimp only
  constructor <;> simp only [twoPhase_eq, PMF.map_bind] <;>
    refine congrArg _ (funext fun r => congrArg _ (funext fun y => congrArg _ (funext fun z => ?_)))
  all_goals
    cases z with
    | none => simp [PMF.pure_map]
    | some z =>
      simp only [ProgComp.andThen_some, mark, MultiOracleComp.runRandom_bind,
        MultiOracleComp.runRandom, PMF.map_bind, PMF.pure_map, Option.map]
      first | rfl | exact PMF.bind_const _ _

open Recovery PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks
  RustDecoder Recovery.FinalInstance CompElliptic.Fields.Pasta GoodProb NovelCoins

section JoinSplit2

/-- **The exact check at the geometry of JoinSplit2 fails at most as often as the pruned test.**
For every layout of the data, under `coinLawPins` the pads fail to cover the data or `H0'` fails
with probability at most `100 / 10 ^ 6` plus the terms of the field coins. The bound is the one
proved for `Prune.goodCheckPruned` at this geometry. -/
theorem joinSplit2_exact_checkFailsRare {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : LayoutS.DataLayout joinSplit2S ι) :
    CheckFailsRare (chk := PublicCheck.exact joinSplit2S) D Novel.beta128 (2 ^ 18) (2 ^ 17)
      joinSplit2_queries₀_le joinSplit2_queries₁_le ⟨0, by decide⟩ ⟨1, by decide⟩
      (100 / 10 ^ 6 + (57 / 2 ^ 128 + (30 * 34048 / 2 ^ 128 + 98040 / 2 ^ 128))) :=
  CheckFailsRare.exact_of_pruned D _ _ _ _ _ _ _ fun ℓ' z hz =>
    (Prune.joinSplit2_goodCheckPruned_fail_pins_struct_prob_le ℓ' z hz _ subset_rfl).trans
      (add_le_add Prune.joinSplit2_coinFreeBadPruned_tier2_prob_le le_rfl)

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
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

variable [chk : PublicCheck joinSplit2S] in
/-- **One attempt at JoinSplit2, charged with the rejections of the reference game of a
`PublicCheck`.** The release `actual` is within the probability that one reference attempt
publishes no proof, plus `1 / 2 ^ 149`, of the simulator of that game. The simulator uses only the
statement and the public model parameters. The hypotheses on the circuit, the encoding and the
queries are those of `joinSplit2_profile_rom_chk_finite_security`. `agree` compares the release with
the reference game of the check; at the exact check that game is a law, not an execution. -/
theorem joinSplit2_release_chk_finite_security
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
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {actual : PMF (Option γ)}
    (agree : Agrees actual
      (joinSplit2ProfileRealGameChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (joinSplit2ProfileSimGameChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        x 1 pre post)
      ((joinSplit2ProfileRealGameChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w 1 pre fun o _ =>
          MultiOracleComp.pure o.isSome).toOuterMeasure
          {some false} + 1 / 2 ^ 149) := by
  let real {β : Type} (k : Option Blake2sPlainProof₃ → Aux → Blake2sComp β) :=
    joinSplit2ProfileRealGameChk
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w 1 pre k
  have hm :
      (real (mark post)).map (Option.map Prod.snd) = real post ∧
      (real (mark post)).map (Option.map Prod.fst) =
        real (fun o _ => MultiOracleComp.pure o.isSome) := by
    unfold real joinSplit2ProfileRealGameChk joinSplit2PallasRealGameChk joinSplit2RealGameChk
      keyPlainRealGameChk fsPlainSeededGame seededGame
    apply mark_marginals (post := post)
  refine simulation (run := real (mark post)) ?_ (le_of_eq ?_) agree
  · rw [hm.1]
    exact joinSplit2_profile_rom_chk_finite_security
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
      hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw (c := 1) (by decide) hpre hpost hQ₁ hQ₃
  · rw [hm.2]

variable [chk : PublicCheck joinSplit2S] in
/-- **One attempt at JoinSplit2, from a bound on the test of a `PublicCheck`.** If under the model
law of the coins the test fails or `H0'` fails with probability at most `pS` plus the terms of the
field coins (`hrare`), the release is within `pS + 2 / 10 ^ 30 + 1 / 2 ^ 149 + 1 / 2 ^ 149` of the
simulator. The term `2 / 10 ^ 30` covers the stops of the model prover that do not depend on the
test. The other hypotheses are those of `joinSplit2_release_chk_finite_security`. -/
theorem joinSplit2_release_rare_chk_finite_security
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
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {pS : ℝ≥0∞}
    (hrare : CheckFailsRare (joinSplit2Layout (Profile.joinSplit2 slackBits) 30047
      (joinSplit2_dataBlocks slackBits))
      Novel.beta128 (2 ^ 18) (2 ^ 17) joinSplit2_queries₀_le joinSplit2_queries₁_le ⟨0, by decide⟩
      ⟨1, by decide⟩ (pS + (57 / 2 ^ 128 + (30 * 34048 / 2 ^ 128 + 98040 / 2 ^ 128))))
    {actual : PMF (Option γ)}
    (agree : Agrees actual
      (joinSplit2ProfileRealGameChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (joinSplit2ProfileSimGameChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        x 1 pre post)
      (pS + 2 / 10 ^ 30 + 1 / 2 ^ 149 + 1 / 2 ^ 149) :=
  (joinSplit2_release_chk_finite_security
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
      hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hpre hpost hQ₁ hQ₃ agree).mono
    (add_le_add (by
      simpa only [pow_one] using joinSplit2_profile_exhaustion_chk_prob_le
          slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
          gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
          D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
          hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hrare (c := 1) (by decide) hpre hQ₁) le_rfl)

/-- **One attempt at JoinSplit2 against the game that checks exact coverage.** The reference game
rejects an attempt only when the pads fail to cover the data, when a coin of `H0` is zero, or
when a step of the model prover stops. The release is within
`101 / 10 ^ 6 + 1 / 2 ^ 149 + 1 / 2 ^ 149` of its simulator: the constants of
`joinSplit2_release_finite_security`, because the exact check passes whenever the pruned test does.
The hypotheses are those of `joinSplit2_release_chk_finite_security`. -/
theorem joinSplit2_release_exact_finite_security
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
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {actual : PMF (Option γ)}
    (agree : Agrees actual
      (joinSplit2ProfileRealGameChk (chk := PublicCheck.exact joinSplit2S)
        slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (joinSplit2ProfileSimGameChk (chk := PublicCheck.exact joinSplit2S)
        slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        x 1 pre post)
      (101 / 10 ^ 6 + 1 / 2 ^ 149 + 1 / 2 ^ 149) :=
  (joinSplit2_release_rare_chk_finite_security (chk := PublicCheck.exact joinSplit2S)
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
      hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hpre hpost hQ₁ hQ₃
      (joinSplit2_exact_checkFailsRare _) agree).mono
    (add_le_add (add_le_add joinSplit2_tier2_round_le le_rfl) le_rfl)

/-- **CONDITIONAL on the open statement `ExactCoverageRare`. One attempt at JoinSplit2 with error
`pS + η + …`.** Suppose that outside a set `Struct` of patterns of opened positions, exact
coverage or `H0'` fails with probability at most `η` over the field coins (`hcov`), and that
the positions are in `Struct` with probability at most `pS` (`hstruct`). Then the release is
within `pS + η + 2 / 10 ^ 30 + 1 / 2 ^ 149 + 1 / 2 ^ 149` of the simulator of the game that checks
exact coverage. `hcov` is a hypothesis and is proved for no small `pS + η`; if it is false
this theorem says nothing. The other hypotheses are those of
`joinSplit2_release_exact_finite_security`, which is the statement without `hcov`. -/
theorem joinSplit2_release_exact_coverage_finite_security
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
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    {Struct : Set (PosSet (2 ^ 18) Geometry.joinSplit2.queries₀ × PosSet (2 ^ 17)
        Geometry.joinSplit2.queries₁)}
    {η pS : ℝ≥0∞}
    (hcov : ExactCoverageRare (joinSplit2Layout (Profile.joinSplit2 slackBits) 30047
      (joinSplit2_dataBlocks slackBits))
      Novel.beta128 (2 ^ 18) (2 ^ 17) ⟨0, by decide⟩ ⟨1, by decide⟩ Struct η)
    (hstruct : (patternLaw (2 ^ 18) (2 ^ 17) joinSplit2_queries₀_le
      joinSplit2_queries₁_le).toOuterMeasure Struct ≤ pS)
    {actual : PMF (Option γ)}
    (agree : Agrees actual
      (joinSplit2ProfileRealGameChk (chk := PublicCheck.exact joinSplit2S)
        slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (joinSplit2ProfileSimGameChk (chk := PublicCheck.exact joinSplit2S)
        slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        x 1 pre post)
      (pS + η + 2 / 10 ^ 30 + 1 / 2 ^ 149 + 1 / 2 ^ 149) :=
  joinSplit2_release_rare_chk_finite_security (chk := PublicCheck.exact joinSplit2S)
    slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
      hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hpre hpost hQ₁ hQ₃
    (CheckFailsRare.mono (chk := PublicCheck.exact joinSplit2S) (hcov.checkFailsRare _ _ hstruct)
      le_self_add) agree

/-- At the pruned check the reference games of JoinSplit2 are the games of `Release.lean`. -/
theorem joinSplit2ProfileGame_pruned
    {Satisfies : Stmt → Wit → Prop} {β : Type} (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (k : Option Blake2sPlainProof₃ → Aux → Blake2sComp β) :
    joinSplit2ProfileRealGameChk (chk := PublicCheck.pruned joinSplit2S)
        slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre k =
      joinSplit2ProfileRealGame
        slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre k ∧
    joinSplit2ProfileSimGameChk (chk := PublicCheck.pruned joinSplit2S)
        slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        x c pre k =
      joinSplit2ProfileSimGame
        slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        x c pre k :=
  ⟨rfl, rfl⟩

end JoinSplit2

section KeySwitchKey

/-- **The exact check at the geometry of the key switch authorization fails at most as often as the
pruned test.** For every layout of the data, under `coinLawPins` the pads fail to cover the data or
`H0'` fails with probability at most `13 / 50` plus the terms of the field coins. The bound is the
one proved for `Prune.goodCheckPruned` at this geometry. -/
theorem keySwitch_exact_checkFailsRare {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : LayoutS.DataLayout keySwitchS ι) :
    CheckFailsRare (chk := PublicCheck.exact keySwitchS) D Novel.beta128 (2 ^ 13) (2 ^ 13)
      keySwitch_queries₀_le keySwitch_queries₁_le ⟨0, by decide⟩ ⟨1, by decide⟩
      (13 / 50 + (57 / 2 ^ 128 + (30 * 6784 / 2 ^ 128 + 17957 / 2 ^ 128))) :=
  CheckFailsRare.exact_of_pruned D _ _ _ _ _ _ _ fun ℓ' z hz =>
    (Prune.keySwitch_goodCheckPruned_fail_pins_struct_prob_le ℓ' z hz _ subset_rfl).trans
      (add_le_add Prune.keySwitch_coinFreeBadPruned_degree_prob_le le_rfl)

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

variable [chk : PublicCheck keySwitchS] in
/-- **One attempt at the key switch authorization, charged with the rejections of the reference game
of a `PublicCheck`.** The release `actual` is within the probability that one reference attempt
publishes no proof, plus `1 / 2 ^ 152`, of the simulator of that game. The simulator uses only the
statement and the public model parameters. The hypotheses on the circuit, the encoding and the
queries are those of `keySwitchKey_profile_rom_chk_finite_security`. `agree` compares the release
with the reference game of the check; at the exact check that game is a law, not an execution. -/
theorem keySwitchKey_release_chk_finite_security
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
      (keySwitchKeyProfileRealGameChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (keySwitchKeyProfileSimGameChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        x 1 pre post)
      ((keySwitchKeyProfileRealGameChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w 1 pre fun o _ =>
          MultiOracleComp.pure o.isSome).toOuterMeasure
          {some false} + 1 / 2 ^ 152) := by
  let real {β : Type} (k : Option Blake2sPlainProof₃ → Aux → Blake2sComp β) :=
    keySwitchKeyProfileRealGameChk
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w 1 pre k
  have hm :
      (real (mark post)).map (Option.map Prod.snd) = real post ∧
      (real (mark post)).map (Option.map Prod.fst) =
        real (fun o _ => MultiOracleComp.pure o.isSome) := by
    unfold real keySwitchKeyProfileRealGameChk keySwitchPallasRealGameChk keySwitchRealGameChk
      keyPlainRealGameChk fsPlainSeededGame seededGame
    apply mark_marginals (post := post)
  refine simulation (run := real (mark post)) ?_ (le_of_eq ?_) agree
  · rw [hm.1]
    exact keySwitchKey_profile_rom_chk_finite_security
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
      hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw (c := 1) (by decide) hpre hpost hQ₁ hQ₃
  · rw [hm.2]

variable [chk : PublicCheck keySwitchS] in
/-- **One attempt at the key switch authorization, from a bound on the test of a `PublicCheck`.** If
under the model law of the coins the test fails or `H0'` fails with probability at most `pS` plus
the terms of the field coins (`hrare`), the release is within `pS + 2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 /
2 ^ 152` of the simulator. The term `2 / 10 ^ 30` covers the stops of the model prover that do not
depend on the test. The other hypotheses are those of `keySwitchKey_release_chk_finite_security`. -/
theorem keySwitchKey_release_rare_chk_finite_security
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
    {pS : ℝ≥0∞}
    (hrare : CheckFailsRare (keySwitchLayout (Profile.keySwitchKey slackBits) 2941
      (keySwitchKey_words_le slackBits))
      Novel.beta128 (2 ^ 13) (2 ^ 13) keySwitch_queries₀_le keySwitch_queries₁_le ⟨0, by decide⟩
      ⟨1, by decide⟩ (pS + (57 / 2 ^ 128 + (30 * 6784 / 2 ^ 128 + 17957 / 2 ^ 128))))
    {actual : PMF (Option γ)}
    (agree : Agrees actual
      (keySwitchKeyProfileRealGameChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (keySwitchKeyProfileSimGameChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        x 1 pre post)
      (pS + 2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  (keySwitchKey_release_chk_finite_security
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
      hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hpre hpost hQ₁ hQ₃ agree).mono
    (add_le_add (by
      simpa only [pow_one] using keySwitchKey_profile_exhaustion_chk_prob_le
          slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
          gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
          D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
          hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hrare (c := 1) (by decide) hpre hQ₁) le_rfl)

/-- **One attempt at the key switch authorization against the game that checks exact coverage.** The
reference game rejects an attempt only when the pads fail to cover the data, when a coin of `H0` is
zero, or when a step of the model prover stops. The release is within `2601 / 10 ^ 4 + 1 / 2 ^ 152 +
1 / 2 ^ 152` of its simulator: the constants of `keySwitchKey_release_finite_security`, because the
exact check passes whenever the pruned test does. The hypotheses are those of
`keySwitchKey_release_chk_finite_security`. -/
theorem keySwitchKey_release_exact_finite_security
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
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  (keySwitchKey_release_rare_chk_finite_security (chk := PublicCheck.exact keySwitchS)
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
      hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hpre hpost hQ₁ hQ₃
      (keySwitch_exact_checkFailsRare _) agree).mono
    (add_le_add (add_le_add keySwitch_degree_round_le le_rfl) le_rfl)

/-- **CONDITIONAL on the statement `ExactCoverageRare`. One attempt at the key switch
authorization with error `pS + η + …`.** Suppose that outside a set `Struct` of patterns of opened
positions, exact coverage or `H0'` fails with probability at most `η` over the field coins (`hcov`),
and that the positions are in `Struct` with probability at most `pS` (`hstruct`). Then the release
is within `pS + η + 2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152` of the simulator of the game that
checks exact coverage. `hcov` is a hypothesis; if it is false this theorem says nothing. It is
proved for `Struct = ∅` (`keySwitch_exactCoverageRare`, `Check/KeySwitchFree.lean`), and
`keySwitchKey_release_exact_lanePads_finite_security` there is the statement without `hcov` and
without the term `η`. The other hypotheses are those of
`keySwitchKey_release_exact_finite_security`. -/
theorem keySwitchKey_release_exact_coverage_finite_security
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
    {Struct : Set (PosSet (2 ^ 13) Geometry.keySwitch.queries₀ × PosSet (2 ^ 13)
        Geometry.keySwitch.queries₁)}
    {η pS : ℝ≥0∞}
    (hcov : ExactCoverageRare (keySwitchLayout (Profile.keySwitchKey slackBits) 2941
      (keySwitchKey_words_le slackBits))
      Novel.beta128 (2 ^ 13) (2 ^ 13) ⟨0, by decide⟩ ⟨1, by decide⟩ Struct η)
    (hstruct : (patternLaw (2 ^ 13) (2 ^ 13) keySwitch_queries₀_le
      keySwitch_queries₁_le).toOuterMeasure Struct ≤ pS)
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
      (pS + η + 2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_release_rare_chk_finite_security (chk := PublicCheck.exact keySwitchS)
    slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
      hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hpre hpost hQ₁ hQ₃
    (CheckFailsRare.mono (chk := PublicCheck.exact keySwitchS) (hcov.checkFailsRare _ _ hstruct)
      le_self_add) agree

/-- At the pruned check the reference games of the key switch authorization are the games of
`Release.lean`. -/
theorem keySwitchKeyProfileGame_pruned
    {Satisfies : Stmt → Wit → Prop} {β : Type} (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (k : Option Blake2sPlainProof₃ → Aux → Blake2sComp β) :
    keySwitchKeyProfileRealGameChk (chk := PublicCheck.pruned keySwitchS)
        slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre k =
      keySwitchKeyProfileRealGame
        slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre k ∧
    keySwitchKeyProfileSimGameChk (chk := PublicCheck.pruned keySwitchS)
        slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        x c pre k =
      keySwitchKeyProfileSimGame
        slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        x c pre k :=
  ⟨rfl, rfl⟩

end KeySwitchKey

end PQZcash.Hinoki.ZK.Release
