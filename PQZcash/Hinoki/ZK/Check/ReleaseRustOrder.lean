module

public import PQZcash.Hinoki.ZK.ReleaseRustOrder
public import PQZcash.Hinoki.ZK.Check.Release
public import PQZcash.Hinoki.ZK.Check.KeyProfilesOrder

@[expose] public section

/-!
# One JS2 publication at the Rust's pad order, charged with the failure of exact coverage

`Check/Release.lean` states the release comparison against the reference game of a
`PublicCheck` for JoinSplit2 with the Pallas pad words in the order of the draws.
`ReleaseRustOrder.lean` states the release comparison for the pruned check at
`joinSplit2RustOrder`, the order the Rust uses. This file is the JoinSplit2 section of
`Check/Release.lean` over `joinSplit2OrderRealGameChk` and `joinSplit2OrderSimGameChk` at
`joinSplit2RustOrder`, with the same hypotheses and the same numbers. Each docstring names its
original.

* `joinSplit2_rust_release_chk_finite_security`: the error is the probability that the reference
  attempt rejects, plus the oracle term.
* `joinSplit2_rust_release_rare_chk_finite_security`: the same from a bound `CheckFailsRare` on
  the test.
* `joinSplit2_rust_release_exact_finite_security`: the exact check, with the constants of
  `joinSplit2_rust_release_finite_security`.
* `joinSplit2_rust_release_exact_coverage_finite_security`: **CONDITIONAL** on the open statement
  `ExactCoverageRare`, with error `pS + η` plus the stop and oracle terms.
* `joinSplit2RustGame_pruned`: at the pruned check the games are those of
  `ReleaseRustOrder.lean`.

For the key switch authorization nothing new is needed: there the Rust's order is the order of
the draws (`keySwitchKey_rustOrder`), and `Check/Release.lean` already has the statements.

## What changes in the premise

With the exact check the reference game publishes on more runs than the game of the pruned test,
so `agree` asks for agreement on more runs. The exact check is a classical decision of a public
predicate: its simulator is a law, not a program. That `joinSplit2RustOrder` is the Rust's order
is a reading of the Rust (`KeyProfilesOrder.lean`), not a theorem.
-/

namespace PQZcash.Hinoki.ZK.Release
open PQZcash.Oracle
open scoped ENNReal

open Recovery PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks
  RustDecoder Recovery.FinalInstance CompElliptic.Fields.Pasta GoodProb NovelCoins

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
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

variable [chk : PublicCheck joinSplit2S] in
/-- **One attempt at JoinSplit2 at the Rust's pad order, charged with the rejections of the
reference game of a `PublicCheck`.** `joinSplit2_release_chk_finite_security` over the games at
`joinSplit2RustOrder`. The release `actual` is within the probability that one reference attempt
publishes no proof, plus `1 / 2 ^ 149`, of the simulator of that game. The simulator uses only the
statement and the public model parameters. The hypotheses on the circuit, the encoding and the
queries are those of `joinSplit2_rust_rom_chk_finite_security`. `agree` compares the release with
the reference game of the check; at the exact check that game is a law, not an execution. -/
theorem joinSplit2_rust_release_chk_finite_security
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
      (joinSplit2OrderRealGameChk slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis
        dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (joinSplit2OrderSimGameChk slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis
        dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        x 1 pre post)
      ((joinSplit2OrderRealGameChk slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis
        dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w 1 pre fun o _ =>
          MultiOracleComp.pure o.isSome).toOuterMeasure
          {some false} + 1 / 2 ^ 149) := by
  let real {β : Type} (k : Option Blake2sPlainProof₃ → Aux → Blake2sComp β) :=
    joinSplit2OrderRealGameChk
      slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w 1 pre k
  have hm :
      (real (mark post)).map (Option.map Prod.snd) = real post ∧
      (real (mark post)).map (Option.map Prod.fst) =
        real (fun o _ => MultiOracleComp.pure o.isSome) := by
    unfold real joinSplit2OrderRealGameChk joinSplit2PallasOrderRealGameChk joinSplit2RealGameChk
      keyPlainRealGameChk fsPlainSeededGame seededGame
    apply mark_marginals (post := post)
  refine simulation (run := real (mark post)) ?_ (le_of_eq ?_) agree
  · rw [hm.1]
    exact joinSplit2_rust_rom_chk_finite_security
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
      hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw (c := 1) (by decide) hpre hpost hQ₁ hQ₃
  · rw [hm.2]

variable [chk : PublicCheck joinSplit2S] in
/-- **One attempt at JoinSplit2 at the Rust's pad order, from a bound on the test of a
`PublicCheck`.** `joinSplit2_release_rare_chk_finite_security` over the games at
`joinSplit2RustOrder`. If under the model law of the coins the test fails or `H0'` fails with probability at most `pS` plus the terms of the
field coins (`hrare`), the release is within `pS + 2 / 10 ^ 30 + 1 / 2 ^ 149 + 1 / 2 ^ 149` of the
simulator. The term `2 / 10 ^ 30` covers the stops of the model prover that do not depend on the
test. The other hypotheses are those of `joinSplit2_rust_release_chk_finite_security`. -/
theorem joinSplit2_rust_release_rare_chk_finite_security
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
      (joinSplit2OrderRealGameChk slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis
        dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (joinSplit2OrderSimGameChk slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis
        dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        x 1 pre post)
      (pS + 2 / 10 ^ 30 + 1 / 2 ^ 149 + 1 / 2 ^ 149) :=
  (joinSplit2_rust_release_chk_finite_security
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
      hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hpre hpost hQ₁ hQ₃ agree).mono
    (add_le_add (by
      simpa only [pow_one] using joinSplit2_rust_exhaustion_chk_prob_le
          slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
          gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
          D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
          hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hrare (c := 1) (by decide) hpre hQ₁) le_rfl)

/-- **One attempt at JoinSplit2 at the Rust's pad order against the game that checks exact
coverage.** `joinSplit2_release_exact_finite_security` over the games at `joinSplit2RustOrder`.
The reference game rejects an attempt only when the pads fail to cover the data, when a coin of
`H0` is zero, or when a step of the model prover stops. The release is within
`101 / 10 ^ 6 + 1 / 2 ^ 149 + 1 / 2 ^ 149` of its simulator: the constants of
`joinSplit2_rust_release_finite_security`, because the exact check passes whenever the pruned test
does. The hypotheses are those of `joinSplit2_rust_release_chk_finite_security`. -/
theorem joinSplit2_rust_release_exact_finite_security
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
      (joinSplit2OrderRealGameChk (chk := PublicCheck.exact joinSplit2S)
        slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (joinSplit2OrderSimGameChk (chk := PublicCheck.exact joinSplit2S)
        slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        x 1 pre post)
      (101 / 10 ^ 6 + 1 / 2 ^ 149 + 1 / 2 ^ 149) :=
  (joinSplit2_rust_release_rare_chk_finite_security (chk := PublicCheck.exact joinSplit2S)
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
      hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hpre hpost hQ₁ hQ₃
      (joinSplit2_exact_checkFailsRare _) agree).mono
    (add_le_add (add_le_add joinSplit2_tier2_round_le le_rfl) le_rfl)

/-- **CONDITIONAL on the open statement `ExactCoverageRare`. One attempt at JoinSplit2 at the
Rust's pad order with error `pS + η + …`.** `joinSplit2_release_exact_coverage_finite_security`
over the games at `joinSplit2RustOrder`. Suppose that outside a set `Struct` of patterns of opened
positions, exact coverage or `H0'` fails with probability at most `η` over the field coins
(`hcov`), and that the positions are in `Struct` with probability at most `pS` (`hstruct`). Then
the release is within `pS + η + 2 / 10 ^ 30 + 1 / 2 ^ 149 + 1 / 2 ^ 149` of the simulator of the
game that checks exact coverage. `hcov` is a hypothesis and is proved for no small `pS + η`; if it
is false this theorem says nothing. The other hypotheses are those of
`joinSplit2_rust_release_exact_finite_security`, which is the statement without `hcov`. -/
theorem joinSplit2_rust_release_exact_coverage_finite_security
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
      (joinSplit2OrderRealGameChk (chk := PublicCheck.exact joinSplit2S)
        slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (joinSplit2OrderSimGameChk (chk := PublicCheck.exact joinSplit2S)
        slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        x 1 pre post)
      (pS + η + 2 / 10 ^ 30 + 1 / 2 ^ 149 + 1 / 2 ^ 149) :=
  joinSplit2_rust_release_rare_chk_finite_security (chk := PublicCheck.exact joinSplit2S)
    slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
      hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hpre hpost hQ₁ hQ₃
    (CheckFailsRare.mono (chk := PublicCheck.exact joinSplit2S) (hcov.checkFailsRare _ _ hstruct)
      le_self_add) agree

/-- At the pruned check the reference games of JoinSplit2 at the Rust's order are the games of
`ReleaseRustOrder.lean`. -/
theorem joinSplit2RustGame_pruned
    {Satisfies : Stmt → Wit → Prop} {β : Type} (x : Stmt) (w : Wit) (c : ℕ)
    (pre : Blake2sComp Aux) (k : Option Blake2sPlainProof₃ → Aux → Blake2sComp β) :
    joinSplit2OrderRealGameChk (chk := PublicCheck.pruned joinSplit2S)
        slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis dual rho g data slots
        limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂
        frame Satisfies x w c pre k =
      joinSplit2OrderRealGame
        slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis dual rho g data slots
        limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂
        frame Satisfies x w c pre k ∧
    joinSplit2OrderSimGameChk (chk := PublicCheck.pruned joinSplit2S)
        slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis dual rho g data slots
        limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂
        frame x c pre k =
      joinSplit2OrderSimGame
        slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis dual rho g data slots
        limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂
        frame x c pre k :=
  ⟨rfl, rfl⟩

end JoinSplit2

end PQZcash.Hinoki.ZK.Release
