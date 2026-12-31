module

public import PQZcash.Hinoki.ZK.Release
public import PQZcash.Hinoki.ZK.KeyProfilesOrder

@[expose] public section

/-!
# One JS2 publication with the Pallas pad words in the Rust's order

`joinSplit2_release_finite_security` (`Release.lean`) is stated over
`joinSplit2ProfileRealGame`, whose Pallas pad words are in the order of the draws. That is not
the order the Rust uses (`joinSplit2_rustOrder_ne_draws`). This file states the same
one-publication bound over `joinSplit2OrderRealGame` and `joinSplit2OrderSimGame` at
`joinSplit2RustOrder`, with the same hypotheses and the same number.

For the key switch authorization nothing new is needed: there the Rust order is the order of
the draws (`keySwitchKey_rustOrder`), so `keySwitchKey_release_finite_security` already is the
statement at the Rust order.

That `joinSplit2RustOrder` is the Rust's order is a reading of the Rust, not a theorem
(`KeyProfilesOrder.lean`).
-/

namespace PQZcash.Hinoki.ZK.Release
open PQZcash.Oracle
open scoped ENNReal

open Recovery PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks
  RustDecoder Recovery.FinalInstance CompElliptic.Fields.Pasta

/-- The two marginals of the marked run, as in `Release.lean` (where the lemma is private). -/
private theorem marginals' {Aux γ Ω Out : Type} (coins : PMF Ω) (pre : Blake2sComp Aux)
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

/-- One JS2 attempt with the Pallas pad words in the Rust's order (`joinSplit2RustOrder`). It is
`joinSplit2_release_finite_security` over `joinSplit2OrderRealGame` and `joinSplit2OrderSimGame`
instead of the games in the order of the draws: same hypotheses, same bound. `101 / 10 ^ 6` is
the model's probability that one attempt publishes nothing. The final premise compares two real
executions; nothing here is a statement about the Rust prover. -/
theorem joinSplit2_rust_release_finite_security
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
      (joinSplit2OrderRealGame slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis
        dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (joinSplit2OrderSimGame slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis
        dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt
        head hdr hdrO₁ hdrO₂ frame x 1 pre post)
      (101 / 10 ^ 6 + 1 / 2 ^ 149 + 1 / 2 ^ 149) := by
  let real {β : Type} (k : Option Blake2sPlainProof₃ → Aux → Blake2sComp β) :=
    joinSplit2OrderRealGame slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis dual
      rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head
      hdr hdrO₁ hdrO₂ frame Satisfies x w 1 pre k
  have hm :
      (real (mark post)).map (Option.map Prod.snd) = real post ∧
      (real (mark post)).map (Option.map Prod.fst) =
        real (fun o _ => MultiOracleComp.pure o.isSome) := by
    unfold real joinSplit2OrderRealGame joinSplit2PallasOrderRealGame joinSplit2RealGame
      keyPlainRealGame fsPlainSeededGame seededGame
    apply marginals' (post := post)
  refine simulation (run := real (mark post)) ?_ ?_ agree
  · rw [hm.1]
    exact joinSplit2_rust_rom_finite_security
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
      hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw (c := 1) (by decide) hpre hpost hQ₁ hQ₃
  · rw [hm.2]
    simpa only [pow_one] using joinSplit2_rust_exhaustion_prob_le
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
      hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw (c := 1) (by decide) hpre hQ₁

end JoinSplit2

end PQZcash.Hinoki.ZK.Release
