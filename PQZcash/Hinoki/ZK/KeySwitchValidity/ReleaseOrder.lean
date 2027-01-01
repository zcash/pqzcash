module

public import PQZcash.Hinoki.ZK.KeySwitchValidity.Release
public import PQZcash.Hinoki.ZK.KeySwitchValidity.ProfileOrder

@[expose] public section

/-!
# One publication at the key switch validity with the Pallas pad words in the Rust's order

`keySwitchValidity_release_finite_security` (`KeySwitchValidity/Release.lean`) is stated over
`keySwitchValidityProfileRealGame`, whose Pallas pad words are in the order of the draws. That is
not the order the Rust uses (`keySwitchValidity_rustOrder_ne_draws`). This file states the same
bound for one publication over `keySwitchValidityOrderRealGame` and
`keySwitchValidityOrderSimGame` at `keySwitchValidityRustOrder`, with the same hypotheses and the
same number, as `ReleaseRustOrder.lean` does at IronwoodJoinSplit with two inputs.

That `keySwitchValidityRustOrder` is the Rust's order is a reading of the Rust, not a theorem
(`KeyProfilesOrder.lean`, `KeySwitchValidity/ProfileOrder.lean`). `Agrees` is a premise, and no
capture of this key exists.
-/

namespace PQZcash.Hinoki.ZK.Release
open PQZcash.Oracle
open scoped ENNReal

open Recovery PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks
  RustDecoder Recovery.FinalInstance CompElliptic.Fields.Pasta

section KeySwitchValidity

variable {Stmt Wit HC Hd : Type} {header : Stmt → HC → Hd} (slackBits : ℕ)
  (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitchValidity) (fq2 : Block → Fp64.Fq2) (Why :
      Type)
  (coord : F128 → Fin 128 → F128) (basis dual : Fin 128 → F128) (rho : F128) (g : F128ˣ)
  (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128) →
    (Fin 17 → PallasBaseField) → Gate PallasBaseField)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
    (Fin Geometry.keySwitchValidity.pins → F128) →
    List (Event (Profile.keySwitchValidity slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 19 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitchValidity.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- **One attempt at the key switch validity with the Pallas pad words in the Rust's order: the
observer's result is within `183 / 10 ^ 6 + 1 / 2 ^ 149 + 1 / 2 ^ 149` of the simulated game.**
`keySwitchValidity_release_finite_security` over `keySwitchValidityOrderRealGame` and
`keySwitchValidityOrderSimGame` at `keySwitchValidityRustOrder`, with the same hypotheses and the
same number: `Release.simulation` at `keySwitchValidity_rust_rom_finite_security` and
`keySwitchValidity_rust_exhaustion_prob_le` with one attempt.

That `keySwitchValidityRustOrder` is the order of the Rust is a reading, not a theorem. The facts
on the compiled circuit are proved for no circuit of Hinoki, and `agree` is a premise, proved for
no Rust prover. There is no trace capture of this key. -/
theorem keySwitchValidity_rust_release_finite_security
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 60)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 126 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 23)
    (hread : ∀ cx, (circuit cx).Below 14567680)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
        (Fin Geometry.keySwitchValidity.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 24) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchValidity.pins → F128))
        (Fin Geometry.keySwitchValidity.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 17 → PallasBaseField,
        gateSum [2, 3, 4, 5, 3] 17
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 768 ≤ 2 ^ 16)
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
      (keySwitchValidityOrderRealGame slackBits (keySwitchValidityRustOrder slackBits) R₀ fq2 Why
          coord basis
        dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt
        head hdr hdrO₁ hdrO₂ frame Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (keySwitchValidityOrderSimGame slackBits (keySwitchValidityRustOrder slackBits) R₀ fq2 Why
          coord
          basis
        dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt
        head hdr hdrO₁ hdrO₂ frame x 1 pre post)
      (183 / 10 ^ 6 + 1 / 2 ^ 149 + 1 / 2 ^ 149) := by
  let real {β : Type} (k : Option Blake2sPlainProof₃ → Aux → Blake2sComp β) :=
    keySwitchValidityOrderRealGame slackBits (keySwitchValidityRustOrder slackBits) R₀ fq2 Why coord
        basis dual
      rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head
      hdr hdrO₁ hdrO₂ frame Satisfies x w 1 pre k
  have hm :
      (real (mark post)).map (Option.map Prod.snd) = real post ∧
      (real (mark post)).map (Option.map Prod.fst) =
        real (fun o _ => MultiOracleComp.pure o.isSome) := by
    unfold real keySwitchValidityOrderRealGame keySwitchValidityPallasOrderRealGame
        keySwitchValidityRealGame
      keyPlainRealGame fsPlainSeededGame seededGame
    apply mark_marginals (post := post)
  refine simulation (run := real (mark post)) ?_ ?_ agree
  · rw [hm.1]
    exact keySwitchValidity_rust_rom_finite_security
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
      hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw (c := 1) (by decide) hpre hpost hQ₁ hQ₃
  · rw [hm.2]
    simpa only [pow_one] using keySwitchValidity_rust_exhaustion_prob_le
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
      hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw (c := 1) (by decide) hpre hQ₁

end KeySwitchValidity

end PQZcash.Hinoki.ZK.Release
