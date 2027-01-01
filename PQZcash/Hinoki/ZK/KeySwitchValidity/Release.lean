module

public import PQZcash.Hinoki.ZK.Release
public import PQZcash.Hinoki.ZK.KeySwitchValidity.ProfileRom

@[expose] public section

/-!
# One publication at the key switch validity

`Release.lean` compares one publication with the simulated game: run the checked model once,
mark whether it published a proof, and allow an arbitrary law of the observer on the paths
where the check failed, at the cost of the mass of those paths (`Release.simulation`). It
states the result at IronwoodJoinSplit with two inputs and at the key switch authorization.
This file states it at the measured profile of the key switch validity
(`KeySwitchValidity/ProfileRom.lean`).

`keySwitchValidity_release_finite_security`: for one attempt, an observer's result `actual` that
agrees with the marked real game of the model on the paths that publish a proof is within
`183 / 10 ^ 6 + 1 / 2 ^ 149 + 1 / 2 ^ 149` of the simulated game, which reads no witness.

## What it does not say

* `Agrees` is a premise about the prover that is run. It is proved for no Rust prover, and at
  this key there is no trace capture and no statement of `TraceRefinement/`: the theorems of
  `TraceRefinement/Internal/Composed*.lean`, which discharge part of the premises from a checked
  capture, are stated at the two keys that have one.
* The facts on the compiled circuit are hypotheses, proved for no circuit of Hinoki.
* The check is that of the designed prover, the pruned check and the reject of a zero coin.
  The variants of `Check/Release.lean` (an abstract public check, the exact coverage check)
  are not stated at this key.
* The basis of the trace packing is a parameter here, with `D` as a hypothesis, and the pad
  words of the Pallas reduction are in the order of the draws.
  `KeySwitchValidity/ReleaseRustBasis.lean` has the statement at the basis of the Rust and
  `KeySwitchValidity/ReleaseOrder.lean` at the Rust's order of the pad words. No statement has
  both at once, as at the other keys.
-/

namespace PQZcash.Hinoki.ZK.Release
open PQZcash.Oracle
open scoped ENNReal

variable {Aux γ : Type}

open Recovery PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks
  RustDecoder Recovery.FinalInstance CompElliptic.Fields.Pasta

section KeySwitchValidity

variable {Stmt Wit HC Hd : Type} {header : Stmt → HC → Hd} (slackBits : ℕ)
  (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitchValidity) (fq2 : Block → Fp64.Fq2)
  (Why : Type)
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

/-- **One attempt at the key switch validity: the observer's result is within
`183 / 10 ^ 6 + 1 / 2 ^ 149 + 1 / 2 ^ 149` of the simulated game.** `Release.simulation` at
`keySwitchValidity_profile_rom_finite_security` and `keySwitchValidity_profile_exhaustion_prob_le`
with one attempt, as `joinSplit2_release_finite_security` is at its key. The simulator uses only
the statement and the public parameters of the model. `183 / 10 ^ 6` bounds the paths on which the
designed prover publishes no proof, where `actual` may do anything; it is paid once.

The hypotheses on the circuit, the encodings and the queries are those of the profile theorem,
and the facts on the compiled circuit are proved for no circuit of Hinoki. **`agree` is a
premise**: it compares `actual` with the marked real game of the model on the paths that publish
a proof, and no theorem proves it for a Rust prover. There is no trace capture of this key, and
no statement of `TraceRefinement` is made at it. -/
theorem keySwitchValidity_release_finite_security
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
      (keySwitchValidityProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w 1 pre (mark post))) :
    EventClose actual
      (keySwitchValidityProfileSimGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        x 1 pre post)
      (183 / 10 ^ 6 + 1 / 2 ^ 149 + 1 / 2 ^ 149) := by
  let real {β : Type} (k : Option Blake2sPlainProof₃ → Aux → Blake2sComp β) :=
    keySwitchValidityProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w 1 pre k
  have hm :
      (real (mark post)).map (Option.map Prod.snd) = real post ∧
      (real (mark post)).map (Option.map Prod.fst) =
        real (fun o _ => MultiOracleComp.pure o.isSome) := by
    unfold real keySwitchValidityProfileRealGame keySwitchValidityPallasRealGame
      keySwitchValidityRealGame keyPlainRealGame fsPlainSeededGame seededGame
    apply mark_marginals (post := post)
  refine simulation (run := real (mark post)) ?_ ?_ agree
  · rw [hm.1]
    exact keySwitchValidity_profile_rom_finite_security
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
      hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw (c := 1) (by decide) hpre hpost hQ₁ hQ₃
  · rw [hm.2]
    simpa only [pow_one] using keySwitchValidity_profile_exhaustion_prob_le
      slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
      hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw (c := 1) (by decide) hpre hQ₁

end KeySwitchValidity

end PQZcash.Hinoki.ZK.Release
