module

public import PQZcash.Hinoki.ZK.KeyOpeningSwitchDegree
public import PQZcash.Hinoki.ZK.KeyProfilesRom

@[expose] public section

/-!
# The retry policy at the key switch authorization: the prover at pad addresses and the profile

`KeyOpeningSwitchDegree.lean` bounds how often the hashed prover publishes no proof at the key
switch, with no hypothesis on the positions and a weak constant. This file restates those
bounds for the prover built at pad addresses, where the hypothesis `TF` is proved, and at the
fixed profile `Profile.keySwitchKey` of the key switch authorization, and it has the attempt of
the simulator and the artificial instance. So this key has the statements of completeness that
the four other production keys have in `KeyProfilesRom.lean`: the exhaustion bound at the
profile, a view of the simulator for some randomness, and an instance at which the hypotheses
hold together. It is completeness of the retry policy of the designed prover, statement 2 of
three. It is not hiding and not a statement about the Rust. Every statement here holds for
every head `head`, so in both orders of the transcript, except the artificial instance, which
takes `head = []` ("Both orders of the transcript", `KeyOpeningRom.lean`).

**The key switch is at the fixed placement.** Every statement here is at the opening
`Geometry.keySwitch` of `KeyOpening.lean`: the pad region of `3072` words at blocks `0..23`,
53 final words (24 reserve blocks and 29 payload blocks), 54 and 32 queries,
and the bits `keySwitchBits` (`policyBits_keySwitch`). The sizes of the step list and the
searches are those measured at `8fd5d966` (`notes/key-profiles-tz.md`).

**No hypothesis on the positions, and a weak constant.** One attempt is bounded by
`2601 / 10 ^ 4`, of which `13 / 50` is the proved bound on the positions
(`Prune.keySwitch_coinFreeBadPruned_degree_prob_le`, the degree count at `d = 14`). The
positions were measured to fail at a rate of about `1.9 / 10 ^ 6` at the full-message geometry
of 64 final words (`notes/keyswitch-completeness.md`); that rate is in no theorem. The sharp
form, `51 / 10 ^ 6` per attempt, is conditional on `Prune.CoinFreeIndepPruned`. The other
hypotheses stay: the facts on the compiled circuit are assumed in the forms with a circuit.

## Results

* `keySwitch_pallas_rom_exhaustion_degree_prob_le`,
  `keySwitch_pallas_rom_exhaustion_indep_prob_le`: the prover built at pad addresses, any
  profile; the second is CONDITIONAL.
* `keySwitchKey_profile_exhaustion_prob_le`: at the profile of the key,
  `(2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152`.
* `keySwitchKey_profile_exhaustion_cap_prob_le`: at most `1 / 2 ^ 128` for `66 ≤ c ≤ 2 ^ 10`
  attempts.
* `keySwitchSimView`, `keySwitch_sim_attempt_fail_degree_prob_le`, `keySwitch_sim_view_exists`,
  `keySwitchKey_profile_sim_view_exists`: one attempt of the simulator returns no view with
  probability at most `2601 / 10 ^ 4`, so it returns one for some randomness.
* `keySwitchKey_instance_exhaustion_prob_le`, `exists_keySwitchKey_profile_instance_complete`:
  the hypotheses of the zero-knowledge statement and of the completeness statement hold
  together at the profile, for an empty circuit.

## What is not covered

The facts on the compiled circuit are hypotheses, proved for no circuit of Hinoki, as in
`keySwitchKey_profile_rom_finite_security`; the instance has an empty circuit and is a
consistency check. The caps on the attempts and on the searches are of the model. There is no
form for every order of the pad words or for the order of the Rust (`KeyProfilesOrder.lean`
has them for the keys with batched products; this key has one product).
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  FinalInstance CompElliptic.Fields.Pasta GoodProb Prune PositionsLoop
open scoped ENNReal

/-! ## The prover built at pad addresses -/

section Pallas

variable {Fp : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] {Stmt Wit HC Hd : Type}
  {p : Profile} {m : ℕ} {header : Stmt → HC → Hd}

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitch) (fq2 : Block → Fp64.Fq2)
  (Why : Type)

variable (Ad : PadAddresses) (words packingLog : ℕ) (coord : F128 → Fin p.lanes → F128)
  (basis dual : Fin p.lanes → F128) (rho : F128) (g : F128ˣ) (active : ℕ)
  (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (limbBits digits slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    (Fin p.eqLog → Fp) → Gate Fp)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128) →
    List (Event p Fp Fp64.Fq2) → ℕ → F128)

local notation "𝒮" =>
  (PadAddresses.pallasSource Ad words packingLog basis g fq2Quadratic active data C limbBits
    digits slots limbs gate circuit gateWeight bindWeight :
      Source p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128))

local notation "𝒫" =>
  (PadAddresses.pallasCompiled Ad words packingLog coord basis dual rho g fq2Quadratic active
    data C limbBits digits slots limbs gate circuit gateWeight bindWeight :
      Compiled p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128))

variable
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128) (Chunk (sorts Fp Fp64.Fq2)) F128 →
    List UInt8)
  {Aux γ : Type} (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- **Completeness of the retry policy of the hashed prover at the key switch, from facts on
the compiled circuit, with no hypothesis on the positions.**
`keySwitch_rom_exhaustion_degree_prob_le` for the prover built at pad addresses, with its
hypothesis `TF` proved (`pallas_tableFacts_of_data`): in the real game
`keySwitchPallasRealGame` the hashed prover with `c ≤ 2 ^ 10` attempts gives the observer no
proof with probability at most `(2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152`.

**No hypothesis on the positions, and a weak constant**: `13 / 50` of the `2601 / 10 ^ 4` is
the proved bound on the positions, and their rate measured at the full-message geometry is about
`1.9 / 10 ^ 6`.

This is statement 2 of three, completeness of the retry policy of the designed prover with the
caps of the model, for the pruned check and the reject of a zero coin. It is not hiding. The
hypotheses on the key and on the circuit are those of `pallas_tableFacts_of_data`; the facts on
the compiled circuit `hshape`, `hread`, `hcirc`, `hrel` are proved for no circuit of Hinoki.
**The profile `p` is a parameter.** `hT`, `hsp`, `hsf`, `hcbits` and the base field (`hK`,
`hlo`, `hhi`) are hypotheses as in `keySwitch_rom_exhaustion_degree_prob_le`. -/
theorem keySwitch_pallas_rom_exhaustion_degree_prob_le
    {Satisfies : Stmt → Wit → Prop} (hwords : dataWords p words ≤ 3712)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 300) (hnc : nc ≤ 34) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchPallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
      limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
      head hdr hdrO₁ hdrO₂ frame Satisfies hwords x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152 :=
  keySwitch_rom_exhaustion_degree_prob_le (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁ paths₂ ser serO 𝒮 hwords _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw q hK hlo
      hhi hc hpre hQ₁

/-- **CONDITIONAL. Completeness of the retry policy of the hashed prover at the key switch,
from facts on the compiled circuit, under `CoinFreeIndepPruned`.**
`keySwitch_rom_exhaustion_indep_prob_le` for the prover built at pad addresses: the bound is
`(51 / 10 ^ 6) ^ c + 1 / 2 ^ 152`. `hindep` is a hypothesis and is not proved at any size; the
evidence for it at the key switch is a measurement (`notes/keyswitch-completeness.md`). If
`hindep` is false this theorem says nothing. The other hypotheses are those of
`keySwitch_pallas_rom_exhaustion_degree_prob_le`, which is the statement without `hindep`. -/
theorem keySwitch_pallas_rom_exhaustion_indep_prob_le
    {Satisfies : Stmt → Wit → Prop} (hwords : dataWords p words ≤ 3712)
    (N : KeyNumbers Ad p active limbBits digits)
    (D : DualBasis 128 coord basis dual rho) (hpk : 2 ^ packingLog ≤ p.lanes)
    (hpacking : packingLog ≤ p.logBits) (hend : Ad.endBit ≤ words * 2 ^ packingLog)
    (hm : m ≤ 2 ^ 256) (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + digits ≤ p.columns)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ limbBits)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ limbBits - 1) ^ 2 < 2 ^ p.columnBits)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hshape : ∀ cx, (circuit cx).WellFormed p.productLog)
    (hread : ∀ cx, (circuit cx).Below Ad.firstBit)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ p.logBits) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin p.eqLog → Fp,
        gateSum p.groups p.gateRounds
            ((gate cx e).table slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal limbBits (data cx.stmt w) (limbs cx) s : Fp))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 300) (hnc : nc ≤ 34) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256)
    (hindep : CoinFreeIndepPruned Novel.beta128 keySwitchS (2 ^ 13) (2 ^ 13) 5)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchPallasRealGame R₀ fq2 Why Ad words packingLog coord basis dual rho g active data C
      limbBits digits slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
      head hdr hdrO₁ hdrO₂ frame Satisfies hwords x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (51 / 10 ^ 6) ^ c + 1 / 2 ^ 152 :=
  keySwitch_rom_exhaustion_indep_prob_le (P := 𝒫) fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁ paths₂ ser serO 𝒮 hwords _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw q hK hlo
      hhi hindep hc hpre hQ₁

end Pallas

/-! ## The attempt of the simulator at the key switch -/

section KeySwitchSim

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (fq2 : Block → Fq2) (Why : Type) (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))
  (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitch)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128)}
  (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)

/-- **One attempt of the simulator at the key switch**: `keySimView` at the parameters of
`keySwitchSimGame`. -/
noncomputable def keySwitchSimView (hwords : dataWords p P.witnessWords ≤ 3712) (x : Stmt) :=
  keySimView R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le keySwitch_queries₁_le Why
    (keySwitchLayout p P.witnessWords hwords) keySwitchPiv ser serO T 128 keySwitchBits stmt head
    hdr hdrO₁ hdrO₂ frame x

/-- **One attempt of the simulator at the key switch returns no view with probability at most
`2601 / 10 ^ 4`, with no hypothesis on the positions.** The probability is over the uniform
randomness of the simulator. `2601 / 10 ^ 4` is the proved bound `13 / 50` on the positions
(`Prune.keySwitch_coinFreeBadPruned_degree_prob_le`) and less than `10 ^ -29` for the other
terms of an attempt and for the searches at their caps. The statement mentions no witness, no
relation and no fact on a circuit: the simulator reads the statement and its own randomness.

Conditional on `hT`, the sizes of the sites of the step list, with at most `300` searches of the
compact proof of at most 9 bits each and at most `34` of the circuit transcript; on `hsp`,
`hsf`, at most `2 ^ 16` sacrifices of each kind; and on the base field. This is completeness of
an attempt of the simulator, not hiding. The constant is weak, as in
`keySwitch_attempt_fail_degree_prob_le`. -/
theorem keySwitch_sim_attempt_fail_degree_prob_le
    (hwords : dataWords p P.witnessWords ≤ 3712) {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 300) (hnc : nc ≤ 34) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16) (x : Stmt)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    ((uniform _).map
      (keySwitchSimView fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ ser serO hwords
        x)).toOuterMeasure {none} ≤
      2601 / 10 ^ 4 := by
  have hatt := keySwitch_attempt_fail_degree_prob_le (P := P) R₀.withPoints fq2 Why
    (keySwitchLayout p P.witnessWords hwords) x (withPoints_hz R₀ x) q hK hlo hhi
  have hsim := key_sim_attempt_fail_prob_le R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le
    keySwitch_queries₁_le Why (keySwitchLayout p P.witnessWords hwords) keySwitchPiv ser serO T
    128 keySwitchBits stmt head hdr hdrO₁ hdrO₂ frame x keySwitch_openSized hT hcbits (fun i =>
    (keySwitchBits_le i).trans (by norm_num)) hatt
  refine (hsim.trans ?_).trans keySwitch_degree_round_le
  rw [add_assoc]
  refine add_le_add le_rfl (attempt_tail_le (keySwitchAttemptRest_le hsp hsf)
    (hcb.trans (by norm_num)) (by
      have h4 : Geometry.keySwitch.lanes₀ = 4 := rfl
      have h3 : Geometry.keySwitch.lanes₁ = 3 := rfl
      omega))

/-- **The simulator at the key switch returns a view for some randomness**, under the
hypotheses of `keySwitch_sim_attempt_fail_degree_prob_le`: an attempt fails with probability at
most `2601 / 10 ^ 4`, which is below `1`. -/
theorem keySwitch_sim_view_exists
    (hwords : dataWords p P.witnessWords ≤ 3712) {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 300) (hnc : nc ≤ 34) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16) (x : Stmt)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    ∃ ρ, keySwitchSimView fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ ser serO hwords x ρ ≠ none :=
  exists_ne_none_of_prob_lt_one _
    ((keySwitch_sim_attempt_fail_degree_prob_le fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ ser
      serO hwords hT hcb hnc hcbits hsp hsf x q hK hlo hhi).trans_lt
      (by
        refine ENNReal.div_lt_of_lt_mul' ?_
        norm_num))

end KeySwitchSim

/-! ## At the profile of the key switch authorization -/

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

/-- **Completeness of the retry policy at the profile of the key switch authorization: the
hashed prover with `c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152`**, with no hypothesis on the positions.

Statement 2 of three, for the designed prover with the caps of the model, the pruned check and
the reject of a zero coin; it is not hiding. It is
`keySwitch_pallas_rom_exhaustion_degree_prob_le` with the profile, `KeyNumbers`, the sizes of
the step sites, the bits of the searches, the sacrifices and the Pallas base field proved. The
hypotheses are those of `keySwitchKey_profile_rom_finite_security` without the observer after
the proof: **the facts on the compiled circuit are assumed and proved for no circuit of
Hinoki**.

**No hypothesis on the positions, and a weak constant.** `13 / 50` of the `2601 / 10 ^ 4` per
attempt is the proved bound on the opened positions
(`Prune.keySwitch_coinFreeBadPruned_degree_prob_le`), a degree count at `d = 14` that uses of
the basis only its linear independence. The positions were measured
to fail at a rate of about `1.9 / 10 ^ 6` at the full-message geometry
(`notes/keyswitch-completeness.md`); that rate is in no theorem. The sharp form is
`keySwitch_pallas_rom_exhaustion_indep_prob_le` and is conditional.

**The cap of `2 ^ 16` on a search of the compact proof is of the model alone at this key**, as
in `keySwitchKey_profile_rom_finite_security`. The bound counts the cap as a failed attempt and
is for the modelled prover. -/
theorem keySwitchKey_profile_exhaustion_prob_le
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
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchKeyProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w c pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤
      (2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152 := by
  have hread' : ∀ cx, (circuit cx).Below keySwitchKeyAddresses.firstBit := by
    rw [keySwitchKeyAddresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.keySwitchKey slackBits)) rustCnt
      (schedule (Profile.keySwitchKey slackBits)) ≤ 2 ^ 16 := by
    rw [keySwitchKey_nRounds]
    exact hn
  have hsp : pallasStopCount (Profile.keySwitchKey slackBits) ≤ 2 ^ 16 := by
    rw [(keySwitchKey_stopCounts slackBits).1]
    norm_num
  have hsf : f128StopCount (Profile.keySwitchKey slackBits) ≤ 2 ^ 16 := by
    rw [(keySwitchKey_stopCounts slackBits).2]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact keySwitch_pallas_rom_exhaustion_degree_prob_le
    (Fp := PallasBaseField) (p := Profile.keySwitchKey slackBits) R₀ fq2 Why
    keySwitchKeyAddresses 2941 7 coord basis dual rho g 16 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO keySwitchKeySites stmt head hdr
    hdrO₁ hdrO₂ frame (keySwitchKey_words_le slackBits) (keySwitchKey_keyNumbers slackBits) D
    (show 2 ^ 7 ≤ 128 by norm_num) (show 7 ≤ 20 by norm_num) keySwitchKey_end_le
    (by decide +kernel) hslot hpos hwidth hlen hlimb hshape hread' hcirc hrel hall₀ hser hserO
    (keySwitchKeySites_sized slackBits) (le_of_eq keySwitchKeyCompactBits_length) le_rfl
    keySwitchKeyCompactBits_le
    hn' hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw PALLAS_BASE_CARD (ZMod.card _)
    (by decide +kernel) (by decide +kernel) hc hpre hQ₁

/-- **At the profile of the key switch authorization the hashed prover with `66 ≤ c ≤ 2 ^ 10`
attempts gives the observer no proof with probability at most `1 / 2 ^ 128`**, with no
hypothesis on the positions. It is `keySwitchKey_profile_exhaustion_prob_le` and
`(2601 / 10 ^ 4) ^ 66 + 1 / 2 ^ 152 ≤ 1 / 2 ^ 128`.

So this key has a statement of completeness of the retry policy at its profile, as the four
other production keys have, with a weak constant: `66` attempts are what the bound on the
positions at `d = 14` needs, and their rate measured at the full-message geometry, about
`1.9 / 10 ^ 6`, would need `7`.
The hypotheses are those of `keySwitchKey_profile_exhaustion_prob_le`; the facts on the
compiled circuit are assumed. -/
theorem keySwitchKey_profile_exhaustion_cap_prob_le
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
    {c : ℕ} (hc₀ : 66 ≤ c) (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchKeyProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w c pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤
      1 / 2 ^ 128 :=
  (keySwitchKey_profile_exhaustion_prob_le slackBits R₀ fq2 Why coord basis dual rho g data slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
    D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn hstmt hhead hhdr
    hhdrO₁ hhdrO₂ hframe hw hc hpre hQ₁).trans
    ((add_le_add (pow_le_pow_right_of_le_one' (ENNReal.div_le_of_le_mul (by norm_num)) hc₀)
      le_rfl).trans keySwitch_degree_cap_le)


/-- **The simulator at the profile of the key switch authorization returns a view for some
randomness.** `keySwitchSimView` is one attempt of the simulator, a function of the statement
and of its own randomness that reads no witness; the simulated game
`keySwitchKeyProfileSimGame` runs it at most `c` times (`keyPlainSimGame_eq_run`). It is
`keySwitch_sim_view_exists` with the profile, the sizes of the step sites, the bits of the
searches, the sacrifices and the Pallas base field proved, so it has no hypothesis: an attempt
fails with probability at most `2601 / 10 ^ 4`. The limbs, the gate and the circuit are
parameters and nothing is assumed of them. -/
theorem keySwitchKey_profile_sim_view_exists (x : Stmt) :
    ∃ ρ, keySwitchSimView (Fp := PallasBaseField) (p := Profile.keySwitchKey slackBits)
      (P := PadAddresses.pallasCompiled keySwitchKeyAddresses 2941 7 coord basis dual rho g
        fq2Quadratic 16 data pallasCanon 20 13 slots limbs gate circuit gateWeight
        bindWeight)
      fq2 Why keySwitchKeySites stmt head hdr hdrO₁ hdrO₂ frame R₀ ser serO
      (keySwitchKey_words_le slackBits) x ρ ≠ none := by
  have hsp : pallasStopCount (Profile.keySwitchKey slackBits) ≤ 2 ^ 16 := by
    rw [(keySwitchKey_stopCounts slackBits).1]
    norm_num
  have hsf : f128StopCount (Profile.keySwitchKey slackBits) ≤ 2 ^ 16 := by
    rw [(keySwitchKey_stopCounts slackBits).2]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact keySwitch_sim_view_exists fq2 Why keySwitchKeySites stmt head hdr hdrO₁ hdrO₂ frame R₀
    ser serO (keySwitchKey_words_le slackBits) (keySwitchKeySites_sized slackBits)
    (le_of_eq keySwitchKeyCompactBits_length) le_rfl
    keySwitchKeyCompactBits_le hsp hsf x PALLAS_BASE_CARD (ZMod.card _)
    (by decide +kernel) (by decide +kernel)

end KeySwitchKey

/-! ## The hypotheses hold together at the profile -/

section Instances

variable (slackBits : ℕ) (basis dual : Fin 128 → F128) (rho : F128) {Aux : Type}

/-- The real game of the artificial instance at the profile of the key switch authorization
publishes no proof with probability at most `(2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152`:
`keySwitchKey_profile_exhaustion_prob_le` with every hypothesis but the trace-dual basis proved.
The facts on the circuit hold because the circuit has no gate and the Pallas gate is zero. -/
theorem keySwitchKey_instance_exhaustion_prob_le
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {c : ℕ}
    (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchKeyInstanceReal slackBits basis dual rho c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152 :=
  keySwitchKey_profile_exhaustion_prob_le (Stmt := Unit) (Wit := Unit) slackBits
    (pointsReading (Stmt := Unit) Geometry.keySwitch) (fun _ => 0) Unit
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 (fun _ _ _ => false) 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ => []) [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (Satisfies := fun _ _ => True) D
    (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit], by simp [emptyCircuit],
      by simp [emptyCircuit]⟩)
    (fun _ _ _ _ _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (by
      intro cx w _ e
      simp [gateSum, Gate.table, Gate.linear])
    (pointsReading_hall Geometry.keySwitch) (by simp) (by simp)
    (show Geometry.keySwitch.pins + 614 ≤ 2 ^ 16 by decide)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (x := ()) (w := ()) trivial
    hc hpre hQ₁

end Instances

/-- **The hypotheses of the two statements at the profile of the key switch authorization hold
together.** There is a trace-dual basis for which, at the profile, the pad addresses and the
step sites of the key and for an empty circuit:

* the real game and the simulated game are within `1 / 2 ^ 152`, for every cap `c ≤ 2 ^ 10`
  and every observer that asks each oracle at most `2 ^ 64` times in each phase;
* the real game publishes no proof with probability at most
  `(2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152`.

A consistency check and nothing more: the statement and the witness are `Unit`, the circuit
constrains nothing, the Pallas gate is zero and there is no limb. The profile is the measured
one; the circuit is not the one of the key. The basis is that of `exists_dualBasis`. It is
`exists_keySwitchKey_profile_instance` (`KeyProfilesRom.lean`) with the second statement. -/
theorem exists_keySwitchKey_profile_instance_complete (slackBits : ℕ) :
    ∃ (basis dual : Fin 128 → F128) (rho : F128),
      DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho ∧
        (∀ {Aux γ : Type} {c : ℕ}, c ≤ 2 ^ 10 → ∀ {q₁ q₃ : Blake2sOracle → ℕ}
          {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ},
          pre.QueryBound q₁ → (∀ o aux, (post o aux).QueryBound q₃) → (∀ j, q₁ j ≤ 2 ^ 64) →
          (∀ j, q₃ j ≤ 2 ^ 64) →
          EventClose (keySwitchKeyInstanceReal slackBits basis dual rho c pre post)
            (keySwitchKeyInstanceSim slackBits basis dual rho c pre post) (1 / 2 ^ 152)) ∧
        (∀ {Aux : Type} {c : ℕ}, c ≤ 2 ^ 10 → ∀ {q₁ : Blake2sOracle → ℕ}
          {pre : Blake2sComp Aux}, pre.QueryBound q₁ → (∀ j, q₁ j ≤ 2 ^ 64) →
          (keySwitchKeyInstanceReal slackBits basis dual rho c pre
              fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
            (2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152) := by
  obtain ⟨basis, dual, rho, D, -⟩ := exists_dualBasis (B := F128) (n := 128) F128.card
  exact ⟨basis, dual, rho, D,
    fun hc _ _ _ _ hpre hpost hQ₁ hQ₃ =>
      keySwitchKey_instance_rom_finite_security slackBits basis dual rho D hc hpre hpost hQ₁ hQ₃,
    fun hc _ _ hpre hQ₁ =>
      keySwitchKey_instance_exhaustion_prob_le slackBits basis dual rho D hc hpre hQ₁⟩

end Recovery

end PQZcash.Hinoki.ZK
