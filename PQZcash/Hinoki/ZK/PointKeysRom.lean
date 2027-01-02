module

public import PQZcash.Hinoki.ZK.KeyRomFirstUpper
public import PQZcash.Hinoki.ZK.PointKeys

@[expose] public section

/-!
# Zero knowledge at the key switch authorization, with the layers checked at one point

`PointKeys.lean` states the interactive layer at the two keys with one Pallas product, for the
profile with the flag `Profile.pointwise`, whose step list is the whole variant of
`zakura-core/common` pull request 1474 there. This file states the hashed layer at the key
switch authorization, in the order of `KeyRomFirstUpper.lean`: the message before the search
and the round challenge of the Pallas gate read from 16 bytes.

Every statement of the hashed layer that it uses is stated for every profile. Only the
numerals are new: the samples of the step list, the sites and the bits of the searches.

## Results

* `keySwitchKey_atPoint_nRounds`, `keySwitchKey_atPoint_upper_nRounds`: the step list has `558`
  samples at `rustCnt` and `547` at `upperCnt`, `56` fewer than without the flag.
* `keySwitchKeyPointUpperSites`, `keySwitchKeyPointUpperSites_sized`: the sites, with `286`
  searches of the compact proof (`keySwitchKeyPointCompactBits`) and `34` of the circuit
  transcript.
* `keySwitchKey_atPoint_firstUpper_profile_rom_chk_finite_security`: the real and the
  simulated game are within `1 / 2 ^ 152`, the number of
  `keySwitchKey_firstUpper_profile_rom_chk_finite_security`. It is
  `keySwitch_firstUpper_pallas_rom_numeric_successOnly_chk_finite_security` at the profile
  with the flag.

## The numbers and the Rust

The numbers were printed by probes in a scratch copy of the pull request at `3d36b750e`, on
one honest proof of the test `proves_each_vector` of the key switch authorization, and at its
base `82058d492` for comparison (`notes/what-if.md` has the commands). The probes are print
statements; no source of the protocol was changed, and the example that records a trace is
not in the pull request.

* Measured: `3665` committed words for `2941` witness words; `513` mask words of the product
  trees; the pad addresses and the `31` Pallas pad words of the base.
* Measured: `286` searches of the compact proof and `34` of the circuit transcript before the
  opening, and `18` of the opening. In their order, the kinds and the bits of the `320` are
  those of `keySwitchKeyPointUpperSites`, and so are the numbers of samples of 16 bytes
  between two searches. This was compared by a script on that one proof; no theorem states it.
* Measured: the product trees have `56` fewer samples of 16 bytes than at the base, and the
  sites of the model differ from those without the flag by the same events.
* Evaluated in Lean: `558` and `547`. The Rust draws samples that the step list does not have
  (two before the first search, two after the last, one of 32 bytes before each search of the
  circuit transcript), as at the base, so the probe has no count to set beside them.

## What is not claimed

* Everything that `KeyRomFirstUpper.lean` lists. The prover is the designed one; the framers,
  the serializers and the headers are parameters; the facts on the compiled circuit are
  assumed.
* **That the published and hashed evaluations are the pair of the Rust, as a theorem about
  bytes.** The record of the two evaluations is the pair `(u, v)` divided by the weight
  `l_M(ρ)` of the last node at the point `ρ`, and the Rust sends and absorbs `(u, v)`. The
  rounds of the step list send the weight times the record (`Decoder.sendMap`,
  `RecoveryRom.lean`): the round after the point is sent with its two values multiplied by the
  weight at the point of the verifier's coins, in the real and in the simulated game alike.
  The published messages are `ser` of those round messages (`blake2sStageView`) and the
  transcript hashes what the framers read of them, so both hold the weight times the record
  (`Decoder.shown_evals`, `PointEvalsRounds.lean`, for a decoder that reads the point from at
  least one challenge, as `upperCnt` does). That this is the pair of the Rust is by reading
  `finish` of `pcs/gkr/transcript_masks.rs` against `Interpolated.weight_mul_normal_add`; `ser`
  and the framers are parameters, and no capture with the flag has these values compared.
  Before this change the model published and hashed the record itself.
* That the sites are the order of the Rust with the flag, as a theorem: `LayoutReplay.lean`
  has no capture with the change.
* Completeness, the release and the publication statements: none is stated with the flag.
* SaplingRecovery and the five keys with several Pallas products.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb LeafRank FinalInstance CompElliptic.Fields.Pasta
open scoped ENNReal

/-! ## The numerals -/

/-- With the flag the step list of the key switch authorization has `558` samples, for the
numbers of samples `rustCnt`: the `614` without the flag, less the 15 sacrifice challenges and
42 of the 60 batch weights, and one more for the point. -/
theorem keySwitchKey_atPoint_nRounds (slackBits : ℕ) :
    nRounds (kind (Profile.keySwitchKey slackBits).atPoint) rustCnt
        (schedule (Profile.keySwitchKey slackBits).atPoint) = 558 := by
  have h : nRounds (kind (Profile.keySwitchKey 0).atPoint) rustCnt
      (schedule (Profile.keySwitchKey 0).atPoint) = 558 := by
    decide +kernel
  exact (nRounds_slackBits (Profile.keySwitchKey 0).atPoint slackBits).trans h

/-- With the flag the step list of the key switch authorization has `547` samples with the
round challenge of the gate read from 16 bytes: `558` less its `11` rounds of the gate. -/
theorem keySwitchKey_atPoint_upper_nRounds (slackBits : ℕ) :
    nRounds (kind (Profile.keySwitchKey slackBits).atPoint) upperCnt
      (schedule (Profile.keySwitchKey slackBits).atPoint) = 547 := by
  have h := nRounds_upperCnt_schedule (Profile.keySwitchKey slackBits).atPoint
  rw [keySwitchKey_atPoint_nRounds] at h
  have hg : (Profile.keySwitchKey slackBits).atPoint.gateRounds = 11 := rfl
  omega

/-- The bits of the `286` searches of the compact proof of the key switch authorization with
the flag: 280 of 2 bits, and one each of 4, 5, 6, 6, 7 and 9 bits. The search of 7 bits is
that of the point, and the second of 6 bits that of the 18 batch weights, which had 8 bits for
60 weights. -/
def keySwitchKeyPointCompactBits : List ℕ := List.replicate 280 2 ++ [4, 5, 6, 6, 7, 9]

/-- With the flag the key switch authorization has `286` searches of the compact proof. -/
theorem keySwitchKeyPointCompactBits_length : keySwitchKeyPointCompactBits.length = 286 := by
  simp only [keySwitchKeyPointCompactBits, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]

/-- The sites of the step list of the key switch authorization with the flag, with the round
challenge of the Pallas gate read from 16 bytes. -/
def keySwitchKeyPointUpperSites : StepSites :=
  StepSites.ofProfileUpper (Profile.keySwitchKey 0).atPoint

/-- **The sizes of the sites `keySwitchKeyPointUpperSites`**: every site is good, the blocks of
streams are the `547` samples of the step list at `upperCnt`, and the searches are `286` of the
compact proof with the bits `keySwitchKeyPointCompactBits` and `34` of the circuit
transcript. -/
theorem keySwitchKeyPointUpperSites_sized (slackBits : ℕ) :
    keySwitchKeyPointUpperSites.Sized
      (nRounds (kind (Profile.keySwitchKey slackBits).atPoint) upperCnt
        (schedule (Profile.keySwitchKey slackBits).atPoint))
      keySwitchKeyPointCompactBits 34 where
  good := by
    have h : keySwitchKeyPointUpperSites.all.all Site.good = true := by decide +kernel
    exact fun s hs => List.all_eq_true.mp h s hs
  rounds := (StepSites.ofProfileUpper_samples _).trans
    ((keySwitchKey_atPoint_upper_nRounds 0).trans
      (keySwitchKey_atPoint_upper_nRounds slackBits).symm)
  searches := by decide +kernel

/-- With the flag the committed words of the key switch authorization fit its opening of 53
occupied blocks: there are `3665`, at most `3712`. -/
theorem keySwitchKey_atPoint_words_le (slackBits : ℕ) :
    dataWords (Profile.keySwitchKey slackBits).atPoint 2941 ≤ 3712 :=
  (le_of_eq (keySwitchKey_atPoint_dataWords slackBits)).trans (by norm_num)

/-! ## The games and the statement -/

section KeySwitchKeyPoint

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
    List (Event (Profile.keySwitchKey slackBits).atPoint PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (f₁ f₂ f₃ : Framer)

variable [chk : PublicCheck keySwitchS] in
/-- **The real game at the profile of the key switch authorization with the layers checked at
one point**, with the message before the search and the short round challenge.
`keySwitchFirstUpperPallasRealGameChk` at the profile `(Profile.keySwitchKey slackBits).atPoint`,
the pad addresses `keySwitchKeyAddresses`, `2941` witness words of `2 ^ 7` bits and the sites
`keySwitchKeyPointUpperSites`. The limbs, the gate, the circuit, the bits of the witness, the
headers, the serializers and the framers stay parameters. -/
noncomputable def keySwitchKeyPointFirstUpperProfileRealGameChk (Satisfies : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keySwitchFirstUpperPallasRealGameChk (Fp := PallasBaseField)
    (p := (Profile.keySwitchKey slackBits).atPoint) R₀ fq2 Why keySwitchKeyAddresses 2941 7
    coord basis dual rho g 16 data pallasCanon 20 13 slots limbs gate circuit gateWeight
    bindWeight paths₁ paths₂ ser serO keySwitchKeyPointUpperSites stmt head hdr hdrO₁ hdrO₂ f₁
    f₂ f₃ Satisfies (keySwitchKey_atPoint_words_le slackBits) x w c pre post

variable [chk : PublicCheck keySwitchS] in
/-- **The simulated game at the profile of the key switch authorization with the layers
checked at one point.** `keySwitchFirstUpperPallasSimGameChk` at the parameters of
`keySwitchKeyPointFirstUpperProfileRealGameChk`. Neither a witness nor the relation is an
argument. -/
noncomputable def keySwitchKeyPointFirstUpperProfileSimGameChk (x : Stmt) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keySwitchFirstUpperPallasSimGameChk (Wit := Wit) (Fp := PallasBaseField)
    (p := (Profile.keySwitchKey slackBits).atPoint) R₀ fq2 Why keySwitchKeyAddresses 2941 7
    coord basis dual rho g 16 data pallasCanon 20 13 slots limbs gate circuit gateWeight
    bindWeight paths₁ paths₂ ser serO keySwitchKeyPointUpperSites stmt head hdr hdrO₁ hdrO₂ f₁
    f₂ f₃ (keySwitchKey_atPoint_words_le slackBits) x c pre post

variable [chk : PublicCheck keySwitchS] in
/-- **Zero knowledge of the designed prover at the profile of the key switch authorization,
with the layers of the product trees checked at one point: the real and the simulated game are
within `1 / 2 ^ 152`**, for at most `2 ^ 10` attempts and `2 ^ 64` queries to each oracle
before and after the proof. The message is absorbed before the search and the round challenge
of the Pallas gate is read from 16 bytes.

It is the statement of `keySwitchKey_firstUpper_profile_rom_chk_finite_security` at the profile
with the flag, whose step list is the whole variant of `zakura-core/common` pull request 1474
at this key (`keySwitchKey_atPoint_scheduleWith`), with the sites
`keySwitchKeyPointUpperSites`. The number is the same. The step list has `547` samples where
that statement has `603`, so `hn` asks `R₀.nh + 547 ≤ 2 ^ 16`. The other hypotheses are the
same, with the same facts on the compiled circuit, assumed and proved for no circuit of
Hinoki.

A reader may conclude only success-only zero knowledge of the designed prover, with the check
of a `PublicCheck`, at the cap of `2 ^ 16` on a search of the compact proof.

Not claimed: what `keySwitchKey_firstUpper_profile_rom_chk_finite_security` does not claim;
that the proof is the bytes of the Rust. The games publish and hash the two evaluations at
the point as the weight of the last node times their record (`Decoder.sendMap`), which is the
pair `(u, v)` that the Rust sends, by reading and by no theorem about bytes (module
docstring); that the sites are the order of the Rust with the change; completeness, the
release and the publication statements, none of which is stated with the flag. -/
theorem keySwitchKey_atPoint_firstUpper_profile_rom_chk_finite_security
    {Satisfies : Stmt → Wit → Prop} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (D : DualBasis 128 coord basis dual rho)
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
    (hn : R₀.nh + 547 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keySwitchKeyPointFirstUpperProfileRealGameChk slackBits R₀ fq2 Why coord basis dual rho g
        data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr
        hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w c pre post)
      (keySwitchKeyPointFirstUpperProfileSimGameChk (Wit := Wit) slackBits R₀ fq2 Why coord basis
        dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO
        stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x c pre post)
      (1 / 2 ^ 152) := by
  have hread' : ∀ cx, (circuit cx).Below keySwitchKeyAddresses.firstBit := by
    rw [keySwitchKeyAddresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.keySwitchKey slackBits).atPoint) upperCnt
      (schedule (Profile.keySwitchKey slackBits).atPoint) ≤ 2 ^ 16 := by
    rw [keySwitchKey_atPoint_upper_nRounds]
    exact hn
  exact keySwitch_firstUpper_pallas_rom_numeric_successOnly_chk_finite_security
    (Fp := PallasBaseField) (p := (Profile.keySwitchKey slackBits).atPoint) R₀ fq2 Why
    keySwitchKeyAddresses 2941 7 coord basis dual rho g 16 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO keySwitchKeyPointUpperSites
    stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ (keySwitchKey_atPoint_words_le slackBits)
    (keySwitchKey_atPoint_keyNumbers slackBits) D (show 2 ^ 7 ≤ 128 by norm_num)
    (show 7 ≤ 20 by norm_num) keySwitchKey_end_le (by decide +kernel) hslot hpos hwidth hlen
    hlimb hshape hread' hcirc hrel hall₀ hser hserO (keySwitchKeyPointUpperSites_sized slackBits)
    ((le_of_eq keySwitchKeyPointCompactBits_length).trans (by norm_num)) (le_refl 34) hn' hstmt
    hhead hhdr hhdrO₁ hhdrO₂ hw hc hpre hpost hQ₁ hQ₃

end KeySwitchKeyPoint

end Recovery

end PQZcash.Hinoki.ZK
