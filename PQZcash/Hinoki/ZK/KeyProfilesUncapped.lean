module

public import PQZcash.Hinoki.ZK.KeyUncapped
public import PQZcash.Hinoki.ZK.KeyProfilesRom
public import PQZcash.Hinoki.ZK.KeyOpeningSwitchDegree

@[expose] public section

/-!
# SaplingRecovery and the key switch authorization without the caps of the model

At SaplingRecovery and the key switch authorization the relation has no selection, so the Rust
caps no search (`KeyUncapped.lean`, "The caps of the Rust and of the model"). The games of
`KeyProfilesRom.lean` cap the `370` (`300`) searches of the compact proof at `2 ^ 16` nonces,
and the `18` searches of the opening and the `43` (`34`) of the circuit transcript at
`2 ^ bits * 128`. This file states zero knowledge and completeness for the prover with wide
caps instead: every search of `b` bits stops only after `2 ^ b * 2 ^ 16` nonces, a cap that it
reaches with probability at most `2 ^ (-65536)`.

## Results

* SaplingRecovery. Zero knowledge, real against simulated:
  `saplingRecovery_uncapped_rom_finite_security`, `1 / 2 ^ 140`. No proof after `c` attempts:
  `saplingRecovery_uncapped_exhaustion_prob_le`, `(160 / 10 ^ 6) ^ c + 1 / 2 ^ 140`.
* The key switch authorization. Zero knowledge: `keySwitchKey_uncapped_rom_finite_security`,
  `1 / 2 ^ 144`. No proof after `c` attempts: `keySwitchKey_uncapped_exhaustion_prob_le`,
  `(2601 / 10 ^ 4) ^ c + 1 / 2 ^ 144`.

For `c ≤ 2 ^ 10` attempts and `2 ^ 64` queries to each oracle before and after the proof. The
hypotheses are those of the `_profile_` endpoints of the same key, word for word.

## The games

`saplingRecoveryUncappedRealGame` is `keyPlainRealGame` at the arguments of
`saplingRecoveryProfileRealGame` (`saplingRecoveryProfileRealGame_eq`) with three changed: the
sites `saplingRecoverySites.uncap 18` for `saplingRecoverySites`, the factor `2 ^ 16` for `128`
and the bits `uncapBits 18 recovery16Bits` for `recovery16Bits`. By `keyUncap_st₁` and its
siblings the schedules are then those of the profile with every cap `2 ^ b * 2 ^ 16`. The same
holds of the simulated game and of the key switch.

## Why the distance grew

The bound of the random-oracle step grows with the blocks that one attempt may read, and the wide
caps raise that count from about `2 ^ 27` to at most `2 ^ 36` at SaplingRecovery, and from about
`2 ^ 25` to about `2 ^ 33` at the key switch. So `1 / 2 ^ 149` becomes `1 / 2 ^ 140`, and
`1 / 2 ^ 152` becomes `1 / 2 ^ 144`. At SaplingRecovery the stated `1 / 2 ^ 140` keeps the value
proved before the DKT26 schedule, when the wide caps gave about `2 ^ 37` blocks; it is not
tightened here. The term of the caps in one attempt,
`(18 + 370 + 43) / 2 ^ 65536` at SaplingRecovery, falls inside the rounding of the existing
per-attempt constants.

## What is not shown

* **The simulated game is that of the wide caps**, not `saplingRecoveryProfileSimGame`. So the
  statement is zero knowledge of the prover with wide caps, with its own simulator. The distance
  from the games of `KeyProfilesRom.lean` is in no theorem (`KeyUncapped.lean`).
* **Each search still has a cap**, `2 ^ b * 2 ^ 16` nonces, where the Rust's is `2 ^ 64`. The
  model and the Rust differ only when a search passes `2 ^ b * 2 ^ 16` nonces, at most
  `2 ^ (-65536)` per search; the Rust is in no theorem.
* The loops of the positions keep their caps `64` and `128`, and the three keys with a selection
  are not restated: their searches of the opening and of the circuit transcript are capped by
  the model alone too.
* Everything else that the `_profile_` endpoints assume or leave out: the facts on the compiled
  circuit, the basis `D`, the order of the sites, the random oracles.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  LeafRank
  FinalInstance CompElliptic.Fields.Pasta GoodProb Prune
open scoped ENNReal

/-- `b / 2 ^ (2 ^ 16) ≤ 1 / 10 ^ 30` for `b ≤ 2 ^ 10`: the searches of one attempt at their wide
caps. -/
theorem wide_search_term_le {b : ℕ} (hb : b ≤ 2 ^ 10) :
    (b : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (2 ^ 16 : ℕ))⁻¹ ≤ 1 / 10 ^ 30 := by
  have hp : ((2 : ℝ≥0∞) ^ (2 ^ 16 : ℕ))⁻¹ ≤ ((2 : ℝ≥0∞) ^ 128)⁻¹ :=
    ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num) (by norm_num))
  refine (by gcongr : (b : ℝ≥0∞) * _ ≤ b * ((2 : ℝ≥0∞) ^ 128)⁻¹).trans ?_
  have h := search_terms_le (a := 0) (Nat.zero_le _) hb
  rwa [Nat.cast_zero, zero_mul, zero_add] at h

/-- **An attempt of SaplingRecovery with wide caps reads at most `2 ^ 36` blocks**, for at most
`2 ^ 16 + 266` squeezes: `153354610` for the `370` searches of the compact proof, `41875931154`
for the `18` of the opening and `2885681195` for the `43` of the circuit transcript, three for
each squeeze and two more for each search of the circuit transcript. -/
theorem saplingRecovery_uncapBlocks_le (n : ℕ) (hn : n ≤ 2 ^ 16 + 266) :
    uncapBlocks saplingRecoveryCompactBits 43
      (2 * Geometry.saplingRecovery.lanes₀ + 2 * Geometry.saplingRecovery.lanes₁ + 4) (2 ^ 16)
      recovery16Bits n ≤ 2 ^ 36 := by
  have hcb : (saplingRecoveryCompactBits.map fun b => 1 + 2 ^ b * 2 ^ 16).sum = 153354610 := by
    decide +kernel
  have hbeep : ((List.range 18).map fun i => 1 + 2 ^ recovery16Bits i * 2 ^ 16).sum =
      41875931154 := by
    decide +kernel
  have h18 : 2 * Geometry.saplingRecovery.lanes₀ + 2 * Geometry.saplingRecovery.lanes₁ + 4 = 18 :=
    rfl
  rw [uncapBlocks, h18, hcb, hbeep]
  norm_num at hn ⊢
  omega

/-- **An attempt of the key switch authorization with wide caps reads at most `2 ^ 33` blocks**,
for at most `2 ^ 16 + 370` squeezes: `135004460` for the `300` searches of the compact proof,
`4496293906` for the `18` of the opening and `2281701410` for the `34` of the circuit transcript,
three for each squeeze and two more for each search of the circuit transcript. -/
theorem keySwitchKey_uncapBlocks_le (n : ℕ) (hn : n ≤ 2 ^ 16 + 370) :
    uncapBlocks keySwitchKeyCompactBits 34
      (2 * Geometry.keySwitch.lanes₀ + 2 * Geometry.keySwitch.lanes₁ + 4) (2 ^ 16)
      keySwitchBits n ≤ 2 ^ 33 := by
  have hcb : (keySwitchKeyCompactBits.map fun b => 1 + 2 ^ b * 2 ^ 16).sum = 135004460 := by
    decide +kernel
  have hbeep : ((List.range 18).map fun i => 1 + 2 ^ keySwitchBits i * 2 ^ 16).sum =
      4496293906 := by
    decide +kernel
  have h18 : 2 * Geometry.keySwitch.lanes₀ + 2 * Geometry.keySwitch.lanes₁ + 4 = 18 := rfl
  rw [uncapBlocks, h18, hcb, hbeep]
  norm_num at hn ⊢
  omega

/-! ## SaplingRecovery, at `2 ^ 16` words -/

section SaplingRecovery

variable {Stmt Wit HC Hd : Type} {header : Stmt → HC → Hd} (slackBits : ℕ)
  (R₀ : HeaderReading Stmt HC Hd header Geometry.saplingRecovery) (fq2 : Block → Fp64.Fq2)
  (Why : Type)
  (coord : F128 → Fin 128 → F128) (basis dual : Fin 128 → F128) (rho : F128) (g : F128ˣ)
  (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
    (Fin Geometry.saplingRecovery.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
    (Fin Geometry.saplingRecovery.pins → F128) →
    (Fin 16 → PallasBaseField) → Gate PallasBaseField)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
    (Fin Geometry.saplingRecovery.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
    (Fin Geometry.saplingRecovery.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
    (Fin Geometry.saplingRecovery.pins → F128) →
    List (Event (Profile.saplingRecovery slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.saplingRecovery.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

local notation "𝔄" =>
  (PadAddresses.pallas saplingRecoveryAddresses (Profile.saplingRecovery slackBits) 51037 7 basis
    fq2Quadratic 98 data pallasCanon 20 13 slots limbs gate :
      Pallas (Profile.saplingRecovery slackBits) 51037 Fp64.modulus _ PallasBaseField Fp64.Fq2 Stmt
        Wit (Hd × (Fin Geometry.saplingRecovery.pins → F128))
          (Fin Geometry.saplingRecovery.pins → F128))

local notation "𝒮" =>
  (PadAddresses.pallasSource saplingRecoveryAddresses 51037 7 basis g fq2Quadratic 98 data
    pallasCanon 20 13 slots limbs gate circuit gateWeight bindWeight :
      Source (Profile.saplingRecovery slackBits) PallasBaseField Fp64.Fq2 Stmt
        (Hd × (Fin Geometry.saplingRecovery.pins → F128))
        (Fin Geometry.saplingRecovery.pins → F128))

local notation "𝒫" =>
  (PadAddresses.pallasCompiled saplingRecoveryAddresses 51037 7 coord basis dual rho g
    fq2Quadratic 98 data pallasCanon 20 13 slots limbs gate circuit gateWeight bindWeight :
      Compiled (Profile.saplingRecovery slackBits) PallasBaseField Fp64.Fq2 Stmt
        (Hd × (Fin Geometry.saplingRecovery.pins → F128))
        (Fin Geometry.saplingRecovery.pins → F128))

local notation "𝔅" =>
  (Pallas.bridge 𝒫 𝔄 :
    Bridge (Profile.saplingRecovery slackBits) 51037 Fp64.modulus PallasBaseField Fp64.Fq2 Stmt
      Wit (Hd × (Fin Geometry.saplingRecovery.pins → F128))
        (Fin Geometry.saplingRecovery.pins → F128))

/-- **The real game of SaplingRecovery with wide caps.** `keyPlainRealGame` at the arguments of
`saplingRecoveryProfileRealGame` but three: the sites `saplingRecoverySites.uncap 18`, the factor
`2 ^ 16` of the caps and the bits `uncapBits 18 recovery16Bits`. Every search of `b` bits has the
cap `2 ^ b * 2 ^ 16` (`keyUncap_st₁`). -/
noncomputable def saplingRecoveryUncappedRealGame (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyPlainRealGame (P := 𝒫) R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le
    saplingRecovery_queries₁_le
    Why (saplingRecoveryLayout _ _ (saplingRecovery_dataBlocks slackBits)) saplingRecoveryPiv paths₁
    paths₂ ser serO 𝒮 (saplingRecoverySites.uncap 18) (2 ^ 16) (uncapBits 18 recovery16Bits) stmt
    head hdr hdrO₁ hdrO₂ frame (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies
    x w c pre post

/-- **The simulated game of SaplingRecovery with wide caps.** `keyPlainSimGame` at the arguments of
`saplingRecoveryUncappedRealGame`. Neither a witness nor the relation is an argument. -/
noncomputable def saplingRecoveryUncappedSimGame (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyPlainSimGame (P := 𝒫) R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le
    saplingRecovery_queries₁_le
    Why (saplingRecoveryLayout _ _ (saplingRecovery_dataBlocks slackBits)) saplingRecoveryPiv paths₁
    paths₂ ser serO (saplingRecoverySites.uncap 18) (2 ^ 16) (uncapBits 18 recovery16Bits) stmt head
    hdr hdrO₁ hdrO₂ frame x c pre post

/-- The real game of the profile of SaplingRecovery is `keyPlainRealGame` at the arguments of
`saplingRecoveryUncappedRealGame`, with the sites `saplingRecoverySites`, the factor `128` and
the bits `recovery16Bits`. So the two games differ in the caps alone. -/
theorem saplingRecoveryProfileRealGame_eq (Satisfies : Stmt → Wit → Prop) (x : Stmt) (w : Wit)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    saplingRecoveryProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post =
      keyPlainRealGame (P := 𝒫) R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le
        saplingRecovery_queries₁_le Why
        (saplingRecoveryLayout _ _ (saplingRecovery_dataBlocks slackBits)) saplingRecoveryPiv
        paths₁ paths₂ ser serO 𝒮 saplingRecoverySites 128 recovery16Bits stmt head hdr hdrO₁ hdrO₂
        frame (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies x w c pre post :=
  rfl

/-- **Zero knowledge at the profile of SaplingRecovery with wide caps: the real and the simulated
game are within `1 / 2 ^ 140`**, for at most `2 ^ 10` attempts and `2 ^ 64` queries to each
oracle before and after the proof. The games are
`keyPlainRealGame` and `keyPlainSimGame`, whose first tree has no salts as at zakura-core
`18b3a519` (see the module docstring of `KeyProfilesRom.lean`).

Statement 3 of three, for the prover whose searches of `b` bits stop after `2 ^ b * 2 ^ 16`
nonces. It is `keyUncap_rom_successOnly_finite_security` at the profile; an attempt reads at most
`2 ^ 36` blocks. The simulated game is that of the wide caps (see the module docstring).

The hypotheses are those of `saplingRecovery_profile_rom_finite_security`: **the facts on the
compiled circuit `hshape`, `hread`, `hcirc`, `hrel` and the limbs `hslot`, `hpos`, `hwidth`,
`hlen`, `hlimb` are assumed and proved for no circuit of Hinoki**; `D`, the basis is trace-dual;
the header `hall₀`, `hn`; the encodings `hser`, `hserO`, `hstmt`, `hhead`, `hhdr`, `hhdrO₁`,
`hhdrO₂`, `hframe`; the witness `hw`; the budgets `hc`, `hpre`, `hpost`, `hQ₁`, `hQ₃`. -/
theorem saplingRecovery_uncapped_rom_finite_security
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 59)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 98 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 16)
    (hread : ∀ cx, (circuit cx).Below 6488704)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
        (Fin Geometry.saplingRecovery.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 23) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
        (Fin Geometry.saplingRecovery.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 16 → PallasBaseField,
        gateSum [2] 17
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 720 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (saplingRecoveryUncappedRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots
        limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂
        frame Satisfies x w c pre post)
      (saplingRecoveryUncappedSimGame slackBits R₀ fq2 Why coord basis dual rho g data slots
        limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂
        frame x c pre post)
      (1 / 2 ^ 140) := by
  have hread' : ∀ cx, (circuit cx).Below saplingRecoveryAddresses.firstBit := by
    rw [saplingRecoveryAddresses_starts.1]
    exact hread
  have hTt := saplingRecovery_uncapBlocks_le (R₀.nh + Geometry.saplingRecovery.pins +
    nRounds (kind (Profile.saplingRecovery slackBits)) rustCnt
      (schedule (Profile.saplingRecovery slackBits)) + 35 + 66 + 127)
    (by rw [saplingRecovery_nRounds]; have h2 : Geometry.saplingRecovery.pins = 2 := rfl; omega)
  have hX : 2 ^ 64 + 2 ^ 64 + c * (2 ^ 36 + 2 ^ 20) ≤ 2 ^ 237 :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _).trans (by norm_num)
  exact (keyUncap_rom_successOnly_finite_security (P := 𝒫) R₀ fq2 64 18 17 64 64
    saplingRecovery_queries₀_le saplingRecovery_queries₁_le Why _ saplingRecoveryPiv paths₁ paths₂
    ser serO 𝒮 saplingRecoverySites (2 ^ 16) recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame
    saplingRecovery_leafRoom (by norm_num) ⟨0, by decide⟩ rfl (saplingRecovery_squeezes 0).2.2.2
    (columnGuess_small (by decide)) _ _ Satisfies
    (pallas_tableFacts_of_data (p := Profile.saplingRecovery slackBits) saplingRecoveryAddresses
      51037 7 coord basis dual rho g 98 data pallasCanon 20 13 slots limbs gate circuit gateWeight
      bindWeight Why (saplingRecovery_keyNumbers slackBits) D (show 2 ^ 7 ≤ 128 by norm_num)
      (show 7 ≤ 23 by norm_num) saplingRecovery_end_le (by decide +kernel) hslot hpos hwidth hlen
      hlimb hshape hread' hcirc hrel)
    hall₀ (by decide) hser hserO saplingRecovery_openSized (saplingRecoverySites_sized slackBits)
    (fun i => (recovery16Bits_le i).trans_lt (by norm_num)) hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe
    hTt (by norm_num) (H := 18) (M := 2 ^ 20) (A := 2 ^ 22) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hw c (2 ^ 64) (2 ^ 64) hpre hpost hQ₁ hQ₃
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hX)).trans (by norm_num))).mono
    (key_numeric_error_bound_le hc (e := 116) (by norm_num) (by norm_num))

/-- **Completeness at the profile of SaplingRecovery with wide caps: the hashed prover with
`c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(160 / 10 ^ 6) ^ c + 1 / 2 ^ 140`**, with no hypothesis on the positions.

Statement 2 of three, for the prover whose searches of `b` bits stop after `2 ^ b * 2 ^ 16`
nonces; it is not hiding. One attempt fails with probability at most `159 / 10 ^ 6`
(`saplingRecovery_attempt_fail_tier2_prob_le`) plus less than `2 / 10 ^ 30`, of which
`431 / 2 ^ 65536` is the term of the caps (`keyUncap_sim_attempt_fail_prob_le`). `1 / 2 ^ 140` is
the distance of `saplingRecovery_uncapped_rom_finite_security`.

The hypotheses are those of `saplingRecovery_profile_exhaustion_prob_le`: **the facts on the
compiled circuit are assumed and proved for no circuit of Hinoki**. -/
theorem saplingRecovery_uncapped_exhaustion_prob_le
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 59)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 98 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 16)
    (hread : ∀ cx, (circuit cx).Below 6488704)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
        (Fin Geometry.saplingRecovery.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 23) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
        (Fin Geometry.saplingRecovery.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 16 → PallasBaseField,
        gateSum [2] 17
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 720 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (saplingRecoveryUncappedRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w c pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤
      (160 / 10 ^ 6) ^ c + 1 / 2 ^ 140 := by
  have hsp : pallasStopCount (Profile.saplingRecovery slackBits) ≤ 2 ^ 16 := by
    rw [(saplingRecovery_stopCounts slackBits).1]
    norm_num
  have hsf : f128StopCount (Profile.saplingRecovery slackBits) ≤ 2 ^ 16 := by
    rw [(saplingRecovery_stopCounts slackBits).2]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  have hzk := saplingRecovery_uncapped_rom_finite_security slackBits R₀ fq2 Why coord basis dual
    rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr
    hdrO₁ hdrO₂ frame D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc (q₃ := fun _ => 0) (pre := pre)
    (post := fun o _ => MultiOracleComp.pure o.isSome) hpre (fun o _ => QueryBound.pure _ _)
    hQ₁ (fun _ => Nat.zero_le _)
  have hatt := saplingRecovery_attempt_fail_tier2_prob_le (P := 𝒫) R₀.withPoints fq2 Why
    (saplingRecoveryLayout _ _ (saplingRecovery_dataBlocks slackBits)) x (withPoints_hz R₀ x)
    PALLAS_BASE_CARD (ZMod.card _) (by decide +kernel) (by decide +kernel)
  have hsim := keyUncap_sim_attempt_fail_prob_le (P := 𝒫) R₀ fq2 64 18 17 64 64
    saplingRecovery_queries₀_le saplingRecovery_queries₁_le Why
    (saplingRecoveryLayout _ _ (saplingRecovery_dataBlocks slackBits)) saplingRecoveryPiv ser serO
    saplingRecoverySites (2 ^ 16) recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame x
    saplingRecovery_openSized (saplingRecoverySites_sized slackBits)
    (fun i => (recovery16Bits_le i).trans (by norm_num)) hatt
  refine (key_rom_exhaustion_prob_le R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le
    saplingRecovery_queries₁_le Why _ _ paths₁ paths₂ ser serO 𝒮 (saplingRecoverySites.uncap 18)
    (2 ^ 16) (uncapBits 18 recovery16Bits) stmt head hdr hdrO₁ hdrO₂ frame _ _ Satisfies x w c pre
    hzk hsim).trans (add_le_add (pow_le_pow_left' ?_ c) le_rfl)
  -- One attempt: the positions, then the other terms and the caps, each below `1 / 10 ^ 30`.
  have hcaps : ((2 * Geometry.saplingRecovery.lanes₀ + 2 * Geometry.saplingRecovery.lanes₁ + 4 +
      saplingRecoveryCompactBits.length + 43 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (2 ^ 16 : ℕ))⁻¹ ≤
        1 / 10 ^ 30 :=
    wide_search_term_le (by rw [saplingRecoveryCompactBits_length]; decide)
  refine (add_le_add (add_le_add le_rfl (saplingRecoveryAttemptRest_le hsp hsf)) hcaps).trans ?_
  refine le_trans (le_of_eq ?_) saplingRecovery_tier2_round_le
  rw [add_assoc, ← ENNReal.add_div]
  norm_num

end SaplingRecovery

/-! ## The key switch authorization, at `2 ^ 13` words -/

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

local notation "𝔄" =>
  (PadAddresses.pallas keySwitchKeyAddresses (Profile.keySwitchKey slackBits) 2941 7 basis
    fq2Quadratic 16 data pallasCanon 20 13 slots limbs gate :
      Pallas (Profile.keySwitchKey slackBits) 2941 Fp64.modulus _ PallasBaseField Fp64.Fq2 Stmt
        Wit (Hd × (Fin Geometry.keySwitch.pins → F128)) (Fin Geometry.keySwitch.pins → F128))

local notation "𝒮" =>
  (PadAddresses.pallasSource keySwitchKeyAddresses 2941 7 basis g fq2Quadratic 16 data
    pallasCanon 20 13 slots limbs gate circuit gateWeight bindWeight :
      Source (Profile.keySwitchKey slackBits) PallasBaseField Fp64.Fq2 Stmt
        (Hd × (Fin Geometry.keySwitch.pins → F128)) (Fin Geometry.keySwitch.pins → F128))

local notation "𝒫" =>
  (PadAddresses.pallasCompiled keySwitchKeyAddresses 2941 7 coord basis dual rho g
    fq2Quadratic 16 data pallasCanon 20 13 slots limbs gate circuit gateWeight bindWeight :
      Compiled (Profile.keySwitchKey slackBits) PallasBaseField Fp64.Fq2 Stmt
        (Hd × (Fin Geometry.keySwitch.pins → F128)) (Fin Geometry.keySwitch.pins → F128))

local notation "𝔅" =>
  (Pallas.bridge 𝒫 𝔄 :
    Bridge (Profile.keySwitchKey slackBits) 2941 Fp64.modulus PallasBaseField Fp64.Fq2 Stmt
      Wit (Hd × (Fin Geometry.keySwitch.pins → F128)) (Fin Geometry.keySwitch.pins → F128))

/-- **The real game of the key switch authorization with wide caps.** `keyPlainRealGame` at the
arguments of `keySwitchKeyProfileRealGame` but three: the sites `keySwitchKeySites.uncap 18`, the
factor `2 ^ 16` of the caps and the bits `uncapBits 18 keySwitchBits`. Every search of `b` bits
has the cap `2 ^ b * 2 ^ 16` (`keyUncap_st₁`). -/
noncomputable def keySwitchKeyUncappedRealGame (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyPlainRealGame (P := 𝒫) R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le keySwitch_queries₁_le Why
    (keySwitchLayout _ _ (keySwitchKey_words_le slackBits)) keySwitchPiv paths₁ paths₂ ser serO
    𝒮 (keySwitchKeySites.uncap 18) (2 ^ 16) (uncapBits 18 keySwitchBits) stmt head hdr hdrO₁ hdrO₂
    frame (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies x w c pre post

/-- **The simulated game of the key switch authorization with wide caps.** `keyPlainSimGame` at the
arguments of `keySwitchKeyUncappedRealGame`. Neither a witness nor the relation is an argument. -/
noncomputable def keySwitchKeyUncappedSimGame (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyPlainSimGame (P := 𝒫) R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le keySwitch_queries₁_le Why
    (keySwitchLayout _ _ (keySwitchKey_words_le slackBits)) keySwitchPiv paths₁ paths₂ ser serO
    (keySwitchKeySites.uncap 18) (2 ^ 16) (uncapBits 18 keySwitchBits) stmt head hdr hdrO₁ hdrO₂
    frame x c pre post

/-- The real game of the profile of the key switch authorization is `keyPlainRealGame` at the
arguments of `keySwitchKeyUncappedRealGame`, with the sites `keySwitchKeySites`, the factor `128`
and the bits `keySwitchBits`. So the two games differ in the caps alone. -/
theorem keySwitchKeyProfileRealGame_eq (Satisfies : Stmt → Wit → Prop) (x : Stmt) (w : Wit)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    keySwitchKeyProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post =
      keyPlainRealGame (P := 𝒫) R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le keySwitch_queries₁_le
        Why (keySwitchLayout _ _ (keySwitchKey_words_le slackBits)) keySwitchPiv paths₁ paths₂
        ser serO 𝒮 keySwitchKeySites 128 keySwitchBits stmt head hdr hdrO₁ hdrO₂ frame
        (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies x w c pre post :=
  rfl

/-- **Zero knowledge at the profile of the key switch authorization with wide caps: the real and
the simulated game are within `1 / 2 ^ 144`**, for at most `2 ^ 10` attempts and `2 ^ 64` queries
to each oracle before and after the proof. The games are
`keyPlainRealGame` and `keyPlainSimGame`, whose first tree has no salts as at zakura-core
`18b3a519` (see the module docstring of `KeyProfilesRom.lean`).

Statement 3 of three, for the prover whose searches of `b` bits stop after `2 ^ b * 2 ^ 16`
nonces. It is `keyUncap_rom_successOnly_finite_security` at the profile; an attempt reads at most
`2 ^ 33` blocks. The simulated game is that of the wide caps (see the module docstring).

The hypotheses are those of `keySwitchKey_profile_rom_finite_security`: **the facts on the
compiled circuit `hshape`, `hread`, `hcirc`, `hrel` and the limbs `hslot`, `hpos`, `hwidth`,
`hlen`, `hlimb` are assumed and proved for no circuit of Hinoki**; `D`, the basis is trace-dual;
the header `hall₀`, `hn`; the encodings `hser`, `hserO`, `hstmt`, `hhead`, `hhdr`, `hhdrO₁`,
`hhdrO₂`, `hframe`; the witness `hw`; the budgets `hc`, `hpre`, `hpost`, `hQ₁`, `hQ₃`. -/
theorem keySwitchKey_uncapped_rom_finite_security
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
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keySwitchKeyUncappedRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post)
      (keySwitchKeyUncappedSimGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame x
        c pre post)
      (1 / 2 ^ 144) := by
  have hread' : ∀ cx, (circuit cx).Below keySwitchKeyAddresses.firstBit := by
    rw [keySwitchKeyAddresses_starts.1]
    exact hread
  have hTt := keySwitchKey_uncapBlocks_le (R₀.nh + Geometry.keySwitch.pins +
    nRounds (kind (Profile.keySwitchKey slackBits)) rustCnt
      (schedule (Profile.keySwitchKey slackBits)) + 35 + 130 + 203)
    (by rw [keySwitchKey_nRounds]; have h2 : Geometry.keySwitch.pins = 2 := rfl; omega)
  have hX : 2 ^ 64 + 2 ^ 64 + c * (2 ^ 33 + 2 ^ 15) ≤ 2 ^ 241 :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _).trans (by norm_num)
  exact (keyUncap_rom_successOnly_finite_security (P := 𝒫) R₀ fq2 128 13 13 128 128
    keySwitch_queries₀_le keySwitch_queries₁_le Why _ keySwitchPiv paths₁ paths₂ ser serO 𝒮
    keySwitchKeySites (2 ^ 16) keySwitchBits stmt head hdr hdrO₁ hdrO₂ frame keySwitch_leafRoom
    (by norm_num) ⟨0, by decide⟩ rfl (keySwitch_squeezes 0).2.2.2 (columnGuess_small (by decide))
    _ _ Satisfies
    (pallas_tableFacts_of_data (p := Profile.keySwitchKey slackBits) keySwitchKeyAddresses
      2941 7 coord basis dual rho g 16 data pallasCanon 20 13 slots limbs gate circuit gateWeight
      bindWeight Why (keySwitchKey_keyNumbers slackBits) D (show 2 ^ 7 ≤ 128 by norm_num)
      (show 7 ≤ 20 by norm_num) keySwitchKey_end_le (by decide +kernel) hslot hpos hwidth hlen
      hlimb hshape hread' hcirc hrel)
    hall₀ (by decide) hser hserO keySwitch_openSized (keySwitchKeySites_sized slackBits)
    (fun i => (keySwitchBits_le i).trans_lt (by norm_num)) hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hTt
    (by norm_num) (H := 13) (M := 2 ^ 15) (A := 2 ^ 18) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hw c (2 ^ 64) (2 ^ 64) hpre hpost hQ₁ hQ₃
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hX)).trans (by norm_num))).mono
    (key_numeric_error_bound_le hc (e := 112) (by norm_num) (by norm_num))

/-- **Completeness at the profile of the key switch authorization with wide caps: the hashed
prover with `c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(2601 / 10 ^ 4) ^ c + 1 / 2 ^ 144`**, with no hypothesis on the positions and a weak constant.

Statement 2 of three, for the prover whose searches of `b` bits stop after `2 ^ b * 2 ^ 16`
nonces; it is not hiding. One attempt fails with probability at most `13 / 50`
(`keySwitch_attempt_fail_degree_prob_le`, a degree count; the rate measured at the
full-message geometry is about `1.9 / 10 ^ 6` and in no theorem) plus less than `2 / 10 ^ 30`,
of which `352 / 2 ^ 65536` is the term of the caps. `1 / 2 ^ 144` is the distance of
`keySwitchKey_uncapped_rom_finite_security`.

The hypotheses are those of `keySwitchKey_profile_exhaustion_prob_le`: **the facts on the
compiled circuit are assumed and proved for no circuit of Hinoki**. -/
theorem keySwitchKey_uncapped_exhaustion_prob_le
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
    (keySwitchKeyUncappedRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w c pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤
      (2601 / 10 ^ 4) ^ c + 1 / 2 ^ 144 := by
  have hsp : pallasStopCount (Profile.keySwitchKey slackBits) ≤ 2 ^ 16 := by
    rw [(keySwitchKey_stopCounts slackBits).1]
    norm_num
  have hsf : f128StopCount (Profile.keySwitchKey slackBits) ≤ 2 ^ 16 := by
    rw [(keySwitchKey_stopCounts slackBits).2]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  have hzk := keySwitchKey_uncapped_rom_finite_security slackBits R₀ fq2 Why coord basis dual
    rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr
    hdrO₁ hdrO₂ frame D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser hserO hn
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc (q₃ := fun _ => 0) (pre := pre)
    (post := fun o _ => MultiOracleComp.pure o.isSome) hpre (fun o _ => QueryBound.pure _ _)
    hQ₁ (fun _ => Nat.zero_le _)
  have hatt := keySwitch_attempt_fail_degree_prob_le (P := 𝒫) R₀.withPoints fq2 Why
    (keySwitchLayout _ _ (keySwitchKey_words_le slackBits)) x (withPoints_hz R₀ x)
    PALLAS_BASE_CARD (ZMod.card _) (by decide +kernel) (by decide +kernel)
  have hsim := keyUncap_sim_attempt_fail_prob_le (P := 𝒫) R₀ fq2 128 13 13 128 128
    keySwitch_queries₀_le keySwitch_queries₁_le Why
    (keySwitchLayout _ _ (keySwitchKey_words_le slackBits)) keySwitchPiv ser serO
    keySwitchKeySites (2 ^ 16) keySwitchBits stmt head hdr hdrO₁ hdrO₂ frame x keySwitch_openSized
    (keySwitchKeySites_sized slackBits) (fun i => (keySwitchBits_le i).trans (by norm_num)) hatt
  refine (key_rom_exhaustion_prob_le R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le
    keySwitch_queries₁_le Why _ _ paths₁ paths₂ ser serO 𝒮 (keySwitchKeySites.uncap 18)
    (2 ^ 16) (uncapBits 18 keySwitchBits) stmt head hdr hdrO₁ hdrO₂ frame _ _ Satisfies x w c pre
    hzk hsim).trans (add_le_add (pow_le_pow_left' ?_ c) le_rfl)
  -- One attempt: the positions, then the other terms and the caps, each below `1 / 10 ^ 30`.
  have hcaps : ((2 * Geometry.keySwitch.lanes₀ + 2 * Geometry.keySwitch.lanes₁ + 4 +
      keySwitchKeyCompactBits.length + 34 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (2 ^ 16 : ℕ))⁻¹ ≤
        1 / 10 ^ 30 :=
    wide_search_term_le (by rw [keySwitchKeyCompactBits_length]; decide)
  refine (add_le_add (add_le_add le_rfl (keySwitchAttemptRest_le hsp hsf)) hcaps).trans ?_
  refine le_trans (le_of_eq ?_) keySwitch_degree_round_le
  rw [add_assoc, ← ENNReal.add_div]
  norm_num

end KeySwitchKey

end Recovery

end PQZcash.Hinoki.ZK
