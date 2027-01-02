module

public import PQZcash.Hinoki.ZK.KeyProfilesRom
public import PQZcash.Hinoki.ZK.KeySwitchValidity.Profile
public import PQZcash.Hinoki.ZK.KeySwitchValidity.SimView

@[expose] public section

/-!
# Zero knowledge and completeness at the key switch validity, with the profile fixed

`KeyProfilesRom.lean` states zero knowledge of the designed prover in the random-oracle model,
and completeness of its retry policy, at the measured profiles of five production keys, and
`KeySwitchOrchard/ProfileRom.lean` at a sixth. This file does the same at the measured profile
of the production key `KeySwitchValidityKey` (`KeySwitchValidity/Profile.lean`), at its opening
(`KeySwitchValidity/Opening.lean`). **It is the first key with 16 lanes at level 1 that has
these statements.** No general theorem was changed for it: the games, the bound in the
random-oracle model and the retry bound take any geometry. Every statement holds for every head
`head`, so in both orders of the transcript, except the artificial instance, which takes
`head = []`.

Three statements are kept apart for the proof system. This file has the second and the third.

1. Hiding given the check: `KeySwitchValidity/Hiding.lean`. Exact, no probability. Not here.
2. Completeness of the retry policy: `keySwitchValidity_profile_exhaustion_prob_le`.
3. Zero knowledge of the hashed prover in the random-oracle model:
   `keySwitchValidity_profile_rom_finite_security`.

## Results

| Key | Zero knowledge | No proof after `c` attempts |
| --- | --- | --- |
| Key switch validity | `1 / 2 ^ 149` | `(183 / 10 ^ 6) ^ c + 1 / 2 ^ 149` |

For at most `2 ^ 10` attempts and `2 ^ 64` queries to each oracle before and after the proof.
The games are `keyPlainRealGame` and `keyPlainSimGame` (`KeyPlainRom.lean`) at the opening of
the key: the first tree has no salts and each attempt draws one seed for the salts of the tree
of level 1. `183 / 10 ^ 6` is a proved upper bound on the failure of an attempt of the designed
prover, whose check is the pruned check and the reject of a zero coin; it is not the rate of
the check of the Rust, which was not measured at this key.

`exists_keySwitchValidity_profile_instance` shows that the hypotheses hold together at the
profile, for an empty circuit. `keySwitchValidity_profile_sim_view_exists` says that the
simulator returns a view for some randomness.

## What is fixed, and where it comes from

The profile, the pad addresses, the 126 data columns and the 114432 witness words are those of
`KeySwitchValidity/Profile.lean`: measured at key generation in a scratch copy of the Rust at
common `a71b2fe4`. The words pack `2 ^ 7` bits, limbs have 13 digits of 20 bits, and the base
field is the Pallas base field (read). From these the file proves what the general statements
assume of a profile:

* `KeyNumbers`, the data words (`keySwitchValidity_dataBlocks`: 451 blocks), and that the pads
  end inside the witness words.
* The sizes of the step sites (`hT`, `hcb`, `hnc`, `hcbits`). The sites are
  `StepSites.ofProfile` of the profile: the table `labelSites` of the model, a reading of the
  Rust at `aebabca8`, applied to the measured profile. The table was not read again at
  `a71b2fe4`. `keySwitchValiditySites_sized` checks in the kernel that the searches of the table
  at this profile are 395 of the compact proof, 390 of 2 bits and one each of 4, 5, 7, 8 and 9
  bits, and 44 of the circuit transcript. One honest proof of the key at `a71b2fe4` printed the
  same 395 and 44 searches with the same bits. **The order of the sites is not a theorem.** A
  script outside the Lean compared the searches of the circuit transcript and of the compact
  proof of that one proof, in order, with those of the table, and they agree; the samples
  between them were not compared at this key.
* The sacrifices: one with a Pallas challenge and 18 with a challenge of `F128` (`hsp`, `hsf`).

## What stays a hypothesis

* **The facts on the compiled circuit**: `hshape`, `hread`, `hcirc`, `hrel`, and the limbs
  `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`. They are assumed of the arguments `circuit`,
  `gate`, `limbs` and `data`, and **proved for no circuit of Hinoki**. So no theorem here is
  about the circuit of the key switch validity.
* `D`: the basis of the trace packing is trace-dual. The basis is a parameter.
* The header: `hall₀`, and `hn`, the samples of the header reading and of the step list are at
  most `2 ^ 16`. The encodings, the witness `hw` and the budgets.

## What is not shown

* That the production relation has the profile fixed here: the numbers are literals of one
  build. The key is checked against its pinned digest by the code that builds it.
* That the geometry of the opening is the one of the Rust: it is a literal copied from a key
  probe, and there is no trace capture of this key.
* The order of the pad words of the Pallas reduction is that of the draws here, which is not
  the order of the Rust at a key with batched products. `KeySwitchValidity/ProfileOrder.lean`
  has the statements of this file for every order and at the order of the Rust.
* Everything that `KeyProfilesRom.lean` lists as idealized: the hash is modelled by random
  oracles, the caps of the searches and of the loops are of the model, the prover is the
  designed one and not the Rust.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  FinalInstance CompElliptic.Fields.Pasta
open scoped ENNReal

/-! ## The step list of the profile -/

/-- The step sites of the key switch validity: the table `labelSites` at its profile.
They do not depend on the unused committed bits. -/
def keySwitchValiditySites : StepSites := StepSites.ofProfile (Profile.keySwitchValidity 0)

/-- The bits of the `395` searches of the compact proof of the key switch validity: 390
of 2 bits and one each of 4, 5, 7, 8 and 9 bits, as measured on one honest proof. -/
def keySwitchValidityCompactBits : List ℕ := List.replicate 390 2 ++ [4, 5, 7, 8, 9]

/-- The key switch validity has `395` searches of the compact proof. -/
theorem keySwitchValidityCompactBits_length : keySwitchValidityCompactBits.length = 395 := by
  simp only [keySwitchValidityCompactBits, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]

/-- A search of the compact proof of the key switch validity has at most 9 bits. -/
theorem keySwitchValidityCompactBits_le : ∀ b ∈ keySwitchValidityCompactBits, b ≤ 9 := by
  intro b hb
  simp only [keySwitchValidityCompactBits, List.mem_append, List.mem_replicate, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  omega

/-- The step list of the key switch validity has `768` samples, for the numbers of
samples `rustCnt` and any number of unused committed bits. -/
theorem keySwitchValidity_nRounds (slackBits : ℕ) :
    nRounds (kind (Profile.keySwitchValidity slackBits)) rustCnt
        (schedule (Profile.keySwitchValidity slackBits)) = 768 := by
  have h : nRounds (kind (Profile.keySwitchValidity 0)) rustCnt
      (schedule (Profile.keySwitchValidity 0)) = 768 := by
    decide +kernel
  exact (nRounds_slackBits (Profile.keySwitchValidity 0) slackBits).trans h

/-- The key switch validity has one sacrifice with a Pallas challenge and 18 with a
challenge of `F128`. -/
theorem keySwitchValidity_stopCounts (slackBits : ℕ) :
    pallasStopCount (Profile.keySwitchValidity slackBits) = 1 ∧
      f128StopCount (Profile.keySwitchValidity slackBits) = 18 := by
  have h : pallasStopCount (Profile.keySwitchValidity 0) = 1 ∧
      f128StopCount (Profile.keySwitchValidity 0) = 18 := by
    decide +kernel
  have h' := stopCounts_slackBits (Profile.keySwitchValidity 0) slackBits
  exact ⟨h'.1.trans h.1, h'.2.trans h.2⟩

/-- **The sizes of the step sites of the key switch validity**: every site is good, the blocks of
streams are the samples of the step list, and the searches are the `395` of the compact proof with
the bits `keySwitchValidityCompactBits` and `44` of the circuit transcript. The counts and the bits
are those measured on one honest proof of the key at common `a71b2fe4`: the kernel checks here that
the searches of the table `labelSites` at the measured profile are these, up to order. The order of
the sites is not a theorem (see the module docstring). -/
theorem keySwitchValiditySites_sized (slackBits : ℕ) :
    keySwitchValiditySites.Sized
      (nRounds (kind (Profile.keySwitchValidity slackBits)) rustCnt
        (schedule (Profile.keySwitchValidity slackBits)))
      keySwitchValidityCompactBits 44 where
  good := by
    have h : keySwitchValiditySites.all.all Site.good = true := by decide +kernel
    exact fun s hs => List.all_eq_true.mp h s hs
  rounds := (StepSites.ofProfile_samples _).trans
    (nRounds_slackBits (Profile.keySwitchValidity 0) slackBits).symm
  searches := by decide +kernel

/-- **The committed words of the key switch validity fill `451` blocks of 256 words**: its `115377`
committed words (`keySwitchValidity_dataWords`) rounded up to whole blocks. With the 12 blocks of
the region they are the 463 occupied blocks of its opening (`Geometry.keySwitchValidity`). This is
the hypothesis `hblocks` of the statements at that opening. -/
theorem keySwitchValidity_dataBlocks (slackBits : ℕ) :
    (dataWords (Profile.keySwitchValidity slackBits) 114432 + 255) / 256 = 451 :=
  (congrArg (fun n => (n + 255) / 256) (keySwitchValidity_dataWords slackBits)).trans (by norm_num)

/-- The pads of the key switch validity end inside its `114432` witness words of `2 ^ 7`
bits. -/
theorem keySwitchValidity_end_le : keySwitchValidityAddresses.endBit ≤ 114432 * 2 ^ 7 := by
  rw [keySwitchValidityAddresses_starts.2.2.2.2.2]
  norm_num

/-! ## The two statements at the profile -/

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

/-- **The real game of the key switch validity.** `keySwitchValidityPallasRealGame` at the profile
`Profile.keySwitchValidity`, the pad addresses `keySwitchValidityAddresses`, `114432` witness words
of `2 ^ 7` bits, 126 data columns, limbs of 13 digits of 20 bits, the Pallas base field and the step
sites `keySwitchValiditySites`. The limbs, the gate, the circuit and the bits of the witness stay
parameters. -/
noncomputable def keySwitchValidityProfileRealGame (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keySwitchValidityPallasRealGame (Fp := PallasBaseField) (p := Profile.keySwitchValidity slackBits)
      R₀ fq2
    Why keySwitchValidityAddresses 114432 7 coord basis dual rho g 126 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO keySwitchValiditySites stmt head
        hdr
    hdrO₁ hdrO₂ frame Satisfies (keySwitchValidity_dataBlocks slackBits) x w c pre post

/-- **The simulated game of the key switch validity.** `keySwitchValidityPallasSimGame` at the
same choices. Neither a witness nor the relation `Satisfies` is an argument. -/
noncomputable def keySwitchValidityProfileSimGame (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keySwitchValidityPallasSimGame (Fp := PallasBaseField) (p := Profile.keySwitchValidity slackBits)
      R₀
      fq2
    Why keySwitchValidityAddresses 114432 7 coord basis dual rho g 126 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO keySwitchValiditySites stmt head
        hdr
    hdrO₁ hdrO₂ frame (keySwitchValidity_dataBlocks slackBits) x c pre post

/-- **Zero knowledge of the designed prover at the profile of the key switch validity:
the real and the simulated game are within `1 / 2 ^ 149`**, for at most `2 ^ 10` attempts and `2 ^
64` queries to each oracle before and after the proof. The games are
`keyPlainRealGame` and `keyPlainSimGame`, whose first tree has no salts as at zakura-core
`18b3a519` (see the module docstring of `KeyProfilesRom.lean`).

Statement 3 of three; not hiding given the check and not completeness. It is
`keySwitchValidity_pallas_rom_numeric_successOnly_finite_security` with the profile, the pad
addresses, the integers `KeyNumbers` and the sizes of the step sites proved. The numbers of the
profile are measured at common `a71b2fe4` (`KeySwitchValidity/Profile.lean`). Its key is checked
against a pinned digest.

**The facts on the compiled circuit are assumed and proved for no circuit of Hinoki**: `hshape`,
`hread`, `hcirc`, `hrel` and the limbs `hslot`, `hpos`, `hwidth`, `hlen`, `hlimb`. The other
hypotheses: `D`, the basis is trace-dual (the basis is a parameter; `RustBasis.dualBasis` proves
`D` at the basis of the Rust); the header `hall₀`, `hn`; the
encodings `hser`, `hserO`, `hstmt`, `hhead`, `hhdr`, `hhdrO₁`, `hhdrO₂`, `hframe`; the witness `hw`;
the budgets `hc`, `hpre`, `hpost`, `hQ₁`, `hQ₃`. See the module docstring for what is not shown. -/
theorem keySwitchValidity_profile_rom_finite_security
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
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keySwitchValidityProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post)
      (keySwitchValidityProfileSimGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame x
        c pre post)
      (1 / 2 ^ 149) := by
  have hread' : ∀ cx, (circuit cx).Below keySwitchValidityAddresses.firstBit := by
    rw [keySwitchValidityAddresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.keySwitchValidity slackBits)) rustCnt
      (schedule (Profile.keySwitchValidity slackBits)) ≤ 2 ^ 16 := by
    rw [keySwitchValidity_nRounds]
    exact hn
  exact keySwitchValidity_pallas_rom_numeric_successOnly_finite_security
    (Fp := PallasBaseField) (p := Profile.keySwitchValidity slackBits) R₀ fq2 Why
    keySwitchValidityAddresses 114432 7 coord basis dual rho g 126 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO keySwitchValiditySites stmt head
        hdr
    hdrO₁ hdrO₂ frame (keySwitchValidity_dataWords slackBits) (keySwitchValidity_keyNumbers
        slackBits)
        D
    (show 2 ^ 7 ≤ 128 by norm_num) (show 7 ≤ 24 by norm_num) keySwitchValidity_end_le
    (by decide +kernel) hslot hpos hwidth hlen hlimb hshape hread' hcirc hrel hall₀ hser hserO
    (keySwitchValiditySites_sized slackBits) keySwitchValidityCompactBits_length hn' hstmt hhead
        hhdr
        hhdrO₁
    hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **Completeness of the retry policy at the profile of the key switch validity: the
hashed prover with `c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(183 / 10 ^ 6) ^ c + 1 / 2 ^ 149`**, with no hypothesis on the positions.

Statement 2 of three, for the designed prover with the caps of the model, the pruned check and the
reject of a zero coin; it is not hiding. It is
`keySwitchValidity_pallas_rom_exhaustion_tier2_prob_le` with the profile, `KeyNumbers`, the sizes of
the step sites, the bits of the searches, the sacrifices and the Pallas base field proved. The
hypotheses are those of `keySwitchValidity_profile_rom_finite_security` without the observer after
the proof: **the facts on the compiled circuit are assumed and proved for no circuit of Hinoki**. -/
theorem keySwitchValidity_profile_exhaustion_prob_le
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
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchValidityProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w c pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤
      (183 / 10 ^ 6) ^ c + 1 / 2 ^ 149 := by
  have hread' : ∀ cx, (circuit cx).Below keySwitchValidityAddresses.firstBit := by
    rw [keySwitchValidityAddresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.keySwitchValidity slackBits)) rustCnt
      (schedule (Profile.keySwitchValidity slackBits)) ≤ 2 ^ 16 := by
    rw [keySwitchValidity_nRounds]
    exact hn
  have hsp : pallasStopCount (Profile.keySwitchValidity slackBits) ≤ 2 ^ 16 := by
    rw [(keySwitchValidity_stopCounts slackBits).1]
    norm_num
  have hsf : f128StopCount (Profile.keySwitchValidity slackBits) ≤ 2 ^ 16 := by
    rw [(keySwitchValidity_stopCounts slackBits).2]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact keySwitchValidity_pallas_rom_exhaustion_tier2_prob_le
    (Fp := PallasBaseField) (p := Profile.keySwitchValidity slackBits) R₀ fq2 Why
    keySwitchValidityAddresses 114432 7 coord basis dual rho g 126 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO keySwitchValiditySites stmt head
        hdr
    hdrO₁ hdrO₂ frame (keySwitchValidity_dataBlocks slackBits) (keySwitchValidity_keyNumbers
        slackBits) D
    (show 2 ^ 7 ≤ 128 by norm_num) (show 7 ≤ 24 by norm_num) keySwitchValidity_end_le
    (by decide +kernel) hslot hpos hwidth hlen hlimb hshape hread' hcirc hrel hall₀ hser hserO
    (keySwitchValiditySites_sized slackBits)
    ((le_of_eq keySwitchValidityCompactBits_length).trans (by norm_num)) (by norm_num)
    keySwitchValidityCompactBits_le
    hn' hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw PALLAS_BASE_CARD (ZMod.card _)
    (by decide +kernel) (by decide +kernel) hc hpre hQ₁

/-- **The simulator at the profile of the key switch validity returns a view for some randomness.**
`keySwitchValiditySimView` is one attempt of the simulator, a function of the statement and of its
own randomness that reads no witness; the simulated game `keySwitchValidityProfileSimGame` runs it
at most `c` times (`keyPlainSimGame_eq_run`). It is `keySwitchValidity_sim_view_exists` with the
profile, the sizes of the step sites, the bits of the searches, the sacrifices and the Pallas base
field proved, so it has no hypothesis: an attempt fails with probability at most `183 / 10 ^ 6`. The
limbs, the gate and the circuit are parameters and nothing is assumed of them. -/
theorem keySwitchValidity_profile_sim_view_exists (x : Stmt) :
    ∃ ρ, keySwitchValiditySimView (Fp := PallasBaseField) (p := Profile.keySwitchValidity slackBits)
      (P := PadAddresses.pallasCompiled keySwitchValidityAddresses 114432 7 coord basis dual rho g
        fq2Quadratic 126 data pallasCanon 20 13 slots limbs gate circuit gateWeight
        bindWeight)
      fq2 Why keySwitchValiditySites stmt head hdr hdrO₁ hdrO₂ frame R₀ ser serO
      (keySwitchValidity_dataBlocks slackBits) x ρ ≠ none := by
  have hsp : pallasStopCount (Profile.keySwitchValidity slackBits) ≤ 2 ^ 16 := by
    rw [(keySwitchValidity_stopCounts slackBits).1]
    norm_num
  have hsf : f128StopCount (Profile.keySwitchValidity slackBits) ≤ 2 ^ 16 := by
    rw [(keySwitchValidity_stopCounts slackBits).2]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact keySwitchValidity_sim_view_exists fq2 Why keySwitchValiditySites stmt head hdr hdrO₁ hdrO₂
      frame R₀
    ser serO (keySwitchValidity_dataBlocks slackBits) (keySwitchValiditySites_sized slackBits)
    ((le_of_eq keySwitchValidityCompactBits_length).trans (by norm_num)) (by norm_num)
    keySwitchValidityCompactBits_le hsp hsf x PALLAS_BASE_CARD (ZMod.card _)
    (by decide +kernel) (by decide +kernel)

end KeySwitchValidity

/-! ## The hypotheses hold together at the profile -/

section Instances

variable (slackBits : ℕ) (basis dual : Fin 128 → F128) (rho : F128) {Aux γ : Type}


/-- The real game of the artificial instance at the profile of the key switch validity:
`keySwitchValidityProfileRealGame` for the statement and the witness `()`, the relation `True`, the
empty circuit, the zero gate, no limb, the header of the binding points alone and empty
encodings. -/
noncomputable def keySwitchValidityInstanceReal (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keySwitchValidityProfileRealGame (Stmt := Unit) (Wit := Unit) slackBits
    (pointsReading (Stmt := Unit) Geometry.keySwitchValidity) (fun _ => 0) Unit
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 (fun _ _ _ => false) 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ => []) [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ _ => True) () () c
    pre post

/-- The simulated game of the artificial instance at the profile of the key switch validity:
`keySwitchValidityProfileSimGame` at the same choices. -/
noncomputable def keySwitchValidityInstanceSim (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keySwitchValidityProfileSimGame (Stmt := Unit) (Wit := Unit) slackBits
    (pointsReading (Stmt := Unit) Geometry.keySwitchValidity) (fun _ => 0) Unit
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 (fun _ _ _ => false) 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => []) (fun _ => []) [] []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => []) () c pre post

/-- The two games of the artificial instance at the profile of the key switch validity are within
`1 / 2 ^ 149`: `keySwitchValidity_profile_rom_finite_security` with every hypothesis but the
trace-dual basis proved. The facts on the circuit hold because the circuit has no gate and the
Pallas gate is zero; nothing follows for a circuit that constrains its bits. -/
theorem keySwitchValidity_instance_rom_finite_security
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {c : ℕ}
    (hc : c ≤ 2 ^ 10) {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose (keySwitchValidityInstanceReal slackBits basis dual rho c pre post)
      (keySwitchValidityInstanceSim slackBits basis dual rho c pre post) (1 / 2 ^ 149) :=
  keySwitchValidity_profile_rom_finite_security (Stmt := Unit) (Wit := Unit) slackBits
    (pointsReading (Stmt := Unit) Geometry.keySwitchValidity) (fun _ => 0) Unit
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
      simp [gateSum, Gate.table, Gate.linear, Finset.sum_range_succ])
    (pointsReading_hall Geometry.keySwitchValidity) (by simp) (by simp)
    (show Geometry.keySwitchValidity.pins + 768 ≤ 2 ^ 16 by decide)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (x := ()) (w := ()) trivial hc hpre
    hpost hQ₁ hQ₃

/-- The real game of the artificial instance at the profile of the key switch validity publishes no
proof with probability at most `(183 / 10 ^ 6) ^ c + 1 / 2 ^ 149`:
`keySwitchValidity_profile_exhaustion_prob_le` with every hypothesis but the trace-dual basis
proved. -/
theorem keySwitchValidity_instance_exhaustion_prob_le
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {c : ℕ}
    (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchValidityInstanceReal slackBits basis dual rho c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (183 / 10 ^ 6) ^ c + 1 / 2 ^ 149 :=
  keySwitchValidity_profile_exhaustion_prob_le (Stmt := Unit) (Wit := Unit) slackBits
    (pointsReading (Stmt := Unit) Geometry.keySwitchValidity) (fun _ => 0) Unit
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
      simp [gateSum, Gate.table, Gate.linear, Finset.sum_range_succ])
    (pointsReading_hall Geometry.keySwitchValidity) (by simp) (by simp)
    (show Geometry.keySwitchValidity.pins + 768 ≤ 2 ^ 16 by decide)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (x := ()) (w := ()) trivial
    hc hpre hQ₁

end Instances

/-- **The hypotheses of the two statements at the profile of the key switch validity hold
together.** There is a trace-dual basis for which, at the profile, the pad addresses and the step
sites of the key and for an empty circuit:

* the real game and the simulated game are within `1 / 2 ^ 149`, for every cap `c ≤ 2 ^ 10` and
  every observer that asks each oracle at most `2 ^ 64` times in each phase;
* the real game publishes no proof with probability at most `(183 / 10 ^ 6) ^ c + 1 / 2 ^ 149`.

A consistency check and nothing more: the statement and the witness are `Unit`, the circuit
constrains nothing, the Pallas gate is zero and there is no limb. The profile is the measured one;
the circuit is not the one of the key. The basis is that of `exists_dualBasis`. -/
theorem exists_keySwitchValidity_profile_instance (slackBits : ℕ) :
    ∃ (basis dual : Fin 128 → F128) (rho : F128),
      DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho ∧
        (∀ {Aux γ : Type} {c : ℕ}, c ≤ 2 ^ 10 → ∀ {q₁ q₃ : Blake2sOracle → ℕ}
          {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ},
          pre.QueryBound q₁ → (∀ o aux, (post o aux).QueryBound q₃) → (∀ j, q₁ j ≤ 2 ^ 64) →
          (∀ j, q₃ j ≤ 2 ^ 64) →
          EventClose (keySwitchValidityInstanceReal slackBits basis dual rho c pre post)
            (keySwitchValidityInstanceSim slackBits basis dual rho c pre post) (1 / 2 ^ 149)) ∧
        (∀ {Aux : Type} {c : ℕ}, c ≤ 2 ^ 10 → ∀ {q₁ : Blake2sOracle → ℕ}
          {pre : Blake2sComp Aux}, pre.QueryBound q₁ → (∀ j, q₁ j ≤ 2 ^ 64) →
          (keySwitchValidityInstanceReal slackBits basis dual rho c pre
              fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
            (183 / 10 ^ 6) ^ c + 1 / 2 ^ 149) := by
  obtain ⟨basis, dual, rho, D, -⟩ := exists_dualBasis (B := F128) (n := 128) F128.card
  exact ⟨basis, dual, rho, D,
    fun hc _ _ _ _ hpre hpost hQ₁ hQ₃ =>
      keySwitchValidity_instance_rom_finite_security slackBits basis dual rho D hc hpre hpost hQ₁
          hQ₃,
    fun hc _ _ hpre hQ₁ =>
      keySwitchValidity_instance_exhaustion_prob_le slackBits basis dual rho D hc hpre hQ₁⟩

end Recovery

end PQZcash.Hinoki.ZK
