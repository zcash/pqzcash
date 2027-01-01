module

public import PQZcash.Hinoki.ZK.KeyProfilesOrder
public import PQZcash.Hinoki.ZK.KeySwitchOrchard.RomOrder
public import PQZcash.Hinoki.ZK.KeySwitchOrchard.ProfileRom

@[expose] public section

/-!
# The Orchard key switch at the Rust's order of the Pallas pad words

The statements of `KeySwitchOrchard/ProfileRom.lean` have the pad words of the Pallas reduction
in the order of the draws, which is not the order of the Rust at a key with a product
sumcheck. `KeyProfilesOrder.lean` restates the profile theorems of three keys for every order
of the pad words and at the order of the Rust. This file does the same at the measured profile
of the Orchard key switch, with the same numbers: `1 / 2 ^ 149` and
`(44 / 10 ^ 6) ^ c + 1 / 2 ^ 149`.

* `keySwitchOrchard_order_rom_finite_security`, `keySwitchOrchard_order_exhaustion_prob_le`,
  `keySwitchOrchard_order_sim_view_exists`: for every order `O`.
* `keySwitchOrchard_rust_rom_finite_security`, `keySwitchOrchard_rust_exhaustion_prob_le`: at
  `keySwitchOrchardRustOrder`, the list `rustSlots` at this profile.
* `keySwitchOrchard_rustSlots`: that list is the one of IronwoodJoinSplit with five inputs.
* `keySwitchOrchardOrderRealGame_draws`, `keySwitchOrchardOrderSimGame_draws`: at the order of
  the draws the games are those of `KeySwitchOrchard/ProfileRom.lean`.

That `rustSlots` is the Rust's index arithmetic, that `rustArity` and `rustLayoutWords` are the
Rust's `arity` and `Layout::words`, and that the Rust lists the terms by word index are readings
(`PallasOrder.lean`, `KeyProfilesOrder.lean`), not theorems about the Rust. The readings were
made at `8fd5d966` and not repeated at `a71b2fe4`; the probe of this key printed 153 pad words,
the value of `rustLayoutWords` (`keySwitchOrchard_rustLayoutWords`). The hypotheses are those of
`KeySwitchOrchard/ProfileRom.lean`: the facts on the compiled circuit are proved for no circuit
of Hinoki.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  FinalInstance CompElliptic.Fields.Pasta

open scoped ENNReal

section KeySwitchOrchard

/-- **The order of the Rust at the profile of the Orchard key switch**: `rustOrder` in
the 153 slots of `keySwitchOrchardAddresses`. -/
def keySwitchOrchardRustOrder (slackBits : ℕ) : PadOrder keySwitchOrchardAddresses.pallasWords :=
  rustOrder (Profile.keySwitchOrchard slackBits) keySwitchOrchardAddresses.pallasWords
    (keySwitchOrchard_batched slackBits).group_pos (keySwitchOrchard_keyNumbers slackBits).pad

/-- At the profile of the Orchard key switch the Rust and the model place the pad words
differently. Pad word 88 of the draws, the first word of the first product, is word 103 of the Rust,
the first after the messages. Pad word 91 of the draws, the first factor of the second group, is
word 88 of the Rust. -/
theorem keySwitchOrchard_rustOrder_slot (slackBits : ℕ) :
    (keySwitchOrchardRustOrder slackBits).slot 88 = 103 ∧
      (keySwitchOrchardRustOrder slackBits).slot 91 = 88 :=
  (by decide : (rustSlots (Profile.keySwitchOrchard 0)).getD 88 88 = 103 ∧
    (rustSlots (Profile.keySwitchOrchard 0)).getD 91 91 = 88)

/-- **At the profile of the Orchard key switch the order of the Rust is not the order of
the draws.** -/
theorem keySwitchOrchard_rustOrder_ne_draws (slackBits : ℕ) :
    keySwitchOrchardRustOrder slackBits ≠ PadOrder.draws _ := fun h => by
  have h1 := (keySwitchOrchard_rustOrder_slot slackBits).1
  rw [h] at h1
  exact absurd h1 (by decide)

/-- **The Rust places the pad words of the Orchard key switch as it places those of
IronwoodJoinSplit with five inputs**: `rustSlots`, the transcription of the Rust's word indices,
is the same list of 153 slots at the two profiles, for any numbers of unused committed bits. The
two Pallas reductions have the same 103 messages, 12 products in the same groups and 4 rounds of
the product sumcheck. Review 10 compared `rustSlots` at every word of the five profiles of
`KeyProfiles.lean` with an independent transcription (`KeyProfilesOrder.lean`, module docstring);
no such comparison was made at this key, and this equality carries the one at five inputs over to
it. -/
theorem keySwitchOrchard_rustSlots (slackBits slackBits' : ℕ) :
    rustSlots (Profile.keySwitchOrchard slackBits) = rustSlots (Profile.joinSplit5 slackBits') :=
  (by decide +kernel :
    rustSlots (Profile.keySwitchOrchard 0) = rustSlots (Profile.joinSplit5 0))

/-- The profile of the Orchard key switch has the number of rounds of the product
sumcheck of `rustArity`, the transcription of the Rust in this development: `batchRounds` is 4,
the `arity` of its 12 products. -/
theorem keySwitchOrchard_batchRounds (slackBits : ℕ) :
    (Profile.keySwitchOrchard slackBits).batchRounds =
      rustArity (Profile.keySwitchOrchard slackBits).products := by
  change 4 = Nat.clog 2 12
  exact le_antisymm (Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by decide)))
    ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (by decide))

/-- **`rustLayoutWords` at the profile of the Orchard key switch is 153**, the pad words of the
model and of the pad region `keySwitchOrchardAddresses`. A theorem about the Lean transcriptions
`rustLayoutWords` and `rustArity`; that they are the Rust's `Layout::words` and `arity` is a reading
(module docstring of `KeyProfilesOrder.lean`). -/
theorem keySwitchOrchard_rustLayoutWords (slackBits : ℕ) :
    rustLayoutWords (Profile.keySwitchOrchard slackBits) = 153 :=
  (rustLayoutWords_eq_padTotal _ (keySwitchOrchard_batched slackBits).group_pos
    fun _ => keySwitchOrchard_batchRounds slackBits).trans (keySwitchOrchard_padTotal slackBits)

variable {Stmt Wit HC Hd : Type} {header : Stmt → HC → Hd} (slackBits : ℕ)
  (O : PadOrder keySwitchOrchardAddresses.pallasWords)
  (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitchOrchard) (fq2 : Block → Fp64.Fq2) (Why :
      Type)
  (coord : F128 → Fin 128 → F128) (basis dual : Fin 128 → F128) (rho : F128) (g : F128ˣ)
  (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
    (Fin Geometry.keySwitchOrchard.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
    (Fin Geometry.keySwitchOrchard.pins → F128) →
    (Fin 17 → PallasBaseField) → Gate PallasBaseField)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
    (Fin Geometry.keySwitchOrchard.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
    (Fin Geometry.keySwitchOrchard.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
    (Fin Geometry.keySwitchOrchard.pins → F128) →
    List (Event (Profile.keySwitchOrchard slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 19 + 2 ^ 18)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitchOrchard.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- **The real game of the Orchard key switch for the order `O` of the pad words.**
`keySwitchOrchardProfileRealGame` with the prover built at pad addresses with the order `O`
(`keySwitchOrchardPallasOrderRealGame`). `keySwitchOrchardProfileRealGame` is the case
`PadOrder.draws`. -/
noncomputable def keySwitchOrchardOrderRealGame (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keySwitchOrchardPallasOrderRealGame (Fp := PallasBaseField) (p := Profile.keySwitchOrchard
      slackBits) R₀ fq2
    Why keySwitchOrchardAddresses O 124256 7 coord basis dual rho g 138 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO keySwitchOrchardSites stmt head
        hdr
    hdrO₁ hdrO₂ frame Satisfies (keySwitchOrchard_dataBlocks slackBits) x w c pre post

/-- **The simulated game of the Orchard key switch for the order `O` of the pad words.**
`keySwitchOrchardPallasOrderSimGame` at the same choices. Neither a witness nor the relation
`Satisfies` is an argument. -/
noncomputable def keySwitchOrchardOrderSimGame (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keySwitchOrchardPallasOrderSimGame (Fp := PallasBaseField) (p := Profile.keySwitchOrchard
      slackBits) R₀ fq2
    Why keySwitchOrchardAddresses O 124256 7 coord basis dual rho g 138 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO keySwitchOrchardSites stmt head
        hdr
    hdrO₁ hdrO₂ frame (keySwitchOrchard_dataBlocks slackBits) x c pre post

/-- **Zero knowledge of the designed prover at the profile of the Orchard key switch,
for every order of the Pallas pad words: the real and the simulated game are within `1 / 2 ^ 149`**,
for at most `2 ^ 10` attempts and `2 ^ 64` queries to each oracle before and after the proof.

Statement 3 of three; not hiding given the check and not completeness. It is
`keySwitchOrchard_profile_rom_finite_security` with the order `O` as a parameter. The hypotheses are
the same, word for word, and none mentions the order: **the facts on the compiled circuit `hshape`,
`hread`, `hcirc`, `hrel` and the limbs are assumed and proved for no circuit of Hinoki**. -/
theorem keySwitchOrchard_order_rom_finite_security
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 60)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 138 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 23)
    (hread : ∀ cx, (circuit cx).Below 15822080)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
        (Fin Geometry.keySwitchOrchard.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 24) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
        (Fin Geometry.keySwitchOrchard.pins → F128)) (w : Wit), Satisfies cx.stmt w →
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
      (keySwitchOrchardOrderRealGame slackBits O R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post)
      (keySwitchOrchardOrderSimGame slackBits O R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame x
        c pre post)
      (1 / 2 ^ 149) := by
  have hread' : ∀ cx, (circuit cx).Below keySwitchOrchardAddresses.firstBit := by
    rw [keySwitchOrchardAddresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.keySwitchOrchard slackBits)) rustCnt
      (schedule (Profile.keySwitchOrchard slackBits)) ≤ 2 ^ 16 := by
    rw [keySwitchOrchard_nRounds]
    exact hn
  exact keySwitchOrchard_order_rom_numeric_successOnly_finite_security
    (Fp := PallasBaseField) (p := Profile.keySwitchOrchard slackBits) R₀ fq2 Why
    keySwitchOrchardAddresses O 124256 7 coord basis dual rho g 138 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO keySwitchOrchardSites stmt head
        hdr
    hdrO₁ hdrO₂ frame (keySwitchOrchard_dataBlocks slackBits) (keySwitchOrchard_keyNumbers
        slackBits) D
    (show 2 ^ 7 ≤ 128 by norm_num) (show 7 ≤ 24 by norm_num) keySwitchOrchard_end_le
    (by decide +kernel) hslot hpos hwidth hlen hlimb hshape hread' hcirc hrel hall₀ hser hserO
    (keySwitchOrchardSites_sized slackBits)
    ((le_of_eq keySwitchOrchardCompactBits_length).trans (by norm_num)) (by norm_num) hn' hstmt
        hhead hhdr
      hhdrO₁
    hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **Completeness of the retry policy at the profile of the Orchard key switch, for
every order of the Pallas pad words**: the hashed prover with `c ≤ 2 ^ 10` attempts gives the
observer no proof with probability at most `(44 / 10 ^ 6) ^ c + 1 / 2 ^ 149`, with no hypothesis on
the positions.

Statement 2 of three; it is not hiding. It is `keySwitchOrchard_profile_exhaustion_prob_le` with the
order `O` as a parameter and the same hypotheses. -/
theorem keySwitchOrchard_order_exhaustion_prob_le
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 60)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 138 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 23)
    (hread : ∀ cx, (circuit cx).Below 15822080)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
        (Fin Geometry.keySwitchOrchard.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 24) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
        (Fin Geometry.keySwitchOrchard.pins → F128)) (w : Wit), Satisfies cx.stmt w →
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
    (keySwitchOrchardOrderRealGame slackBits O R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w c pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤
      (44 / 10 ^ 6) ^ c + 1 / 2 ^ 149 := by
  have hread' : ∀ cx, (circuit cx).Below keySwitchOrchardAddresses.firstBit := by
    rw [keySwitchOrchardAddresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.keySwitchOrchard slackBits)) rustCnt
      (schedule (Profile.keySwitchOrchard slackBits)) ≤ 2 ^ 16 := by
    rw [keySwitchOrchard_nRounds]
    exact hn
  have hsp : pallasStopCount (Profile.keySwitchOrchard slackBits) ≤ 2 ^ 16 := by
    rw [(keySwitchOrchard_stopCounts slackBits).1]
    norm_num
  have hsf : f128StopCount (Profile.keySwitchOrchard slackBits) ≤ 2 ^ 16 := by
    rw [(keySwitchOrchard_stopCounts slackBits).2]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact keySwitchOrchard_order_rom_exhaustion_tier2_prob_le
    (Fp := PallasBaseField) (p := Profile.keySwitchOrchard slackBits) R₀ fq2 Why
    keySwitchOrchardAddresses O 124256 7 coord basis dual rho g 138 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO keySwitchOrchardSites stmt head
        hdr
    hdrO₁ hdrO₂ frame (keySwitchOrchard_dataBlocks slackBits) (keySwitchOrchard_keyNumbers
        slackBits) D
    (show 2 ^ 7 ≤ 128 by norm_num) (show 7 ≤ 24 by norm_num) keySwitchOrchard_end_le
    (by decide +kernel) hslot hpos hwidth hlen hlimb hshape hread' hcirc hrel hall₀ hser hserO
    (keySwitchOrchardSites_sized slackBits)
    ((le_of_eq keySwitchOrchardCompactBits_length).trans (by norm_num)) (by norm_num)
    keySwitchOrchardCompactBits_le
    hn' hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw PALLAS_BASE_CARD (ZMod.card _)
    (by decide +kernel) (by decide +kernel) hc hpre hQ₁

/-- The simulator at the profile of the Orchard key switch returns a view for some randomness, for
every order of the pad words. `keySwitchOrchard_profile_sim_view_exists` with the order `O` as a
parameter; it has no hypothesis. -/
theorem keySwitchOrchard_order_sim_view_exists (x : Stmt) :
    ∃ ρ, keySwitchOrchardSimView (Fp := PallasBaseField) (p := Profile.keySwitchOrchard slackBits)
      (P := PadAddresses.pallasCompiledAt keySwitchOrchardAddresses O 124256 7 coord basis dual rho
          g
        fq2Quadratic 138 data pallasCanon 20 13 slots limbs gate circuit gateWeight
        bindWeight)
      fq2 Why keySwitchOrchardSites stmt head hdr hdrO₁ hdrO₂ frame R₀ ser serO
      (keySwitchOrchard_dataBlocks slackBits) x ρ ≠ none := by
  have hsp : pallasStopCount (Profile.keySwitchOrchard slackBits) ≤ 2 ^ 16 := by
    rw [(keySwitchOrchard_stopCounts slackBits).1]
    norm_num
  have hsf : f128StopCount (Profile.keySwitchOrchard slackBits) ≤ 2 ^ 16 := by
    rw [(keySwitchOrchard_stopCounts slackBits).2]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact keySwitchOrchard_sim_view_exists fq2 Why keySwitchOrchardSites stmt head hdr hdrO₁ hdrO₂
      frame R₀
    ser serO (keySwitchOrchard_dataBlocks slackBits) (keySwitchOrchardSites_sized slackBits)
    ((le_of_eq keySwitchOrchardCompactBits_length).trans (by norm_num)) (by norm_num)
    keySwitchOrchardCompactBits_le hsp hsf x PALLAS_BASE_CARD (ZMod.card _)
    (by decide +kernel) (by decide +kernel)

/-- **Zero knowledge of the designed prover at the profile of the Orchard key switch,
with the Pallas pad words at the Rust's word indices and the terms of the Pallas congruence in the
Rust's order: the real and the simulated game are within `1 / 2 ^ 149`.**
`keySwitchOrchard_order_rom_finite_security` at `keySwitchOrchardRustOrder`, with the hypotheses of
`keySwitchOrchard_profile_rom_finite_security`.

The model at this order has pad word `i` of the draws at word `(rustSlots p)[i]` of the pad region,
and the terms of the Pallas congruence, so their leaves in the trees of its three fingerprints, in
the order of the addresses (`PadAddresses.pallasAt_bridgeTerms`,
`PadAddresses.pallasAt_pallasCong_sorted`). That these are the indices and the order of the Rust is
a reading, made at `8fd5d966` and not repeated at `a71b2fe4`, of `masked_pallas.rs` and of
`pallas_bridge` (`PallasOrder.lean`), not a theorem about the Rust. **The facts on the compiled
circuit are assumed and proved for no circuit of Hinoki.** -/
theorem keySwitchOrchard_rust_rom_finite_security
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 60)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 138 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 23)
    (hread : ∀ cx, (circuit cx).Below 15822080)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
        (Fin Geometry.keySwitchOrchard.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 24) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
        (Fin Geometry.keySwitchOrchard.pins → F128)) (w : Wit), Satisfies cx.stmt w →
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
      (keySwitchOrchardOrderRealGame slackBits (keySwitchOrchardRustOrder slackBits) R₀ fq2 Why
          coord basis dual
        rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post)
      (keySwitchOrchardOrderSimGame slackBits (keySwitchOrchardRustOrder slackBits) R₀ fq2 Why coord
          basis dual
        rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame x
        c pre post)
      (1 / 2 ^ 149) :=
  keySwitchOrchard_order_rom_finite_security slackBits (keySwitchOrchardRustOrder slackBits) R₀ fq2
      Why coord
    basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt
    head hdr hdrO₁ hdrO₂ frame D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser
    hserO hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **Completeness of the retry policy at the profile of the Orchard key switch, with the Pallas pad
words at the Rust's word indices and the terms of the Pallas congruence in the Rust's order**: no
proof with probability at most `(44 / 10 ^ 6) ^ c + 1 / 2 ^ 149`.
`keySwitchOrchard_order_exhaustion_prob_le` at `keySwitchOrchardRustOrder`, with the hypotheses of
`keySwitchOrchard_profile_exhaustion_prob_le`. The model is that of
`keySwitchOrchard_rust_rom_finite_security`, and what is a reading is said there. -/
theorem keySwitchOrchard_rust_exhaustion_prob_le
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 60)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 138 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 23)
    (hread : ∀ cx, (circuit cx).Below 15822080)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
        (Fin Geometry.keySwitchOrchard.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 24) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitchOrchard.pins → F128))
        (Fin Geometry.keySwitchOrchard.pins → F128)) (w : Wit), Satisfies cx.stmt w →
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
    (keySwitchOrchardOrderRealGame slackBits (keySwitchOrchardRustOrder slackBits) R₀ fq2 Why coord
        basis dual
      rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w c pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤
      (44 / 10 ^ 6) ^ c + 1 / 2 ^ 149 :=
  keySwitchOrchard_order_exhaustion_prob_le slackBits (keySwitchOrchardRustOrder slackBits) R₀ fq2
      Why coord
    basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt
    head hdr hdrO₁ hdrO₂ frame D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser
    hserO hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hQ₁

/-- At the order of the draws the real game is `keySwitchOrchardProfileRealGame`. -/
theorem keySwitchOrchardOrderRealGame_draws (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    keySwitchOrchardOrderRealGame slackBits (PadOrder.draws _) R₀ fq2 Why coord basis dual rho g
        data
      slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
      hdrO₂ frame Satisfies x w c pre post =
      keySwitchOrchardProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
          gate
        circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post :=
  rfl

/-- At the order of the draws the simulated game is `keySwitchOrchardProfileSimGame`. -/
theorem keySwitchOrchardOrderSimGame_draws (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    keySwitchOrchardOrderSimGame slackBits (PadOrder.draws _) R₀ fq2 Why coord basis dual rho g data
        slots
      limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂
      frame x c pre post =
      keySwitchOrchardProfileSimGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
          gate
        circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame x c pre
        post :=
  rfl

end KeySwitchOrchard

end Recovery

end PQZcash.Hinoki.ZK
