module

public import PQZcash.Hinoki.ZK.KeyProfilesRom
public import PQZcash.Hinoki.ZK.KeyOpeningRomOrder

@[expose] public section

/-!
# The production profiles with the Pallas pad words in the order of the Rust

`KeyProfilesRom.lean` states zero knowledge and completeness at the five production profiles
for the prover built at pad addresses with the pad words of the Pallas reduction in the order
of the draws. The Rust places them in another order: the masked messages first, then the
words of the products (`rustSlots`, `PallasOrder.lean`, read at `8fd5d966`; `masked_pallas.rs`
is the same at `9e958c4c`, `notes/key-profiles-tz.md`, section 4). This file has the
statements for every order of the pad words and at the order of the Rust. Every statement here
holds for every head `head`, so in both orders of the transcript ("Both orders of the
transcript", `KeyOpeningRom.lean`).

## Results

At the three keys with a product sumcheck, IronwoodJoinSplit with two and with five inputs
and OrchardRecovery. The names are those of `joinSplit2`; the same hold with `joinSplit5` and
`orchardRecovery`.

* `joinSplit2RustOrder`: the order of the Rust in the pad region of the key, a `PadOrder`.
  `joinSplit2_rustOrder_slot`, `joinSplit2_rustOrder_ne_draws`: it is not the order of the
  draws.
* `joinSplit2_batchRounds`, `joinSplit2_rustLayoutWords`: the profile has `rustArity` of its
  products as its number of rounds of the product sumcheck, and `rustLayoutWords` is the 143
  words of the pad region (153 at `joinSplit5`). `rustArity` and `rustLayoutWords` are Lean
  transcriptions of the Rust's `arity` and `Layout::words`.
* `joinSplit2OrderRealGame`, `joinSplit2OrderSimGame`: the games of the key for an order `O`.
  At `PadOrder.draws` they are `joinSplit2ProfileRealGame` and `joinSplit2ProfileSimGame`
  (`joinSplit2OrderRealGame_draws`, `joinSplit2OrderSimGame_draws`).
* `joinSplit2_order_rom_finite_security` (`1 / 2 ^ 149`),
  `joinSplit2_order_exhaustion_prob_le`, `joinSplit2_order_sim_view_exists`: **the statements
  of `KeyProfilesRom.lean` for every order**, with the same hypotheses and the same numbers.
* `joinSplit2_rust_rom_finite_security`, `joinSplit2_rust_exhaustion_prob_le`: **the same at
  the order of the Rust.** The model there has the pad words at the Rust's word indices and
  the terms of the Pallas congruence, so their leaves in the trees of its three fingerprints,
  in the order of the addresses, as the Rust lists them (`PadAddresses.pallasAt_bridgeTerms`,
  `PadAddresses.pallasAt_pallasCong_sorted`, `PallasOrder.lean`).

At the two keys with one product, SaplingRecovery and the key switch authorization, the list
`rustSlots` is the order of the draws: `saplingRecovery_rustOrder`, `keySwitchKey_rustOrder`
state that `rustOrder` is `PadOrder.draws`, and `PadAddresses.pallasAt_rustOrder_of_single`
that the data `Pallas` at `rustOrder` is `PadAddresses.pallas`. No game at an order is defined
at these two keys. A game at `rustOrder` there is the game of `KeyProfilesRom.lean` by a
rewrite with the first equality, so `saplingRecovery_profile_rom_finite_security` and the
other statements of `KeyProfilesRom.lean` at these keys are statements at the order of the
Rust. `saplingRecovery_rustLayoutWords`, `keySwitchKey_rustLayoutWords`: `rustLayoutWords`, the
transcription of the Rust's `Layout::words`, is 43 and 31.

The three sections of the batched keys are written out in full, one per key, and maintained by
hand; they differ only in each key's numerals.

## What is hypothesis, and what is not shown

The hypotheses are those of `KeyProfilesRom.lean`: the facts on the compiled circuit and its
limbs, proved for no circuit of Hinoki; the trace-dual basis; the header, the encodings and
the budgets. The order adds none. That they hold together at each profile is
`exists_joinSplit2_profile_instance` and the others of `KeyProfilesRom.lean`: no hypothesis
mentions the order.

Not shown: that the Rust prover is the model at `rustOrder`. Three things are readings of the
Rust at `8fd5d966` and not theorems about it.

* `rustSlots` is the index arithmetic of `masked_pallas.rs`, and `rustArity` and
  `rustLayoutWords` are the Rust's `arity` and `Layout::words`. Review 10
  (`notes/review10.md`) compared `rustSlots` at every word of the five profiles with an
  independent transcription, and the other two with the Rust at the five keys and on synthetic
  profiles, outside the Lean.
* The weight that the Rust has at word `r` is the model's weight of the draw word at slot `r`.
* `pallas_bridge` lists the terms of the pad words by word index, and leaf `k` of a tree is at
  row `k` of its lane (`pcs/bitz/mod.rs:346-356`, `:303-312`, `:570-583`).

Review 10 compared the whole list of the terms, address and weight in order, with that of
`pallas_bridge` at the five profiles, with no mismatch. Both sides were Python transcriptions,
of the model and of the Rust, with the equality table (`eq_table` in the Rust, `eqW` in the
model) as one opaque function on both. So the convention of that table is not covered.

What is a theorem: at every order the model lists the terms by address, with the weight of the
draw word at each slot. In `KeyProfilesRom.lean`, at the three batched keys, the model has the
terms by address too, with the pad words at other addresses than the Rust's. The model is of
the designed prover with the fixed placement, at the opening of each key of the zero-suffix
layout (`KeyOpening.lean`).
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  FinalInstance CompElliptic.Fields.Pasta

open scoped ENNReal

/-! ## IronwoodJoinSplit with two inputs, at `2 ^ 16` words -/

section JoinSplit2

/-- **The order of the Rust at the profile of IronwoodJoinSplit with two inputs**: `rustOrder` in
the 143 slots of `joinSplit2Addresses`. -/
def joinSplit2RustOrder (slackBits : ℕ) : PadOrder joinSplit2Addresses.pallasWords :=
  rustOrder (Profile.joinSplit2 slackBits) joinSplit2Addresses.pallasWords
    (joinSplit2_batched slackBits).group_pos (joinSplit2_keyNumbers slackBits).pad

/-- At the profile of IronwoodJoinSplit with two inputs the Rust and the model place the pad words
differently. Pad word 78 of the draws, the first word of the first product, is word 93 of the Rust,
the first after the messages. Pad word 81 of the draws, the first factor of the second group, is
word 78 of the Rust. -/
theorem joinSplit2_rustOrder_slot (slackBits : ℕ) :
    (joinSplit2RustOrder slackBits).slot 78 = 93 ∧
      (joinSplit2RustOrder slackBits).slot 81 = 78 :=
  (by decide : (rustSlots (Profile.joinSplit2 0)).getD 78 78 = 93 ∧
    (rustSlots (Profile.joinSplit2 0)).getD 81 81 = 78)

/-- **At the profile of IronwoodJoinSplit with two inputs the order of the Rust is not the order of
the draws.** -/
theorem joinSplit2_rustOrder_ne_draws (slackBits : ℕ) :
    joinSplit2RustOrder slackBits ≠ PadOrder.draws _ := fun h => by
  have h1 := (joinSplit2_rustOrder_slot slackBits).1
  rw [h] at h1
  exact absurd h1 (by decide)

/-- The profile of IronwoodJoinSplit with two inputs has the number of rounds of the product
sumcheck of `rustArity`, the transcription of the Rust in this development: `batchRounds` is 4,
the `arity` of its 12 products. -/
theorem joinSplit2_batchRounds (slackBits : ℕ) :
    (Profile.joinSplit2 slackBits).batchRounds =
      rustArity (Profile.joinSplit2 slackBits).products := by
  change 4 = Nat.clog 2 12
  exact le_antisymm (Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by decide)))
    ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (by decide))

/-- **`rustLayoutWords` at the profile of IronwoodJoinSplit with two inputs is 143**, the pad words
of the model and of the pad region `joinSplit2Addresses`. A theorem about the Lean transcriptions
`rustLayoutWords` and `rustArity`; that they are the Rust's `Layout::words` and `arity` is a
reading (module docstring). -/
theorem joinSplit2_rustLayoutWords (slackBits : ℕ) :
    rustLayoutWords (Profile.joinSplit2 slackBits) = 143 :=
  (rustLayoutWords_eq_padTotal _ (joinSplit2_batched slackBits).group_pos
    fun _ => joinSplit2_batchRounds slackBits).trans (joinSplit2_padTotal slackBits)

variable {Stmt Wit HC Hd : Type} {header : Stmt → HC → Hd} (slackBits : ℕ)
  (O : PadOrder joinSplit2Addresses.pallasWords)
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
/-- `joinSplit2OrderRealGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. `joinSplit2OrderRealGame` is the case `PublicCheck.pruned`
(`joinSplit2OrderRealGameChk_pruned`). -/
noncomputable def joinSplit2OrderRealGameChk (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  joinSplit2PallasOrderRealGameChk (Fp := PallasBaseField) (p := Profile.joinSplit2 slackBits) R₀
    fq2 Why joinSplit2Addresses O 30047 7 coord basis dual rho g 37 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO joinSplit2Sites stmt head hdr
    hdrO₁ hdrO₂ frame Satisfies (joinSplit2_dataBlocks slackBits) x w c pre post

/-- **The real game of IronwoodJoinSplit with two inputs for the order `O` of the pad words.**
`joinSplit2ProfileRealGame` with the prover built at pad addresses with the order `O`
(`joinSplit2PallasOrderRealGame`). `joinSplit2ProfileRealGame` is the case `PadOrder.draws`. -/
noncomputable def joinSplit2OrderRealGame (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  joinSplit2PallasOrderRealGame (Fp := PallasBaseField) (p := Profile.joinSplit2 slackBits) R₀ fq2
    Why joinSplit2Addresses O 30047 7 coord basis dual rho g 37 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO joinSplit2Sites stmt head hdr
    hdrO₁ hdrO₂ frame Satisfies (joinSplit2_dataBlocks slackBits) x w c pre post

/-- At the pruned check, `joinSplit2OrderRealGameChk` is `joinSplit2OrderRealGame`. -/
theorem joinSplit2OrderRealGameChk_pruned (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    joinSplit2OrderRealGameChk (chk := PublicCheck.pruned joinSplit2S) slackBits O R₀ fq2 Why coord
        basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO
        stmt head hdr hdrO₁ hdrO₂ frame Satisfies x w c pre post =
      joinSplit2OrderRealGame slackBits O R₀ fq2 Why coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post :=
  rfl

variable [chk : PublicCheck joinSplit2S] in
/-- `joinSplit2OrderSimGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. Neither a witness nor the relation `Satisfies` is an argument.
`joinSplit2OrderSimGame` is the case `PublicCheck.pruned`. -/
noncomputable def joinSplit2OrderSimGameChk (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  joinSplit2PallasOrderSimGameChk (Fp := PallasBaseField) (p := Profile.joinSplit2 slackBits) R₀
    fq2 Why joinSplit2Addresses O 30047 7 coord basis dual rho g 37 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO joinSplit2Sites stmt head hdr
    hdrO₁ hdrO₂ frame (joinSplit2_dataBlocks slackBits) x c pre post

/-- **The simulated game of IronwoodJoinSplit with two inputs for the order `O` of the pad words.**
`joinSplit2PallasOrderSimGame` at the same choices. Neither a witness nor the relation
`Satisfies` is an argument. -/
noncomputable def joinSplit2OrderSimGame (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  joinSplit2OrderSimGameChk (chk := PublicCheck.pruned joinSplit2S) slackBits O R₀ fq2 Why coord
    basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt
    head hdr hdrO₁ hdrO₂ frame x c pre post

variable [chk : PublicCheck joinSplit2S] in
/-- `joinSplit2_order_rom_finite_security` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. **The facts on the compiled circuit are assumed and
proved for no circuit of Hinoki.** `joinSplit2_order_rom_finite_security` is the case
`PublicCheck.pruned`. -/
theorem joinSplit2_order_rom_chk_finite_security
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
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (joinSplit2OrderRealGameChk slackBits O R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post)
      (joinSplit2OrderSimGameChk slackBits O R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame x
        c pre post)
      (1 / 2 ^ 149) := by
  have hread' : ∀ cx, (circuit cx).Below joinSplit2Addresses.firstBit := by
    rw [joinSplit2Addresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.joinSplit2 slackBits)) rustCnt
      (schedule (Profile.joinSplit2 slackBits)) ≤ 2 ^ 16 := by
    rw [joinSplit2_nRounds]
    exact hn
  exact joinSplit2_order_rom_numeric_successOnly_chk_finite_security
    (Fp := PallasBaseField) (p := Profile.joinSplit2 slackBits) R₀ fq2 Why
    joinSplit2Addresses O 30047 7 coord basis dual rho g 37 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO joinSplit2Sites stmt head hdr
    hdrO₁ hdrO₂ frame (joinSplit2_dataBlocks slackBits) (joinSplit2_keyNumbers slackBits) D
    (show 2 ^ 7 ≤ 128 by norm_num) (show 7 ≤ 22 by norm_num) joinSplit2_end_le
    (by decide +kernel) hslot hpos hwidth hlen hlimb hshape hread' hcirc hrel hall₀ hser hserO
    (joinSplit2Sites_sized slackBits)
    ((le_of_eq joinSplit2CompactBits_length).trans (by norm_num)) (by norm_num) hn' hstmt hhead hhdr
    hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **Zero knowledge of the designed prover at the profile of IronwoodJoinSplit with two inputs, for
every order of the Pallas pad words: the real and the simulated game are within `1 / 2 ^ 149`**, for
at most `2 ^ 10` attempts and `2 ^ 64` queries to each oracle before and after the proof.

Statement 3 of three; not hiding given the check and not completeness. It is
`joinSplit2_profile_rom_finite_security` with the order `O` as a parameter. The hypotheses are the
same, word for word, and none mentions the order: **the facts on the compiled circuit `hshape`,
`hread`, `hcirc`, `hrel` and the limbs are assumed and proved for no circuit of Hinoki**. -/
theorem joinSplit2_order_rom_finite_security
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
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (joinSplit2OrderRealGame slackBits O R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post)
      (joinSplit2OrderSimGame slackBits O R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame x
        c pre post)
      (1 / 2 ^ 149) :=
  joinSplit2_order_rom_chk_finite_security (chk := PublicCheck.pruned joinSplit2S) slackBits O R₀
    fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂
    ser serO stmt head hdr hdrO₁ hdrO₂ frame D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel
    hall₀ hser hserO hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **Completeness of the retry policy at the profile of IronwoodJoinSplit with two inputs, for
every order of the Pallas pad words**: the hashed prover with `c ≤ 2 ^ 10` attempts gives the
observer no proof with probability at most `(101 / 10 ^ 6) ^ c + 1 / 2 ^ 149`, with no hypothesis on
the positions.

Statement 2 of three; it is not hiding. It is `joinSplit2_profile_exhaustion_prob_le` with the order
`O` as a parameter and the same hypotheses. -/
theorem joinSplit2_order_exhaustion_prob_le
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
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (joinSplit2OrderRealGame slackBits O R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w c pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤
      (101 / 10 ^ 6) ^ c + 1 / 2 ^ 149 := by
  have hread' : ∀ cx, (circuit cx).Below joinSplit2Addresses.firstBit := by
    rw [joinSplit2Addresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.joinSplit2 slackBits)) rustCnt
      (schedule (Profile.joinSplit2 slackBits)) ≤ 2 ^ 16 := by
    rw [joinSplit2_nRounds]
    exact hn
  have hsp : pallasStopCount (Profile.joinSplit2 slackBits) ≤ 2 ^ 16 := by
    rw [(joinSplit2_stopCounts slackBits).1]
    norm_num
  have hsf : f128StopCount (Profile.joinSplit2 slackBits) ≤ 2 ^ 16 := by
    rw [(joinSplit2_stopCounts slackBits).2]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact joinSplit2_order_rom_exhaustion_tier2_prob_le
    (Fp := PallasBaseField) (p := Profile.joinSplit2 slackBits) R₀ fq2 Why
    joinSplit2Addresses O 30047 7 coord basis dual rho g 37 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO joinSplit2Sites stmt head hdr
    hdrO₁ hdrO₂ frame (joinSplit2_dataBlocks slackBits) (joinSplit2_keyNumbers slackBits) D
    (show 2 ^ 7 ≤ 128 by norm_num) (show 7 ≤ 22 by norm_num) joinSplit2_end_le
    (by decide +kernel) hslot hpos hwidth hlen hlimb hshape hread' hcirc hrel hall₀ hser hserO
    (joinSplit2Sites_sized slackBits)
    ((le_of_eq joinSplit2CompactBits_length).trans (by norm_num)) (by norm_num)
    joinSplit2CompactBits_le
    hn' hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw PALLAS_BASE_CARD (ZMod.card _)
    (by decide +kernel) (by decide +kernel) hc hpre hQ₁

/-- The simulator at the profile of IronwoodJoinSplit with two inputs returns a view for some
randomness, for every order of the pad words. `joinSplit2_profile_sim_view_exists` with the order
`O` as a parameter; it has no hypothesis. -/
theorem joinSplit2_order_sim_view_exists (x : Stmt) :
    ∃ ρ, joinSplit2SimView (Fp := PallasBaseField) (p := Profile.joinSplit2 slackBits)
      (P := PadAddresses.pallasCompiledAt joinSplit2Addresses O 30047 7 coord basis dual rho g
        fq2Quadratic 37 data pallasCanon 20 13 slots limbs gate circuit gateWeight
        bindWeight)
      fq2 Why joinSplit2Sites stmt head hdr hdrO₁ hdrO₂ frame R₀ ser serO
      (joinSplit2_dataBlocks slackBits) x ρ ≠ none := by
  have hsp : pallasStopCount (Profile.joinSplit2 slackBits) ≤ 2 ^ 16 := by
    rw [(joinSplit2_stopCounts slackBits).1]
    norm_num
  have hsf : f128StopCount (Profile.joinSplit2 slackBits) ≤ 2 ^ 16 := by
    rw [(joinSplit2_stopCounts slackBits).2]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact joinSplit2_sim_view_exists fq2 Why joinSplit2Sites stmt head hdr hdrO₁ hdrO₂ frame R₀
    ser serO (joinSplit2_dataBlocks slackBits) (joinSplit2Sites_sized slackBits)
    ((le_of_eq joinSplit2CompactBits_length).trans (by norm_num)) (by norm_num)
    joinSplit2CompactBits_le hsp hsf x PALLAS_BASE_CARD (ZMod.card _)
    (by decide +kernel) (by decide +kernel)

variable [chk : PublicCheck joinSplit2S] in
/-- `joinSplit2_rust_rom_finite_security` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`, at `joinSplit2RustOrder`. That this is the Rust's
order is a reading (`KeyProfilesOrder.lean`). **The facts on the compiled circuit are assumed and
proved for no circuit of Hinoki.** `joinSplit2_rust_rom_finite_security` is the case
`PublicCheck.pruned`. -/
theorem joinSplit2_rust_rom_chk_finite_security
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
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (joinSplit2OrderRealGameChk slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis
        dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post)
      (joinSplit2OrderSimGameChk slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis
        dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame x
        c pre post)
      (1 / 2 ^ 149) :=
  joinSplit2_order_rom_chk_finite_security slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why
    coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
    serO stmt head hdr hdrO₁ hdrO₂ frame D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel
    hall₀ hser hserO hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **Zero knowledge of the designed prover at the profile of IronwoodJoinSplit with two inputs,
with the Pallas pad words at the Rust's word indices and the terms of the Pallas congruence in the
Rust's order: the real and the simulated game are within `1 / 2 ^ 149`.**
`joinSplit2_order_rom_finite_security` at `joinSplit2RustOrder`, with the hypotheses of
`joinSplit2_profile_rom_finite_security`.

The model at this order has pad word `i` of the draws at word `(rustSlots p)[i]` of the pad region,
and the terms of the Pallas congruence, so their leaves in the trees of its three fingerprints, in
the order of the addresses (`PadAddresses.pallasAt_bridgeTerms`,
`PadAddresses.pallasAt_pallasCong_sorted`). That these are the
indices and the order of the Rust at `8fd5d966` is a reading of `masked_pallas.rs` and of
`pallas_bridge` (`PallasOrder.lean`), not a theorem about the Rust. **The facts on the compiled
circuit are assumed and proved for no circuit of Hinoki.** -/
theorem joinSplit2_rust_rom_finite_security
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
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (joinSplit2OrderRealGame slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis dual
        rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post)
      (joinSplit2OrderSimGame slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis dual
        rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame x
        c pre post)
      (1 / 2 ^ 149) :=
  joinSplit2_rust_rom_chk_finite_security (chk := PublicCheck.pruned joinSplit2S) slackBits R₀ fq2
    Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
    serO stmt head hdr hdrO₁ hdrO₂ frame D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel
    hall₀ hser hserO hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **Completeness of the retry policy at the profile of IronwoodJoinSplit with two inputs, with the
Pallas pad words at the Rust's word indices and the terms of the Pallas congruence in the Rust's
order**: no proof with probability at most `(101 / 10 ^ 6) ^ c + 1 / 2 ^ 149`.
`joinSplit2_order_exhaustion_prob_le` at `joinSplit2RustOrder`, with the hypotheses of
`joinSplit2_profile_exhaustion_prob_le`. The model is that of `joinSplit2_rust_rom_finite_security`,
and what is a reading is said there. -/
theorem joinSplit2_rust_exhaustion_prob_le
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
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (joinSplit2OrderRealGame slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis dual
      rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w c pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤
      (101 / 10 ^ 6) ^ c + 1 / 2 ^ 149 :=
  joinSplit2_order_exhaustion_prob_le slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord
    basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt
    head hdr hdrO₁ hdrO₂ frame D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser
    hserO hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hQ₁

variable [chk : PublicCheck joinSplit2S] in
/-- `joinSplit2OrderRealGame_draws` for the check of a `PublicCheck`: at the order of the draws the
real game is `joinSplit2ProfileRealGameChk`. `joinSplit2OrderRealGame_draws` is the case
`PublicCheck.pruned`. -/
theorem joinSplit2OrderRealGameChk_draws (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    joinSplit2OrderRealGameChk slackBits (PadOrder.draws _) R₀ fq2 Why coord basis dual rho g data
      slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
      hdrO₂ frame Satisfies x w c pre post =
      joinSplit2ProfileRealGameChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post :=
  rfl

/-- At the order of the draws the real game is `joinSplit2ProfileRealGame`. -/
theorem joinSplit2OrderRealGame_draws (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    joinSplit2OrderRealGame slackBits (PadOrder.draws _) R₀ fq2 Why coord basis dual rho g data
      slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
      hdrO₂ frame Satisfies x w c pre post =
      joinSplit2ProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post :=
  joinSplit2OrderRealGameChk_draws (chk := PublicCheck.pruned joinSplit2S) slackBits R₀ fq2 Why
    coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
    serO stmt head hdr hdrO₁ hdrO₂ frame Satisfies x w c pre post

variable [chk : PublicCheck joinSplit2S] in
/-- `joinSplit2OrderSimGame_draws` for the check of a `PublicCheck`: at the order of the draws the
simulated game is `joinSplit2ProfileSimGameChk`. `joinSplit2OrderSimGame_draws` is the case
`PublicCheck.pruned`. -/
theorem joinSplit2OrderSimGameChk_draws (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    joinSplit2OrderSimGameChk slackBits (PadOrder.draws _) R₀ fq2 Why coord basis dual rho g data
      slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
      hdrO₂ frame x c pre post =
      joinSplit2ProfileSimGameChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame x
        c pre post :=
  rfl

/-- At the order of the draws the simulated game is `joinSplit2ProfileSimGame`. -/
theorem joinSplit2OrderSimGame_draws (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    joinSplit2OrderSimGame slackBits (PadOrder.draws _) R₀ fq2 Why coord basis dual rho g data slots
      limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂
      frame x c pre post =
      joinSplit2ProfileSimGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame x c pre
        post :=
  joinSplit2OrderSimGameChk_draws (chk := PublicCheck.pruned joinSplit2S) slackBits R₀ fq2 Why coord
    basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt
    head hdr hdrO₁ hdrO₂ frame x c pre post

end JoinSplit2

/-! ## OrchardRecovery, at `2 ^ 16` words -/

section OrchardRecovery

/-- **The order of the Rust at the profile of OrchardRecovery**: `rustOrder` in the 143 slots of
`orchardRecoveryAddresses`. -/
def orchardRecoveryRustOrder (slackBits : ℕ) : PadOrder orchardRecoveryAddresses.pallasWords :=
  rustOrder (Profile.orchardRecovery slackBits) orchardRecoveryAddresses.pallasWords
    (orchardRecovery_batched slackBits).group_pos (orchardRecovery_keyNumbers slackBits).pad

/-- At the profile of OrchardRecovery the Rust and the model place the pad words differently. Pad
word 78 of the draws, the first word of the first product, is word 93 of the Rust, the first after
the messages. Pad word 81 of the draws, the first factor of the second group, is word 78 of the
Rust. -/
theorem orchardRecovery_rustOrder_slot (slackBits : ℕ) :
    (orchardRecoveryRustOrder slackBits).slot 78 = 93 ∧
      (orchardRecoveryRustOrder slackBits).slot 81 = 78 :=
  (by decide : (rustSlots (Profile.orchardRecovery 0)).getD 78 78 = 93 ∧
    (rustSlots (Profile.orchardRecovery 0)).getD 81 81 = 78)

/-- **At the profile of OrchardRecovery the order of the Rust is not the order of the draws.** -/
theorem orchardRecovery_rustOrder_ne_draws (slackBits : ℕ) :
    orchardRecoveryRustOrder slackBits ≠ PadOrder.draws _ := fun h => by
  have h1 := (orchardRecovery_rustOrder_slot slackBits).1
  rw [h] at h1
  exact absurd h1 (by decide)

/-- The profile of OrchardRecovery has the number of rounds of the product sumcheck of
`rustArity`, the transcription of the Rust in this development: `batchRounds` is 4, the `arity`
of its 12 products. -/
theorem orchardRecovery_batchRounds (slackBits : ℕ) :
    (Profile.orchardRecovery slackBits).batchRounds =
      rustArity (Profile.orchardRecovery slackBits).products := by
  change 4 = Nat.clog 2 12
  exact le_antisymm (Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by decide)))
    ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (by decide))

/-- **`rustLayoutWords` at the profile of OrchardRecovery is 143**, the pad words of the model and
of the pad region `orchardRecoveryAddresses`. A theorem about the Lean transcriptions
`rustLayoutWords` and `rustArity`; that they are the Rust's `Layout::words` and `arity` is a
reading (module docstring). -/
theorem orchardRecovery_rustLayoutWords (slackBits : ℕ) :
    rustLayoutWords (Profile.orchardRecovery slackBits) = 143 :=
  (rustLayoutWords_eq_padTotal _ (orchardRecovery_batched slackBits).group_pos
    fun _ => orchardRecovery_batchRounds slackBits).trans (orchardRecovery_padTotal slackBits)

variable {Stmt Wit HC Hd : Type} {header : Stmt → HC → Hd} (slackBits : ℕ)
  (O : PadOrder orchardRecoveryAddresses.pallasWords)
  (R₀ : HeaderReading Stmt HC Hd header Geometry.orchardRecovery) (fq2 : Block → Fp64.Fq2)
  (Why : Type)
  (coord : F128 → Fin 128 → F128) (basis dual : Fin 128 → F128) (rho : F128) (g : F128ˣ)
  (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
    (Fin Geometry.orchardRecovery.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
    (Fin Geometry.orchardRecovery.pins → F128) →
    (Fin 16 → PallasBaseField) → Gate PallasBaseField)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
    (Fin Geometry.orchardRecovery.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
    (Fin Geometry.orchardRecovery.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
    (Fin Geometry.orchardRecovery.pins → F128) →
    List (Event (Profile.orchardRecovery slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.orchardRecovery.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- **The real game of OrchardRecovery for the order `O` of the pad words.**
`orchardRecoveryProfileRealGame` with the prover built at pad addresses with the order `O`
(`orchardRecoveryPallasOrderRealGame`). `orchardRecoveryProfileRealGame` is the case
`PadOrder.draws`. -/
noncomputable def orchardRecoveryOrderRealGame (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  orchardRecoveryPallasOrderRealGame (Fp := PallasBaseField)
    (p := Profile.orchardRecovery slackBits) R₀ fq2 Why orchardRecoveryAddresses O 33632 7 coord
    basis dual rho g 64 data pallasCanon 20 13 slots limbs gate circuit gateWeight bindWeight
    paths₁ paths₂ ser serO orchardRecoverySites stmt head hdr
    hdrO₁ hdrO₂ frame Satisfies (orchardRecovery_dataBlocks slackBits) x w c pre post

/-- **The simulated game of OrchardRecovery for the order `O` of the pad words.**
`orchardRecoveryPallasOrderSimGame` at the same choices. Neither a witness nor the relation
`Satisfies` is an argument. -/
noncomputable def orchardRecoveryOrderSimGame (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  orchardRecoveryPallasOrderSimGame (Fp := PallasBaseField)
    (p := Profile.orchardRecovery slackBits) R₀ fq2 Why orchardRecoveryAddresses O 33632 7 coord
    basis dual rho g 64 data pallasCanon 20 13 slots limbs gate circuit gateWeight bindWeight
    paths₁ paths₂ ser serO orchardRecoverySites stmt head hdr
    hdrO₁ hdrO₂ frame (orchardRecovery_dataBlocks slackBits) x c pre post

/-- **Zero knowledge of the designed prover at the profile of OrchardRecovery, for every order of
the Pallas pad words: the real and the simulated game are within `1 / 2 ^ 149`**, for at most `2 ^
10` attempts and `2 ^ 64` queries to each oracle before and after the proof.

Statement 3 of three; not hiding given the check and not completeness. It is
`orchardRecovery_profile_rom_finite_security` with the order `O` as a parameter. The hypotheses are
the same, word for word, and none mentions the order: **the facts on the compiled circuit `hshape`,
`hread`, `hcirc`, `hrel` and the limbs are assumed and proved for no circuit of Hinoki**. -/
theorem orchardRecovery_order_rom_finite_security
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 59)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 64 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 15)
    (hread : ∀ cx, (circuit cx).Below 4243968)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
        (Fin Geometry.orchardRecovery.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 23) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
        (Fin Geometry.orchardRecovery.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 16 → PallasBaseField,
        gateSum [2, 3, 4, 5, 3] 15
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 732 ≤ 2 ^ 16)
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
      (orchardRecoveryOrderRealGame slackBits O R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post)
      (orchardRecoveryOrderSimGame slackBits O R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame x
        c pre post)
      (1 / 2 ^ 149) := by
  have hread' : ∀ cx, (circuit cx).Below orchardRecoveryAddresses.firstBit := by
    rw [orchardRecoveryAddresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.orchardRecovery slackBits)) rustCnt
      (schedule (Profile.orchardRecovery slackBits)) ≤ 2 ^ 16 := by
    rw [orchardRecovery_nRounds]
    exact hn
  exact orchardRecovery_order_rom_numeric_successOnly_finite_security
    (Fp := PallasBaseField) (p := Profile.orchardRecovery slackBits) R₀ fq2 Why
    orchardRecoveryAddresses O 33632 7 coord basis dual rho g 64 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO orchardRecoverySites stmt head
    hdr hdrO₁ hdrO₂ frame (orchardRecovery_dataBlocks slackBits) (orchardRecovery_keyNumbers
    slackBits) D
    (show 2 ^ 7 ≤ 128 by norm_num) (show 7 ≤ 23 by norm_num) orchardRecovery_end_le
    (by decide +kernel) hslot hpos hwidth hlen hlimb hshape hread' hcirc hrel hall₀ hser hserO
    (orchardRecoverySites_sized slackBits)
    ((le_of_eq orchardRecoveryCompactBits_length).trans (by norm_num)) (by norm_num) hn' hstmt hhead
      hhdr hhdrO₁
    hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **Completeness of the retry policy at the profile of OrchardRecovery, for every order of the
Pallas pad words**: the hashed prover with `c ≤ 2 ^ 10` attempts gives the observer no proof with
probability at most `(115 / 10 ^ 6) ^ c + 1 / 2 ^ 149`, with no hypothesis on the positions.

Statement 2 of three; it is not hiding. It is `orchardRecovery_profile_exhaustion_prob_le` with the
order `O` as a parameter and the same hypotheses. -/
theorem orchardRecovery_order_exhaustion_prob_le
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 59)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 64 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 15)
    (hread : ∀ cx, (circuit cx).Below 4243968)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
        (Fin Geometry.orchardRecovery.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 23) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
        (Fin Geometry.orchardRecovery.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 16 → PallasBaseField,
        gateSum [2, 3, 4, 5, 3] 15
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 732 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (orchardRecoveryOrderRealGame slackBits O R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w c pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤
      (115 / 10 ^ 6) ^ c + 1 / 2 ^ 149 := by
  have hread' : ∀ cx, (circuit cx).Below orchardRecoveryAddresses.firstBit := by
    rw [orchardRecoveryAddresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.orchardRecovery slackBits)) rustCnt
      (schedule (Profile.orchardRecovery slackBits)) ≤ 2 ^ 16 := by
    rw [orchardRecovery_nRounds]
    exact hn
  have hsp : pallasStopCount (Profile.orchardRecovery slackBits) ≤ 2 ^ 16 := by
    rw [(orchardRecovery_stopCounts slackBits).1]
    norm_num
  have hsf : f128StopCount (Profile.orchardRecovery slackBits) ≤ 2 ^ 16 := by
    rw [(orchardRecovery_stopCounts slackBits).2]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact orchardRecovery_order_rom_exhaustion_tier2_prob_le
    (Fp := PallasBaseField) (p := Profile.orchardRecovery slackBits) R₀ fq2 Why
    orchardRecoveryAddresses O 33632 7 coord basis dual rho g 64 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO orchardRecoverySites stmt head
    hdr hdrO₁ hdrO₂ frame (orchardRecovery_dataBlocks slackBits) (orchardRecovery_keyNumbers
    slackBits) D
    (show 2 ^ 7 ≤ 128 by norm_num) (show 7 ≤ 23 by norm_num) orchardRecovery_end_le
    (by decide +kernel) hslot hpos hwidth hlen hlimb hshape hread' hcirc hrel hall₀ hser hserO
    (orchardRecoverySites_sized slackBits)
    ((le_of_eq orchardRecoveryCompactBits_length).trans (by norm_num)) (by norm_num)
    orchardRecoveryCompactBits_le
    hn' hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw PALLAS_BASE_CARD (ZMod.card _)
    (by decide +kernel) (by decide +kernel) hc hpre hQ₁

/-- The simulator at the profile of OrchardRecovery returns a view for some randomness, for every
order of the pad words. `orchardRecovery_profile_sim_view_exists` with the order `O` as a parameter;
it has no hypothesis. -/
theorem orchardRecovery_order_sim_view_exists (x : Stmt) :
    ∃ ρ, orchardRecoverySimView (Fp := PallasBaseField) (p := Profile.orchardRecovery slackBits)
      (P := PadAddresses.pallasCompiledAt orchardRecoveryAddresses O 33632 7 coord basis dual rho g
        fq2Quadratic 64 data pallasCanon 20 13 slots limbs gate circuit gateWeight
        bindWeight)
      fq2 Why orchardRecoverySites stmt head hdr hdrO₁ hdrO₂ frame R₀ ser serO
      (orchardRecovery_dataBlocks slackBits) x ρ ≠ none := by
  have hsp : pallasStopCount (Profile.orchardRecovery slackBits) ≤ 2 ^ 16 := by
    rw [(orchardRecovery_stopCounts slackBits).1]
    norm_num
  have hsf : f128StopCount (Profile.orchardRecovery slackBits) ≤ 2 ^ 16 := by
    rw [(orchardRecovery_stopCounts slackBits).2]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact orchardRecovery_sim_view_exists fq2 Why orchardRecoverySites stmt head hdr hdrO₁ hdrO₂ frame
    R₀ ser serO (orchardRecovery_dataBlocks slackBits) (orchardRecoverySites_sized slackBits)
    ((le_of_eq orchardRecoveryCompactBits_length).trans (by norm_num)) (by norm_num)
    orchardRecoveryCompactBits_le hsp hsf x PALLAS_BASE_CARD (ZMod.card _)
    (by decide +kernel) (by decide +kernel)

/-- **Zero knowledge of the designed prover at the profile of OrchardRecovery, with the Pallas pad
words at the Rust's word indices and the terms of the Pallas congruence in the Rust's order: the
real and the simulated game are within `1 / 2 ^ 149`.** `orchardRecovery_order_rom_finite_security`
at `orchardRecoveryRustOrder`, with the hypotheses of `orchardRecovery_profile_rom_finite_security`.

The model at this order has pad word `i` of the draws at word `(rustSlots p)[i]` of the pad region,
and the terms of the Pallas congruence, so their leaves in the trees of its three fingerprints, in
the order of the addresses (`PadAddresses.pallasAt_bridgeTerms`,
`PadAddresses.pallasAt_pallasCong_sorted`). That these are the
indices and the order of the Rust at `8fd5d966` is a reading of `masked_pallas.rs` and of
`pallas_bridge` (`PallasOrder.lean`), not a theorem about the Rust. **The facts on the compiled
circuit are assumed and proved for no circuit of Hinoki.** -/
theorem orchardRecovery_rust_rom_finite_security
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 59)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 64 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 15)
    (hread : ∀ cx, (circuit cx).Below 4243968)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
        (Fin Geometry.orchardRecovery.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 23) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
        (Fin Geometry.orchardRecovery.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 16 → PallasBaseField,
        gateSum [2, 3, 4, 5, 3] 15
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 732 ≤ 2 ^ 16)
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
      (orchardRecoveryOrderRealGame slackBits (orchardRecoveryRustOrder slackBits) R₀ fq2 Why coord
        basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post)
      (orchardRecoveryOrderSimGame slackBits (orchardRecoveryRustOrder slackBits) R₀ fq2 Why coord
        basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame x
        c pre post)
      (1 / 2 ^ 149) :=
  orchardRecovery_order_rom_finite_security slackBits (orchardRecoveryRustOrder slackBits) R₀ fq2
    Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
    serO stmt head hdr hdrO₁ hdrO₂ frame D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel
    hall₀ hser hserO hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **Completeness of the retry policy at the profile of OrchardRecovery, with the Pallas pad words
at the Rust's word indices and the terms of the Pallas congruence in the Rust's order**: no proof
with probability at most `(115 / 10 ^ 6) ^ c + 1 / 2 ^ 149`.
`orchardRecovery_order_exhaustion_prob_le` at `orchardRecoveryRustOrder`, with the hypotheses of
`orchardRecovery_profile_exhaustion_prob_le`. The model is that of
`orchardRecovery_rust_rom_finite_security`, and what is a reading is said there. -/
theorem orchardRecovery_rust_exhaustion_prob_le
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 59)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 64 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 15)
    (hread : ∀ cx, (circuit cx).Below 4243968)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
        (Fin Geometry.orchardRecovery.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 23) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
        (Fin Geometry.orchardRecovery.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 16 → PallasBaseField,
        gateSum [2, 3, 4, 5, 3] 15
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 732 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (orchardRecoveryOrderRealGame slackBits (orchardRecoveryRustOrder slackBits) R₀ fq2 Why coord
      basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w c pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤
      (115 / 10 ^ 6) ^ c + 1 / 2 ^ 149 :=
  orchardRecovery_order_exhaustion_prob_le slackBits (orchardRecoveryRustOrder slackBits) R₀ fq2 Why
    coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
    serO stmt head hdr hdrO₁ hdrO₂ frame D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel
    hall₀ hser hserO hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hQ₁

/-- At the order of the draws the real game is `orchardRecoveryProfileRealGame`. -/
theorem orchardRecoveryOrderRealGame_draws (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    orchardRecoveryOrderRealGame slackBits (PadOrder.draws _) R₀ fq2 Why coord basis dual rho g data
      slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
      hdrO₂ frame Satisfies x w c pre post =
      orchardRecoveryProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post :=
  rfl

/-- At the order of the draws the simulated game is `orchardRecoveryProfileSimGame`. -/
theorem orchardRecoveryOrderSimGame_draws (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    orchardRecoveryOrderSimGame slackBits (PadOrder.draws _) R₀ fq2 Why coord basis dual rho g data
      slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
      hdrO₂ frame x c pre post =
      orchardRecoveryProfileSimGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame x
        c pre post :=
  rfl

end OrchardRecovery

/-! ## IronwoodJoinSplit with five inputs, at `2 ^ 17` words -/

section JoinSplit5

/-- **The order of the Rust at the profile of IronwoodJoinSplit with five inputs**: `rustOrder` in
the 153 slots of `joinSplit5Addresses`. -/
def joinSplit5RustOrder (slackBits : ℕ) : PadOrder joinSplit5Addresses.pallasWords :=
  rustOrder (Profile.joinSplit5 slackBits) joinSplit5Addresses.pallasWords
    (joinSplit5_batched slackBits).group_pos (joinSplit5_keyNumbers slackBits).pad

/-- At the profile of IronwoodJoinSplit with five inputs the Rust and the model place the pad words
differently. Pad word 88 of the draws, the first word of the first product, is word 103 of the Rust,
the first after the messages. Pad word 91 of the draws, the first factor of the second group, is
word 88 of the Rust. -/
theorem joinSplit5_rustOrder_slot (slackBits : ℕ) :
    (joinSplit5RustOrder slackBits).slot 88 = 103 ∧
      (joinSplit5RustOrder slackBits).slot 91 = 88 :=
  (by decide : (rustSlots (Profile.joinSplit5 0)).getD 88 88 = 103 ∧
    (rustSlots (Profile.joinSplit5 0)).getD 91 91 = 88)

/-- **At the profile of IronwoodJoinSplit with five inputs the order of the Rust is not the order of
the draws.** -/
theorem joinSplit5_rustOrder_ne_draws (slackBits : ℕ) :
    joinSplit5RustOrder slackBits ≠ PadOrder.draws _ := fun h => by
  have h1 := (joinSplit5_rustOrder_slot slackBits).1
  rw [h] at h1
  exact absurd h1 (by decide)

/-- The profile of IronwoodJoinSplit with five inputs has the number of rounds of the product
sumcheck of `rustArity`, the transcription of the Rust in this development: `batchRounds` is 4,
the `arity` of its 12 products. -/
theorem joinSplit5_batchRounds (slackBits : ℕ) :
    (Profile.joinSplit5 slackBits).batchRounds =
      rustArity (Profile.joinSplit5 slackBits).products := by
  change 4 = Nat.clog 2 12
  exact le_antisymm (Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by decide)))
    ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (by decide))

/-- **`rustLayoutWords` at the profile of IronwoodJoinSplit with five inputs is 153**, the pad words
of the model and of the pad region `joinSplit5Addresses`. A theorem about the Lean transcriptions
`rustLayoutWords` and `rustArity`; that they are the Rust's `Layout::words` and `arity` is a
reading (module docstring). -/
theorem joinSplit5_rustLayoutWords (slackBits : ℕ) :
    rustLayoutWords (Profile.joinSplit5 slackBits) = 153 :=
  (rustLayoutWords_eq_padTotal _ (joinSplit5_batched slackBits).group_pos
    fun _ => joinSplit5_batchRounds slackBits).trans (joinSplit5_padTotal slackBits)

variable {Stmt Wit HC Hd : Type} {header : Stmt → HC → Hd} (slackBits : ℕ)
  (O : PadOrder joinSplit5Addresses.pallasWords)
  (R₀ : HeaderReading Stmt HC Hd header Geometry.joinSplit5) (fq2 : Block → Fp64.Fq2) (Why : Type)
  (coord : F128 → Fin 128 → F128) (basis dual : Fin 128 → F128) (rho : F128) (g : F128ˣ)
  (data : Stmt → Wit → ℕ → Bool) (slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
    (Fin Geometry.joinSplit5.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
    (Fin Geometry.joinSplit5.pins → F128) →
    (Fin 16 → PallasBaseField) → Gate PallasBaseField)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
    (Fin Geometry.joinSplit5.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
    (Fin Geometry.joinSplit5.pins → F128) →
    List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
    (Fin Geometry.joinSplit5.pins → F128) →
    List (Event (Profile.joinSplit5 slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 19 + 2 ^ 18)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.joinSplit5.pins → F128)
    (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- **The real game of IronwoodJoinSplit with five inputs for the order `O` of the pad words.**
`joinSplit5ProfileRealGame` with the prover built at pad addresses with the order `O`
(`joinSplit5PallasOrderRealGame`). `joinSplit5ProfileRealGame` is the case `PadOrder.draws`. -/
noncomputable def joinSplit5OrderRealGame (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  joinSplit5PallasOrderRealGame (Fp := PallasBaseField) (p := Profile.joinSplit5 slackBits) R₀ fq2
    Why joinSplit5Addresses O 68389 7 coord basis dual rho g 79 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO joinSplit5Sites stmt head hdr
    hdrO₁ hdrO₂ frame Satisfies (joinSplit5_dataBlocks slackBits) x w c pre post

/-- **The simulated game of IronwoodJoinSplit with five inputs for the order `O` of the pad words.**
`joinSplit5PallasOrderSimGame` at the same choices. Neither a witness nor the relation
`Satisfies` is an argument. -/
noncomputable def joinSplit5OrderSimGame (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  joinSplit5PallasOrderSimGame (Fp := PallasBaseField) (p := Profile.joinSplit5 slackBits) R₀ fq2
    Why joinSplit5Addresses O 68389 7 coord basis dual rho g 79 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO joinSplit5Sites stmt head hdr
    hdrO₁ hdrO₂ frame (joinSplit5_dataBlocks slackBits) x c pre post

/-- **Zero knowledge of the designed prover at the profile of IronwoodJoinSplit with five inputs,
for every order of the Pallas pad words: the real and the simulated game are within `1 / 2 ^ 149`**,
for at most `2 ^ 10` attempts and `2 ^ 64` queries to each oracle before and after the proof.

Statement 3 of three; not hiding given the check and not completeness. It is
`joinSplit5_profile_rom_finite_security` with the order `O` as a parameter. The hypotheses are the
same, word for word, and none mentions the order: **the facts on the compiled circuit `hshape`,
`hread`, `hcirc`, `hrel` and the limbs are assumed and proved for no circuit of Hinoki**. -/
theorem joinSplit5_order_rom_finite_security
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 59)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 79 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 22)
    (hread : ∀ cx, (circuit cx).Below 8686208)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
        (Fin Geometry.joinSplit5.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 24) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
        (Fin Geometry.joinSplit5.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 16 → PallasBaseField,
        gateSum [2, 3, 4, 5, 3] 17
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 764 ≤ 2 ^ 16)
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
      (joinSplit5OrderRealGame slackBits O R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post)
      (joinSplit5OrderSimGame slackBits O R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame x
        c pre post)
      (1 / 2 ^ 149) := by
  have hread' : ∀ cx, (circuit cx).Below joinSplit5Addresses.firstBit := by
    rw [joinSplit5Addresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.joinSplit5 slackBits)) rustCnt
      (schedule (Profile.joinSplit5 slackBits)) ≤ 2 ^ 16 := by
    rw [joinSplit5_nRounds]
    exact hn
  exact joinSplit5_order_rom_numeric_successOnly_finite_security
    (Fp := PallasBaseField) (p := Profile.joinSplit5 slackBits) R₀ fq2 Why
    joinSplit5Addresses O 68389 7 coord basis dual rho g 79 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO joinSplit5Sites stmt head hdr
    hdrO₁ hdrO₂ frame (joinSplit5_dataBlocks slackBits) (joinSplit5_keyNumbers slackBits) D
    (show 2 ^ 7 ≤ 128 by norm_num) (show 7 ≤ 24 by norm_num) joinSplit5_end_le
    (by decide +kernel) hslot hpos hwidth hlen hlimb hshape hread' hcirc hrel hall₀ hser hserO
    (joinSplit5Sites_sized slackBits)
    ((le_of_eq joinSplit5CompactBits_length).trans (by norm_num)) (by norm_num) hn' hstmt hhead hhdr
      hhdrO₁
    hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **Completeness of the retry policy at the profile of IronwoodJoinSplit with five inputs, for
every order of the Pallas pad words**: the hashed prover with `c ≤ 2 ^ 10` attempts gives the
observer no proof with probability at most `(30 / 10 ^ 6) ^ c + 1 / 2 ^ 149`, with no hypothesis on
the positions.

Statement 2 of three; it is not hiding. It is `joinSplit5_profile_exhaustion_prob_le` with the order
`O` as a parameter and the same hypotheses. -/
theorem joinSplit5_order_exhaustion_prob_le
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 59)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 79 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 22)
    (hread : ∀ cx, (circuit cx).Below 8686208)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
        (Fin Geometry.joinSplit5.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 24) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
        (Fin Geometry.joinSplit5.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 16 → PallasBaseField,
        gateSum [2, 3, 4, 5, 3] 17
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 764 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (joinSplit5OrderRealGame slackBits O R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w c pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤
      (30 / 10 ^ 6) ^ c + 1 / 2 ^ 149 := by
  have hread' : ∀ cx, (circuit cx).Below joinSplit5Addresses.firstBit := by
    rw [joinSplit5Addresses_starts.1]
    exact hread
  have hn' : R₀.nh + nRounds (kind (Profile.joinSplit5 slackBits)) rustCnt
      (schedule (Profile.joinSplit5 slackBits)) ≤ 2 ^ 16 := by
    rw [joinSplit5_nRounds]
    exact hn
  have hsp : pallasStopCount (Profile.joinSplit5 slackBits) ≤ 2 ^ 16 := by
    rw [(joinSplit5_stopCounts slackBits).1]
    norm_num
  have hsf : f128StopCount (Profile.joinSplit5 slackBits) ≤ 2 ^ 16 := by
    rw [(joinSplit5_stopCounts slackBits).2]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact joinSplit5_order_rom_exhaustion_tier2_prob_le
    (Fp := PallasBaseField) (p := Profile.joinSplit5 slackBits) R₀ fq2 Why
    joinSplit5Addresses O 68389 7 coord basis dual rho g 79 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO joinSplit5Sites stmt head hdr
    hdrO₁ hdrO₂ frame (joinSplit5_dataBlocks slackBits) (joinSplit5_keyNumbers slackBits) D
    (show 2 ^ 7 ≤ 128 by norm_num) (show 7 ≤ 24 by norm_num) joinSplit5_end_le
    (by decide +kernel) hslot hpos hwidth hlen hlimb hshape hread' hcirc hrel hall₀ hser hserO
    (joinSplit5Sites_sized slackBits)
    ((le_of_eq joinSplit5CompactBits_length).trans (by norm_num)) (by norm_num)
    joinSplit5CompactBits_le
    hn' hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw PALLAS_BASE_CARD (ZMod.card _)
    (by decide +kernel) (by decide +kernel) hc hpre hQ₁

/-- The simulator at the profile of IronwoodJoinSplit with five inputs returns a view for some
randomness, for every order of the pad words. `joinSplit5_profile_sim_view_exists` with the order
`O` as a parameter; it has no hypothesis. -/
theorem joinSplit5_order_sim_view_exists (x : Stmt) :
    ∃ ρ, joinSplit5SimView (Fp := PallasBaseField) (p := Profile.joinSplit5 slackBits)
      (P := PadAddresses.pallasCompiledAt joinSplit5Addresses O 68389 7 coord basis dual rho g
        fq2Quadratic 79 data pallasCanon 20 13 slots limbs gate circuit gateWeight
        bindWeight)
      fq2 Why joinSplit5Sites stmt head hdr hdrO₁ hdrO₂ frame R₀ ser serO
      (joinSplit5_dataBlocks slackBits) x ρ ≠ none := by
  have hsp : pallasStopCount (Profile.joinSplit5 slackBits) ≤ 2 ^ 16 := by
    rw [(joinSplit5_stopCounts slackBits).1]
    norm_num
  have hsf : f128StopCount (Profile.joinSplit5 slackBits) ≤ 2 ^ 16 := by
    rw [(joinSplit5_stopCounts slackBits).2]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact joinSplit5_sim_view_exists fq2 Why joinSplit5Sites stmt head hdr hdrO₁ hdrO₂ frame R₀
    ser serO (joinSplit5_dataBlocks slackBits) (joinSplit5Sites_sized slackBits)
    ((le_of_eq joinSplit5CompactBits_length).trans (by norm_num)) (by norm_num)
    joinSplit5CompactBits_le hsp hsf x PALLAS_BASE_CARD (ZMod.card _)
    (by decide +kernel) (by decide +kernel)

/-- **Zero knowledge of the designed prover at the profile of IronwoodJoinSplit with five inputs,
with the Pallas pad words at the Rust's word indices and the terms of the Pallas congruence in the
Rust's order: the real and the simulated game are within `1 / 2 ^ 149`.**
`joinSplit5_order_rom_finite_security` at `joinSplit5RustOrder`, with the hypotheses of
`joinSplit5_profile_rom_finite_security`.

The model at this order has pad word `i` of the draws at word `(rustSlots p)[i]` of the pad region,
and the terms of the Pallas congruence, so their leaves in the trees of its three fingerprints, in
the order of the addresses (`PadAddresses.pallasAt_bridgeTerms`,
`PadAddresses.pallasAt_pallasCong_sorted`). That these are the
indices and the order of the Rust at `8fd5d966` is a reading of `masked_pallas.rs` and of
`pallas_bridge` (`PallasOrder.lean`), not a theorem about the Rust. **The facts on the compiled
circuit are assumed and proved for no circuit of Hinoki.** -/
theorem joinSplit5_rust_rom_finite_security
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 59)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 79 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 22)
    (hread : ∀ cx, (circuit cx).Below 8686208)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
        (Fin Geometry.joinSplit5.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 24) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
        (Fin Geometry.joinSplit5.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 16 → PallasBaseField,
        gateSum [2, 3, 4, 5, 3] 17
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 764 ≤ 2 ^ 16)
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
      (joinSplit5OrderRealGame slackBits (joinSplit5RustOrder slackBits) R₀ fq2 Why coord basis dual
        rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post)
      (joinSplit5OrderSimGame slackBits (joinSplit5RustOrder slackBits) R₀ fq2 Why coord basis dual
        rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame x
        c pre post)
      (1 / 2 ^ 149) :=
  joinSplit5_order_rom_finite_security slackBits (joinSplit5RustOrder slackBits) R₀ fq2 Why coord
    basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt
    head hdr hdrO₁ hdrO₂ frame D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser
    hserO hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

/-- **Completeness of the retry policy at the profile of IronwoodJoinSplit with five inputs, with
the Pallas pad words at the Rust's word indices and the terms of the Pallas congruence in the Rust's
order**: no proof with probability at most `(30 / 10 ^ 6) ^ c + 1 / 2 ^ 149`.
`joinSplit5_order_exhaustion_prob_le` at `joinSplit5RustOrder`, with the hypotheses of
`joinSplit5_profile_exhaustion_prob_le`. The model is that of `joinSplit5_rust_rom_finite_security`,
and what is a reading is said there. -/
theorem joinSplit5_rust_exhaustion_prob_le
    {Satisfies : Stmt → Wit → Prop} (D : DualBasis 128 coord basis dual rho)
    (hslot : ∀ cx, ∀ l ∈ limbs cx, l.slot < slots)
    (hpos : ∀ cx, ∀ l ∈ limbs cx, l.pos + 13 ≤ 25)
    (hwidth : ∀ cx, ∀ l ∈ limbs cx, l.width ≤ 20)
    (hlen : ∀ cx, (limbs cx).length * (2 ^ 20 - 1) ^ 2 < 2 ^ 59)
    (hlimb : ∀ cx, ∀ l ∈ limbs cx, l.address + l.width ≤ 79 * 2 ^ 16)
    (hshape : ∀ cx, (circuit cx).WellFormed 22)
    (hread : ∀ cx, (circuit cx).Below 8686208)
    (hcirc : ∀ x w, Satisfies x w →
      ∀ cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
        (Fin Geometry.joinSplit5.pins → F128), cx.stmt = x →
        (circuit cx).Holds (2 ^ 24) (bitsOf (data x w)))
    (hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
        (Fin Geometry.joinSplit5.pins → F128)) (w : Wit), Satisfies cx.stmt w →
      ∀ e : Fin 16 → PallasBaseField,
        gateSum [2, 3, 4, 5, 3] 17
            ((gate cx e).table slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField)) =
          -(gate cx e).constant -
            (gate cx e).linear slots fun s =>
              (slotVal 20 (data cx.stmt w) (limbs cx) s : PallasBaseField))
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    (hn : R₀.nh + 764 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (joinSplit5OrderRealGame slackBits (joinSplit5RustOrder slackBits) R₀ fq2 Why coord basis dual
      rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w c pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤
      (30 / 10 ^ 6) ^ c + 1 / 2 ^ 149 :=
  joinSplit5_order_exhaustion_prob_le slackBits (joinSplit5RustOrder slackBits) R₀ fq2 Why coord
    basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt
    head hdr hdrO₁ hdrO₂ frame D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel hall₀ hser
    hserO hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hQ₁

/-- At the order of the draws the real game is `joinSplit5ProfileRealGame`. -/
theorem joinSplit5OrderRealGame_draws (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    joinSplit5OrderRealGame slackBits (PadOrder.draws _) R₀ fq2 Why coord basis dual rho g data
      slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
      hdrO₂ frame Satisfies x w c pre post =
      joinSplit5ProfileRealGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies x w c pre post :=
  rfl

/-- At the order of the draws the simulated game is `joinSplit5ProfileSimGame`. -/
theorem joinSplit5OrderSimGame_draws (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    joinSplit5OrderSimGame slackBits (PadOrder.draws _) R₀ fq2 Why coord basis dual rho g data slots
      limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂
      frame x c pre post =
      joinSplit5ProfileSimGame slackBits R₀ fq2 Why coord basis dual rho g data slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame x c pre
        post :=
  rfl

end JoinSplit5

/-! ## The two keys with one product -/

/-- **At the profile of SaplingRecovery `rustOrder` is the order of the draws**: one group of
two factors (`rustOrder_of_single`). A game at `rustOrder` is then the game of
`KeyProfilesRom.lean` by a rewrite with this equality; no game at an order is defined at this
key. -/
theorem saplingRecovery_rustOrder (slackBits : ℕ) :
    rustOrder (Profile.saplingRecovery slackBits) saplingRecoveryAddresses.pallasWords
        (saplingRecovery_shaped slackBits).group_pos (saplingRecovery_keyNumbers slackBits).pad =
      PadOrder.draws _ :=
  rustOrder_of_single _ _ rfl _ _

/-- **At the profile of the key switch authorization `rustOrder` is the order of the draws**:
one group of two factors (`rustOrder_of_single`). The data `Pallas` at `rustOrder` is then
`PadAddresses.pallas` (`PadAddresses.pallasAt_rustOrder_of_single`); no game at an order is
defined at this key or at its size. -/
theorem keySwitchKey_rustOrder (slackBits : ℕ) :
    rustOrder (Profile.keySwitchKey slackBits) keySwitchKeyAddresses.pallasWords
        (keySwitchKey_shaped slackBits).group_pos (keySwitchKey_keyNumbers slackBits).pad =
      PadOrder.draws _ :=
  rustOrder_of_single _ _ rfl _ _

/-- `rustLayoutWords` at the profile of SaplingRecovery is 43. Below four products it counts no
product sumcheck and nothing is asked of `batchRounds`. That it is the Rust's `Layout::words` is
a reading (module docstring). -/
theorem saplingRecovery_rustLayoutWords (slackBits : ℕ) :
    rustLayoutWords (Profile.saplingRecovery slackBits) = 43 :=
  (rustLayoutWords_eq_padTotal _ (saplingRecovery_shaped slackBits).group_pos
    fun h => absurd h Bool.false_ne_true).trans (saplingRecovery_padTotal slackBits)

/-- `rustLayoutWords` at the profile of the key switch authorization is 31. That it is the Rust's
`Layout::words` is a reading (module docstring). -/
theorem keySwitchKey_rustLayoutWords (slackBits : ℕ) :
    rustLayoutWords (Profile.keySwitchKey slackBits) = 31 :=
  (rustLayoutWords_eq_padTotal _ (keySwitchKey_shaped slackBits).group_pos
    fun h => absurd h Bool.false_ne_true).trans (keySwitchKey_padTotal slackBits)

end Recovery

end PQZcash.Hinoki.ZK
