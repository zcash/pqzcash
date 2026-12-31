module

public import PQZcash.Hinoki.ZK.KeyProfilesOrder
public import PQZcash.Hinoki.ZK.Check.KeyProfilesRomComplete
public import PQZcash.Hinoki.ZK.Check.KeyOpeningRomOrder

@[expose] public section

/-!
# `KeyProfilesOrder.lean` for the check of a `PublicCheck`

Copies of the IronwoodJoinSplit-with-two-inputs section of `KeyProfilesOrder.lean` with
`Decoder.goodChk`, the check of a `PublicCheck` (`Check/Basic.lean`), in place of `Decoder.good`.
The hiding statements and the proofs are the originals with the new names. The statements of
completeness take a bound `CheckFailsRare` on the test (`Check/GoodProbAssembled.lean`) where the
originals use the bound proved for the pruned check. Each docstring names its original.

That `joinSplit2RustOrder` is the Rust's order is a reading of the Rust, not a theorem
(`KeyProfilesOrder.lean`). At the key switch the Rust's order is the order of the draws
(`keySwitchKey_rustOrder`), so nothing is copied for it.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  FinalInstance CompElliptic.Fields.Pasta

open scoped ENNReal

section JoinSplit2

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

variable [chk : PublicCheck joinSplit2S]

/-- `joinSplit2OrderRealGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. -/
noncomputable def joinSplit2OrderRealGameChk (Satisfies : Stmt → Wit → Prop) (x : Stmt)
    (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  joinSplit2PallasOrderRealGameChk (Fp := PallasBaseField) (p := Profile.joinSplit2 slackBits) R₀
    fq2 Why joinSplit2Addresses O 30047 7 coord basis dual rho g 37 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO joinSplit2Sites stmt head hdr
    hdrO₁ hdrO₂ frame Satisfies (joinSplit2_dataBlocks slackBits) x w c pre post

/-- `joinSplit2OrderSimGame` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. Neither a witness nor the relation `Satisfies` is an argument. -/
noncomputable def joinSplit2OrderSimGameChk (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  joinSplit2PallasOrderSimGameChk (Fp := PallasBaseField) (p := Profile.joinSplit2 slackBits) R₀
    fq2 Why joinSplit2Addresses O 30047 7 coord basis dual rho g 37 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO joinSplit2Sites stmt head hdr
    hdrO₁ hdrO₂ frame (joinSplit2_dataBlocks slackBits) x c pre post

/-- `joinSplit2_order_rom_finite_security` for the check of a `PublicCheck`: the same statement and
proof with `Decoder.goodChk` in place of `Decoder.good`. **The facts on the compiled circuit are
assumed and proved for no circuit of Hinoki.** -/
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

/-- **Completeness of the retry policy at the profile of IronwoodJoinSplit with two inputs, for
every order of the pad words and the check of a `PublicCheck`, from a bound on the test.** Under
`hrare`, which is `CheckFailsRare` with `pS` plus the terms of the field coins, the hashed prover
with `c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 149`. The other hypotheses are those of
`joinSplit2_order_exhaustion_prob_le`, which is the case of the pruned check with
`pS = 100 / 10 ^ 6`. This is not hiding. -/
theorem joinSplit2_order_exhaustion_chk_prob_le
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
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {pS : ℝ≥0∞}
    (hrare : CheckFailsRare (joinSplit2Layout (Profile.joinSplit2 slackBits) 30047
      (joinSplit2_dataBlocks slackBits)) Novel.beta128
      (2 ^ 18) (2 ^ 17) joinSplit2_queries₀_le joinSplit2_queries₁_le ⟨0, by decide⟩ ⟨1, by decide⟩
      (pS + (57 / 2 ^ 128 + (30 * 34048 / 2 ^ 128 + 98040 / 2 ^ 128)))) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (joinSplit2OrderRealGameChk slackBits O R₀ fq2 Why coord basis dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w c pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤
      (pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 149 := by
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
  exact joinSplit2_order_rom_exhaustion_chk_prob_le
    (Fp := PallasBaseField) (p := Profile.joinSplit2 slackBits) R₀ fq2 Why
    joinSplit2Addresses O 30047 7 coord basis dual rho g 37 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO joinSplit2Sites stmt head hdr
    hdrO₁ hdrO₂ frame (joinSplit2_dataBlocks slackBits) (joinSplit2_keyNumbers slackBits) D
    (show 2 ^ 7 ≤ 128 by norm_num) (show 7 ≤ 22 by norm_num) joinSplit2_end_le
    (by decide +kernel) hslot hpos hwidth hlen hlimb hshape hread' hcirc hrel hall₀ hser hserO
    (joinSplit2Sites_sized slackBits)
    ((le_of_eq joinSplit2CompactBits_length).trans (by norm_num)) (by norm_num)
    joinSplit2CompactBits_le
    hn' hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hrare PALLAS_BASE_CARD (ZMod.card _)
    (by decide +kernel) (by decide +kernel) hc hpre hQ₁

/-- `joinSplit2_rust_rom_finite_security` for the check of a `PublicCheck`: the same statement and
proof with `Decoder.goodChk` in place of `Decoder.good`, at `joinSplit2RustOrder`. That this is
the Rust's order is a reading (`KeyProfilesOrder.lean`). **The facts on the compiled circuit are
assumed and proved for no circuit of Hinoki.** -/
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

/-- `joinSplit2_rust_exhaustion_prob_le` for the check of a `PublicCheck`, from a bound on the
test: `joinSplit2_order_exhaustion_chk_prob_le` at `joinSplit2RustOrder`. This is not hiding. -/
theorem joinSplit2_rust_exhaustion_chk_prob_le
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
    {x : Stmt} {w : Wit} (hw : Satisfies x w) {pS : ℝ≥0∞}
    (hrare : CheckFailsRare (joinSplit2Layout (Profile.joinSplit2 slackBits) 30047
      (joinSplit2_dataBlocks slackBits)) Novel.beta128
      (2 ^ 18) (2 ^ 17) joinSplit2_queries₀_le joinSplit2_queries₁_le ⟨0, by decide⟩ ⟨1, by decide⟩
      (pS + (57 / 2 ^ 128 + (30 * 34048 / 2 ^ 128 + 98040 / 2 ^ 128)))) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (joinSplit2OrderRealGameChk slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why coord basis
      dual rho g data slots limbs
      gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
      Satisfies x w c pre fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure
        {some false} ≤
      (pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 149 :=
  joinSplit2_order_exhaustion_chk_prob_le slackBits (joinSplit2RustOrder slackBits) R₀ fq2 Why
    coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser
    serO stmt head hdr hdrO₁ hdrO₂ frame D hslot hpos hwidth hlen hlimb hshape hread hcirc hrel
    hall₀ hser hserO hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hrare hc hpre hQ₁

/-- `joinSplit2OrderRealGame_draws` for the check of a `PublicCheck`: at the order of the draws
the real game is `joinSplit2ProfileRealGameChk`. -/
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

/-- `joinSplit2OrderSimGame_draws` for the check of a `PublicCheck`: at the order of the draws the
simulated game is `joinSplit2ProfileSimGameChk`. -/
theorem joinSplit2OrderSimGameChk_draws (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    joinSplit2OrderSimGameChk slackBits (PadOrder.draws _) R₀ fq2 Why coord basis dual rho g data
      slots limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁
      hdrO₂ frame x c pre post =
      joinSplit2ProfileSimGameChk slackBits R₀ fq2 Why coord basis dual rho g data slots limbs
        gate circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame x
        c pre post :=
  rfl

end JoinSplit2

end Recovery

end PQZcash.Hinoki.ZK
