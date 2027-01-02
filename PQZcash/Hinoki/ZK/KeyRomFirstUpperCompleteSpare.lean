module

public import PQZcash.Hinoki.ZK.KeyRomFirstUpperComplete
public import PQZcash.Hinoki.ZK.KeyRomFirstUpperSpare

@[expose] public section

/-!
# Completeness of the retry policy at a key opening in the order of the Rust, with spare blocks

`KeyRomFirstUpperComplete.lean` bounds the probability that the hashed prover of the key switch
authorization in the order of the Rust publishes nothing. This file restates its statements for
any entries of the first opening with *spare blocks* (`KeyPlainRomSpare.lean`,
`KeyRomFirstUpperSpare.lean`). The bounds do not change: a spare block is a block of the game
that no coin and no stop rule reads, the bound on an attempt without searches does not read
the widths of the rounds, and the schedule of the first stage has one `coin` round for each
squeeze when the sites have `roundBlocks k sp np` blocks of streams.

The bounds on one attempt without searches (`keySwitch_upper_attempt_fail_struct_prob_le`,
`keySwitch_upper_attempt_fail_degree_prob_le`) are used as they are.

Each declaration names the one it restates. The text of these declarations was generated from
the text of those and is maintained by hand from here on.

Not claimed. Which block of the transcript of the Rust is a spare block. That the prover of the
Rust is the prover of these games. These are statements on completeness with the caps of the
model; they are not hiding, and nothing here is on soundness.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb Prune PositionsLoop FinalInstance CompElliptic.Fields.Pasta
open scoped ENNReal

section GenericAt

variable (sp : ℕ → ℕ)

variable (enc : PlainOpening → List Transcript.Entry)
  (henc : ∀ o, Short (enc o))

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} (R₀ : HeaderReading Stmt HC Hd header G)
  (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Aux : Type}
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128))
  (cnt : CoinCode → ℕ)
  (dec : (c : CoinCode) → (Fin (cnt c) → Block) → (sorts Fp Fq2).Coin c)
  (L : WorkChainLayout) (due₁ due₂ due₃ : List Block → Bool)

local notation "ℰ" =>
  codedDecoder (Fp := Fp) R₀.withPoints Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p

local notation "𝔏" => L

set_option quotPrecheck false in
local notation "𝔚₁" => stage₁Of G K₀ K₁ (singles k sp R₀.withPoints.nh (ℰ).np)

local notation "𝔚₂" => stage₂ G K₀

local notation "𝔚₃" => stage₃ G K₀ K₁

set_option quotPrecheck false in
local notation "𝔍₁" => searchBlocks (𝔏).st₁.steps

set_option quotPrecheck false in
local notation "𝔍₂" => searchBlocks (𝔏).st₂.steps

set_option quotPrecheck false in
local notation "𝔍₃" => searchBlocks (𝔏).st₃.steps

variable [chk : PublicCheck S] in
/-- **One attempt of the simulator with the searches of a key opening returns no view with
probability at most `pA + pO`, with spare blocks.** The statement of
`key_simAt_attempt_fail_chk_prob_le` for the simulator of `keyPlainSpareSimGameAtChk`. `hn₁` asks
one `coin` round of the schedule for each squeeze of the first stage, spare blocks included. The
bound on an attempt without searches (`hA`) does not depend on the widths of the rounds
(`sqSimView₃_none_prob_chk`). Not claimed: that the prover of the Rust is this prover; which block
of the transcript of the Rust is a spare block. This is completeness of the retry policy of the
designed prover with the caps of the model, not hiding.

A reader may conclude only what the statement named above gives, for games with spare blocks: a
bound on the probability that an attempt, or the retry policy, of these games returns nothing, with
the caps of the model, which is a statement on completeness and not on hiding. The differences from
the transcript of the Rust that are left, by reading both sources and not by a theorem: prime
sampling; the digest of the reduction transcript handed to the ring switch; Fp64 sampling; the
absorbs that are not messages, for which the headers, the framers and the serialisations are
parameters; the context sample of the ring switch, unless the sites and the spare blocks are those
of `Recovery.keySwitchContext`; the framing of the first opening, unless the entries are
`rustOpeningEntries`. The caps of the searches are the model's. -/
theorem key_spareSimAt_attempt_fail_chk_prob_le (x : Stmt)
    (hD₁ : DueLaws (𝔏).st₁.steps due₁) (hD₂ : DueLaws (𝔏).st₂.steps due₂)
    (hD₃ : DueLaws (𝔏).st₃.steps due₃) (hE₁ : DueEnds (𝔏).st₁.steps due₁)
    (hE₂ : DueEnds (𝔏).st₂.steps due₂) (hE₃ : DueEnds (𝔏).st₃.steps due₃)
    (hn₁ : coinCount (𝔏).st₁.steps = (𝔚₁).sum) (hn₂ : coinCount (𝔏).st₂.steps = (𝔚₂).sum)
    (hn₃ : coinCount (𝔏).st₃.steps = (𝔚₃).sum) {pA pO : ℝ≥0∞}
    (hA : romFailProbChk (P := P) ℰ Why D piv x ≤ pA)
    (hO : overflowBound (𝔏).st₁.steps + overflowBound (𝔏).st₂.steps +
      overflowBound (𝔏).st₃.steps ≤ pO) :
    ((uniform _).map
        (workSimViewChkAt₃ (P := P) ℰ Why D piv ser serO 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps
          (𝔏).st₃.steps
          (wideSlices (P := P) ℰ Why D
            (codedCode_reads R₀.withPoints Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p))
          due₁ due₂ due₃ (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) 𝔍₁ 𝔍₂ 𝔍₃ x)).toOuterMeasure {none} ≤
      pA + pO := by
  refine (recovery_work_simAt_fail_chk_prob_le (P := P) ℰ Why D piv ser serO 𝔚₁ 𝔚₂ 𝔚₃
    (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps _ due₁ due₂ due₃ hD₁ hD₂ hD₃ hE₁ hE₂ hE₃
    (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) 𝔍₁ 𝔍₂ 𝔍₃ x hn₁ hn₂ hn₃ le_rfl le_rfl le_rfl).trans
    (add_le_add ?_ ((add_assoc _ _ _).symm.trans_le hO))
  rw [sqSimView₃_none_prob_chk]
  exact hA

variable [chk : PublicCheck S] in
/-- **Completeness of the retry policy at a key opening, from the two other statements, with spare
blocks.** The statement of `key_enc_rom_exhaustionAt_chk_prob_le` for the games
`keyPlainSpareRealGameAtChk` and `keyPlainSpareSimGameAtChk`: if they are within `ε` (`hzk`) and one
attempt of the simulator returns no view with probability at most `pfail` (`hsim`), the real game
publishes nothing with probability at most `pfail ^ c + ε`. Not claimed: that the prover of the Rust
is this prover; which block of the transcript of the Rust is a spare block. This is completeness of
the retry policy of the designed prover with the caps of the model, not hiding.

A reader may conclude only what the statement named above gives, for games with spare blocks: a
bound on the probability that an attempt, or the retry policy, of these games returns nothing, with
the caps of the model, which is a statement on completeness and not on hiding. The differences from
the transcript of the Rust that are left, by reading both sources and not by a theorem: prime
sampling; the digest of the reduction transcript handed to the ring switch; Fp64 sampling; the
absorbs that are not messages, for which the headers, the framers and the serialisations are
parameters; the context sample of the ring switch, unless the sites and the spare blocks are those
of `Recovery.keySwitchContext`; the framing of the first opening, unless the entries are
`rustOpeningEntries`. The caps of the searches are the model's. -/
theorem key_spare_rom_exhaustionAt_chk_prob_le
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux) {ε pfail : ℝ≥0∞}
    (hzk : EventClose
      (keyPlainSpareRealGameAtChk sp enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
          Src
          cnt
        dec L due₁ due₂ due₃ Cm M₀ Sat x w c pre fun o _ => MultiOracleComp.pure o.isSome)
      (keyPlainSpareSimGameAtChk sp enc (P := P) R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂
          ser
          serO
        cnt dec L due₁ due₂ due₃ x c pre fun o _ => MultiOracleComp.pure o.isSome) ε)
    (hsim : ((uniform _).map
        (workSimViewChkAt₃ (P := P) ℰ Why D piv ser serO 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps
          (𝔏).st₃.steps
          (wideSlices (P := P) ℰ Why D
            (codedCode_reads R₀.withPoints Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ cnt dec p))
          due₁ due₂ due₃ (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) 𝔍₁ 𝔍₂ 𝔍₃ x)).toOuterMeasure {none} ≤
      pfail) :
    (keyPlainSpareRealGameAtChk sp enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO
        Src cnt
        dec
        L due₁ due₂ due₃ Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      pfail ^ c + ε :=
  (hzk {some false}).1.trans (add_le_add ((fsPlainSimGame_exhaust_prob_le plainLeafBytes c _
    pre).trans (pow_le_pow_left' hsim c)) le_rfl)

end GenericAt

section Generic

variable (sp : ℕ → ℕ)

variable (enc : PlainOpening → List Transcript.Entry)
  (henc : ∀ o, Short (enc o))

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} (R₀ : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2)
  (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Aux : Type}
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128))
  (T : StepSites) (cap : ℕ) (bb : ℕ → ℕ) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (f₁ f₂ f₃ : Framer)

/-- The layout of the chains. -/
local notation "𝔏" => keyFirstChains G K₀ K₁ T cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃

variable [chk : PublicCheck S] in
/-- **Completeness of the retry policy at a key opening in the order of the Rust, with spare blocks,
for every geometry.** The statement of `key_firstUpperEnc_rom_exhaustion_chk_prob_le` for the games
`keyFirstUpperSpareRealGameChk` and `keyFirstUpperSpareSimGameChk`, with the same bound `(pA +
cbits.length / 2 ^ 184 + (nb + nc) / 2 ^ cap) ^ c + ε`. The sites `T` have `roundBlocks k sp np`
blocks of streams (`hT`), so the schedule of the first stage has one `coin` round for each squeeze,
spare blocks included. A spare block adds no term: the terms are those of the searches and of an
attempt without searches. Not claimed: that the prover of the Rust is this prover; which block of
the transcript of the Rust is a spare block. This is completeness of the retry policy of the
designed prover with the caps of the model, not hiding.

A reader may conclude only what the statement named above gives, for games with spare blocks: a
bound on the probability that an attempt, or the retry policy, of these games returns nothing, with
the caps of the model, which is a statement on completeness and not on hiding. The differences from
the transcript of the Rust that are left, by reading both sources and not by a theorem: prime
sampling; the digest of the reduction transcript handed to the ring switch; Fp64 sampling; the
absorbs that are not messages, for which the headers, the framers and the serialisations are
parameters; the context sample of the ring switch, unless the sites and the spare blocks are those
of `Recovery.keySwitchContext`; the framing of the first opening, unless the entries are
`rustOpeningEntries`. The caps of the searches are the model's. -/
theorem key_firstUpperSpare_rom_exhaustion_chk_prob_le
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux) {a₁ a₂ a₃ nc : ℕ} {cbits : List ℕ}
    (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃)
    (hT : T.Sized (roundBlocks k sp (nRounds (kind p) upperCnt (schedule p))) cbits nc)
    (hcbits : ∀ b ∈ cbits, b ≤ 9) (hbb : ∀ i, bb i ≤ 64) {ε pA : ℝ≥0∞}
    (hzk : EventClose
      (keyFirstUpperSpareRealGameChk sp enc R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂
          ser serO
          Src
        T cap bb stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome)
      (keyFirstUpperSpareSimGameChk sp enc R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser
          serO
          T
        cap bb stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ x c pre
        fun o _ => MultiOracleComp.pure o.isSome) ε)
    (hA : romFailProbChk (P := P)
        (upperDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p) Why D
        piv x ≤ pA) :
    (keyFirstUpperSpareRealGameChk sp enc R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser
        serO
        Src T
        cap bb stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (pA + ((cbits.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 184)⁻¹ +
        ((2 * G.lanes₀ + 2 * G.lanes₁ + 4 + nc : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ cap)⁻¹)) ^ c +
        ε := by
  have s₁ : (stage₁Of G K₀ K₁ (singles k sp (R₀.nh + G.pins)
      (nRounds (kind p) upperCnt (schedule p)))).sum =
      R₀.nh + G.pins + roundBlocks k sp (nRounds (kind p) upperCnt (schedule p)) + a₁ := by
    rw [sum_stage₁Of, sum_singles]
    exact hO.sum₁ _
  obtain ⟨c₁, c₂, c₃⟩ :=
    keyWorkChains_coinCount cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ (fun a => [a]) hO hT.rounds
  have hov := search_overflow_prob_le (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps cbits nc cap
    ((List.range (2 * G.lanes₀ + 2 * G.lanes₁ + 4)).map bb) hcbits
    (fun b hb => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
      exact hbb i)
    (keyWorkChains_sites cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ (fun a => [a]) hO hT.searches)
  rw [List.length_map, List.length_range] at hov
  have hsim := key_spareSimAt_attempt_fail_chk_prob_le sp (P := P) R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D
      piv
    ser serO upperCnt (upperDec fq2) 𝔏 (firstAt (𝔏).st₁.steps) (firstAt (𝔏).st₂.steps)
    (firstAt (𝔏).st₃.steps) x (firstAt_laws _) (firstAt_laws _) (firstAt_laws _)
    (firstAt_ends _) (firstAt_ends _) (firstAt_ends _) (c₁.trans s₁.symm)
    (c₂.trans hO.sum₂.symm) (c₃.trans hO.sum₃.symm) hA hov
  exact key_spare_rom_exhaustionAt_chk_prob_le sp enc R₀ k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁
      paths₂
      ser
    serO Src upperCnt (upperDec fq2) 𝔏 _ _ _ Cm M₀ Sat x w c pre hzk hsim

end Generic

section KeySwitch

variable (sp : ℕ → ℕ)

variable (enc : PlainOpening → List Transcript.Entry)
  (henc : ∀ o, Short (enc o))

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitch) (fq2 : Block → Fq2) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  {Aux : Type}
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128))
  (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (f₁ f₂ f₃ : Framer)

variable [chk : PublicCheck keySwitchS] in
include henc in
/-- **Completeness of the retry policy of the hashed prover at the key switch in the order of the
Rust, from a bound on one attempt, with spare blocks.** The statement of
`keySwitch_firstUpperEnc_rom_exhaustion_prob_le_of_chk` for the game
`keySwitchFirstUpperSpareRealGameChk`, with the same bound `(pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 152`.
**CONDITIONAL on `hatt`**, a bound on one attempt without searches, which does not read the widths
of the rounds. The sites `T` have `roundBlocks 128 sp np` blocks of streams (`hT`, `hn`). Not
claimed: that the prover of the Rust is this prover; which block of the transcript of the Rust is a
spare block. This is completeness of the retry policy of the designed prover with the caps of the
model, not hiding.

A reader may conclude only what the statement named above gives, for games with spare blocks: a
bound on the probability that an attempt, or the retry policy, of these games returns nothing, with
the caps of the model, which is a statement on completeness and not on hiding. The differences from
the transcript of the Rust that are left, by reading both sources and not by a theorem: prime
sampling; the digest of the reduction transcript handed to the ring switch; Fp64 sampling; the
absorbs that are not messages, for which the headers, the framers and the serialisations are
parameters; the context sample of the ring switch, unless the sites and the spare blocks are those
of `Recovery.keySwitchContext`; the framing of the first opening, unless the entries are
`rustOpeningEntries`. The caps of the searches are the model's. -/
theorem keySwitch_firstUpperSpare_rom_exhaustion_prob_le_of_chk
    (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (hwords : dataWords p P.witnessWords ≤ 3712)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.keySwitch.pins))
      (upperDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 128 13 13 128 128
        keySwitch_queries₀_le keySwitch_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (roundBlocks 128 sp (nRounds (kind p) upperCnt (schedule p))) cbits nc)
    (hcb : cbits.length ≤ 300) (hnc : nc ≤ 34) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + roundBlocks 128 sp (nRounds (kind p) upperCnt (schedule p)) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {pS : ℝ≥0∞}
    (hatt : romFailProbChk (P := P)
        (upperDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 128 13 13 128 128
          keySwitch_queries₀_le keySwitch_queries₁_le p)
        Why (keySwitchLayout p P.witnessWords hwords) keySwitchPiv x ≤
      pS + keySwitchAttemptRest p)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchFirstUpperSpareRealGameChk sp enc R₀ fq2 Why paths₁ paths₂ ser serO Src T stmt head
        hdr
        hdrO₁
        hdrO₂ f₁ f₂ f₃ hwords Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 152 := by
  have hzk := keySwitch_firstUpperSpare_rom_numeric_successOnly_chk_finite_security sp enc henc R₀
      fq2
      Why paths₁
    paths₂ ser serO Src T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ hwords Cm M₀ Sat TF
    hall₀ hser hserO hT hcb hnc hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hw hc (q₃ := fun _ => 0)
    (pre := pre) (post := fun o _ => MultiOracleComp.pure o.isSome) hpre
    (fun o _ => QueryBound.pure _ _) hQ₁ (fun _ => Nat.zero_le _)
  refine (key_firstUpperSpare_rom_exhaustion_chk_prob_le sp enc R₀ fq2 128 13 13 128 128
    keySwitch_queries₀_le keySwitch_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128
    keySwitchBits stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Cm M₀ Sat x w c pre keySwitch_openSized hT
    hcbits (fun i => (keySwitchBits_le i).trans (by norm_num)) hzk hatt).trans
    (add_le_add (pow_le_pow_left' ?_ c) le_rfl)
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  exact attempt_tail_le (keySwitchAttemptRest_le hsp hsf) (hcb.trans (by norm_num)) (by
    have h4 : Geometry.keySwitch.lanes₀ = 4 := rfl
    have h3 : Geometry.keySwitch.lanes₁ = 3 := rfl
    omega)

include henc in
/-- **Completeness of the retry policy at the key switch in the order of the Rust, with no
hypothesis on the positions, with spare blocks.** The statement of
`keySwitch_firstUpperEnc_rom_exhaustion_degree_prob_le` for the game
`keySwitchFirstUpperSpareRealGameChk` with the pruned check, with the same bound `(2601 / 10 ^ 4) ^
c + 1 / 2 ^ 152`. The sites `T` have `roundBlocks 128 sp np` blocks of streams (`hT`, `hn`). Not
claimed: that the prover of the Rust is this prover; which block of the transcript of the Rust is a
spare block. This is completeness of the retry policy of the designed prover with the caps of the
model, not hiding.

A reader may conclude only what the statement named above gives, for games with spare blocks: a
bound on the probability that an attempt, or the retry policy, of these games returns nothing, with
the caps of the model, which is a statement on completeness and not on hiding. The differences from
the transcript of the Rust that are left, by reading both sources and not by a theorem: prime
sampling; the digest of the reduction transcript handed to the ring switch; Fp64 sampling; the
absorbs that are not messages, for which the headers, the framers and the serialisations are
parameters; the context sample of the ring switch, unless the sites and the spare blocks are those
of `Recovery.keySwitchContext`; the framing of the first opening, unless the entries are
`rustOpeningEntries`. The caps of the searches are the model's. -/
theorem keySwitch_firstUpperSpare_rom_exhaustion_degree_prob_le
    (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (hwords : dataWords p P.witnessWords ≤ 3712)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.keySwitch.pins))
      (upperDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 128 13 13 128 128
        keySwitch_queries₀_le keySwitch_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (roundBlocks 128 sp (nRounds (kind p) upperCnt (schedule p))) cbits nc)
    (hcb : cbits.length ≤ 300) (hnc : nc ≤ 34) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + roundBlocks 128 sp (nRounds (kind p) upperCnt (schedule p)) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) (q : ℕ) [NeZero q] [CharP Fp q]
    (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchFirstUpperSpareRealGameChk sp enc (chk := PublicCheck.pruned keySwitchS) R₀ fq2 Why
        paths₁
        paths₂ ser serO Src T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hwords Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152 :=
  (keySwitch_firstUpperSpare_rom_exhaustion_prob_le_of_chk sp enc henc (chk := PublicCheck.pruned
      keySwitchS) R₀
    fq2 Why paths₁ paths₂ ser serO Src T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ hwords
    Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hw
    (keySwitch_upper_attempt_fail_degree_prob_le R₀.withPoints fq2 Why _ x (withPoints_hz R₀ x)
      q hK hlo hhi) hc hpre hQ₁).trans
    (add_le_add (pow_le_pow_left' keySwitch_degree_round_le c) le_rfl)

end KeySwitch

section KeySwitchPallas

variable (sp : ℕ → ℕ)

variable (enc : PlainOpening → List Transcript.Entry)
  (henc : ∀ o, Short (enc o))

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

/-- The source of the tables at the pad addresses. -/
local notation "𝒮" =>
  (PadAddresses.pallasSource Ad words packingLog basis g fq2Quadratic active data C limbBits
    digits slots limbs gate circuit gateWeight bindWeight :
      Source p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128))

/-- The compiled relation at the pad addresses. -/
local notation "𝒫" =>
  (PadAddresses.pallasCompiled Ad words packingLog coord basis dual rho g fq2Quadratic active
    data C limbBits digits slots limbs gate circuit gateWeight bindWeight :
      Compiled p Fp Fp64.Fq2 Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
        (Fin Geometry.keySwitch.pins → F128))

variable
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128) (Chunk (sorts Fp Fp64.Fq2)) F128 →
    List UInt8)
  {Aux : Type} (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (f₁ f₂ f₃ : Framer)

include henc in
/-- **Completeness of the retry policy at the key switch for the prover built at pad addresses, with
spare blocks.** The statement of `keySwitch_firstUpperEnc_pallas_rom_exhaustion_degree_prob_le` for
the game `keySwitchFirstUpperSparePallasRealGameChk` with the pruned check, with the same bound
`(2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152`. The facts on the compiled circuit are assumed, as there. Not
claimed: that the prover of the Rust is this prover; which block of the transcript of the Rust is a
spare block. This is completeness of the retry policy of the designed prover with the caps of the
model, not hiding.

A reader may conclude only what the statement named above gives, for games with spare blocks: a
bound on the probability that an attempt, or the retry policy, of these games returns nothing, with
the caps of the model, which is a statement on completeness and not on hiding. The differences from
the transcript of the Rust that are left, by reading both sources and not by a theorem: prime
sampling; the digest of the reduction transcript handed to the ring switch; Fp64 sampling; the
absorbs that are not messages, for which the headers, the framers and the serialisations are
parameters; the context sample of the ring switch, unless the sites and the spare blocks are those
of `Recovery.keySwitchContext`; the framing of the first opening, unless the entries are
`rustOpeningEntries`. The caps of the searches are the model's. -/
theorem keySwitch_firstUpperSpare_pallas_rom_exhaustion_degree_prob_le
    {Satisfies : Stmt → Wit → Prop} (hf₁ : f₁.Short) (hf₂ : f₂.Short) (hf₃ : f₃.Short)
    (hwords : dataWords p words ≤ 3712)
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
    (hT : T.Sized (roundBlocks 128 sp (nRounds (kind p) upperCnt (schedule p))) cbits nc)
    (hcb : cbits.length ≤ 300) (hnc : nc ≤ 34) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + roundBlocks 128 sp (nRounds (kind p) upperCnt (schedule p)) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchFirstUpperSparePallasRealGameChk sp enc (chk := PublicCheck.pruned keySwitchS) R₀ fq2
        Why
        Ad
        words packingLog coord basis dual rho g active data C limbBits digits slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃
        Satisfies hwords x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152 :=
  keySwitch_firstUpperSpare_rom_exhaustion_degree_prob_le sp enc henc (P := 𝒫) R₀ fq2 Why paths₁
      paths₂
      ser serO
    𝒮 T stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ hwords _ _ Satisfies
    (pallas_tableFacts_of_data Ad words packingLog coord basis dual rho g active data C limbBits
      digits slots limbs gate circuit gateWeight bindWeight Why N D hpk hpacking hend hm hslot hpos
      hwidth hlen hlimb hshape hread hcirc hrel)
    hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhead hhdr hhdrO₁ hhdrO₂ hw q hK hlo hhi
    hc hpre hQ₁

end KeySwitchPallas

section KeySwitchKey

variable (sp : ℕ → ℕ) (T : StepSites)

variable (enc : PlainOpening → List Transcript.Entry)
  (henc : ∀ o, Short (enc o))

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
  {Aux : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (f₁ f₂ f₃ : Framer)

include henc in
/-- **Completeness of the retry policy at the profile of the key switch authorization in the order
of the Rust, with spare blocks: the hashed prover with `c ≤ 2 ^ 10` attempts gives the observer no
proof with probability at most `(2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152`.** The statement of
`keySwitchKey_firstUpperEnc_profile_exhaustion_prob_le` for the game
`keySwitchKeyFirstUpperSpareProfileRealGameChk` with the pruned check, with sites `T` and spare
blocks `sp` as parameters: the sites have `roundBlocks 128 sp 603` blocks of streams and the
searches of `keySwitchKeyUpperSites` (`hT`), and `hn` asks `R₀.nh + roundBlocks 128 sp 603 ≤ 2 ^
16`. The bound is the same. `2601 / 10 ^ 4` is a weak constant that is not the rate of the
positions. The facts on the compiled circuit are assumed, as there. Not claimed: that the prover of
the Rust is this prover; which block of the transcript of the Rust is a spare block. This is
completeness of the retry policy of the designed prover with the caps of the model, not hiding.

A reader may conclude only what the statement named above gives, for games with spare blocks: a
bound on the probability that an attempt, or the retry policy, of these games returns nothing, with
the caps of the model, which is a statement on completeness and not on hiding. The differences from
the transcript of the Rust that are left, by reading both sources and not by a theorem: prime
sampling; the digest of the reduction transcript handed to the ring switch; Fp64 sampling; the
absorbs that are not messages, for which the headers, the framers and the serialisations are
parameters; the context sample of the ring switch, unless the sites and the spare blocks are those
of `Recovery.keySwitchContext`; the framing of the first opening, unless the entries are
`rustOpeningEntries`. The caps of the searches are the model's. -/
theorem keySwitchKey_firstUpperSpare_profile_exhaustion_prob_le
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
    (hT : T.Sized (roundBlocks 128 sp 603) keySwitchKeyCompactBits 34)
    (hn : R₀.nh + roundBlocks 128 sp 603 ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (keySwitchKeyFirstUpperSpareProfileRealGameChk sp T enc (chk := PublicCheck.pruned keySwitchS)
        slackBits
        R₀ fq2 Why coord basis dual rho g data slots limbs gate circuit gateWeight bindWeight
        paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ Satisfies x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (2601 / 10 ^ 4) ^ c + 1 / 2 ^ 152 := by
  have hread' : ∀ cx, (circuit cx).Below keySwitchKeyAddresses.firstBit := by
    rw [keySwitchKeyAddresses_starts.1]
    exact hread
  have hn' : R₀.nh + roundBlocks 128 sp (nRounds (kind (Profile.keySwitchKey slackBits)) upperCnt
      (schedule (Profile.keySwitchKey slackBits))) ≤ 2 ^ 16 := by
    rw [keySwitchKey_upper_nRounds]
    exact hn
  have hT' : T.Sized (roundBlocks 128 sp (nRounds (kind (Profile.keySwitchKey slackBits))
      upperCnt (schedule (Profile.keySwitchKey slackBits)))) keySwitchKeyCompactBits 34 := by
    rw [keySwitchKey_upper_nRounds]
    exact hT
  have hsp : pallasStopCount (Profile.keySwitchKey slackBits) ≤ 2 ^ 16 := by
    rw [(keySwitchKey_stopCounts slackBits).1]
    norm_num
  have hsf : f128StopCount (Profile.keySwitchKey slackBits) ≤ 2 ^ 16 := by
    rw [(keySwitchKey_stopCounts slackBits).2]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact keySwitch_firstUpperSpare_pallas_rom_exhaustion_degree_prob_le sp enc henc
    (Fp := PallasBaseField) (p := Profile.keySwitchKey slackBits) R₀ fq2 Why
    keySwitchKeyAddresses 2941 7 coord basis dual rho g 16 data pallasCanon 20 13 slots
    limbs gate circuit gateWeight bindWeight paths₁ paths₂ ser serO T stmt
    head hdr hdrO₁ hdrO₂ f₁ f₂ f₃ hf₁ hf₂ hf₃ (keySwitchKey_words_le slackBits)
    (keySwitchKey_keyNumbers slackBits) D (show 2 ^ 7 ≤ 128 by norm_num)
    (show 7 ≤ 20 by norm_num) keySwitchKey_end_le (by decide +kernel) hslot hpos hwidth hlen
    hlimb hshape hread' hcirc hrel hall₀ hser hserO (hT')
    (le_of_eq keySwitchKeyCompactBits_length) le_rfl keySwitchKeyCompactBits_le hn' hsp hsf
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hw PALLAS_BASE_CARD (ZMod.card _) (by decide +kernel)
    (by decide +kernel) hc hpre hQ₁

end KeySwitchKey

end Recovery

end PQZcash.Hinoki.ZK
