module

public import PQZcash.Hinoki.ZK.RecoveryPlainRom
public import PQZcash.Hinoki.ZK.Check.ShadowFreeWork

@[expose] public section

/-!
# `RecoveryPlainRom.lean` for the check of a `PublicCheck`

Copies of declarations of `RecoveryPlainRom.lean` with `Decoder.goodChk`, the check of a
`PublicCheck` (`Check/Basic.lean`), in place of `Decoder.good`. The statements and the proofs are
the originals with the new names. Each docstring names its original.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder

open scoped ENNReal

section Rust

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2)
  (β : ℕ → F128) (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Aux γ : Type} {Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128)}

local notation "ℰ" => rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p

local notation "𝒦" => rustCode (Hd := Hd) (G := G) β k h₁ h₂ K₀ K₁ hq₀ hq₁

variable [chk : PublicCheck S]

/-- `recovery_rust_plain_rom_close_of_columnGuess` for the check of a `PublicCheck`: the same
statement and proof with `Decoder.goodChk` in place of `Decoder.good`. -/
theorem recovery_rust_plain_rom_close_of_columnGuess_chk (L : WorkChainLayout) (hL : L.Valid)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀ (replay (Why := Why) P header) (ℰ).laws Sat)
    (hall : ∀ x hd, ∃ f : Fin R.nh → Block, header x (R.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ m, (ser m).length < 2 ^ 64)
    (hserO : ∀ m, (serO m).length < 2 ^ 64) (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k)
    (J₁ J₂ J₃ : ℕ)
    (hN₁ : (stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum + J₁ ≤ UInt64.size)
    (hN₂ : (stage₂ G K₀).sum + J₂ ≤ UInt64.size)
    (hN₃ : (stage₃ G K₀ K₁).sum + J₃ ≤ UInt64.size)
    {x : Stmt} {w : Wit} (hw : Sat x w) (c : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {δv δp εg : ℝ≥0∞}
    (hv : ∀ j y, ((prodLaw (tapes (ℰ).laws (schedule p)).prover
        (uniform (S.PadIdx → F128))).map fun ω => ((ω, default), default, default)).toOuterMeasure
        {ω | plainLeafBytes ((workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.plainRules paths₁
          paths₂ ser serO 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
          L.st₁.steps L.st₂.steps L.st₃.steps x w).rows₁ ω j) = y} ≤ δv)
    (hp : ∀ i j, i ≠ j → ((prodLaw (tapes (ℰ).laws (schedule p)).prover
        (uniform (S.PadIdx → F128))).map fun ω => ((ω, default), default, default)).toOuterMeasure
        {ω | plainLeafBytes ((workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.plainRules paths₁
          paths₂ ser serO 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
          L.st₁.steps L.st₂.steps L.st₃.steps x w).rows₁ ω i) =
          plainLeafBytes ((workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.plainRules paths₁
          paths₂ ser serO 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
          L.st₁.steps L.st₂.steps L.st₃.steps x w).rows₁ ω j)} ≤ δp)
    (hrow : PlainColumnGuess plainLeafBytes
      (plainLayoutProver (workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.plainRules paths₁
        paths₂ ser serO 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
        L.st₁.steps L.st₂.steps L.st₃.steps x w))
      (weaveRules L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
          (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
      (workGood L.st₁.steps L.st₂.steps L.st₃.steps (stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum
        (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum J₁ J₂ J₃ (romGood₃ h₁ h₂))
      ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
        fun ω => ((ω, default), default, default))
      (fun j => q₁ j + blake2sPlainFoot h₁ h₂ ((stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum + J₁)
        ((stage₂ G K₀).sum + J₂) ((stage₃ G K₀ K₁).sum + J₃) j + q₃ j) εg)
    {pre : Blake2sComp Aux} {post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose
      (fsPlainSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest) plainLeafBytes
        plainSeedInput (saltBlocks h₂) (plainSaltExpand h₂)
        (plainLayoutProver (workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.plainRules paths₁
          paths₂ ser serO 𝒦 (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁)
          L.st₁.steps L.st₂.steps L.st₃.steps x w))
        (weaveRules L.st₁.steps L.st₂.steps L.st₃.steps
          (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
            (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃) c
        ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
          fun ω => ((ω, default), default, default))
        (workGood L.st₁.steps L.st₂.steps L.st₃.steps (stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum
          (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum J₁ J₂ J₃ (romGood₃ h₁ h₂)) pre post)
      (fsPlainSimGame (blake2sPlainLayoutFormat₃ (L.plainRules.layout h₁ h₂) paths₁ paths₂)
        plainLeafBytes c
        ((uniform _).map (workSimViewChk₃ (P := P) ℰ Why D piv ser serO
          (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁) L.st₁.steps
          L.st₂.steps L.st₃.steps
          (wideSlices (P := P) ℰ Why D (rustCode_reads R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p))
          (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) J₁ J₂ J₃ x)) pre post)
      (blake2sPlainSeedBound h₂ c q₁ q₃ +
        blake2sPlainBound h₁ h₂ ((stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum + J₁)
          ((stage₂ G K₀).sum + J₂) ((stage₃ G K₀ K₁).sum + J₃) c q₁ q₃ 0 δv δp εg) := by
  have hK₀ : K₀ ≤ k := by
    have h := hk (G.lanes₀ + 2)
    simpa [groupWidth] using h
  -- The facts on the decoder of the Rust: the simulator of the interactive run with uniform
  -- shadows, and the same runs whatever the shadows are.
  have hint₀ := fullProver₃_forget_close_chk (P := P) ℰ Why D piv paths₁ paths₂ ser serO
    (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁) L.plainRules Cm M₀ Sat TF
    (rustCode_reads R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p) (rustCode_earlyPos β k h₁ h₂ K₀ K₁ hq₀ hq₁)
    (rustCode_squeezePos R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p hK₀)
    (rustDecoder_hall R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ hall) hq
    (width_le G K₀ K₁ hk (NeZero.pos k) _) (length_stage₁ G K₀ K₁ _) rfl
    (length_stage₃ G K₀ K₁) (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) hw
  have hsame : ∀ ω a t₂ t₃, SameRuns
      (workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.plainRules paths₁ paths₂ ser serO 𝒦
        (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁) L.st₁.steps
        L.st₂.steps L.st₃.steps x w)
      (weaveRules L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
          (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
      (workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.plainRules paths₁ paths₂ ser serO 𝒦
        (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁) L.st₁.steps
        L.st₂.steps L.st₃.steps x w)
      (weaveRules L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
          (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
      (workGood L.st₁.steps L.st₂.steps L.st₃.steps (stage₁ G K₀ K₁ (R.nh + (ℰ).np)).sum
        (stage₂ G K₀).sum (stage₃ G K₀ K₁).sum J₁ J₂ J₃ (romGood₃ h₁ h₂))
      ((ω, a), t₂, t₃) ((ω, default), default, default) :=
    fun ω a t₂ t₃ => workProver₃_sameRuns_rust_chk R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁
      paths₂ ser serO Src L.plainRules L.st₁.steps L.st₂.steps L.st₃.steps J₁ J₂ J₃ Cm M₀ Sat hq
      hk x w _ (fun _ hv => workGood_stageOk₃ L.st₁.steps L.st₂.steps L.st₃.steps hv) ω a
      default t₂ default t₃ default
  -- From here on the widths of the stages are any lists: the numbers of rounds of the stop
  -- rules are then their sums without unfolding.
  generalize stage₁ G K₀ K₁ (R.nh + (ℰ).np) = ws₁ at *
  generalize stage₂ G K₀ = ws₂ at *
  generalize stage₃ G K₀ K₁ = ws₃ at *
  have hint₁ := hint_weave L.st₁.steps L.st₂.steps L.st₃.steps L.plainRules L.plainRules paths₁
    paths₂ _ _ _ _ _ _ _ (good₀ := romGood₃ h₁ h₂) (g := romGood₃ h₁ h₂) (fun _ _ _ _ => rfl)
    (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w (stop₂ G h₁)
        (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃ _ _ hint₀
  have hgood : ∀ ω b₁ b₂ b₃, (workGood L.st₁.steps L.st₂.steps L.st₃.steps ws₁.sum ws₂.sum
      ws₃.sum J₁ J₂ J₃ (romGood₃ h₁ h₂))
      ((workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.plainRules paths₁ paths₂ ser serO 𝒦
        ws₁ ws₂ ws₃ L.st₁.steps L.st₂.steps L.st₃.steps x w).view ω b₁ b₂ b₃) = true →
        (weaveRules L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w (stop₂ G h₁)
          (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃).go₁ ω b₁ = true ∧
        (weaveRules L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w (stop₂ G h₁)
          (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃).go₂ ω b₁ b₂ = true := by
    unfold workProverChk₃ workLoopProver₃
    exact workGood_go L.st₁.steps L.st₂.steps L.st₃.steps L.plainRules L.plainRules paths₁
      paths₂ _ _ _ _ _ _ _ (good₀ := romGood₃ h₁ h₂) (g := romGood₃ h₁ h₂) (fun _ _ _ _ => rfl)
      (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w (stop₂ G h₁)
        (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃
      (fullProver₃_go_chk (P := P) (Src := Src) (Kc := 𝒦) ℰ Why D piv paths₁ paths₂ ser serO
        ws₁ ws₂ ws₃ L.plainRules Cm M₀ Sat hq (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) x w)
  have hint : EventClose
      ((openView
        (workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.plainRules paths₁ paths₂ ser serO 𝒦
        ws₁ ws₂ ws₃ L.st₁.steps L.st₂.steps L.st₃.steps x w)
        (weaveRules L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w (stop₂ G h₁)
          (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
        ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
          fun ω => ((ω, default), default, default))).map
        (forgetView (workGood L.st₁.steps L.st₂.steps L.st₃.steps ws₁.sum ws₂.sum ws₃.sum J₁ J₂
          J₃ (romGood₃ h₁ h₂))))
      ((uniform _).map (workSimViewChk₃ (P := P) ℰ Why D piv ser serO ws₁ ws₂ ws₃ L.st₁.steps
          L.st₂.steps L.st₃.steps
          (wideSlices (P := P) ℰ Why D (rustCode_reads R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p))
          (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) J₁ J₂ J₃ x)) 0 := by
    rw [← openView_forget_shadow_free hgood default default default hsame]
    unfold workProverChk₃ workLoopProver₃
    exact hint₁
  have hS : OpenShape
      (workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.plainRules paths₁ paths₂ ser serO 𝒦
        ws₁ ws₂ ws₃ L.st₁.steps L.st₂.steps L.st₃.steps x w)
      (weaveRules L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w (stop₂ G h₁)
          (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
      L.rootOf blockSeed seedQuery SeedKVal (fun _ bs => L.seed₁ bs)
      (fun _ _ bs => L.seed₂ bs) (fun _ _ _ bs => L.seed₃ bs) := by
    unfold workProverChk₃ workLoopProver₃
    exact WorkChainLayout.openShape_plain_weave paths₁ paths₂ _ _ _ _ _ _ _ hL
      (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w (stop₂ G h₁)
        (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃ hN₁ hN₂ hN₃ (fun _ _ => length_optSer_lt hser _)
      (fun _ _ _ => length_optSer_lt hser _)
      (fun _ _ _ _ => length_headMsg_lt _ _ _ (fun _ _ => length_optSer_lt hser _)
        (fun _ _ => length_optSer_lt hserO _) _ _ _)
  exact blake2s_plain_seeded_shape_close (L.plainRules.layout h₁ h₂) paths₁ paths₂
    (plainLayoutProver
      (workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat L.plainRules paths₁ paths₂ ser serO 𝒦
        ws₁ ws₂ ws₃ L.st₁.steps L.st₂.steps L.st₃.steps x w)) L.rootOf
    (weaveRules L.st₁.steps L.st₂.steps L.st₃.steps
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w (stop₂ G h₁)
          (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
    hS.plainLayout c _ _ _ hgood hint hv hp hrow hpre hpost

end Rust

end Recovery

end PQZcash.Hinoki.ZK
