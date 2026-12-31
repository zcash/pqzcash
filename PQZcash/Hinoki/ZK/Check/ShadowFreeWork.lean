module

public import PQZcash.Hinoki.ZK.ShadowFreeWork
public import PQZcash.Hinoki.ZK.Check.RecoveryRomWork
public import PQZcash.Hinoki.ZK.Check.ShadowFreeRust

@[expose] public section

/-!
# `ShadowFreeWork.lean` for the check of a `PublicCheck`

Copies of declarations of `ShadowFreeWork.lean` with `Decoder.goodChk`, the check of a `PublicCheck`
(`Check/Basic.lean`), in place of `Decoder.good`. The statements and the proofs are the originals
with the new names. Each docstring names its original.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields

namespace Recovery

open Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder

section SameRuns

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2)
  (β : ℕ → F128) (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  (Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128))

local notation "ℰ" => rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p

local notation "𝒦" => rustCode (Hd := Hd) (G := G) β k h₁ h₂ K₀ K₁ hq₀ hq₁

set_option quotPrecheck false in
local notation "𝒲" => stage₁ G K₀ K₁ (R.nh + (ℰ).np) ++ stage₂ G K₀ ++ stage₃ G K₀ K₁

variable [chk : PublicCheck S]

/-- `workProver₃_sameRuns_rust` for the check of a `PublicCheck`: the same statement and proof with
`Decoder.goodChk` in place of `Decoder.good`. -/
theorem workProver₃_sameRuns_rust_chk (Rl : Rules₃) (st₁ st₂ st₃ : List (WStep Block))
    (J₁ J₂ J₃ : ℕ) (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (hq : 0 < G.queries₁)
    (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) (x : Stmt) (w : Wit)
    (good : Blake2sView₃ h₁ h₂ → Bool)
    (hgood : ∀ v, good v = true → stageOk st₃ (stage₃ G K₀ K₁).sum J₃ v.coins₃ = true)
    (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (a a' : Fin (𝒲).length → Fin k → Block) (t₂ s₂ : Fin (stage₂ G K₀).sum → Block)
    (t₃ s₃ : Fin (stage₃ G K₀ K₁).sum → Block) :
    SameRuns
      (workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat Rl paths₁ paths₂ ser serO 𝒦
        (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁) st₁ st₂ st₃ x w)
      (weaveRules st₁ st₂ st₃
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
          (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
      (workProverChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat Rl paths₁ paths₂ ser serO 𝒦
        (stage₁ G K₀ K₁ (R.nh + (ℰ).np)) (stage₂ G K₀) (stage₃ G K₀ K₁) st₁ st₂ st₃ x w)
      (weaveRules st₁ st₂ st₃
        (sqRulesChk₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (stage₁ G K₀ K₁ (R.nh + (ℰ).np))
          (stage₂ G K₀) (stage₃ G K₀ K₁) x w (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)) J₁ J₂ J₃)
      good ((ω, a), t₂, t₃) ((ω, a'), s₂, s₃) :=
  sameRuns_weaveProver₃ st₁ st₂ st₃ Rl paths₁ paths₂ J₁ J₂ J₃
    (sq_loopParts_rust_chk R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv ser serO Src Cm M₀ Sat hq hk x w
      ω a a' t₂ s₂ t₃ s₃) good hgood

end SameRuns

end Recovery

end PQZcash.Hinoki.ZK
