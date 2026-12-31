module

public import PQZcash.Hinoki.ZK.RecoveryRomWorkComplete
public import PQZcash.Hinoki.ZK.Check.RecoveryRomWork

@[expose] public section

/-!
# `RecoveryRomWorkComplete.lean` for the check of a `PublicCheck`

Copies of declarations of `RecoveryRomWorkComplete.lean` with `Decoder.goodChk`, the check of a
`PublicCheck` (`Check/Basic.lean`), in place of `Decoder.good`. The statements and the proofs are
the originals with the new names. Each docstring names its original.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly

open scoped ENNReal

namespace Recovery

open Schedule LayoutS Disclosures Interactive CompactS Checks

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} {k : ℕ}
  (E : Decoder p Fp Fq2 Stmt HC Hd header G (Fin k → Block)) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128))
  (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
  (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
    (Data p P.witnessWords))
  (Sat : Stmt → Wit → Prop) {h₁ h₂ : ℕ} (R R₀ : Rules₃)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  (Kc : ColumnCode F128 G Hd (Fin G.groups → Fin k → Block) (2 ^ h₁) (2 ^ h₂))
  (ws₁ ws₂ ws₃ : List ℕ) (st₁ st₂ st₃ : List (WStep Block))

variable [chk : PublicCheck S]

section Simulator

variable {Kc}

/-- `recovery_work_sim_fail_prob_le` for the check of a `PublicCheck`: the same statement and proof
with `Decoder.goodChk` in place of `Decoder.good`. -/
theorem recovery_work_sim_fail_chk_prob_le
    (Rd : ColumnReader Kc E.frame fun pub => D.extend ((replay (Why := Why) P header).query pub))
    (d₂ d₃ : List Block → Bool) (K₁ K₂ K₃ : ℕ) (x : Stmt) (hn₁ : coinCount st₁ = ws₁.sum)
    (hn₂ : coinCount st₂ = ws₂.sum) (hn₃ : coinCount st₃ = ws₃.sum)
    (hK₁ : searchBlocks st₁ ≤ K₁) (hK₂ : searchBlocks st₂ ≤ K₂)
    (hK₃ : searchBlocks st₃ ≤ K₃) :
    ((uniform (SimRand S E × Tapes₃ Block K₁ K₂ K₃)).map
        (workSimViewChk₃ E Why D piv ser serO ws₁ ws₂ ws₃ st₁ st₂ st₃ Rd d₂ d₃ K₁ K₂ K₃
          x)).toOuterMeasure {none} ≤
      ((uniform (SimRand S E)).map
        (sqSimViewChk₃ E Why D piv ser serO ws₁ ws₂ ws₃ Rd d₂ d₃ x)).toOuterMeasure {none} +
        (overflowBound st₁ + (overflowBound st₂ + overflowBound st₃)) :=
  weaveSim_fail_prob_le st₁ st₂ st₃ hn₁ hn₂ hn₃ K₁ K₂ K₃ hK₁ hK₂ hK₃
    (sqSimViewChk₃ E Why D piv ser serO ws₁ ws₂ ws₃ Rd d₂ d₃ x)

end Simulator

end Recovery

end PQZcash.Hinoki.ZK
