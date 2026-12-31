module

public import PQZcash.Hinoki.ZK.RecoveryComplete
public import PQZcash.Hinoki.ZK.Check.RecoveryRomRustPass
public import PQZcash.Hinoki.ZK.Check.RecoveryRomWorkComplete

@[expose] public section

/-!
# `RecoveryComplete.lean` for the check of a `PublicCheck`

Copies of declarations of `RecoveryComplete.lean` with `Decoder.goodChk`, the check of a
`PublicCheck` (`Check/Basic.lean`), in place of `Decoder.good`. The statements and the proofs are
the originals with the new names. Each docstring names its original.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

open scoped ENNReal

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb Prune

section SimFail

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} {k : ℕ}
  (E : Decoder p Fp Fq2 Stmt HC Hd header G (Fin k → Block)) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  {h₁ h₂ : ℕ}
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Kc : ColumnCode F128 G Hd (Fin G.groups → Fin k → Block) (2 ^ h₁) (2 ^ h₂)}
  (ws₁ ws₂ ws₃ : List ℕ)
  (Rd : ColumnReader Kc E.frame fun pub => D.extend ((replay (Why := Why) P header).query pub))
  (d₂ d₃ : List Block → Bool)

variable [chk : PublicCheck S]

/-- `sqSimView₃_none_prob` for the check of a `PublicCheck`: the same statement and proof with
`Decoder.goodChk` in place of `Decoder.good`. -/
theorem sqSimView₃_none_prob_chk (x : Stmt) :
    ((uniform (SimRand S E)).map
        (sqSimViewChk₃ E Why D piv ser serO ws₁ ws₂ ws₃ Rd d₂ d₃ x)).toOuterMeasure {none} =
      romFailProbChk E Why D piv x := by
  let M : ProverModel (sorts Fp Fq2) (kind p) Stmt Unit Hd (Fin G.pins → F128)
      (Data p P.witnessWords) := ⟨fun _ _ _ => none, fun _ _ _ => 0⟩
  rw [← romLayout_simLaw_none_chk E Why D piv M (fun _ _ => True) x,
    romLayout_simLaw_eq_simAttempt_chk E D piv M (fun _ _ => True) x,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  congr 1
  ext ρ
  simp only [Set.mem_preimage, Set.mem_singleton_iff, sqSimViewChk₃, Option.map_eq_none_iff]

end SimFail

end Recovery

end PQZcash.Hinoki.ZK
