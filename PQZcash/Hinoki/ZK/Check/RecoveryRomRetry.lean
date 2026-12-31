module

public import PQZcash.Hinoki.ZK.RecoveryRomRetry
public import PQZcash.Hinoki.ZK.Check.RecoveryRom

@[expose] public section

/-!
# `RecoveryRomRetry.lean` for the check of a `PublicCheck`

Copies of declarations of `RecoveryRomRetry.lean` with `Decoder.goodChk`, the check of a
`PublicCheck` (`Check/Basic.lean`), in place of `Decoder.good`. The statements and the proofs are
the originals with the new names. Each docstring names its original.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

open scoped ENNReal

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS

section Rounds

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {C : Type} [Fintype C] [Inhabited C] {header : Stmt → HC → Hd}
  (E : Decoder p Fp Fq2 Stmt HC Hd header G C) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128))
  (B : Base p P.witnessWords Fp Fq2 Stmt Wit Hd (Fin G.pins → F128))

variable [chk : PublicCheck S]

/-- `romFailProb` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. -/
noncomputable abbrev romFailProbChk (x : Stmt) : ℝ≥0∞ :=
  doneFailProb (replay (Why := Why) P header) E.laws D E.frame piv
    (uniform (Fin G.groups → C)) (E.goodChk (Why := Why) D) x

end Rounds

end Recovery

end PQZcash.Hinoki.ZK
