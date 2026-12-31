module

public import PQZcash.Hinoki.ZK.RecoveryRomRustPass
public import PQZcash.Hinoki.ZK.Check.RecoveryRomSqueeze
public import PQZcash.Hinoki.ZK.Check.RecoveryRomRetry

@[expose] public section

/-!
# `RecoveryRomRustPass.lean` for the check of a `PublicCheck`

Copies of declarations of `RecoveryRomRustPass.lean` with `Decoder.goodChk`, the check of a
`PublicCheck` (`Check/Basic.lean`), in place of `Decoder.good`. The statements and the proofs are
the originals with the new names. Each docstring names its original.
-/

namespace PQZcash.Hinoki.ZK

open scoped ENNReal

namespace Recovery

open PQZcash.Oracle PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS

section Pass

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {C : Type} [Fintype C] [Inhabited C] {header : Stmt → HC → Hd}
  (E : Decoder p Fp Fq2 Stmt HC Hd header G C) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)

variable (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
  (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)

variable [chk : PublicCheck S]

/-- `romLayout_simLaw_none` for the check of a `PublicCheck`: the same statement and proof with
`Decoder.goodChk` in place of `Decoder.good`. -/
theorem romLayout_simLaw_none_chk (x : Stmt) :
    ((romLayoutChk (Why := Why) E D M piv Sat).simLaw x).toOuterMeasure {none} =
      romFailProbChk E Why D piv x := by
  have h : (romLayoutChk (Why := Why) E D M piv Sat).simLaw x =
      (((attemptSimulator (replay (Why := Why) P header) E.laws D E.frame piv
          (uniform (Fin G.groups → C)) (E.goodChk (Why := Why) D)).law x).map doneView).bind
        (Rounds.resample ((romLayoutChk (Why := Why) E D M piv Sat).dec x)
          ((romLayoutChk (Why := Why) E D M piv Sat).coinsOf x)
          ((romLayoutChk (Why := Why) E D M piv Sat).lift x)) := rfl
  rw [h, Rounds.resample_none_prob, PMF.toOuterMeasure_map_apply]
  rfl

end Pass

end Recovery

end PQZcash.Hinoki.ZK
