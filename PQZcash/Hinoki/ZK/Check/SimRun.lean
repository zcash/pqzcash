module

public import PQZcash.Hinoki.ZK.SimRun
public import PQZcash.Hinoki.ZK.Check.RecoveryRom

@[expose] public section

/-!
# `SimRun.lean` for the check of a `PublicCheck`

Copies of declarations of `SimRun.lean` with `Decoder.goodChk`, the check of a `PublicCheck`
(`Check/Basic.lean`), in place of `Decoder.good`. The statements and the proofs are the originals
with the new names. Each docstring names its original.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle

open scoped ENNReal

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS

section Run

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G} {C : Type} [Inhabited C]
  {header : Stmt → HC → Hd} (E : Decoder p Fp Fq2 Stmt HC Hd header G C) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)

variable [chk : PublicCheck S]

/-- `simAttempt` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. -/
def simAttemptChk (x : Stmt) (ρ : SimRand S E) :
    Option (Rounds.View (RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128) C
      (Option (StagedView F128 G Hd
        (Schedule.Halt (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128) Why)
        (Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)) C))) :=
  (doneView (attemptSimRun (replay (Why := Why) P header) D E.frame piv (E.goodChk (Why := Why) D)
    x ((simCoins E ρ.1).1, ρ.2.1,
      (simTape (schedule p) ρ.2.2.1 (simCoins E ρ.1).2.1, (simCoins E ρ.1).2.2),
      ρ.2.2.2))).map fun v => simLift E Why D v ρ.1

end Run

section Law

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {C : Type} [Fintype C] [Inhabited C] {header : Stmt → HC → Hd}
  (E : Decoder p Fp Fq2 Stmt HC Hd header G C) {Why : Type}
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
    (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)

variable [chk : PublicCheck S]

/-- `romLayout_lift` for the check of a `PublicCheck`: the same statement and proof with
`Decoder.goodChk` in place of `Decoder.good`. -/
theorem romLayout_lift_chk (x : Stmt) :
    (romLayoutChk (Why := Why) E D M piv Sat).lift x = simLift E Why D := by
  funext v f
  change liftView (game M (replay (Why := Why) P header) (schedule p))
    (E.rounds (Why := Why) M) D E.frame x v f = simLift E Why D v f
  unfold liftView simLift
  cases viewParts v with
  | none => rfl
  | some t =>
    obtain ⟨hd, h, pub, oc, rest⟩ := t
    rfl

/-- `romLayout_dec_exact` for the check of a `PublicCheck`: the same statement and proof with
`Decoder.goodChk` in place of `Decoder.good`. -/
theorem romLayout_dec_exact_chk (x : Stmt) :
    (uniform (Fin (E.nh + E.np + G.groups) → C)).map
        ((romLayoutChk (Why := Why) E D M piv Sat).dec x) =
      prodLaw E.laws.header
        (prodLaw (verifierLaw E.laws (schedule p)) (uniform (Fin G.groups → C))) :=
  eventClose_zero_iff.mp
    (((romLayoutChk (Why := Why) E D M piv Sat).dec_close x).mono
      (by rw [tapeErr_zero, add_zero]))

/-- `romLayout_coinsOf_simRun` for the check of a `PublicCheck`: the same statement and proof with
`Decoder.goodChk` in place of `Decoder.good`. -/
theorem romLayout_coinsOf_simRun_chk (x : Stmt)
    (k : HC × (VerifierTape (sorts Fp Fq2) (kind p) (schedule p) × (Fin G.groups → C)))
    (h : Fin G.pins → F128) (m : MsgTape (sorts Fp Fq2) (kind p) (schedule p))
    (z : S.PadIdx → F128)
    (v : StagedView F128 G Hd
      (Schedule.Halt (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128) Why)
      (Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)) C)
    (hv : doneView (attemptSimRun (replay (Why := Why) P header) D E.frame piv
      (E.goodChk (Why := Why) D) x (k.1, h, (simTape (schedule p) m k.2.1, k.2.2), z)) = some v) :
    (romLayoutChk (Why := Why) E D M piv Sat).coinsOf x v = k := by
  obtain ⟨pub', rest, hsim, -, rfl⟩ := doneView_simRun_eq_some hv
  change (simulate (replay (Why := Why) P header) (schedule p)
    (start (sorts Fp Fq2) (kind p) x (header x k.1) h) (simTape (schedule p) m k.2.1)).map
      (fun pub => (header x k.1, pub, k.2.2)) = .done pub' at hsim
  cases hr : simulate (replay (Why := Why) P header) (schedule p)
      (start (sorts Fp Fq2) (kind p) x (header x k.1) h) (simTape (schedule p) m k.2.1) with
  | abort e =>
    rw [hr] at hsim
    cases hsim
  | done pub =>
    rw [hr] at hsim
    obtain rfl := Result.done.inj hsim
    obtain ⟨evs, hq, hrec⟩ := simulate_done_recTape E.dflt _ (schedule p) hr
    change (E.recH x (header x k.1), (recTape E.dflt (schedule p) pub.events, k.2.2)) = k
    rw [E.recH_header, hq]
    exact Prod.ext rfl (Prod.ext hrec rfl)

/-- `romLayout_simLaw_eq_simAttempt` for the check of a `PublicCheck`: the same statement and proof
with `Decoder.goodChk` in place of `Decoder.good`. -/
theorem romLayout_simLaw_eq_simAttempt_chk (x : Stmt) :
    (romLayoutChk (Why := Why) E D M piv Sat).simLaw x =
      (uniform (SimRand S E)).map (simAttemptChk E Why D piv x) := by
  have h := (romLayoutChk (Why := Why) E D M piv Sat).simLaw_eq_blockFirst x
    (uniform (MsgTape (sorts Fp Fq2) (kind p) (schedule p)))
    (fun m tv => (simTape (schedule p) m tv.1, tv.2))
    (romLayout_dec_exact_chk E D piv M Sat x)
    (prodLaw_simLaw_eq_map E.laws (schedule p) (uniform (Fin G.groups → C)))
    (fun k h m z v hv => romLayout_coinsOf_simRun_chk E D piv M Sat x k h m z v hv)
  rw [h, prodLaw_uniform, prodLaw_uniform, prodLaw_uniform]
  refine congrArg (PMF.map · _) (funext fun ρ => ?_)
  rw [romLayout_lift_chk]
  rfl

end Law

end Recovery

end PQZcash.Hinoki.ZK
