module

public import PQZcash.Hinoki.ZK.RecoveryRom
public import PQZcash.Hinoki.ZK.Check.Basic

@[expose] public section

/-!
# `RecoveryRom.lean` for the check of a `PublicCheck`

Copies of declarations of `RecoveryRom.lean` with `Decoder.goodChk`, the check of a `PublicCheck`
(`Check/Basic.lean`), in place of `Decoder.good`. The statements and the proofs are the originals
with the new names. Each docstring names its original.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS

open scoped ENNReal

section Rom

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {C : Type} [Fintype C] [Inhabited C]

variable {header : Stmt → HC → Hd} (E : Decoder p Fp Fq2 Stmt HC Hd header G C)

variable {Why : Type} {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords))

variable (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
  (Data p P.witnessWords))

variable (piv : Fin G.pins → S.PadIdx) (Satisfies : Stmt → Wit → Prop)

variable [chk : PublicCheck S]

/-- `romLayout` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of `Decoder.good`. -/
noncomputable def romLayoutChk :
    DecodedLayout
      ((game M (replay (Why := Why) P header) (schedule p)).withCoins (Fin G.groups → C))
      (layout D E.frame piv (blindSq p P.witnessWords) (replay (Why := Why) P header).query)
      ((tapes E.laws (schedule p)).withCoins (uniform (Fin G.groups → C))) Satisfies
      (E.goodChk (Why := Why) D) (E.nh + E.np + G.groups) C
      (RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128)
      (Option (StagedView F128 G Hd
        (Schedule.Halt (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128) Why)
        (Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)) C))
      (0 + tapeErr (kind p) (fun _ => 0) (schedule p)) :=
  (placementSLayout (game M (replay (Why := Why) P header) (schedule p)) (E.rounds M) D piv
    (blindSq p P.witnessWords) E.frame (E.goodChk (Why := Why) D) (stopOn G (zeroBad E.rd))
    (groupFrame_inRounds E.pinDir E.pinMid E.rd) Satisfies
    (fun hd h pub oc l hl hs => goodWith_eq_false_of_stopOn _ _ hd h pub oc l hl hs)).withHalt
    (fun _ => flagHalt Chunk.halted)
    (fun x w ω cs hg i _ => placementS_flagHalt (E.rounds M) Chunk.halted rfl
      (fun x hd h pub i => prefixRounds_shown_halted M (replay (Why := Why) P header) E.laws
        (schedule p) E.cnt E.dec E.dflt E.decH (blockLaws_header_close E.cnt E.dec E.decH)
        E.recH E.recH_header (fun _ => 0) (blockLaws_coin_close E.cnt E.dec E.decH) x hd h pub i)
      (groupFrame_inRounds E.pinDir E.pinMid E.rd) x w ω cs hg i)

variable {D piv M Satisfies} in
/-- `romLayout_halt_eq_false` for the check of a `PublicCheck`: the same statement and proof with
`Decoder.goodChk` in place of `Decoder.good`. -/
theorem romLayout_halt_eq_false_chk (x : Stmt) (w : Wit)
    (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) (cs : List C)
    (hg : (romLayoutChk (Why := Why) E D M piv Satisfies).goodR x
      (((romLayoutChk (Why := Why) E D M piv Satisfies).prover x w).view ω cs) = true)
    (i : ℕ) (hi : i ≤ cs.length) :
    (romLayoutChk (Why := Why) E D M piv Satisfies).halt x
      (((romLayoutChk (Why := Why) E D M piv Satisfies).prover x w).rounds ω [] (cs.take i)) =
        false := by
  have h₁ := placementS_hgood (E.rounds (Why := Why) M) (stopOn G (zeroBad E.rd))
    (fun hd h pub oc l hl hs => goodWith_eq_false_of_stopOn _ _ hd h pub oc l hl hs) x w ω cs hg
    i hi
  have h₂ := placementS_flagHalt (E.rounds (Why := Why) M) Chunk.halted rfl
    (fun x hd h pub i => prefixRounds_shown_halted M (replay (Why := Why) P header) E.laws
      (schedule p) E.cnt E.dec E.dflt E.decH (blockLaws_header_close E.cnt E.dec E.decH)
      E.recH E.recH_header (fun _ => 0) (blockLaws_coin_close E.cnt E.dec E.decH) x hd h pub i)
    (groupFrame_inRounds E.pinDir E.pinMid E.rd) x w ω cs hg i
  change (roundsHalt _ _ _ _ _ _ _ _ _ || flagHalt _ _) = false
  rw [Bool.or_eq_false_iff]
  exact ⟨h₁, h₂⟩

end Rom

end Recovery

end PQZcash.Hinoki.ZK
