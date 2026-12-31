module

public import PQZcash.Hinoki.ZK.ShadowParts
public import PQZcash.Hinoki.ZK.Check.RecoveryRomFull

@[expose] public section

/-!
# `ShadowParts.lean` for the check of a `PublicCheck`

Copies of declarations of `ShadowParts.lean` with `Decoder.goodChk`, the check of a `PublicCheck`
(`Check/Basic.lean`), in place of `Decoder.good`. The statements and the proofs are the originals
with the new names. Each docstring names its original.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields

namespace Recovery

open Schedule LayoutS Disclosures Interactive CompactS Checks

open scoped ENNReal

section Read

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} {C : Type} [Fintype C] [Inhabited C]
  (E : Decoder p Fp Fq2 Stmt HC Hd header G C) {m₁ m₂ : ℕ}
  (Kc : ColumnCode F128 G Hd (Fin G.groups → C) m₁ m₂)

variable {E Kc}

variable {Why : Type} {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords))
  (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
    (Data p P.witnessWords))
  (piv : Fin G.pins → S.PadIdx) (Sat : Stmt → Wit → Prop)

variable [chk : PublicCheck S]

/-- `Decoder.SameRead.msg_eq` for the check of a `PublicCheck`: the same statement and proof with
`Decoder.goodChk` in place of `Decoder.good`. -/
theorem Decoder.SameRead.msg_eq_chk {cs cs' : List C} (h : E.SameRead Kc cs cs') (x : Stmt)
    (w : Wit) (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) :
    ((romLayoutChk (Why := Why) E D M piv Sat).prover x w).msg ω cs =
      ((romLayoutChk (Why := Why) E D M piv Sat).prover x w).msg ω cs' := by
  refine roundsProver_msg_congr (game M (replay (Why := Why) P header) (schedule p))
    (E.rounds (Why := Why) M) D piv (blindSq p P.witnessWords) E.frame (E.goodChk (Why := Why) D)
    x w ω h.length h.header (fun hd hp s => ?_) h.tape h.frame
  have hlen : ((cs.drop E.nh).take E.np).length = ((cs'.drop E.nh).take E.np).length := by
    rw [List.length_take, List.length_take, List.length_drop, List.length_drop, h.length]
  change chunk M (replay (Why := Why) P header) E.cnt E.dec (schedule p) _ _ s _ _ =
    chunk M (replay (Why := Why) P header) E.cnt E.dec (schedule p) _ _ s _ _
  rw [hlen]
  exact chunk_congr_of_decCoin _ _ _ _ _ h.pre

/-- `Decoder.SameReads.halt_eq` for the check of a `PublicCheck`: the same statement and proof with
`Decoder.goodChk` in place of `Decoder.good`. -/
theorem Decoder.SameReads.halt_eq_chk {cs cs' : List C} (h : E.SameReads Kc cs cs') (x : Stmt)
    (w : Wit) (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) :
    (romLayoutChk (Why := Why) E D M piv Sat).halt x
        (((romLayoutChk (Why := Why) E D M piv Sat).prover x w).rounds ω [] cs) =
      (romLayoutChk (Why := Why) E D M piv Sat).halt x
        (((romLayoutChk (Why := Why) E D M piv Sat).prover x w).rounds ω [] cs') := by
  have hl := h.self.length
  have hfst : (((romLayoutChk (Why := Why) E D M piv Sat).prover x w).rounds ω [] cs).map Prod.fst =
      (((romLayoutChk (Why := Why) E D M piv Sat).prover x w).rounds ω [] cs').map Prod.fst := by
    rw [Rounds.Prover.map_fst_rounds, Rounds.Prover.map_fst_rounds, hl]
    exact List.map_congr_left fun i _ => (h i).msg_eq_chk D M piv Sat x w ω
  change (roundsHalt _ _ _ _ _ _ _ _ _ || flagHalt _ _) = (roundsHalt _ _ _ _ _ _ _ _ _ ||
    flagHalt _ _)
  rw [flagHalt_congr _ hfst]
  refine congrArg (· || _) (roundsHalt_congr _ _ _ _ _ _ _ _ ?_ ?_ ?_)
  · rw [Rounds.Prover.length_rounds, Rounds.Prover.length_rounds, hl]
  · rw [Rounds.Prover.map_snd_rounds, Rounds.Prover.map_snd_rounds]
    exact h.self.header
  · intro hd
    rw [Rounds.Prover.map_snd_rounds, Rounds.Prover.map_snd_rounds]
    exact h.self.stop hd

omit [Fintype Fp] [Fintype Fq2] [Fintype C] in
/-- `Decoder.SameRead.good_eq` for the check of a `PublicCheck`: the same statement and proof with
`Decoder.goodChk` in place of `Decoder.good`. -/
theorem Decoder.SameRead.good_eq_chk {cs cs' : List C} (h : E.SameRead Kc cs cs') (hd : Hd)
    (hp : Fin G.pins → F128) (pub : Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)) :
    E.goodChk (Why := Why) D hd hp (hd, pub, groupsOf G (E.nh + E.np) cs) =
      E.goodChk (Why := Why) D hd hp (hd, pub, groupsOf G (E.nh + E.np) cs') := by
  unfold Decoder.goodChk goodWith
  dsimp only
  rw [h.frame, h.bad]

/-- `Decoder.SameRead.lastOpened_eq` for the check of a `PublicCheck`: the same statement and proof
with `Decoder.goodChk` in place of `Decoder.good`. -/
theorem Decoder.SameRead.lastOpened_eq_chk {cs cs' : List C} (h : E.SameRead Kc cs cs')
    (j₀ : Fin (m₁ + m₂)) (x : Stmt) (w : Wit)
    (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) :
    lastOpenedOf Kc j₀ (((romLayoutChk (Why := Why) E D M piv Sat).prover x w).last ω cs) =
      lastOpenedOf Kc j₀ (((romLayoutChk (Why := Why) E D M piv Sat).prover x w).last ω cs') := by
  change lastOpenedOf Kc j₀ (if cs.length = E.nh + E.np + G.groups then
      stagedAttempt (game M (replay (Why := Why) P header) (schedule p))
        (E.rounds (Why := Why) M) D piv (blindSq p P.witnessWords) E.frame
        (E.goodChk (Why := Why) D) x w ω cs else none) =
    lastOpenedOf Kc j₀ (if cs'.length = E.nh + E.np + G.groups then
      stagedAttempt (game M (replay (Why := Why) P header) (schedule p))
        (E.rounds (Why := Why) M) D piv (blindSq p P.witnessWords) E.frame
        (E.goodChk (Why := Why) D) x w ω cs' else none)
  rw [h.length]
  split_ifs
  · exact lastOpenedOf_stagedAttempt_congr _ _ D piv _ _ _ Kc j₀ x w ω h.header h.tape
      (fun hd hp pub => h.good_eq_chk D hd hp pub) h.pos₁
  · rfl

end Read

section Wide

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} {k : ℕ}
  {E : Decoder p Fp Fq2 Stmt HC Hd header G (Fin k → Block)} {Why : Type}
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128))
  (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
  (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
    (Data p P.witnessWords))
  (Sat : Stmt → Wit → Prop) {h₁ h₂ : ℕ}
  {Kc : ColumnCode F128 G Hd (Fin G.groups → Fin k → Block) (2 ^ h₁) (2 ^ h₂)}

variable [chk : PublicCheck S]

/-- `Decoder.SameReads.squeezeL_msg_eq` for the check of a `PublicCheck`: the same statement and
proof with `Decoder.goodChk` in place of `Decoder.good`. -/
theorem Decoder.SameReads.squeezeL_msg_eq_chk (ws : List ℕ) {sh sh' : List (Fin k → Block)}
    {bs bs' : List Block} (hl : bs.length = bs'.length)
    (h : E.SameReads Kc (Rounds.regroup ws sh bs) (Rounds.regroup ws sh' bs')) (x : Stmt)
    (w : Wit) (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) :
    (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).squeezeL
        ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) ws sh).msg ω bs =
      (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).squeezeL
        ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) ws sh').msg ω bs' := by
  change ((if Rounds.atStart ws bs.length then some _ else none, _) : Option _ × Bool) =
    (if Rounds.atStart ws bs'.length then some _ else none, _)
  rw [hl, h.self.msg_eq_chk D _ piv Sat x w ω, h.halt_eq_chk D _ piv Sat x w ω]

/-- `lastOpenedOf_squeeze_eq_empty_of_flag` for the check of a `PublicCheck`: the same statement and
proof with `Decoder.goodChk` in place of `Decoder.good`. -/
theorem lastOpenedOf_squeeze_eq_empty_of_flag_chk (hq : 0 < G.queries₁)
    (j₀ : Fin (2 ^ h₁ + 2 ^ h₂)) (ws : List ℕ) (x : Stmt) (w : Wit)
    (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (a : Fin ws.length → Fin k → Block) (bs ext : List Block)
    (hflag : Rounds.flagStop ((((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).squeeze
      ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) ws).rounds (ω, a) [] bs) = true) :
    lastOpenedOf Kc j₀ ((((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).squeeze
      ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) ws).last (ω, a) (bs ++ ext)) = ∅ := by
  by_contra hne
  have hsome := (nonempty_lastOpenedOf_iff Kc hq j₀ _).mp (Finset.nonempty_iff_ne_empty.mpr hne)
  have hno := fun i hi => romLayout_halt_eq_false_chk (Satisfies := Sat) E x w ω
    (Rounds.regroup ws (List.ofFn a) (bs ++ ext)) hsome i hi
  have hf := Rounds.Prover.squeeze_flagStop_eq_false _ _ ws (ω, a) (bs ++ ext) hno bs.length
    (by rw [List.length_append]; omega)
  rw [List.take_left' rfl, hflag] at hf
  cases hf

end Wide

end Recovery

end PQZcash.Hinoki.ZK
