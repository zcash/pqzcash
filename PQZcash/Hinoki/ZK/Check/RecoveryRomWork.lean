module

public import PQZcash.Hinoki.ZK.RecoveryRomWork
public import PQZcash.Hinoki.ZK.Check.RecoveryRomFull

@[expose] public section

/-!
# `RecoveryRomWork.lean` for the check of a `PublicCheck`

Copies of declarations of `RecoveryRomWork.lean` with `Decoder.goodChk`, the check of a
`PublicCheck` (`Check/Basic.lean`), in place of `Decoder.good`. The statements and the proofs are
the originals with the new names. Each docstring names its original.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly

open MeasureTheory

open scoped ENNReal

namespace Recovery

open Schedule LayoutS Disclosures Interactive CompactS Checks

section Hint

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} {k : ℕ}
  (E : Decoder p Fp Fq2 Stmt HC Hd header G (Fin k → Block)) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  {h₁ h₂ : ℕ}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Kc : ColumnCode F128 G Hd (Fin G.groups → Fin k → Block) (2 ^ h₁) (2 ^ h₂)}
  (ws₁ ws₂ ws₃ : List ℕ) {Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128)}

variable [chk : PublicCheck S]

/-- `fullProver₃_go` for the check of a `PublicCheck`: the same statement and proof with
`Decoder.goodChk` in place of `Decoder.good`. -/
theorem fullProver₃_go_chk (R : Rules₃) (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop) (hq : 0 < G.queries₁)
    (d₂ d₃ : List Block → Bool) (x : Stmt) (w : Wit)
    (ω : ((ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) ×
      (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)) ×
        (Fin ws₂.sum → Block) × (Fin ws₃.sum → Block)) (b₁ b₂ b₃ : List Block)
    (hg : romGood₃ h₁ h₂
      ((fullProverChk₃ E Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser serO Kc ws₁ ws₂ ws₃ x w).view
        ω b₁ b₂ b₃) = true) :
    (sqRulesChk₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃).go₁ ω b₁ = true ∧
      (sqRulesChk₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃).go₂ ω b₁ b₂ = true := by
  refine rulesLoopProver₃_squeeze_go R paths₁ paths₂ (optSer ser) (optSer serO)
    (sqOpened₁ E Kc ws₁ ws₂ x) (fun _ _ _ z => lastOpenedOf Kc (firstLeaf h₁ h₂) z)
    ((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w)
    ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) ws₁ ws₂ ws₃
    (fun ω => wideRows₁ (header := header) Why D Src Cm M₀ Kc x w ω.1)
    (sqRows₂ E Why D Src Cm M₀ Kc ws₁ ws₂ ws₃ x w) (romGood₃ h₁ h₂) d₂ d₃ ?_
    (fun _ _ _ => rfl) ω b₁ b₂ b₃ hg
  intro ω b₁ b₂ b₃ hg i hi
  have h : (lastOpenedOf Kc (firstLeaf h₁ h₂)
      (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).last ω.1
        (Rounds.regroup (ws₁ ++ ws₂ ++ ws₃) (List.ofFn ω.2) (b₁ ++ b₂ ++ b₃)))).Nonempty :=
    of_decide_eq_true hg
  exact romLayout_halt_eq_false_chk E x w ω.1 _
    ((nonempty_lastOpenedOf_iff Kc hq _ _).mp h) i hi

/-- `fullProver₃_forget_close` for the check of a `PublicCheck`: the same statement and proof with
`Decoder.goodChk` in place of `Decoder.good`. -/
theorem fullProver₃_forget_close_chk (R : Rules₃) (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀ (replay (Why := Why) P header) E.laws Sat)
    (hK : Kc.Reads E.frame) (hpos : Kc.EarlyPos) (hsq : SqueezePos E Kc ws₁ ws₂)
    (hall : ∀ x hd, ∃ f : Fin E.nh → Fin k → Block, header x (E.decH f) = hd)
    (hq : 0 < G.queries₁) (hk : ∀ w ∈ ws₁ ++ ws₂ ++ ws₃, w ≤ k)
    (hws₁ : ws₁.length = E.nh + E.np + (G.lanes₀ + 1)) (hws₂ : ws₂.length = 2)
    (hws₃ : ws₃.length = G.lanes₁ + 2) (d₂ d₃ : List Block → Bool) {x : Stmt} {w : Wit}
    (hw : Sat x w) :
    EventClose
      ((openView
        (fullProverChk₃ E Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser serO Kc ws₁ ws₂ ws₃ x w)
        (sqRulesChk₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃)
        (loopState
          (prodLaw (prodLaw (tapes E.laws (schedule p)).prover (uniform (S.PadIdx → F128)))
            (uniform (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block))) ws₂.sum
          ws₃.sum)).map (forgetView (romGood₃ h₁ h₂)))
      ((uniform (SimRand S E)).map
        (sqSimViewChk₃ E Why D piv ser serO ws₁ ws₂ ws₃ (wideSlices E Why D hK) d₂ d₃ x)) 0 := by
  have hlen : (ws₁ ++ ws₂ ++ ws₃).length = E.nh + E.np + G.groups := by
    rw [List.length_append, List.length_append, hws₁, hws₂, hws₃]
    have := rounds_split G E.nh E.np
    omega
  -- The simulator, with the flags of the stop of the layout: they are not read.
  have hfun : sqSimViewChk₃ E Why D piv ser serO ws₁ ws₂ ws₃ (wideSlices E Why D hK) d₂ d₃ x =
      (Option.map (compressView d₂ d₃ ∘ stageView (blake2sStageView (optSer ser) (optSer serO)
        (sqOpened₁ E Kc ws₁ ws₂ x) (fun _ _ _ z => lastOpenedOf Kc (firstLeaf h₁ h₂) z)
        (fun _ _ _ z => columnOfView (wideSlices E Why D hK) z)) ws₁.sum ws₂.sum) ∘
        (Option.map (Rounds.splitView ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x)
          (ws₁ ++ ws₂ ++ ws₃)) ∘ simAttemptChk E Why D piv x)) :=
    funext fun ρ => sqSimView₃_eq_chk E Why D piv ser serO ws₁ ws₂ ws₃ (wideSlices E Why D hK)
      ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) d₂ d₃ x ρ
  rw [hfun]
  refine rulesLoopProver₃_squeeze_forget_close R paths₁ paths₂
    (optSer ser) (optSer serO) (sqOpened₁ E Kc ws₁ ws₂ x)
    (fun _ _ _ z => lastOpenedOf Kc (firstLeaf h₁ h₂) z)
    (fun _ _ _ z => columnOfView (wideSlices E Why D hK) z)
    ((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w)
    ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) ws₁ ws₂ ws₃
    (fun ω => wideRows₁ (header := header) Why D Src Cm M₀ Kc x w ω.1)
    (sqRows₂ E Why D Src Cm M₀ Kc ws₁ ws₂ ws₃ x w) hk _ (simAttemptChk E Why D piv x)
    (romGood₃ h₁ h₂) (fun v => v.2.isSome) d₂ d₃ ?_ ?_ ?_ (fun _ _ _ => rfl) ?_ ?_
  · -- The test on a view of the format reads whether the response is a view.
    intro ω cs _
    rw [Bool.eq_iff_iff]
    change decide (lastOpenedOf Kc (firstLeaf h₁ h₂) _).Nonempty = true ↔ _
    rw [decide_eq_true_eq]
    exact nonempty_lastOpenedOf_iff Kc hq _ _
  · intro ω cs _ hg i hi
    exact romLayout_halt_eq_false_chk E x w ω cs hg i hi
  · intro ω b₁ b₂ b₃ hg i hi
    have h : (lastOpenedOf Kc (firstLeaf h₁ h₂)
        (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).last ω.1
          (Rounds.regroup (ws₁ ++ ws₂ ++ ws₃) (List.ofFn ω.2) (b₁ ++ b₂ ++ b₃)))).Nonempty :=
      of_decide_eq_true hg
    exact romLayout_halt_eq_false_chk E x w ω.1 _
      ((nonempty_lastOpenedOf_iff Kc hq _ _).mp h) i hi
  · rintro ⟨ω, sh⟩ b₁ b₂ b₃ hb₁ hb₂ hb₃ hg j hj
    have h3 := Rounds.regroup_append₃ ws₁ ws₂ ws₃ (List.ofFn sh) b₁ b₂ b₃ List.length_ofFn
      hb₁.symm hb₂.symm
    obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = Rounds.regroup ws₁ ((List.ofFn sh).take ws₁.length) b₁ :=
      ⟨_, rfl⟩
    obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = Rounds.regroup ws₂
        (((List.ofFn sh).drop ws₁.length).take ws₂.length) b₂ := ⟨_, rfl⟩
    obtain ⟨c₃, hc₃⟩ : ∃ c₃, c₃ = Rounds.regroup ws₃
        (((List.ofFn sh).drop ws₁.length).drop ws₂.length) b₃ := ⟨_, rfl⟩
    rw [← hc₁, ← hc₂, ← hc₃] at h3
    have hs₁ : ((List.ofFn sh).take ws₁.length).length = ws₁.length := by
      rw [List.length_take, List.length_ofFn, List.length_append, List.length_append]
      omega
    have hs₂ : (((List.ofFn sh).drop ws₁.length).take ws₂.length).length = ws₂.length := by
      rw [List.length_take, List.length_drop, List.length_ofFn, List.length_append,
        List.length_append]
      omega
    have hl₁ : c₁.length = E.nh + E.np + (G.lanes₀ + 1) := by
      rw [hc₁, Rounds.length_regroup ws₁ _ b₁ hb₁.symm hs₁, hws₁]
    have hl₂ : c₂.length = 2 := by
      rw [hc₂, Rounds.length_regroup ws₂ _ b₂ hb₂.symm hs₂, hws₂]
    -- The response is a view.
    have hz0 : (lastOpenedOf Kc (firstLeaf h₁ h₂)
        (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).last ω
          (Rounds.regroup (ws₁ ++ ws₂ ++ ws₃) (List.ofFn sh) (b₁ ++ b₂ ++ b₃)))).Nonempty :=
      hg.elim (fun h => of_decide_eq_true h) fun h => of_decide_eq_true h
    have hz := (nonempty_lastOpenedOf_iff Kc hq _ _).mp hz0
    rw [h3] at hz
    -- The positions of the two openings, at the wide challenges of the prover.
    have hj' : j ∈ wideOpened₁ E Kc x (c₁ ++ c₂) ∨
        j ∈ lastOpenedOf Kc (firstLeaf h₁ h₂)
          (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).last ω (c₁ ++ c₂ ++ c₃)) := by
      rcases hj with hj | hj
      · left
        have hj1 : j ∈ wideOpened₁ E Kc x (Rounds.regroup (ws₁ ++ ws₂)
            (List.replicate (ws₁ ++ ws₂).length default)
            (((((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).squeeze
                ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) (ws₁ ++ ws₂ ++ ws₃)).rounds
                  (ω, sh) [] b₁ ++
              (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).squeeze
                ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) (ws₁ ++ ws₂ ++ ws₃)).rounds
                  (ω, sh) b₁ b₂).map Prod.snd)) := hj
        rw [List.map_append, Rounds.Prover.map_snd_rounds, Rounds.Prover.map_snd_rounds,
          hsq x _ ((List.ofFn sh).take ws₁.length ++
            ((List.ofFn sh).drop ws₁.length).take ws₂.length) (b₁ ++ b₂)
            List.length_replicate (by rw [List.length_append, hs₁, hs₂, List.length_append])
            (by rw [List.sum_append, List.length_append, hb₁, hb₂]),
          Rounds.regroup_append ws₁ ws₂ _ _ b₁ b₂ hb₁.symm hs₁, ← hc₁, ← hc₂] at hj1
        exact hj1
      · right
        have hj2 : j ∈ lastOpenedOf Kc (firstLeaf h₁ h₂)
            (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).last ω
              (Rounds.regroup (ws₁ ++ ws₂ ++ ws₃) (List.ofFn sh) (b₁ ++ b₂ ++ b₃))) := hj
        rwa [h3] at hj2
    have key := wideLayout_open_rows_chk E Why D piv Src Cm M₀ Sat (wideSlices E Why D hK) hpos x w
      ω c₁ c₂ c₃ hl₁ hl₂ hz j hj'
    rw [← h3, hc₁] at key
    exact key
  · have hcap :=
      recovery_wide_rounds_successOnly_hvzk_chk_error_bound E Why D piv Src Cm M₀ Sat TF hall hw
    rw [romLayout_simLaw_eq_simAttempt_chk E D piv _ Sat x] at hcap
    rw [hlen]
    exact hcap

end Hint

section Model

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
  (Sat : Stmt → Wit → Prop) {h₁ h₂ : ℕ} (R : Rules₃)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  (Kc : ColumnCode F128 G Hd (Fin G.groups → Fin k → Block) (2 ^ h₁) (2 ^ h₂))
  (ws₁ ws₂ ws₃ : List ℕ) (st₁ st₂ st₃ : List (WStep Block))

variable [chk : PublicCheck S]

/-- `workProver₃` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. -/
noncomputable def workProverChk₃ (x : Stmt) (w : Wit) :
    FSProver₃ (blake2sLayoutFormat₃ (R.layout h₁ h₂) paths₁ paths₂)
      (((ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) ×
        (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)) ×
          (Fin ws₂.sum → Block) × (Fin ws₃.sum → Block)) :=
  workLoopProver₃ R paths₁ paths₂ (optSer ser) (optSer serO) (sqOpened₁ E Kc ws₁ ws₂ x)
    (fun _ _ _ z => lastOpenedOf Kc (firstLeaf h₁ h₂) z)
    (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).squeeze
      ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) (ws₁ ++ ws₂ ++ ws₃))
    (fun ω => wideRows₁ (header := header) Why D Src Cm M₀ Kc x w ω.1)
    (sqRows₂ E Why D Src Cm M₀ Kc ws₁ ws₂ ws₃ x w) ws₂.sum ws₃.sum st₁ st₂ st₃

variable {Kc}
  (Rd : ColumnReader Kc E.frame fun pub => D.extend ((replay (Why := Why) P header).query pub))

/-- `workSimView₃` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. -/
def workSimViewChk₃ (d₂ d₃ : List Block → Bool) (K₁ K₂ K₃ : ℕ) (x : Stmt)
    (ρ : SimRand S E × Tapes₃ Block K₁ K₂ K₃) : Option (Blake2sView₃ h₁ h₂) :=
  weaveSim st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum
    (sqSimViewChk₃ E Why D piv ser serO ws₁ ws₂ ws₃ Rd d₂ d₃ x) ρ

end Model

end Recovery

end PQZcash.Hinoki.ZK
