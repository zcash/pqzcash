module

public import PQZcash.Hinoki.ZK.PlainColumnWork
public import PQZcash.Hinoki.ZK.Check.RecoveryRomWork

@[expose] public section

/-!
# `PlainColumnWork.lean` for the check of a `PublicCheck`

Copies of declarations of `PlainColumnWork.lean` with `Decoder.goodChk`, the check of a
`PublicCheck` (`Check/Basic.lean`), in place of `Decoder.good`. The statements and the proofs are
the originals with the new names. Each docstring names its original.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly

open MeasureTheory

open scoped ENNReal

namespace Recovery

open Schedule LayoutS Disclosures Interactive CompactS Checks

section Work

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
  (Sat : Stmt → Wit → Prop) {h₁ h₂ : ℕ}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Kc : ColumnCode F128 G Hd (Fin G.groups → Fin k → Block) (2 ^ h₁) (2 ^ h₂)}
  (ws₁ ws₂ ws₃ : List ℕ) (x : Stmt) (w : Wit)

set_option quotPrecheck false in
/-- The game of the squeezes of `wideLayoutChk`. -/
local notation "𝔖" => (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).squeeze
  ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) (ws₁ ++ ws₂ ++ ws₃))

set_option quotPrecheck false in
/-- The reader of the view of the format from the rounds of the squeezes. -/
local notation "𝔙" hK:max => blake2sStageView (h₁ := h₁) (h₂ := h₂) (optSer ser) (optSer serO)
  (sqOpened₁ E Kc ws₁ ws₂ x) (fun _ _ _ z => lastOpenedOf Kc (firstLeaf h₁ h₂) z)
  (fun _ _ _ z => columnOfView (wideSlices E Why D hK) z)

variable [chk : PublicCheck S]

/-- `sqRows_of_good` for the check of a `PublicCheck`: the same statement and proof with
`Decoder.goodChk` in place of `Decoder.good`. -/
theorem sqRows_of_good_chk (hK : Kc.Reads E.frame) (hpos : Kc.EarlyPos)
    (hsq : SqueezePos E Kc ws₁ ws₂) (hq : 0 < G.queries₁)
    (hws₁ : ws₁.length = E.nh + E.np + (G.lanes₀ + 1)) (hws₂ : ws₂.length = 2)
    (ω : (ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) ×
      (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)) (b₁ b₂ b₃ : List Block)
    (hb₁ : b₁.length = ws₁.sum) (hb₂ : b₂.length = ws₂.sum)
    (hg : romGood₃ h₁ h₂ ((blake2sRoundsProver₃ (optSer ser) (optSer serO)
          (sqOpened₁ E Kc ws₁ ws₂ x) (fun _ _ _ z => lastOpenedOf Kc (firstLeaf h₁ h₂) z)
          Context.opening paths₁ paths₂ 𝔖
          (fun ω => wideRows₁ (header := header) Why D Src Cm M₀ Kc x w ω.1)
          (sqRows₂ E Why D Src Cm M₀ Kc ws₁ ws₂ ws₃ x w)).view ω b₁ b₂ b₃) = true ∨
      romGood₃ h₁ h₂ ((𝔙 hK) ((𝔖).rounds ω [] b₁) ((𝔖).rounds ω b₁ b₂) ((𝔖).rounds ω (b₁ ++ b₂) b₃)
        ((𝔖).last ω (b₁ ++ b₂ ++ b₃))) = true)
    (j : Fin (2 ^ h₁ + 2 ^ h₂))
    (hj : j ∈ sqOpened₁ E Kc ws₁ ws₂ x ((𝔖).rounds ω [] b₁) ((𝔖).rounds ω b₁ b₂) ∨
      j ∈ lastOpenedOf Kc (firstLeaf h₁ h₂) ((𝔖).last ω (b₁ ++ b₂ ++ b₃))) :
    columnOfView (wideSlices E Why D hK) ((𝔖).last ω (b₁ ++ b₂ ++ b₃)) j =
      Fin.append (wideRows₁ (header := header) Why D Src Cm M₀ Kc x w ω.1)
        (sqRows₂ E Why D Src Cm M₀ Kc ws₁ ws₂ ws₃ x w ω b₁) j := by
  obtain ⟨ω, sh⟩ := ω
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

/-- `workProver₃_forget_rounds` for the check of a `PublicCheck`: the same statement and proof with
`Decoder.goodChk` in place of `Decoder.good`. -/
theorem workProver₃_forget_rounds_chk (R : Rules₃) (st₁ st₂ st₃ : List (WStep Block))
    (hK : Kc.Reads E.frame) (hpos : Kc.EarlyPos) (hsq : SqueezePos E Kc ws₁ ws₂)
    (hq : 0 < G.queries₁) (hws₁ : ws₁.length = E.nh + E.np + (G.lanes₀ + 1))
    (hws₂ : ws₂.length = 2) (d₂ d₃ : List Block → Bool) {K₁ K₂ K₃ : ℕ}
    (sp : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (sh : Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block) (s₂ : Fin ws₂.sum → Block)
    (s₃ : Fin ws₃.sum → Block) (t : Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum)
    (u : Tapes₃ Block K₁ K₂ K₃) :
    forgetView (workGood st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum K₁ K₂ K₃ (romGood₃ h₁ h₂))
        (openViewOf (workProverChk₃ E Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser serO Kc ws₁ ws₂
          ws₃ st₁ st₂ st₃ x w)
          (weaveRules st₁ st₂ st₃ (sqRulesChk₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃)
            K₁ K₂ K₃) ((sp, sh), s₂, s₃) (mergeTapes₃ st₁ st₂ st₃ t u)) =
      ((forgetView (romGood₃ h₁ h₂) ((𝔙 hK)
          ((𝔖).rounds (sp, sh) [] (List.ofFn t.1))
          ((𝔖).rounds (sp, sh) (List.ofFn t.1) (List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂)))
          ((𝔖).rounds (sp, sh) (List.ofFn t.1 ++ List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂))
            (List.ofFn (mixAt (cutLen d₃ t.2.2) t.2.2 s₃)))
          ((𝔖).last (sp, sh) (List.ofFn t.1 ++ List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂) ++
            List.ofFn (mixAt (cutLen d₃ t.2.2) t.2.2 s₃))))).map (compressView d₂ d₃)).bind
        (weaveView st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum
          (List.ofFn u.1, List.ofFn u.2.1, List.ofFn u.2.2)) :=
  workLoopProver₃_forget_view R paths₁ paths₂ (optSer ser) (optSer serO)
    (sqOpened₁ E Kc ws₁ ws₂ x) (fun _ _ _ z => lastOpenedOf Kc (firstLeaf h₁ h₂) z)
    (fun _ _ _ z => columnOfView (wideSlices E Why D hK) z) 𝔖
    (fun ω => wideRows₁ (header := header) Why D Src Cm M₀ Kc x w ω.1)
    (sqRows₂ E Why D Src Cm M₀ Kc ws₁ ws₂ ws₃ x w) ws₁.sum ws₂.sum ws₃.sum st₁ st₂ st₃
    (romGood₃ h₁ h₂) Rounds.flagStop d₂ d₃ (fun _ _ _ _ => rfl)
    (fun ω b₁ b₂ b₃ hg i hi => Rounds.Prover.squeeze_flagStop_eq_false _ _ (ws₁ ++ ws₂ ++ ws₃) ω
      (b₁ ++ b₂ ++ b₃) (fun i hi => romLayout_halt_eq_false_chk E x w ω.1 _
        ((nonempty_lastOpenedOf_iff Kc hq _ _).mp (of_decide_eq_true hg)) i hi) i hi)
    (fun _ _ _ => rfl)
    (fun ω b₁ b₂ b₃ hb₁ hb₂ _ hg j hj => sqRows_of_good_chk E Why D piv Src Cm M₀ Sat paths₁ paths₂
      ser serO ws₁ ws₂ ws₃ x w hK hpos hsq hq hws₁ hws₂ ω b₁ b₂ b₃ hb₁ hb₂ hg j hj)
    (sp, sh) s₂ s₃ t u

/-- `workProver₃_forget_view` for the check of a `PublicCheck`: the same statement and proof with
`Decoder.goodChk` in place of `Decoder.good`. -/
theorem workProver₃_forget_view_chk (R : Rules₃) (st₁ st₂ st₃ : List (WStep Block))
    (hK : Kc.Reads E.frame) (hpos : Kc.EarlyPos) (hsq : SqueezePos E Kc ws₁ ws₂)
    (hq : 0 < G.queries₁) (hk : ∀ w ∈ ws₁ ++ ws₂ ++ ws₃, w ≤ k)
    (hws₁ : ws₁.length = E.nh + E.np + (G.lanes₀ + 1)) (hws₂ : ws₂.length = 2)
    (d₂ d₃ : List Block → Bool) {K₁ K₂ K₃ : ℕ}
    (sp : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (sh : Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block) (s₂ : Fin ws₂.sum → Block)
    (s₃ : Fin ws₃.sum → Block) (t : Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum)
    (u : Tapes₃ Block K₁ K₂ K₃) :
    forgetView (workGood st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum K₁ K₂ K₃ (romGood₃ h₁ h₂))
        (openViewOf (workProverChk₃ E Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser serO Kc ws₁ ws₂
          ws₃ st₁ st₂ st₃ x w)
          (weaveRules st₁ st₂ st₃ (sqRulesChk₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃)
            K₁ K₂ K₃) ((sp, sh), s₂, s₃) (mergeTapes₃ st₁ st₂ st₃ t u)) =
      ((forgetView (romGood₃ h₁ h₂) (stageView (𝔙 hK) ws₁.sum ws₂.sum
          (Rounds.splitView ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) (ws₁ ++ ws₂ ++ ws₃)
            (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).view sp
              (workChallenges ws₁ ws₂ ws₃ d₂ d₃ sh s₂ s₃ t))))).map
          (compressView d₂ d₃)).bind
        (weaveView st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum
          (List.ofFn u.1, List.ofFn u.2.1, List.ofFn u.2.2)) := by
  refine (workProver₃_forget_rounds_chk E Why D piv Src Cm M₀ Sat paths₁ paths₂ ser serO ws₁ ws₂
    ws₃ x w R st₁ st₂ st₃ hK hpos hsq hq hws₁ hws₂ d₂ d₃ sp sh s₂ s₃ t u).trans ?_
  have hlen : (ws₁ ++ ws₂ ++ ws₃).sum = (List.ofFn t.1 ++
      List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂) ++
      List.ofFn (mixAt (cutLen d₃ t.2.2) t.2.2 s₃)).length := by
    simp only [List.sum_append, List.length_append, List.length_ofFn]
  rw [← stageView_view_append 𝔖 (𝔙 hK) (sp, sh) (List.ofFn t.1)
    (List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂)) (List.ofFn (mixAt (cutLen d₃ t.2.2) t.2.2 s₃)),
    List.length_ofFn, List.length_ofFn,
    Rounds.Prover.squeeze_view _ _ (ws₁ ++ ws₂ ++ ws₃) hk sp sh _ hlen]
  rfl

/-- `workProver₃_opened₁` for the check of a `PublicCheck`: the same statement and proof with
`Decoder.goodChk` in place of `Decoder.good`. -/
theorem workProver₃_opened₁_chk (R : Rules₃) (st₁ st₂ st₃ : List (WStep Block))
    (hK : Kc.Reads E.frame) (hpos : Kc.EarlyPos) (hsq : SqueezePos E Kc ws₁ ws₂)
    (hq : 0 < G.queries₁) (hws₁ : ws₁.length = E.nh + E.np + (G.lanes₀ + 1))
    (hws₂ : ws₂.length = 2) (d₂ d₃ : List Block → Bool) {K₁ K₂ K₃ : ℕ}
    (sp : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (sh : Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block) (s₂ : Fin ws₂.sum → Block)
    (s₃ : Fin ws₃.sum → Block) (t : Tapes₃ Block ws₁.sum ws₂.sum ws₃.sum)
    (u : Tapes₃ Block K₁ K₂ K₃) (v : Blake2sView₃ h₁ h₂)
    (hv : forgetView (workGood st₁ st₂ st₃ ws₁.sum ws₂.sum ws₃.sum K₁ K₂ K₃ (romGood₃ h₁ h₂))
        (openViewOf (workProverChk₃ E Why D piv Src Cm M₀ Sat R paths₁ paths₂ ser serO Kc ws₁ ws₂
          ws₃ st₁ st₂ st₃ x w)
          (weaveRules st₁ st₂ st₃ (sqRulesChk₃ E Why D piv Src Cm M₀ Sat ws₁ ws₂ ws₃ x w d₂ d₃)
            K₁ K₂ K₃) ((sp, sh), s₂, s₃) (mergeTapes₃ st₁ st₂ st₃ t u)) = some v) :
    v.opened₁ = wideOpened₁ E Kc x (Rounds.regroup (ws₁ ++ ws₂)
      (List.replicate (ws₁ ++ ws₂).length default)
      (List.ofFn t.1 ++ List.ofFn (mixAt (cutLen d₂ t.2.1) t.2.1 s₂))) := by
  rw [workProver₃_forget_rounds_chk E Why D piv Src Cm M₀ Sat paths₁ paths₂ ser serO ws₁ ws₂
    ws₃ x w R st₁ st₂ st₃ hK hpos hsq hq hws₁ hws₂ d₂ d₃ sp sh s₂ s₃ t u] at hv
  obtain ⟨v₁, hv₁, hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨v₀, hv₀, rfl⟩ := Option.map_eq_some_iff.mp hv₁
  unfold forgetView at hv₀
  split_ifs at hv₀
  obtain rfl := Option.some.inj hv₀
  unfold weaveView at hv
  split_ifs at hv
  obtain rfl := Option.some.inj hv
  change sqOpened₁ E Kc ws₁ ws₂ x _ _ = _
  unfold sqOpened₁
  rw [List.map_append, Rounds.Prover.map_snd_rounds, Rounds.Prover.map_snd_rounds]

end Work

end Recovery

end PQZcash.Hinoki.ZK
