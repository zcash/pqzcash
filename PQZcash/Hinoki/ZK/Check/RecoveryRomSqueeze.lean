module

public import PQZcash.Hinoki.ZK.RecoveryRomSqueeze
public import PQZcash.Hinoki.ZK.Check.SimRun

@[expose] public section

/-!
# `RecoveryRomSqueeze.lean` for the check of a `PublicCheck`

Copies of declarations of `RecoveryRomSqueeze.lean` with `Decoder.goodChk`, the check of a
`PublicCheck` (`Check/Basic.lean`), in place of `Decoder.good`. The statements and the proofs are
the originals with the new names. Each docstring names its original. The proof of
`recovery_wide_rounds_successOnly_hvzk_chk_error_bound` is the one place where the check is used
for hiding: it takes coverage from `Decoder.covers_of_goodChk`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks

open scoped ENNReal

section Wide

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

variable [chk : PublicCheck S]

/-- `wideLayout` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. -/
noncomputable abbrev wideLayoutChk :=
  romLayoutChk (Why := Why) E D (tableModel P Cm Src M₀) piv Sat

/-- `recovery_wide_rounds_successOnly_hvzk_error_bound` for the check of a `PublicCheck`: the same
statement with `Decoder.goodChk` in place of `Decoder.good`. This is the one proof of the hiding
chain that uses what the check tests. The coverage that the hiding step needs comes from
`Decoder.covers_of_goodChk`; the original derives it from the pruned test. -/
theorem recovery_wide_rounds_successOnly_hvzk_chk_error_bound
    (TF : TableFacts P Cm Src M₀ (replay (Why := Why) P header) E.laws Sat)
    (hall : ∀ x hd, ∃ f : Fin E.nh → Fin k → Block, header x (E.decH f) = hd) {x : Stmt}
    {w : Wit} (hw : Sat x w) :
    EventClose
      ((((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).interleaved
          ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) (E.nh + E.np + G.groups)
          (prodLaw (tapes E.laws (schedule p)).prover (uniform (S.PadIdx → F128)))).map
        (Rounds.passed fun v => v.2.isSome))
      ((wideLayoutChk E Why D piv Src Cm M₀ Sat).simLaw x) 0 := by
  have hall' : ∀ x hd, ∃ hc ∈ E.laws.header.support, header x hc = hd := fun x hd => by
    obtain ⟨f, hf⟩ := hall x hd
    exact ⟨E.decH f, (PMF.mem_support_map_iff _ _ _).mpr ⟨f, mem_support_uniform f, rfl⟩, hf⟩
  have h := staged_decoded_successOnly_hvzk_error_bound
    ((simulated_of_stepFacts TF.stepFacts hall').withCoins _)
    (layout_sound D E.frame piv (blindSq p P.witnessWords) _)
    (layout_unit D E.frame piv (blindSq p P.witnessWords)
      fun _ _ _ _ hr => query_blindSq_of_simReachable hr)
    (layout_covers D E.frame piv (blindSq p P.witnessWords) fun x hd h pub oc hr _ _ hg =>
      E.covers_of_goodChk hg)
    (wideLayoutChk E Why D piv Src Cm M₀ Sat) hw
  exact h.mono (by rw [tapeErr_zero, add_zero])

variable (Kc : ColumnCode F128 G Hd (Fin G.groups → Fin k → Block) (2 ^ h₁) (2 ^ h₂))

variable {Kc}
  (Rd : ColumnReader Kc E.frame fun pub => D.extend ((replay (Why := Why) P header).query pub))

/-- `wideLayout_open_rows` for the check of a `PublicCheck`: the same statement and proof with
`Decoder.goodChk` in place of `Decoder.good`. -/
theorem wideLayout_open_rows_chk (hpos : Kc.EarlyPos) (x : Stmt) (w : Wit)
    (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128))
    (b₁ b₂ b₃ : List (Fin k → Block)) (hb₁ : b₁.length = E.nh + E.np + (G.lanes₀ + 1))
    (hb₂ : b₂.length = 2)
    (hz : (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).last ω
      (b₁ ++ b₂ ++ b₃)).isSome = true)
    (j : Fin (2 ^ h₁ + 2 ^ h₂))
    (hj : j ∈ wideOpened₁ E Kc x (b₁ ++ b₂) ∨
      j ∈ lastOpenedOf Kc (firstLeaf h₁ h₂)
        (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).last ω (b₁ ++ b₂ ++ b₃))) :
    columnOfView Rd (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).last ω
        (b₁ ++ b₂ ++ b₃)) j =
      Fin.append (wideRows₁ (header := header) Why D Src Cm M₀ Kc x w ω)
        (wideRows₂ E Why D Src Cm M₀ Kc x w ω b₁) j := by
  have hmem : j ∈ openedOf Kc (firstLeaf h₁ h₂)
      (decide (b₁.length = E.nh + E.np + (G.lanes₀ + 1)))
      (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).last ω (b₁ ++ (b₂ ++ b₃))) := by
    rw [← List.append_assoc, hb₁, decide_eq_true rfl]
    rcases hj with hj | hj
    · exact placementS_opened₀_subset (C := Fin k → Block)
        (Γ := game (tableModel P Cm Src M₀) (replay (Why := Why) P header) (schedule p))
        (Pr := E.rounds (Why := Why) (tableModel P Cm Src M₀)) (D := D) (piv := piv)
        (u := blindSq p P.witnessWords) (F := E.frame) (good := E.goodChk (Why := Why) D) Kc hpos
        (firstLeaf h₁ h₂) true x w ω b₁ b₂ b₃
        (by rw [List.length_append, hb₁, hb₂]; omega) hz hj
    · exact lastOpenedOf_subset Kc _ _ hj
  have h := placementS_rows (C := Fin k → Block)
    (Γ := game (tableModel P Cm Src M₀) (replay (Why := Why) P header) (schedule p))
    (Pr := E.rounds (Why := Why) (tableModel P Cm Src M₀)) (D := D) (piv := piv)
    (u := blindSq p P.witnessWords) (F := E.frame) (good := E.goodChk (Why := Why) D) Kc
    (groupFrame_inRounds E.pinDir E.pinMid E.rd) Rd (firstLeaf h₁ h₂) x w ω b₁ (b₂ ++ b₃) j hmem
  rwa [← List.append_assoc] at h

end Wide

section Squeeze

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
  (Sat : Stmt → Wit → Prop) {h₁ h₂ : ℕ} (ctx : Context)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  (Kc : ColumnCode F128 G Hd (Fin G.groups → Fin k → Block) (2 ^ h₁) (2 ^ h₂))
  (ws₁ ws₂ ws₃ : List ℕ)

variable {Kc}
  (Rd : ColumnReader Kc E.frame fun pub => D.extend ((replay (Why := Why) P header).query pub))

variable [chk : PublicCheck S]

/-- `sqSimView₃` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of
`Decoder.good`. -/
def sqSimViewChk₃ (d₂ d₃ : List Block → Bool) (x : Stmt) (ρ : SimRand S E) :
    Option (Blake2sView₃ h₁ h₂) :=
  ((simAttemptChk E Why D piv x ρ).map
    (Rounds.splitView (fun _ => false) (ws₁ ++ ws₂ ++ ws₃))).map
      (compressView d₂ d₃ ∘
        stageView (sqStageView E Why D ser serO ws₁ ws₂ Rd x) ws₁.sum ws₂.sum)

omit [Fintype Fp] [Fintype Fq2] in
/-- `sqSimView₃_eq` for the check of a `PublicCheck`: the same statement and proof with
`Decoder.goodChk` in place of `Decoder.good`. -/
theorem sqSimView₃_eq_chk
    (halt : List (RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 × (Fin k → Block)) →
      Bool) (d₂ d₃ : List Block → Bool) (x : Stmt) (ρ : SimRand S E) :
    sqSimViewChk₃ E Why D piv ser serO ws₁ ws₂ ws₃ Rd d₂ d₃ x ρ =
      ((simAttemptChk E Why D piv x ρ).map (Rounds.splitView halt (ws₁ ++ ws₂ ++ ws₃))).map
        (compressView d₂ d₃ ∘
          stageView (sqStageView E Why D ser serO ws₁ ws₂ Rd x) ws₁.sum ws₂.sum) := by
  unfold sqSimViewChk₃
  cases simAttemptChk E Why D piv x ρ with
  | none => rfl
  | some v =>
    exact congrArg (fun y => some (compressView d₂ d₃ y))
      (stageView_splitView_unflag _
        (sqStageView_map_unflag E Why D ser serO ws₁ ws₂ Rd x) halt _ _ _ v)

variable (Kc)

/-- `sqRules₃` with `Decoder.goodChk`, the check of a `PublicCheck`, in place of `Decoder.good`. -/
noncomputable def sqRulesChk₃ (x : Stmt) (w : Wit) (d₂ d₃ : List Block → Bool) :
    OpenRules (((ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) ×
      (Fin (ws₁ ++ ws₂ ++ ws₃).length → Fin k → Block)) ×
        (Fin ws₂.sum → Block) × (Fin ws₃.sum → Block)) Block :=
  loopRules (((wideLayoutChk E Why D piv Src Cm M₀ Sat).prover x w).squeeze
      ((wideLayoutChk E Why D piv Src Cm M₀ Sat).halt x) (ws₁ ++ ws₂ ++ ws₃))
    ws₁.sum ws₂.sum ws₃.sum Rounds.flagStop d₂ d₃

end Squeeze

end Recovery

end PQZcash.Hinoki.ZK
