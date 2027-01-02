module

public import PQZcash.Hinoki.ZK.FiatShamirPlain

@[expose] public section

/-!
# The programmed attempt when the first tree has no salts

`FiatShamirPlain.lean` takes the real game with an unsalted first tree to a loop of
`fsPlainHybrid`: one attempt whose salted leaves are delayed and whose queries to the transcript
oracle and to the leaf oracle are programmed. This file says how that attempt runs.

* `run_fsPlainHybrid`: on every cache, `fsPlainHybrid` draws the digests `d₁` of the plain columns,
  programs every plain column of the first tree at its digest (`plainEntries`), and then runs
  `fsOpenHybrid` of `plainProver P d₁` in `plainFormat F d₁`. The transcript oracle is programmed
  in both, and the leaf oracle is asked only at the plain columns, so programming it in the rest of
  the attempt changes nothing (`AsksIn`).
* `run_fsPlainHybrid_attempt`: the same with `run_fsOpenHybrid` inside, as a mixture over a draw
  `(ω, b, d₁)`: state, three uniform tapes and the plain digests (`plainDraw`), of
  `plainAttempt`, which programs the plain columns and runs `fsStopSim₃` of `plainFormat F d₁` on
  the view of the tapes. The view does not read `d₁`.
* `fsPlainHybrid_footprint`: an attempt adds at most `plainFootprint`, which discharges the
  hypothesis `hfoot` of `fsPlainRealGame_hybrid_error_bound`.
* `plainPassFail_of_split`: `PlainPassFail` from the chance that the plain columns of a state are
  not fresh and distinct (`plainLeaves_fail_prob_le`) and the chance `PlainTreeFail` that the
  rest of the attempt fails to program once they are installed.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

/-! ## Computations that ask only some oracles -/

section Asks

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {α β : Type}

/-- A computation of the challenger whose queries all go to oracles in `T`. Draws and programmed
entries are not queries. -/
inductive AsksIn (T : ι → Prop) : ProgComp spec α → Prop
  /-- Returning a value asks nothing. -/
  | pure (a : α) : AsksIn T (.pure a)
  /-- A query to an oracle in `T`, and then computations that ask only oracles in `T`. -/
  | query (i : ι) (t : spec.domain i) (k : spec.range i → ProgComp spec α) :
      T i → (∀ r, AsksIn T (k r)) → AsksIn T (.query i t k)
  /-- A draw, and then computations that ask only oracles in `T`. -/
  | draw (γ : Type) [Fintype γ] [Nonempty γ] (k : γ → ProgComp spec α) :
      (∀ c, AsksIn T (k c)) → AsksIn T (.draw γ k)
  /-- A programmed entry, and then a computation that asks only oracles in `T`. -/
  | program (i : ι) (t : spec.domain i) (r : spec.range i) (k : ProgComp spec α) :
      AsksIn T k → AsksIn T (.program i t r k)

/-- Two computations in sequence that ask only oracles in `T`. -/
theorem AsksIn.bind {T : ι → Prop} {A : ProgComp spec α} {f : α → ProgComp spec β}
    (hA : AsksIn T A) (hf : ∀ a, AsksIn T (f a)) : AsksIn T (A >>= f) := by
  induction hA with
  | pure a => exact hf a
  | query i t k hi _ ih => exact .query i t _ hi ih
  | draw γ k _ ih => exact .draw γ _ ih
  | program i t r k _ ih => exact .program i t r _ ih

/-- Programming a list of entries asks nothing. -/
theorem AsksIn.programAll {T : ι → Prop} (E : spec.Log) {k : ProgComp spec α}
    (hk : AsksIn T k) : AsksIn T (ProgComp.programAll E k) := by
  induction E with
  | nil => exact hk
  | cons e E ih => exact .program _ _ _ _ ih

/-- A computation of an observer asks only the oracles where its budget is not zero. -/
theorem AsksIn.lift [DecidableEq ι] {T : ι → Prop} {A : MultiOracleComp spec α} {q : ι → ℕ}
    (hq : A.QueryBound q) (hT : ∀ j, q j ≠ 0 → T j) : AsksIn T (ProgComp.lift A) := by
  induction hq with
  | pure a q => exact .pure a
  | @query i t k q _ ih =>
    refine .query i t _ (hT i (by rw [Function.update_self]; omega)) fun r => ih r fun j hj => ?_
    refine hT j ?_
    rcases eq_or_ne j i with rfl | hji
    · rw [Function.update_self]
      omega
    · rwa [Function.update_of_ne hji]

variable [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]

/-- Programming the queries to the oracles in `S` or in `S'` is the same for a computation whose
queries go to oracles on which `S` and `S'` agree. -/
theorem AsksIn.programQueries_congr {T S S' : ι → Prop} [DecidablePred S] [DecidablePred S']
    (hT : ∀ j, T j → (S j ↔ S' j)) {A : ProgComp spec α} (h : AsksIn T A) :
    A.programQueries S = A.programQueries S' := by
  induction h with
  | pure a => rfl
  | query i t k hi _ ih =>
    by_cases hS : S i
    · have hS' : S' i := (hT i hi).mp hS
      simp only [ProgComp.programQueries, hS, hS', ↓reduceIte, ih]
    · have hS' : ¬S' i := fun h => hS ((hT i hi).mpr h)
      simp only [ProgComp.programQueries, hS, hS', ↓reduceIte, ih]
  | draw γ k _ ih => simp only [ProgComp.programQueries, ih]
  | program i t r k _ ih => simp only [ProgComp.programQueries, ih]

variable {ℓ : ι} {Salt Row Mid Mid₂ Msg : Type} {m₁ m₂ : ℕ} [Fintype Salt] [Nonempty Salt]

/-- An attempt with delayed leaves asks only the oracles that its three stages ask. -/
theorem asksIn_delayedTry₃ [DecidableEq ι] {T : ι → Prop} (enc : Salt → Row → spec.domain ℓ)
    (rows₁ : Fin m₁ → Row) {ch₁₀ : Choose₁ spec ℓ Row Mid m₁ m₂}
    {ch₂₀ : Choose₂ spec ℓ Mid Mid₂ m₁ m₂} {ch₃₀ : Choose₃ spec Salt Mid₂ Msg (m₁ + m₂)}
    {qa qb qc : ι → ℕ} (ha : ∀ d, (ch₁₀ d).QueryBound qa) (hb : ∀ d a, (ch₂₀ d a).QueryBound qb)
    (hc : ∀ σ a, (ch₃₀ σ a).QueryBound qc) (hTa : ∀ j, qa j ≠ 0 → T j)
    (hTb : ∀ j, qb j ≠ 0 → T j) (hTc : ∀ j, qc j ≠ 0 → T j) :
    AsksIn T (delayedTry₃ enc rows₁ ch₁₀ ch₂₀ ch₃₀) := by
  refine .draw _ _ fun d₁ => (AsksIn.lift (ha d₁) hTa).bind fun y => ?_
  obtain ⟨rows, _ | a⟩ := y
  · exact .pure _
  refine .draw _ _ fun d₂ => (AsksIn.lift (hb d₂ a) hTb).bind fun r => ?_
  obtain _ | Ia := r
  · exact .pure _
  refine .draw _ _ fun s => AsksIn.programAll _ ((AsksIn.lift (hc _ _) hTc).bind fun r₃ => ?_)
  obtain _ | Im := r₃
  · exact .pure _
  · exact AsksIn.programAll _ (.pure _)

end Asks

/-! ## Programmed queries of a list of inputs -/

section AskAll

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} [DecidableEq ι]
  [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] {α β : Type}

/-- **Programmed queries of a list of inputs.** Asking the inputs `x` of oracle `i`, with every
query to `i` programmed, and then running `k` on the answers runs as: draw the answers `d`
uniformly, program `x j ↦ d j` for each `j`, input `0` first, then run `k d`. -/
theorem run_programQueries_askAll_bind (S : ι → Prop) [DecidablePred S] {i : ι} (hS : S i) :
    ∀ (m : ℕ) (x : Fin m → spec.domain i) (k : (Fin m → spec.range i) → ProgComp spec β)
      (L : spec.Log),
      ((ProgComp.lift (askAll i m x)).programQueries S >>= k).run L =
        (uniform (Fin m → spec.range i)).bind fun d =>
          (ProgComp.programAll (entriesAt i (List.finRange m) x d) (k d)).run L
  | 0, x, k, L => by
    have hk : (fun d : Fin 0 → spec.range i =>
        (ProgComp.programAll (entriesAt i (List.finRange 0) x d) (k d)).run L) =
          fun _ => (k Fin.elim0).run L :=
      funext fun d => by rw [Subsingleton.elim d Fin.elim0]; rfl
    rw [hk, PMF.bind_const]
    rfl
  | m + 1, x, k, L => by
    have hstep : (ProgComp.lift (askAll i (m + 1) x)).programQueries S >>= k =
        ProgComp.draw (spec.range i) fun r => ProgComp.program i (x 0) r
          ((ProgComp.lift (askAll i m fun j => x j.succ)).programQueries S >>= fun rs =>
            k (Fin.cons r rs)) := by
      change (ProgComp.query i (x 0) fun r => ProgComp.lift (askAll i m (fun j => x j.succ) >>=
        fun rs => MultiOracleComp.pure (Fin.cons r rs))).programQueries S >>= k = _
      simp only [ProgComp.programQueries, hS, ↓reduceIte]
      change ProgComp.draw (spec.range i) (fun r => ProgComp.program i (x 0) r
        (ProgComp.programQueries S (ProgComp.lift (askAll i m (fun j => x j.succ) >>=
          fun rs => MultiOracleComp.pure (Fin.cons r rs))) >>= k)) = _
      refine congrArg (ProgComp.draw (spec.range i)) (funext fun r => ?_)
      refine congrArg (ProgComp.program i (x 0) r) ?_
      rw [ProgComp.lift_bind, ProgComp.programQueries_bind, ProgComp.bind_assoc]
      rfl
    rw [hstep, run_draw, uniform_fin_succ, PMF.bind_bind]
    refine congrArg _ (funext fun r => ?_)
    rw [PMF.bind_map]
    simp only [Function.comp_def]
    rw [ProgComp.run]
    cases hx : L.dlookup (⟨i, x 0⟩ : spec.Query) with
    | some _ =>
      dsimp only
      have hfail (rs : Fin m → spec.range i) :
          (ProgComp.programAll (entriesAt i (List.finRange (m + 1)) x (Fin.cons r rs))
            (k (Fin.cons r rs))).run L = PMF.pure none := by
        simp only [entriesAt, List.finRange_succ, List.map_cons, ProgComp.programAll]
        rw [ProgComp.run, hx]
      simp only [hfail, PMF.bind_const]
    | none =>
      dsimp only
      rw [run_programQueries_askAll_bind S hS m _ _ _]
      refine congrArg _ (funext fun rs => ?_)
      simp only [entriesAt, List.finRange_succ, List.map_cons, List.map_map, ProgComp.programAll,
        Function.comp_def, Fin.cons_succ, Fin.cons_zero]
      conv_rhs => rw [ProgComp.run, hx]

/-- A draw after a computation may be made before it: the draw does not depend on the cache. -/
theorem run_bind_draw {γ : Type} [Fintype γ] [Nonempty γ] (X : ProgComp spec α)
    (K : α → γ → ProgComp spec β) (L : spec.Log) :
    (X >>= fun a => ProgComp.draw γ (K a)).run L =
      (uniform γ).bind fun c => (X >>= fun a => K a c).run L := by
  rw [ProgComp.run_bind]
  simp only [ProgComp.run_bind]
  rw [← PMF.bind_comm]
  refine congrArg _ (funext fun o => ?_)
  cases o with
  | none => simp only [ProgComp.andThen_none, PMF.bind_const]
  | some y => rw [ProgComp.andThen_some, run_draw]; rfl

variable {ℓ : ι} {Salt Row Mid Mid₂ Msg δ : Type} {m₁ m₂ : ℕ} [Fintype Salt] [Nonempty Salt]

/-- **A computation before the first stage of a programmed attempt.** If the first stage of an
attempt with delayed leaves starts with a computation `A` whose result `a` selects the first stage
`ch₁ a`, and the second and third stages are those of `a` for every `a`, then the programmed
attempt runs as: the programmed `A`, then the programmed attempt with the stages of its result.
The digests that the attempt draws do not depend on `A`. -/
theorem run_programQueries_delayedTry₃_ask (S : ι → Prop) [DecidablePred S]
    (enc : Salt → Row → spec.domain ℓ) (rows₁ : Fin m₁ → Row) (A : MultiOracleComp spec δ)
    (ch₁ : δ → Choose₁ spec ℓ Row Mid m₁ m₂) {ch₂' : Choose₂ spec ℓ Mid Mid₂ m₁ m₂}
    {ch₃' : Choose₃ spec Salt Mid₂ Msg (m₁ + m₂)} (ch₂ : δ → Choose₂ spec ℓ Mid Mid₂ m₁ m₂)
    (ch₃ : δ → Choose₃ spec Salt Mid₂ Msg (m₁ + m₂)) (h₂ : ∀ a, ch₂ a = ch₂')
    (h₃ : ∀ a, ch₃ a = ch₃') (L : spec.Log) :
    ((delayedTry₃ enc rows₁ (fun d => A >>= fun a => ch₁ a d) ch₂' ch₃').programQueries S).run L =
      ((ProgComp.lift A).programQueries S >>= fun a =>
        (delayedTry₃ enc rows₁ (ch₁ a) (ch₂ a) (ch₃ a)).programQueries S).run L := by
  simp only [h₂, h₃]
  rw [delayedTry₃]
  simp only [delayedTry₃]
  change (ProgComp.draw _ fun d => ProgComp.programQueries S _).run L =
    (_ >>= fun a => ProgComp.draw _ fun d => ProgComp.programQueries S _).run L
  rw [run_draw, run_bind_draw]
  refine congrArg _ (funext fun d => ?_)
  rw [ProgComp.lift_bind, ProgComp.bind_assoc, ProgComp.programQueries_bind]

end AskAll

/-! ## The run of the programmed attempt -/

section Run

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ : ι}
  {Salt Row V Tr₁ Tr₂ R₁ R₂ Out : Type} {m₁ m₂ : ℕ}
  {F : FSFormat₃ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂} {Ω : Type}

/-- The entries that programming the plain columns `rows` of the first tree at the digests `d`
installs, column `0` first: the leaf input `leaf₀ (rows j)` with the answer `d j`. -/
def plainEntries (leaf₀ : Row → spec.domain ℓ) (rows : Fin m₁ → Row)
    (d : Fin m₁ → spec.range ℓ) : spec.Log :=
  entriesAt ℓ (List.finRange m₁) (fun j => leaf₀ (rows j)) d

variable [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]

/-- One programmed attempt on a draw `(ω, b, d₁)`: program the plain columns of the state `ω` at
the digests `d₁`, then run `fsStopSim₃` of `plainFormat F d₁` on the view of the tapes `b`. -/
def plainAttempt (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (good : V → Bool)
    (x : Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃ × (Fin m₁ → spec.range ℓ)) :
    ProgComp spec (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (0 + m₂))) :=
  ProgComp.programAll (plainEntries leaf₀ (P.rows₁ x.1) x.2.2)
    (fsStopSim₃ (plainFormat F x.2.2) good (S.stopOf x.1 x.2.1) (openViewOf P S x.1 x.2.1))

/-- What one programmed attempt draws: the state, three uniform tapes and the digests of the
plain columns, all independent. -/
noncomputable def plainDraw (S : OpenRules Ω (spec.range τ)) (μ : PMF Ω) :
    PMF (Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃ × (Fin m₁ → spec.range ℓ)) :=
  (openDraw S μ).bind fun x => (uniform (Fin m₁ → spec.range ℓ)).map fun d => (x.1, x.2, d)

omit [∀ i, DecidableEq (spec.domain i)] in
/-- The rest of an attempt after its plain columns never asks the leaf oracle: its stages ask only
the trees and the transcript oracle, and the trees do not ask the leaf oracle (`hTℓ₁`, `hTℓ₂`).
`run_fsPlainHybrid` uses it to stop programming the leaf oracle after the plain columns. -/
theorem asksIn_delayedTry₃_plainProver (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ))
    (good : V → Bool) (hτℓ : τ ≠ ℓ) {qT₁ qT₂ : ι → ℕ} (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁)
    (hTℓ₁ : qT₁ ℓ = 0) (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) (hTℓ₂ : qT₂ ℓ = 0) (ω : Ω)
    (d₁ : Fin m₁ → spec.range ℓ) :
    AsksIn (fun j => j ≠ ℓ)
      (delayedTry₃ F.enc Fin.elim0 (fsOpenChoose₁ (plainProver P d₁) S ω)
        (fsOpenChoose₂ (plainProver P d₁) S ω) (fsOpenChoose₃ (plainProver P d₁) S good ω)) := by
  have hne : ∀ (q : ι → ℕ), q ℓ = 0 → ∀ (N : ℕ) (j : ι),
      q j + (Function.update (fun _ => 0) τ N j + 0) ≠ 0 → j ≠ ℓ := by
    intro q hq N j hj hjℓ
    rw [hjℓ, Function.update_of_ne hτℓ.symm, hq] at hj
    exact hj rfl
  refine asksIn_delayedTry₃ F.enc Fin.elim0
    (fun d => fsOpenChoose₁_queryBound (plainProver P d₁) S ω (qT₁ := qT₁)
      (fun _ => hT₁ d₁) d)
    (fun d a => fsOpenChoose₂_queryBound (plainProver P d₁) S ω hT₂ d a)
    (fun σ a => fsOpenChoose₃_queryBound (plainProver P d₁) S good ω σ a)
    (hne qT₁ hTℓ₁ S.N₁) (hne qT₂ hTℓ₂ S.N₂) fun j hj hjℓ => ?_
  rw [hjℓ, Function.update_of_ne hτℓ.symm] at hj
  exact hj rfl

/-- **The programmed attempt with an unsalted first tree.** On every cache, `fsPlainHybrid`
draws the digests `d₁` of the plain columns, programs each plain column at its digest, column `0`
first, and runs `fsOpenHybrid` of `plainProver P d₁` in `plainFormat F d₁`. The trees ask neither
the leaf oracle nor, through it, any plain column. -/
theorem run_fsPlainHybrid (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (good : V → Bool) (hτℓ : τ ≠ ℓ) {qT₁ qT₂ : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hTℓ₁ : qT₁ ℓ = 0)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) (hTℓ₂ : qT₂ ℓ = 0) (ω : Ω) (L : spec.Log) :
    (fsPlainHybrid leaf₀ P S good ω).run L =
      (uniform (Fin m₁ → spec.range ℓ)).bind fun d₁ =>
        (ProgComp.programAll (plainEntries leaf₀ (P.rows₁ ω) d₁)
          (fsOpenHybrid (plainProver P d₁) S good ω)).run L := by
  have h₁ : plainChoose₁ leaf₀ P S ω = fun d₀ =>
      askAll ℓ m₁ (fun j => leaf₀ (P.rows₁ ω j)) >>= fun d₁ =>
        fsOpenChoose₁ (plainProver P d₁) S ω d₀ := rfl
  rw [fsPlainHybrid, h₁, run_programQueries_delayedTry₃_ask _ F.enc Fin.elim0 _ _
      (fun d₁ => fsOpenChoose₂ (plainProver P d₁) S ω)
      (fun d₁ => fsOpenChoose₃ (plainProver P d₁) S good ω)
      (fun d₁ => (plainChoose₂_eq P S ω d₁).symm) (fun d₁ => (plainChoose₃_eq P S good ω d₁).symm),
    run_programQueries_askAll_bind (fun j => j = τ ∨ j = ℓ) (i := ℓ) (Or.inr rfl)]
  refine congrArg _ (funext fun d₁ => ?_)
  rw [ProgComp.run_programAll, ProgComp.run_programAll, plainEntries]
  cases ProgComp.installAll (entriesAt ℓ (List.finRange m₁) (fun j => leaf₀ (P.rows₁ ω j)) d₁)
    L with
  | none => rfl
  | some L' =>
    dsimp only
    rw [fsOpenHybrid, ← (asksIn_delayedTry₃_plainProver P S good hτℓ hT₁ hTℓ₁ hT₂ hTℓ₂ ω
      d₁).programQueries_congr (S := fun j => j = τ) (S' := fun j => j = τ ∨ j = ℓ)
      (fun j hj => ⟨Or.inl, fun h => h.resolve_right hj⟩)]
    rfl

/-- **The programmed attempt as a mixture of attempts on draws.** On every cache, `fsPlainHybrid`
runs like `plainAttempt` on the state `ω`, three uniform tapes and uniform digests of the plain
columns. A view that passes must belong to an attempt that went on after its first two stages, and
the trees ask neither the transcript oracle nor the leaf oracle. -/
theorem run_fsPlainHybrid_attempt (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (good : V → Bool)
    (hgood : ∀ ω b₁ b₂ b₃, good (P.view ω b₁ b₂ b₃) = true →
      S.go₁ ω b₁ = true ∧ S.go₂ ω b₁ b₂ = true)
    (hτℓ : τ ≠ ℓ) {qT₁ qT₂ : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hTτ₁ : qT₁ τ = 0) (hTℓ₁ : qT₁ ℓ = 0)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) (hTτ₂ : qT₂ τ = 0) (hTℓ₂ : qT₂ ℓ = 0) (ω : Ω)
    (L : spec.Log) :
    (fsPlainHybrid leaf₀ P S good ω).run L =
      ((openTapes (spec.range τ) S.N₁ S.N₂ S.N₃).bind fun b =>
        (uniform (Fin m₁ → spec.range ℓ)).map fun d => (ω, b, d)).bind fun x =>
          (plainAttempt leaf₀ P S good x).run L := by
  rw [run_fsPlainHybrid leaf₀ P S good hτℓ hT₁ hTℓ₁ hT₂ hTℓ₂ ω L, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm (openTapes (spec.range τ) S.N₁ S.N₂ S.N₃)]
  refine congrArg _ (funext fun d₁ => ?_)
  rw [ProgComp.run_programAll]
  simp only [plainAttempt, ProgComp.run_programAll]
  cases ProgComp.installAll (plainEntries leaf₀ (P.rows₁ ω) d₁) L with
  | none => rw [PMF.bind_const]
  | some L' =>
    dsimp only
    exact run_fsOpenHybrid (plainProver P d₁) S good hgood (fun _ => hT₁ d₁) hTτ₁ hT₂ hTτ₂ ω L'

/-- The plain loop on independent states is the loop of `plainAttempt` on independent draws. -/
theorem plainGame_attempts_eq {Aux β : Type} (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (c : ℕ) (μ : PMF Ω) (good : V → Bool)
    (hgood : ∀ ω b₁ b₂ b₃, good (P.view ω b₁ b₂ b₃) = true →
      S.go₁ ω b₁ = true ∧ S.go₂ ω b₁ b₂ = true)
    (hτℓ : τ ≠ ℓ) {qT₁ qT₂ : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hTτ₁ : qT₁ τ = 0) (hTℓ₁ : qT₁ ℓ = 0)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) (hTτ₂ : qT₂ τ = 0) (hTℓ₂ : qT₂ ℓ = 0)
    (pre : MultiOracleComp spec Aux)
    (post : Option (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (0 + m₂))) → Aux →
      MultiOracleComp spec β) :
    ((piLaw c fun _ => μ).bind fun ωs =>
        twoPhase pre (retryLoop Option.isSome c fun k => fsPlainHybrid leaf₀ P S good (ωs k))
          post) =
      (piLaw c fun _ => plainDraw S μ).bind fun xs =>
        twoPhase pre (retryLoop Option.isSome c fun k => plainAttempt leaf₀ P S good (xs k))
          post := by
  have hν : plainDraw S μ = μ.bind fun ω => (openTapes (spec.range τ) S.N₁ S.N₂ S.N₃).bind
      fun b => (uniform (Fin m₁ → spec.range ℓ)).map fun d => (ω, b, d) := by
    rw [plainDraw, openDraw, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def]
  rw [hν, piLaw_bind_const, PMF.bind_bind]
  refine congrArg _ (funext fun ωs => ?_)
  exact twoPhase_eq_bind_of_run _ _ _ _ _
    (run_retryLoop_of_mixture Option.isSome (plainAttempt leaf₀ P S good) c _ _ fun k L =>
      run_fsPlainHybrid_attempt leaf₀ P S good hgood hτℓ hT₁ hTτ₁ hTℓ₁ hT₂ hTτ₂ hTℓ₂ (ωs k) L)

/-! ## What an attempt adds, and when it fails -/

/-- What one programmed attempt with an unsalted first tree adds to the cache at most:
`fsFootprint₃` of the format with no salted column in the first tree, and the `m₁` plain columns as
entries of the leaf oracle. -/
def plainFootprint (qT₁ qT₂ : ι → ℕ) (τ ℓ : ι) (m₁ m₂ N₁ N₂ N₃ : ℕ) (j : ι) : ℕ :=
  fsFootprint₃ qT₁ qT₂ τ ℓ 0 m₂ N₁ N₂ N₃ j + if j = ℓ then m₁ else 0

omit [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] in
/-- The entries at a list of positions of one oracle are as many as the positions. -/
theorem count_entriesAt (i : ι) {n : ℕ} (J : List (Fin n)) (x : Fin n → spec.domain i)
    (d : Fin n → spec.range i) (j : ι) :
    OracleSpec.Log.count (entriesAt i J x d) j = if j = i then J.length else 0 := by
  induction J with
  | nil => simp [entriesAt, OracleSpec.Log.count]
  | cons a J ih =>
    simp only [entriesAt, List.map_cons, OracleSpec.Log.count, List.countP_cons] at ih ⊢
    rw [ih]
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h, Ne.symm h]

/-- **What one attempt on a draw adds.** `plainAttempt` adds at most `plainFootprint`. -/
theorem plainAttempt_footprint (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (good : V → Bool) {qT₁ qT₂ : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂)
    (x : Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃ × (Fin m₁ → spec.range ℓ)) :
    Footprint (plainAttempt leaf₀ P S good x)
      (plainFootprint qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃) := by
  have hlen := openViewOf_coins_length_le (plainProver P x.2.2) S x.1 x.2.1
  refine (Footprint.programAll (e := fun j => if j = ℓ then m₁ else 0) (fun j => ?_)
    (fsStopSim₃_footprint (F := plainFormat F x.2.2) (fun _ => hT₁ x.2.2) hT₂ hlen.1 hlen.2.1
      hlen.2.2 good (S.stopOf x.1 x.2.1))).mono fun j => ?_
  · rw [plainEntries, count_entriesAt, List.length_finRange]
  · dsimp only [plainFootprint]
    omega

/-- **What one programmed attempt adds.** `fsPlainHybrid` adds at most `plainFootprint`: the
hypothesis `hfoot` of `fsPlainRealGame_hybrid_error_bound`. -/
theorem fsPlainHybrid_footprint (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (good : V → Bool)
    (hgood : ∀ ω b₁ b₂ b₃, good (P.view ω b₁ b₂ b₃) = true →
      S.go₁ ω b₁ = true ∧ S.go₂ ω b₁ b₂ = true)
    (hτℓ : τ ≠ ℓ) {qT₁ qT₂ : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hTτ₁ : qT₁ τ = 0) (hTℓ₁ : qT₁ ℓ = 0)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) (hTτ₂ : qT₂ τ = 0) (hTℓ₂ : qT₂ ℓ = 0) (ω : Ω) :
    Footprint (fsPlainHybrid leaf₀ P S good ω)
      (plainFootprint qT₁ qT₂ τ ℓ m₁ m₂ S.N₁ S.N₂ S.N₃) := by
  intro L L' o ho j
  rw [run_fsPlainHybrid_attempt leaf₀ P S good hgood hτℓ hT₁ hTτ₁ hTℓ₁ hT₂ hTτ₂ hTℓ₂ ω L] at ho
  obtain ⟨x, -, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
  exact plainAttempt_footprint leaf₀ P S good hT₁ hT₂ x L L' o hx j

/-- The rest of a programmed attempt fails to program, on average over a draw, once its plain
columns are installed: for a cache within the budget `q`, run `fsPass₃` of `plainFormat F d₁` on the
view of the draw, on the cache with the plain columns of the draw installed. The chance that it
fails is at most `ε` on average. This is the part of `PlainPassFail` after the plain columns: the
transcript inputs, the trees, and the salted columns of the openings. -/
def PlainTreeFail (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (μ : PMF Ω) (q : ι → ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ L : spec.Log, (∀ j, L.count j ≤ q j) →
    (expect (plainDraw S μ) fun x =>
      (ProgComp.installAll (plainEntries leaf₀ (P.rows₁ x.1) x.2.2) L).elim 0 fun L' =>
        ((fsPass₃ (plainFormat F x.2.2) (openViewOf P S x.1 x.2.1)).run L').toOuterMeasure
          {none}) ≤ ε

/-- **`PlainPassFail` from its two parts.** A programmed attempt fails if its plain columns are not
distinct and new to the cache, which has probability at most `ε₀` on average over the state
(`plainLeaves_fail_prob_le`), or if the rest of the attempt fails once they are installed, at most
`ε₁` on average (`PlainTreeFail`). -/
theorem plainPassFail_of_split (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (good : V → Bool) (μ : PMF Ω)
    (hgood : ∀ ω b₁ b₂ b₃, good (P.view ω b₁ b₂ b₃) = true →
      S.go₁ ω b₁ = true ∧ S.go₂ ω b₁ b₂ = true)
    (hτℓ : τ ≠ ℓ) {qT₁ qT₂ : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hTτ₁ : qT₁ τ = 0) (hTℓ₁ : qT₁ ℓ = 0)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) (hTτ₂ : qT₂ τ = 0) (hTℓ₂ : qT₂ ℓ = 0)
    {q : ι → ℕ} {ε₀ ε₁ : ℝ≥0∞}
    (hrows : ∀ L : spec.Log, (∀ j, L.count j ≤ q j) →
      μ.toOuterMeasure {ω | ¬(Function.Injective (fun j => leaf₀ (P.rows₁ ω j)) ∧
        ∀ j, (⟨ℓ, leaf₀ (P.rows₁ ω j)⟩ : spec.Query) ∉ L.keys)} ≤ ε₀)
    (htree : PlainTreeFail leaf₀ P S μ q ε₁) :
    PlainPassFail leaf₀ P S good μ q (ε₀ + ε₁) := by
  classical
  intro L hL
  let bad : Set Ω := {ω | ¬(Function.Injective (fun j => leaf₀ (P.rows₁ ω j)) ∧
    ∀ j, (⟨ℓ, leaf₀ (P.rows₁ ω j)⟩ : spec.Query) ∉ L.keys)}
  have hpt : ∀ x : Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃ × (Fin m₁ → spec.range ℓ),
      ((plainAttempt leaf₀ P S good x).run L).toOuterMeasure {none} ≤
        bad.indicator (fun _ => 1) x.1 +
          (ProgComp.installAll (plainEntries leaf₀ (P.rows₁ x.1) x.2.2) L).elim 0 fun L' =>
            ((fsPass₃ (plainFormat F x.2.2) (openViewOf P S x.1 x.2.1)).run L').toOuterMeasure
              {none} := by
    intro x
    rw [plainAttempt, ProgComp.run_programAll]
    cases hI : ProgComp.installAll (plainEntries leaf₀ (P.rows₁ x.1) x.2.2) L with
    | none =>
      have hb : x.1 ∈ bad := by
        rintro ⟨hinj, hfresh⟩
        rw [plainEntries, ProgComp.installAll_of_fresh
          (nodupKeys_entriesAt hinj (List.nodup_finRange _)) fun y hy hyL => by
            obtain ⟨j, -, rfl⟩ := mem_keys_entriesAt.mp hy
            exact hfresh j hyL] at hI
        exact absurd hI (by simp)
      rw [Set.indicator_of_mem hb]
      exact (toOuterMeasure_apply_le_one _ _).trans le_self_add
    | some L' =>
      dsimp only [Option.elim]
      exact (fsStopSim₃_fail_le (F := plainFormat F x.2.2) good _ _ L').trans le_add_self
  have hsum : (expect μ fun ω => ((fsPlainHybrid leaf₀ P S good ω).run L).toOuterMeasure {none})
      = expect (plainDraw S μ) fun x =>
        ((plainAttempt leaf₀ P S good x).run L).toOuterMeasure {none} := by
    rw [plainDraw, openDraw, PMF.bind_bind, expect_bind]
    refine congrArg _ (funext fun ω => ?_)
    rw [run_fsPlainHybrid_attempt leaf₀ P S good hgood hτℓ hT₁ hTτ₁ hTℓ₁ hT₂ hTτ₂ hTℓ₂ ω L,
      ← expect_indicator, expect_bind]
    simp only [expect_bind, expect_map, expect_indicator]
  rw [hsum]
  refine (expect_mono fun x _ => hpt x).trans ?_
  rw [expect_add]
  refine add_le_add ?_ (htree L hL)
  rw [plainDraw, expect_bind, openDraw, expect_bind]
  simp only [expect_map]
  refine le_of_eq_of_le ?_ (hrows L hL)
  rw [← expect_indicator]
  refine congrArg _ (funext fun ω => ?_)
  rw [expect_const, expect_const]

/-- **The programmed loop with an unsalted first tree rarely fails**, on average over the
states: at most `c * εB` (`PlainPassFail` within the budget of the last attempt). -/
theorem plainHybrid_loop_fail_prob_le {Aux β : Type} (leaf₀ : Row → spec.domain ℓ)
    (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (c : ℕ) (μ : PMF Ω) (good : V → Bool)
    {foot q₁ : ι → ℕ} {εB : ℝ≥0∞}
    (hfoot : ∀ ω, Footprint (fsPlainHybrid leaf₀ P S good ω) foot)
    (hprog : PlainPassFail leaf₀ P S good μ (fun j => q₁ j + (c - 1) * foot j) εB)
    {pre : MultiOracleComp spec Aux} (hpre : pre.QueryBound q₁)
    (post : Option (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (0 + m₂))) → Aux →
      MultiOracleComp spec β) :
    ((piLaw c fun _ => μ).bind fun ωs =>
        twoPhase pre (retryLoop Option.isSome c fun k => fsPlainHybrid leaf₀ P S good (ωs k))
          post).toOuterMeasure {none} ≤ c * εB := by
  rw [← expect_indicator, expect_bind]
  simp only [expect_indicator, twoPhase_none]
  rw [expect_comm]
  refine (expect_mono fun y hy => ?_).trans_eq (expect_const _ _)
  obtain ⟨new, hnew, hcount⟩ := exists_append_of_mem_support hpre hy
  refine expect_retryLoop_fail_le Option.isSome εB μ (fsPlainHybrid leaf₀ P S good) c
    (fun k L => ∀ j, L.count j ≤ q₁ j + k * foot j) (fun k hk L hI => ⟨?_, ?_⟩) y.2 ?_
  · exact hprog L fun j => (hI j).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  · intro ω o L' ho j
    have h₁ := hfoot ω L L' o ho j
    have h₂ := hI j
    rw [Nat.add_mul, one_mul]
    omega
  · intro j
    rw [hnew, List.append_nil, zero_mul, add_zero]
    exact hcount j

end Run

end PQZcash.Hinoki.ZK
