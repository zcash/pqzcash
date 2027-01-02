module

public import PQZcash.Hinoki.ZK.FiatShamirOpenBridge

@[expose] public section

/-!
# A hashed prover with an early opening and a game in rounds that agree on passing views

The hashed prover of a game in rounds is a prover of `FSFormat₃` for given columns, messages and
positions. This file proves the interactive input of the retry theorem from the interleaved game. It
asks that the columns of the first opening can be read from the view in rounds on passing runs only:
a game in rounds whose failed runs do not show these columns has no reading on every run.

This file links a hashed prover `P : FSProver₃ F Ω` to a prover in rounds `G` by a weaker
hypothesis. `P` is any prover of the format, so it opens columns that it committed, in every run.
The view of `P` and the view of the format that `toView` reads from the view in rounds of `G`
need to agree only when one of them passes the public test (`hview`), and only on whole tapes.

## Results

* `Rounds.Prover.openRules`: the stop rules of the hashed prover for a public stop `halt` of the
  game in rounds.
* `openView_forget_eq_interleaved_of_view`: what `forgetView good` keeps of `openView` of `P`
  has the law of what is kept of an attempt of the interleaved game of `G`, read by
  `stageView toView n₁ n₂`.
* `hint₃_of_interleaved_of_view`: the interactive input of
  `fiatShamir_open_forget_error_bound` from a statement about the interleaved game.

## What a failed attempt needs

Nothing is asked of the view of a failed attempt: `hview` compares what `forgetView good`
keeps, which is `none` on both sides for a view that fails. What the retry theorem asks of the
entries that a failed attempt leaves in the cache is in `OpenJunkGuess`, and it is a statement
for every state of the prover. `FiatShamirOpenRoot.lean` proves it from the fresh first root
and the fresh salts, with no condition on the columns.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

/-- The stop rules of a hashed prover with three stages, from a public stop `halt` of a game in
rounds and the numbers of rounds of the stages. A chain stops when `halt` holds of the
transcript so far. The attempt goes on after a stage if `halt` does not hold of the transcript
at its end. -/
def Rounds.Prover.openRules {Ω B M Z : Type} (G : Rounds.Prover Ω B M Z)
    (halt : List (M × B) → Bool) (n₁ n₂ n₃ : ℕ) : OpenRules Ω B where
  N₁ := n₁
  N₂ := n₂
  N₃ := n₃
  stop₁ ω b₁ := halt (G.rounds ω [] b₁)
  go₁ ω b₁ := !halt (G.rounds ω [] b₁)
  stop₂ ω b₁ b₂ := halt (G.rounds ω [] (b₁ ++ b₂))
  go₂ ω b₁ b₂ := !halt (G.rounds ω [] (b₁ ++ b₂))
  stop₃ ω b₁ b₂ b₃ := halt (G.rounds ω [] (b₁ ++ b₂ ++ b₃))

/-- The view of a format for a view in rounds that is cut in three stages: the first `n₁`
rounds, the next `n₂` rounds, and the others. -/
def stageView {M C Z V : Type} (toView : List (M × C) → List (M × C) → List (M × C) → Z → V)
    (n₁ n₂ : ℕ) (v : Rounds.View M C Z) : V :=
  toView (v.1.take n₁) ((v.1.drop n₁).take n₂) (v.1.drop (n₁ + n₂)) v.2

/-- `stageView` of the view of a prover in rounds reads the rounds of the three stages. -/
theorem stageView_view {Ω M C Z V : Type} (G : Rounds.Prover Ω C M Z)
    (toView : List (M × C) → List (M × C) → List (M × C) → Z → V) (n₁ n₂ : ℕ) (ω : Ω)
    (cs : List C) :
    stageView toView n₁ n₂ (G.view ω cs) =
      toView (G.rounds ω [] (cs.take n₁)) (G.rounds ω (cs.take n₁) ((cs.drop n₁).take n₂))
        (G.rounds ω (cs.take n₁ ++ (cs.drop n₁).take n₂) (cs.drop (n₁ + n₂))) (G.last ω cs) := by
  have h₁₂ : cs.take n₁ ++ (cs.drop n₁).take n₂ = cs.take (n₁ + n₂) := (List.take_add).symm
  change toView ((G.rounds ω [] cs).take n₁) (((G.rounds ω [] cs).drop n₁).take n₂)
    ((G.rounds ω [] cs).drop (n₁ + n₂)) (G.last ω cs) = _
  rw [G.take_rounds, G.drop_rounds, G.take_rounds, G.drop_rounds, List.nil_append,
    List.nil_append, h₁₂]

/-- `stageView` of the view on three tapes of `n₁`, `n₂` and more blocks. -/
theorem stageView_view_append {Ω M C Z V : Type} (G : Rounds.Prover Ω C M Z)
    (toView : List (M × C) → List (M × C) → List (M × C) → Z → V) (ω : Ω) (b₁ b₂ b₃ : List C) :
    stageView toView b₁.length b₂.length (G.view ω (b₁ ++ b₂ ++ b₃)) =
      toView (G.rounds ω [] b₁) (G.rounds ω b₁ b₂) (G.rounds ω (b₁ ++ b₂) b₃)
        (G.last ω (b₁ ++ b₂ ++ b₃)) := by
  have e₁ : (b₁ ++ b₂ ++ b₃).take b₁.length = b₁ := by
    rw [List.append_assoc, List.take_left' rfl]
  have e₂ : ((b₁ ++ b₂ ++ b₃).drop b₁.length).take b₂.length = b₂ := by
    rw [List.append_assoc, List.drop_left' rfl, List.take_left' rfl]
  have e₃ : (b₁ ++ b₂ ++ b₃).drop (b₁.length + b₂.length) = b₃ :=
    List.drop_left' (by rw [List.length_append])
  rw [stageView_view, e₁, e₂, e₃]

section Link

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ : ι}
  {Salt Row V Tr₁ Tr₂ R₁ R₂ Out : Type} {m₁ m₂ : ℕ} {M Z Ω : Type}
  {F : FSFormat₃ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂}

/-- What `forgetView` keeps of the view of an attempt with the stop rules `openRules` is what
it keeps of the view on the whole tapes: a view that passes belongs to a run that did not stop,
and a run that stopped has a view that fails. -/
theorem forget_openViewOf_rounds (P : FSProver₃ F Ω) (G : Rounds.Prover Ω (spec.range τ) M Z)
    (good : V → Bool) (halt : List (M × spec.range τ) → Bool) (n₁ n₂ n₃ : ℕ)
    (hgood : ∀ ω b₁ b₂ b₃, good (P.view ω b₁ b₂ b₃) = true →
      ∀ i ≤ (b₁ ++ b₂ ++ b₃).length, halt (G.rounds ω [] ((b₁ ++ b₂ ++ b₃).take i)) = false)
    (ω : Ω) (b : Tapes₃ (spec.range τ) n₁ n₂ n₃) :
    forgetView good (openViewOf P (G.openRules halt n₁ n₂ n₃) ω b) =
      forgetView good (P.view ω (List.ofFn b.1) (List.ofFn b.2.1) (List.ofFn b.2.2)) := by
  -- A prefix of the blocks of a view that passes does not stop the run.
  have hpre : ∀ c₁ c₂ c₃ : List (spec.range τ), good (P.view ω c₁ c₂ c₃) = true →
      ∀ X Y : List (spec.range τ), X ++ Y = c₁ ++ c₂ ++ c₃ →
        halt (G.rounds ω [] X) = false := by
    intro c₁ c₂ c₃ hg X Y e
    have h := hgood ω c₁ c₂ c₃ hg X.length (by rw [← e, List.length_append]; omega)
    rwa [← e, List.take_left' rfl] at h
  obtain ⟨B₁, hB₁⟩ : ∃ B₁, B₁ = List.ofFn b.1 := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B₂, B₂ = List.ofFn b.2.1 := ⟨_, rfl⟩
  obtain ⟨B₃, hB₃⟩ : ∃ B₃, B₃ = List.ofFn b.2.2 := ⟨_, rfl⟩
  let stop₁ : List (spec.range τ) → Bool := fun bs => halt (G.rounds ω [] bs)
  let stop₂ : List (spec.range τ) → List (spec.range τ) → Bool :=
    fun c₁ bs => halt (G.rounds ω [] (c₁ ++ bs))
  let stop₃ : List (spec.range τ) → List (spec.range τ) → List (spec.range τ) → Bool :=
    fun c₁ c₂ bs => halt (G.rounds ω [] (c₁ ++ c₂ ++ bs))
  change forgetView good (P.view ω (cutTape stop₁ (List.ofFn b.1))
    (cutTape (stop₂ (cutTape stop₁ (List.ofFn b.1))) (List.ofFn b.2.1))
    (cutTape (stop₃ (cutTape stop₁ (List.ofFn b.1))
      (cutTape (stop₂ (cutTape stop₁ (List.ofFn b.1))) (List.ofFn b.2.1)))
      (List.ofFn b.2.2))) = _
  rw [← hB₁, ← hB₂, ← hB₃]
  -- A view on the whole tapes that passes: no chain stops.
  have hfull : good (P.view ω B₁ B₂ B₃) = true →
      cutTape stop₁ B₁ = B₁ ∧ cutTape (stop₂ B₁) B₂ = B₂ ∧ cutTape (stop₃ B₁ B₂) B₃ = B₃ := by
    intro hg
    have h := hpre B₁ B₂ B₃ hg
    refine ⟨cutTape_eq_self _ _ fun i _ => h (B₁.take i) (B₁.drop i ++ B₂ ++ B₃) ?_,
      cutTape_eq_self _ _ fun i _ => h (B₁ ++ B₂.take i) (B₂.drop i ++ B₃) ?_,
      cutTape_eq_self _ _ fun i _ => h (B₁ ++ B₂ ++ B₃.take i) (B₃.drop i) ?_⟩
    · simp only [← List.append_assoc, List.take_append_drop]
    · simp only [List.append_assoc]
      rw [← List.append_assoc (B₂.take i), List.take_append_drop]
    · rw [List.append_assoc (B₁ ++ B₂), List.take_append_drop]
  -- A view on the consumed blocks that passes: every chain consumed its tape.
  have hcut : good (P.view ω (cutTape stop₁ B₁) (cutTape (stop₂ (cutTape stop₁ B₁)) B₂)
      (cutTape (stop₃ (cutTape stop₁ B₁) (cutTape (stop₂ (cutTape stop₁ B₁)) B₂)) B₃)) = true →
      cutTape stop₁ B₁ = B₁ ∧ cutTape (stop₂ B₁) B₂ = B₂ ∧ cutTape (stop₃ B₁ B₂) B₃ = B₃ := by
    intro hg
    have h := hpre _ _ _ hg
    have e₁ : cutTape stop₁ B₁ = B₁ := by
      rcases cutTape_eq_or stop₁ B₁ with e | e
      · exact e
      · have := h (cutTape stop₁ B₁) _ (List.append_assoc _ _ _).symm
        exact absurd (e.symm.trans this) (by simp)
    rw [e₁] at h hg ⊢
    have e₂ : cutTape (stop₂ B₁) B₂ = B₂ := by
      rcases cutTape_eq_or (stop₂ B₁) B₂ with e | e
      · exact e
      · have := h (B₁ ++ cutTape (stop₂ B₁) B₂) _ rfl
        exact absurd (e.symm.trans this) (by simp)
    rw [e₂] at h hg ⊢
    have e₃ : cutTape (stop₃ B₁ B₂) B₃ = B₃ := by
      rcases cutTape_eq_or (stop₃ B₁ B₂) B₃ with e | e
      · exact e
      · have := h (B₁ ++ B₂ ++ cutTape (stop₃ B₁ B₂) B₃) [] (List.append_nil _)
        exact absurd (e.symm.trans this) (by simp)
    exact ⟨rfl, rfl, e₃⟩
  by_cases hg : good (P.view ω B₁ B₂ B₃) = true
  · obtain ⟨e₁, e₂, e₃⟩ := hfull hg
    rw [e₁, e₂, e₃]
  · by_cases hg' : good (P.view ω (cutTape stop₁ B₁)
        (cutTape (stop₂ (cutTape stop₁ B₁)) B₂)
        (cutTape (stop₃ (cutTape stop₁ B₁) (cutTape (stop₂ (cutTape stop₁ B₁)) B₂)) B₃)) = true
    · obtain ⟨e₁, e₂, e₃⟩ := hcut hg'
      rw [e₁, e₂, e₃]
    · simp only [forgetView, hg, hg', Bool.false_eq_true, ↓reduceIte]

variable [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]

/-- **What the hashed protocol with an early opening needs of the interactive view is a
statement about the interleaved game, for any hashed prover that agrees with it on passing
views.** Let a view of `P` that passes `good` belong to a run of `G` that did not stop
(`hgood`). On whole tapes, let `forgetView good` keep the same of the view of `P` and of the
view that `toView` reads from the rounds of `G` (`hview`). Then what `forgetView good` keeps of
`openView` of `P` has the law of what is kept of an attempt of the interleaved game of
`n₁ + n₂ + n₃` rounds with the stop `halt`, read by `stageView toView n₁ n₂`. Nothing is asked
of a view that fails. -/
theorem openView_forget_eq_interleaved_of_view (P : FSProver₃ F Ω)
    (G : Rounds.Prover Ω (spec.range τ) M Z)
    (toView : List (M × spec.range τ) → List (M × spec.range τ) → List (M × spec.range τ) →
      Z → V) (n₁ n₂ n₃ : ℕ) (μ : PMF Ω) (good : V → Bool)
    (halt : List (M × spec.range τ) → Bool)
    (hgood : ∀ ω b₁ b₂ b₃, good (P.view ω b₁ b₂ b₃) = true →
      ∀ i ≤ (b₁ ++ b₂ ++ b₃).length, halt (G.rounds ω [] ((b₁ ++ b₂ ++ b₃).take i)) = false)
    (hview : ∀ ω b₁ b₂ b₃, b₁.length = n₁ → b₂.length = n₂ → b₃.length = n₃ →
      forgetView good (P.view ω b₁ b₂ b₃) =
        forgetView good (toView (G.rounds ω [] b₁) (G.rounds ω b₁ b₂)
          (G.rounds ω (b₁ ++ b₂) b₃) (G.last ω (b₁ ++ b₂ ++ b₃)))) :
    (openView P (G.openRules halt n₁ n₂ n₃) μ).map (forgetView good) =
      ((G.interleaved halt (n₁ + n₂ + n₃) μ).map
        (Rounds.passed fun v => good (stageView toView n₁ n₂ v))).map
          (Option.map (stageView toView n₁ n₂)) := by
  -- A view in rounds of `n₁ + n₂ + n₃` rounds that passes belongs to a run that did not stop.
  have hgood' : ∀ ω (cs : List (spec.range τ)), cs.length = n₁ + n₂ + n₃ →
      good (stageView toView n₁ n₂ (G.view ω cs)) = true →
      ∀ i < cs.length, halt (G.rounds ω [] (cs.take i)) = false := by
    intro ω cs hlen hg i hi
    have hcs : cs.take n₁ ++ (cs.drop n₁).take n₂ ++ cs.drop (n₁ + n₂) = cs := by
      rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    have hv := hview ω (cs.take n₁) ((cs.drop n₁).take n₂) (cs.drop (n₁ + n₂))
      (by rw [List.length_take]; omega) (by rw [List.length_take, List.length_drop]; omega)
      (by rw [List.length_drop]; omega)
    rw [hcs, ← stageView_view G toView n₁ n₂ ω cs] at hv
    have hP : good (P.view ω (cs.take n₁) ((cs.drop n₁).take n₂) (cs.drop (n₁ + n₂))) = true := by
      by_contra hne
      simp only [forgetView, hg, hne, ↓reduceIte, reduceCtorEq] at hv
    have h := hgood ω _ _ _ hP i (by rw [hcs]; exact hi.le)
    rwa [hcs] at h
  have hpass : (G.interleaved halt (n₁ + n₂ + n₃) μ).map
      (Rounds.passed fun v => good (stageView toView n₁ n₂ v)) =
      (G.coinsFirst (n₁ + n₂ + n₃) μ).map
        (Rounds.pass fun v => good (stageView toView n₁ n₂ v)) := by
    rw [G.interleaved_eq_coinsFirst, Rounds.Prover.coinsFirst, PMF.map_bind, PMF.map_bind,
      PMF.map_bind]
    refine congrArg _ (funext fun ω => ?_)
    simp only [PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun cs => Rounds.passed_truncate fun hg => ?_)
    refine Rounds.cut_eq_none_iff.mpr fun i hi => ?_
    change i < (G.rounds ω [] (List.ofFn cs)).length at hi
    rw [Rounds.Prover.length_rounds] at hi
    change halt ([] ++ (G.rounds ω [] (List.ofFn cs)).take i) = false
    rw [List.nil_append, Rounds.Prover.take_rounds]
    exact hgood' ω _ List.length_ofFn hg i hi
  rw [hpass, PMF.map_comp, Rounds.Prover.coinsFirst, openView, openDraw, PMF.map_comp,
    PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun ω => ?_)
  rw [PMF.map_comp, PMF.map_comp, openTapes, PMF.map_bind]
  have hsplit : (uniform (Fin (n₁ + n₂ + n₃) → spec.range τ)) =
      (uniform (Fin n₁ → spec.range τ)).bind fun b₁ =>
        (uniform (Fin n₂ → spec.range τ)).bind fun b₂ =>
          (uniform (Fin n₃ → spec.range τ)).map fun b₃ => Fin.append (Fin.append b₁ b₂) b₃ := by
    have h₁ := uniform_fin_append (C := spec.range τ) (n₁ + n₂) n₃ id
    have h₂ := uniform_fin_append (C := spec.range τ) n₁ n₂ id
    rw [PMF.map_id] at h₁ h₂
    rw [← h₁, ← h₂, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def, id]
  rw [hsplit, PMF.map_bind]
  refine congrArg _ (funext fun b₁ => ?_)
  rw [PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun b₂ => ?_)
  rw [PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun b₃ => ?_)
  change forgetView good (openViewOf P (G.openRules halt n₁ n₂ n₃) ω (b₁, b₂, b₃)) =
    (Rounds.pass (fun v => good (stageView toView n₁ n₂ v))
      (G.view ω (List.ofFn (Fin.append (Fin.append b₁ b₂) b₃)))).map (stageView toView n₁ n₂)
  refine (forget_openViewOf_rounds P G good halt n₁ n₂ n₃ hgood ω (b₁, b₂, b₃)).trans ?_
  change forgetView good (P.view ω (List.ofFn b₁) (List.ofFn b₂) (List.ofFn b₃)) = _
  have hv := hview ω (List.ofFn b₁) (List.ofFn b₂) (List.ofFn b₃) (List.length_ofFn (f := b₁))
    (List.length_ofFn (f := b₂)) (List.length_ofFn (f := b₃))
  have h := stageView_view_append G toView ω (List.ofFn b₁) (List.ofFn b₂) (List.ofFn b₃)
  rw [List.length_ofFn (f := b₁), List.length_ofFn (f := b₂)] at h
  rw [hv, ← forgetView_comp, List.ofFn_fin_append, List.ofFn_fin_append]
  exact congrArg (forgetView good) h.symm

/-- **The interactive input of the retry theorem with an early opening, from the interleaved
game, for a hashed prover that agrees with it on passing views.** If what is kept of an
interleaved attempt of `n₁ + n₂ + n₃` rounds is within `ε` of `sim`, the hypothesis `hint` of
`fiatShamir_open_forget_error_bound` holds for `P` and the stop rules `openRules`, with the
simulator `sim` read by `stageView toView n₁ n₂`. -/
theorem hint₃_of_interleaved_of_view (P : FSProver₃ F Ω)
    (G : Rounds.Prover Ω (spec.range τ) M Z)
    (toView : List (M × spec.range τ) → List (M × spec.range τ) → List (M × spec.range τ) →
      Z → V) (n₁ n₂ n₃ : ℕ) (μ : PMF Ω) (good : V → Bool)
    (halt : List (M × spec.range τ) → Bool)
    (hgood : ∀ ω b₁ b₂ b₃, good (P.view ω b₁ b₂ b₃) = true →
      ∀ i ≤ (b₁ ++ b₂ ++ b₃).length, halt (G.rounds ω [] ((b₁ ++ b₂ ++ b₃).take i)) = false)
    (hview : ∀ ω b₁ b₂ b₃, b₁.length = n₁ → b₂.length = n₂ → b₃.length = n₃ →
      forgetView good (P.view ω b₁ b₂ b₃) =
        forgetView good (toView (G.rounds ω [] b₁) (G.rounds ω b₁ b₂)
          (G.rounds ω (b₁ ++ b₂) b₃) (G.last ω (b₁ ++ b₂ ++ b₃))))
    {sim : PMF (Option (Rounds.View M (spec.range τ) Z))} {ε : ℝ≥0∞}
    (h : EventClose
      ((G.interleaved halt (n₁ + n₂ + n₃) μ).map
        (Rounds.passed fun v => good (stageView toView n₁ n₂ v))) sim ε) :
    EventClose ((openView P (G.openRules halt n₁ n₂ n₃) μ).map (forgetView good))
      (sim.map (Option.map (stageView toView n₁ n₂))) ε := by
  rw [openView_forget_eq_interleaved_of_view P G toView n₁ n₂ n₃ μ good halt hgood hview]
  exact h.map _

end Link

end PQZcash.Hinoki.ZK
