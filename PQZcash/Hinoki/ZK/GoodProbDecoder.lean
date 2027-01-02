module

public import PQZcash.Hinoki.ZK.GoodProbAssembled

@[expose] public section

/-!
# A decoder that agrees with an ideal one outside an event is close to the model law

The bounds of `GoodProbAssembled` and `PruneComplete` take `hdec`: the coins that the
frame reads are `δ`-close on events to the model law `coinLawPins`. This file gives the way to
get such a `δ`. It is completeness of the retry policy and says nothing about hiding.

## Results

* `eventClose_map_of_agree`: two functions of the same coins that agree outside an event `F`
  have laws that are `Pr[F]`-close on events.
* `eventClose_of_agree`: so a decoder `g` that agrees outside `F` with a function `g'` whose
  law is the model law `q` is `δ`-close to `q`, for `Pr[F] ≤ δ`.

No decoder is given here, and no `δ` is computed. For a decoder that reads the positions by
rejection from uniform draws, `F` is the event that the draws do not have enough distinct
values, and `g'` continues the draws.
-/

namespace PQZcash.Hinoki.ZK.GoodProb

open scoped ENNReal

/-- **Two functions of the same coins that agree outside an event `F` have laws that are
`Pr[F]`-close on events.** -/
theorem eventClose_map_of_agree {Ω α : Type*} (μ : PMF Ω) (g g' : Ω → α) (F : Set Ω)
    (h : ∀ ω, ω ∉ F → g ω = g' ω) :
    EventClose (μ.map g) (μ.map g') (μ.toOuterMeasure F) := by
  intro s
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  constructor
  · refine (prob_mono _ fun ω hω => ?_).trans (prob_union_le_add _ le_rfl le_rfl)
    by_cases hF : ω ∈ F
    · exact Or.inr hF
    · refine Or.inl ?_
      show g' ω ∈ s
      rw [← h ω hF]
      exact hω
  · refine (prob_mono _ fun ω hω => ?_).trans (prob_union_le_add _ le_rfl le_rfl)
    by_cases hF : ω ∈ F
    · exact Or.inr hF
    · refine Or.inl ?_
      show g ω ∈ s
      rw [h ω hF]
      exact hω

/-- **A decoder that agrees outside an event `F` with a function whose law is `q` is
`δ`-close to `q` on events**, for `Pr[F] ≤ δ`. With `q` the model law of the coins this is the
hypothesis `hdec` of the completeness bounds. -/
theorem eventClose_of_agree {Ω α : Type*} (μ : PMF Ω) (g g' : Ω → α) (F : Set Ω)
    (h : ∀ ω, ω ∉ F → g ω = g' ω) (q : PMF α) (hq : μ.map g' = q) {δ : ℝ≥0∞}
    (hF : μ.toOuterMeasure F ≤ δ) : EventClose (μ.map g) q δ :=
  hq ▸ (eventClose_map_of_agree μ g g' F h).mono hF

end PQZcash.Hinoki.ZK.GoodProb
