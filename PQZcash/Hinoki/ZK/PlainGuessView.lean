module

public import PQZcash.Hinoki.ZK.FiatShamirPlainForget

@[expose] public section

/-!
# A cache drawn from the view against a closed column

`PlainColumnGuess` (`FiatShamirPlainForget.lean`) draws a cache from a law `G v` that reads the view
`v` of an attempt, and asks how often the cache holds the leaf input of a column of the first tree
that the view leaves closed. The bounds of a closed column of level 0 (`LeafView.lean`) are of
another form: for fixed challenges and prover's tape, uniform pads, every event `E` of the view
of the prover in rounds and every guess `g`, `Pr[E ∧ row = g (view)] ≤ δ · Pr[E]`. This file
is the step from the second form to the first. It conditions on the value of the view in rounds:
for a fixed value `r` and a fixed cache, each leaf entry of the cache is one guess, so the cache
holds a closed column with probability at most `q · δ · Pr[view = r]`. Summing over `r` gives
`q · Σ δ`. The cache law may read the hashed view only through the view in rounds: the hashed
view that passes is a function `Ψ` of it.

## Results

* `log_hit_event_le`: a fixed cache holds an input with a rare property, relative to an event.
* `guess_of_view_le`: the step above, for one value of the randomness that the pads do not see.
* `plainColumnGuess_of_view`: `PlainColumnGuess` from a view in rounds, averaged over that
  randomness (used at a key in `PlainColumnKey.lean`).
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle
open MeasureTheory
open scoped ENNReal

universe uι ud

section Guess

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} [DecidableEq ι]

/-- **A fixed cache rarely holds an input with a rare property, relative to an event.** Let
`T ω t` hold together with `E ω` with probability at most `δ · Pr[E]` for each fixed input `t` of
oracle `i`. Then a cache holds, together with `E`, an input `t` of oracle `i` with `T ω t` with
probability at most `δ · Pr[E]` for each entry of that oracle. It is `log_hit_prob_le` relative to
`E`, the form that conditioning on a view needs. -/
theorem log_hit_event_le {Ω : Type*} (π : PMF Ω) (i : ι) (E : Ω → Prop)
    (T : Ω → spec.domain i → Prop) (δ : ℝ≥0∞)
    (hδ : ∀ t, π.toOuterMeasure {ω | E ω ∧ T ω t} ≤ δ * π.toOuterMeasure {ω | E ω})
    (log : spec.Log) :
    π.toOuterMeasure {ω | E ω ∧ ∃ t, (⟨i, t⟩ : spec.Query) ∈ log.keys ∧ T ω t} ≤
      log.count i * (δ * π.toOuterMeasure {ω | E ω}) := by
  induction log with
  | nil => simp
  | cons e L ih =>
    obtain ⟨⟨i', x⟩, r⟩ := e
    have hcons : OracleSpec.Log.count (⟨⟨i', x⟩, r⟩ :: L) i =
        OracleSpec.Log.count L i + if i' = i then 1 else 0 := by
      simp [OracleSpec.Log.count, List.countP_cons]
    by_cases hi : i' = i
    · subst hi
      have hsub : {ω | E ω ∧ ∃ t, (⟨i', t⟩ : spec.Query) ∈ List.keys (⟨⟨i', x⟩, r⟩ :: L) ∧
          T ω t} ⊆ {ω | E ω ∧ T ω x} ∪
            {ω | E ω ∧ ∃ t, (⟨i', t⟩ : spec.Query) ∈ L.keys ∧ T ω t} := by
        rintro ω ⟨hE, t, ht, hT⟩
        have ht' : (⟨i', t⟩ : spec.Query) ∈ (⟨i', x⟩ : spec.Query) :: L.keys := ht
        rcases List.mem_cons.mp ht' with h | h
        · obtain rfl : t = x := eq_of_heq (Sigma.mk.inj h).2
          exact Or.inl ⟨hE, hT⟩
        · exact Or.inr ⟨hE, t, h, hT⟩
      calc _ ≤ _ := (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ δ * π.toOuterMeasure {ω | E ω} +
            OracleSpec.Log.count L i' * (δ * π.toOuterMeasure {ω | E ω}) :=
          add_le_add (hδ _) ih
        _ = _ := by
          rw [hcons]
          simp [add_mul, add_comm]
    · have hsub : {ω | E ω ∧ ∃ t, (⟨i, t⟩ : spec.Query) ∈ List.keys (⟨⟨i', x⟩, r⟩ :: L) ∧
          T ω t} ⊆ {ω | E ω ∧ ∃ t, (⟨i, t⟩ : spec.Query) ∈ L.keys ∧ T ω t} := by
        rintro ω ⟨hE, t, ht, hT⟩
        have ht' : (⟨i, t⟩ : spec.Query) ∈ (⟨i', x⟩ : spec.Query) :: L.keys := ht
        rcases List.mem_cons.mp ht' with h | h
        · exact absurd (Sigma.mk.inj h).1.symm hi
        · exact ⟨hE, t, h, hT⟩
      refine (measure_mono hsub).trans (ih.trans_eq ?_)
      rw [hcons]
      simp [hi]

/-- The probability of the event `R p = r`, summed over the values `r`, is `1`. The last step
of `guess_of_view_le`, after summing the bound over the values of the view in rounds. -/
theorem tsum_toOuterMeasure_fibre {P Rv : Type*} (π : PMF P) (R : P → Rv) :
    ∑' r, π.toOuterMeasure {p | R p = r} = 1 := by
  have h : ∀ r, π.toOuterMeasure {p | R p = r} = π.map R r := fun r => by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  simp only [h]
  exact (π.map R).tsum_coe

/-- An expectation split along the values `r` of a function `R`: the sum over `r` of the
expectation of the function on the event `R p = r`, where it is read at `r`. It lets
`guess_of_view_le` fix the value of the view in rounds. -/
theorem expect_eq_tsum_fibre {P Rv : Type*} (π : PMF P) (R : P → Rv)
    (h : Rv → P → ℝ≥0∞) :
    expect π (fun p => h (R p) p) =
      ∑' r, expect π (fun p => {p | R p = r}.indicator (fun _ => 1) p * h r p) := by
  classical
  unfold expect
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun p => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (R p) fun r hr => ?_]
  · simp
  · have : p ∉ {p | R p = r} := fun h => hr h.symm
    simp [this]

/-- An event of the pads times the probability of an event of a second draw is the expectation,
over the second draw, of the probability of both. Exchanges the two draws. -/
theorem expect_indicator_mul_toOuterMeasure {P O : Type*} (π : PMF P) (ν : PMF O) (E : Set P)
    (A : P → Set O) :
    expect π (fun p => E.indicator (fun _ => 1) p * ν.toOuterMeasure (A p)) =
      expect ν (fun o => π.toOuterMeasure {p | p ∈ E ∧ o ∈ A p}) := by
  have e : ∀ p, E.indicator (fun _ => 1) p * ν.toOuterMeasure (A p) =
      expect ν (fun o => {p | p ∈ E ∧ o ∈ A p}.indicator (fun _ => 1) p) := by
    intro p
    rw [← expect_indicator]
    unfold expect
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun o => ?_
    by_cases h₁ : p ∈ E <;> by_cases h₂ : o ∈ A p <;> simp [Set.indicator, h₁, h₂]
  simp only [e]
  rw [expect_comm]
  exact congrArg _ (funext fun o => expect_indicator π _)

variable {ℓ : ι}

/-- **A cache drawn from the view rarely holds a closed column.** One value of the randomness that
the pads do not see is fixed; the pads `p` have the law `π`. `R p` is the view in rounds, and
`Ψ (R p)` the hashed view if it passes (`none` if not). The cache is drawn from `G v` at the view
`v`, with at most `q` entries of the leaf oracle `ℓ` for the views of the attempt (`hcount`).
Column `j` closed in `v` is in the set `Cl` (`hcl`); for `j ∈ Cl` the column has the fibre bound
`δ j` relative to each value of the view in rounds (`hfib`). The leaf input `key` is injective.
Then the cache holds the leaf input of a closed column of a passing view with probability at most
`q · Σ_{j ∈ Cl} δ j`. This is the step from the bounds of a closed column of level 0, which are
relative to an event of the view, to `PlainColumnGuess`, whose cache law is any law that reads the
view. -/
theorem guess_of_view_le {P Rv V Row : Type*} {m : ℕ} (π : PMF P) (R : P → Rv)
    (Ψ : Rv → Option V) (row : P → Fin m → Row) (key : Row → spec.domain ℓ)
    (hkey : Function.Injective key) (G : V → PMF (Option spec.Log)) (closed : V → Fin m → Prop)
    (Cl : Finset (Fin m)) (q : ℕ) (δ : Fin m → ℝ≥0∞)
    (hcount : ∀ p v, Ψ (R p) = some v → ∀ K, some K ∈ (G v).support → K.count ℓ ≤ q)
    (hcl : ∀ p v j, Ψ (R p) = some v → closed v j → j ∈ Cl)
    (hfib : ∀ j ∈ Cl, ∀ r y, π.toOuterMeasure {p | R p = r ∧ row p j = y} ≤
      δ j * π.toOuterMeasure {p | R p = r}) :
    expect π (fun p => (Ψ (R p)).elim 0 fun v => (G v).toOuterMeasure
      {o | ∃ K ∈ o, ∃ j, closed v j ∧ (⟨ℓ, key (row p j)⟩ : spec.Query) ∈ K.keys}) ≤
      q * ∑ j ∈ Cl, δ j := by
  classical
  -- The event of one value `r` of the view in rounds.
  have hfix : ∀ r, expect π (fun p => {p | R p = r}.indicator (fun _ => 1) p *
      (Ψ r).elim 0 fun v => (G v).toOuterMeasure
        {o | ∃ K ∈ o, ∃ j, closed v j ∧ (⟨ℓ, key (row p j)⟩ : spec.Query) ∈ K.keys}) ≤
      q * ∑ j ∈ Cl, δ j * π.toOuterMeasure {p | R p = r} := by
    intro r
    by_cases hr : ∃ p₀, R p₀ = r
    swap
    · refine le_of_eq_of_le (expect_eq_zero fun p _ => ?_) zero_le
      have : p ∉ {p | R p = r} := fun h => hr ⟨p, h⟩
      simp [this]
    obtain ⟨p₀, rfl⟩ := hr
    cases hv : Ψ (R p₀) with
    | none => simp
    | some v =>
      simp only [Option.elim_some]
      -- Exchange the draw of the cache and the draw of the pads.
      have hswap := expect_indicator_mul_toOuterMeasure π (G v) {p | R p = R p₀}
        fun p => {o | ∃ K ∈ o, ∃ j, closed v j ∧ (⟨ℓ, key (row p j)⟩ : spec.Query) ∈ K.keys}
      rw [hswap]
      refine (expect_mono fun o ho => ?_).trans_eq (expect_const _ _)
      cases o with
      | none => simp
      | some K =>
        have hK := hcount p₀ v hv K ho
        have hsub : {p | R p = R p₀ ∧ ∃ K' ∈ some K, ∃ j, closed v j ∧
            (⟨ℓ, key (row p j)⟩ : spec.Query) ∈ K'.keys} ⊆
            ⋃ j ∈ Cl, {p | R p = R p₀ ∧ ∃ t, (⟨ℓ, t⟩ : spec.Query) ∈ K.keys ∧
              key (row p j) = t} := by
          rintro p ⟨hp, K', hK', j, hj, hmem⟩
          obtain rfl := Option.some.inj hK'
          simp only [Set.mem_iUnion]
          exact ⟨j, hcl p₀ v j hv hj, hp, _, hmem, rfl⟩
        refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have : Nonempty Row := ⟨row p₀ j⟩
        refine (log_hit_event_le π ℓ (fun p => R p = R p₀) (fun p t => key (row p j) = t) (δ j)
          (fun t => ?_) K).trans ?_
        · have hs : {p | R p = R p₀ ∧ key (row p j) = t} ⊆
              {p | R p = R p₀ ∧ row p j = Function.invFun key t} := fun p hp =>
            ⟨hp.1, (Function.leftInverse_invFun hkey (row p j)).symm.trans (congrArg _ hp.2)⟩
          exact (measure_mono hs).trans (hfib j hj (R p₀) _)
        · exact mul_le_mul' (by exact_mod_cast hK) le_rfl
  calc expect π (fun p => (Ψ (R p)).elim 0 fun v => (G v).toOuterMeasure
        {o | ∃ K ∈ o, ∃ j, closed v j ∧ (⟨ℓ, key (row p j)⟩ : spec.Query) ∈ K.keys})
      = ∑' r, expect π (fun p => {p | R p = r}.indicator (fun _ => 1) p *
          (Ψ r).elim 0 fun v => (G v).toOuterMeasure
            {o | ∃ K ∈ o, ∃ j, closed v j ∧ (⟨ℓ, key (row p j)⟩ : spec.Query) ∈ K.keys}) :=
        expect_eq_tsum_fibre π R fun r p => (Ψ r).elim 0 fun v => (G v).toOuterMeasure
          {o | ∃ K ∈ o, ∃ j, closed v j ∧ (⟨ℓ, key (row p j)⟩ : spec.Query) ∈ K.keys}
    _ ≤ ∑' r, q * ∑ j ∈ Cl, δ j * π.toOuterMeasure {p | R p = r} := ENNReal.tsum_le_tsum hfix
    _ = q * ∑ j ∈ Cl, δ j := by
        simp only [← Finset.sum_mul]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, tsum_toOuterMeasure_fibre, mul_one]

end Guess

/-! ## `PlainColumnGuess` from the view in rounds -/

section Row

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ : ι}
  {Salt Row V Tr₁ Tr₂ R₁ R₂ Out : Type} {m₁ m₂ : ℕ}
  {F : FSFormat₃ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂} {Ω : Type}
  [DecidableEq ι] [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]

/-- **`PlainColumnGuess` from a view in rounds.** The draw of an attempt is written as a draw `θ`
that the pads do not see, then pads `p` of law `π`, then the state and the tapes `X θ p`
(`hlaw`). What `forgetView good` keeps of the view of the attempt is a function `Ψ θ` of a
view in rounds `R θ p` (`hfac`). A column that a passing view leaves closed is in a set `Cl θ` that
the pads do not choose (`hcl`), and for such a column the fibre bound `δ θ j` holds relative to
each value of the view in rounds (`hfib`). The leaf input `leaf₀` is injective. Then a cache law
that reads the view, with at most `qK ℓ` leaf entries, finds a closed plain column with probability
at most `qK ℓ · E_θ [Σ_{j ∈ Cl θ} δ θ j]`. The hashed prover's view at a key has this form
(`PlainColumnWork.lean`); this lemma is the generic step to the input of the forget step. -/
theorem plainColumnGuess_of_view (leaf₀ : Row → spec.domain ℓ) (hleaf : Function.Injective leaf₀)
    (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (good : V → Bool) (μ : PMF Ω)
    (qK : ι → ℕ) {Θ Pd Rv : Type*} (θlaw : PMF Θ) (π : PMF Pd)
    (X : Θ → Pd → Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃) (R : Θ → Pd → Rv)
    (Ψ : Θ → Rv → Option V) (Cl : Θ → Finset (Fin m₁)) (δ : Θ → Fin m₁ → ℝ≥0∞)
    (hlaw : ∀ f : Ω × Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃ → ℝ≥0∞,
      expect (openDraw S μ) f = expect θlaw fun θ => expect π fun p => f (X θ p))
    (hfac : ∀ θ p, forgetView good (openViewOf P S (X θ p).1 (X θ p).2) = Ψ θ (R θ p))
    (hcl : ∀ θ p j, good (openViewOf P S (X θ p).1 (X θ p).2) = true →
      j ∉ plainOpened F (openViewOf P S (X θ p).1 (X θ p).2) → j ∈ Cl θ)
    (hfib : ∀ θ, ∀ j ∈ Cl θ, ∀ r y,
      π.toOuterMeasure {p | R θ p = r ∧ P.rows₁ (X θ p).1 j = y} ≤
        δ θ j * π.toOuterMeasure {p | R θ p = r}) :
    PlainColumnGuess leaf₀ P S good μ qK
      (qK ℓ * expect θlaw fun θ => ∑ j ∈ Cl θ, δ θ j) := by
  intro G hG
  rw [hlaw, ← expect_const_mul]
  refine expect_mono fun θ _ => ?_
  -- A passing view of the attempt at `X θ p` is `Ψ θ (R θ p)`.
  have hsome : ∀ p v, Ψ θ (R θ p) = some v →
      good (openViewOf P S (X θ p).1 (X θ p).2) = true ∧
        openViewOf P S (X θ p).1 (X θ p).2 = v := by
    intro p v hv
    rw [← hfac, forgetView] at hv
    split_ifs at hv with hg
    exact ⟨hg, Option.some.inj hv⟩
  refine le_of_eq_of_le (expect_congr fun p _ => ?_) (guess_of_view_le π (R θ) (Ψ θ)
    (fun p => P.rows₁ (X θ p).1) leaf₀ hleaf G (fun v j => j ∉ plainOpened F v) (Cl θ) (qK ℓ)
    (δ θ) (fun p v hv K hK => ?_) (fun p v j hv hj => ?_) (hfib θ))
  · rw [← hfac, forgetView]
    split_ifs with hg <;> rfl
  · obtain ⟨hg, rfl⟩ := hsome p v hv
    exact hG _ _ K hg hK ℓ
  · obtain ⟨hg, rfl⟩ := hsome p v hv
    exact hcl θ p j hg hj

end Row

end PQZcash.Hinoki.ZK
