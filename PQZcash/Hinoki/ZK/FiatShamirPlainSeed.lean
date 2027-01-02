module

public import PQZcash.Hinoki.ZK.FiatShamirPlain
public import PQZcash.Hinoki.ZK.ShadowFree

@[expose] public section

/-!
# Derived salts and reachable runs when the first tree has no salts

`fsPlainRealGame` draws the salts of the second tree uniformly in each attempt. Hinoki derives
them from a secret seed through a stream, one seed for the tree of level 1 only, since the tree of
level 0 has no salts. This file has the game with derived salts and its distance to the game with
uniform salts, as `SaltSeedOpen.lean` has them for two salted trees.

It also moves the honest view of an attempt between two states with the same runs: what is kept
of the view (`forgetView`) is the same (`openView_forget_congr`). The hashed prover of the
Recovery circuit has uniform shadow blocks in its state that no reachable run reads; the
simulator of its interactive run is stated with them, and the game of the Rust has none.

## Results

* `fsPlainSeededGame`, `fsPlainSeededGame_error_bound`: the game with derived salts is within
  the bound of `seed_salts_error_bound` of `fsPlainRealGame`.
* `openView_forget_congr`, `openView_forget_shadow_free`: the kept honest view is the same for
  two states with the same runs, and without the shadow blocks.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

/-! ## Cuts of tapes -/

/-- Two stop rules that agree on blocks with no stopped proper prefix cut a tape at the same
place. States with the same runs therefore cut each stage's tape alike
(`openViewOf_forget_congr`). -/
theorem cutTape_congr_unstopped {B : Type} {d d' : List B → Bool}
    (h : ∀ bs, Unstopped d bs → d bs = d' bs) (l : List B) : cutTape d l = cutTape d' l := by
  have hp := List.prefix_iff_eq_take.mp (cutTape_prefix d l)
  have hle : (cutTape d l).length ≤ l.length := cutTape_length_le d l
  have hun : ∀ i ≤ (cutTape d l).length, Unstopped d (l.take i) := by
    intro i hi k hk
    rw [List.length_take] at hk
    rw [List.take_take, Nat.min_eq_left (by omega)]
    exact cutTape_running d l (by omega)
  refine hp.trans (cutTape_eq_take d' l hle (fun i hi => ?_) ?_).symm
  · rw [← h _ (hun i hi.le)]
    exact cutTape_running d l hi
  · rcases cutTape_eq_or d l with e | e
    · right
      rw [e]
    · left
      rw [← hp, ← h _ (hp ▸ hun _ le_rfl), e]

/-- The blocks that a chain consumes from a tape of `N` blocks end it: no proper prefix is a
stop, and they are a stop or all `N` blocks. This is the end condition under which `SameRuns`
compares the two states (`openViewOf_forget_congr`). -/
theorem cutTape_end {B : Type} (d : List B → Bool) {N : ℕ} (b : Fin N → B) :
    Unstopped d (cutTape d (List.ofFn b)) ∧
      (d (cutTape d (List.ofFn b)) = true ∨ (cutTape d (List.ofFn b)).length = N) := by
  refine ⟨fun i hi => running_cutTape d _ i hi, ?_⟩
  rcases cutTape_eq_or d (List.ofFn b) with e | e
  · right
    rw [e, List.length_ofFn]
  · exact Or.inl e

/-! ## The kept honest view on states with the same runs -/

section View

variable {ι : Type*} {spec : OracleSpec ι} {τ ℓ : ι}
  {Salt Row V Tr₁ Tr₂ R₁ R₂ Out : Type} {m₁ m₂ : ℕ}
  {F : FSFormat₃ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂} {Ω : Type}
  {P : FSProver₃ F Ω} {S : OpenRules Ω (spec.range τ)} {good : V → Bool}

/-- **Two states with the same runs keep the same view of an attempt.** If a passing view
continues past both commitments (`hgood`), then on every three tapes the views of the two
states pass `good` together and are equal when they pass. -/
theorem openViewOf_forget_congr
    (hgood : ∀ ω b₁ b₂ b₃, good (P.view ω b₁ b₂ b₃) = true →
      S.go₁ ω b₁ = true ∧ S.go₂ ω b₁ b₂ = true)
    {ω ω' : Ω} (h : SameRuns P S P S good ω ω') (b : Tapes₃ (spec.range τ) S.N₁ S.N₂ S.N₃) :
    forgetView good (openViewOf P S ω b) = forgetView good (openViewOf P S ω' b) := by
  have e₁ : S.cut₁ ω b = S.cut₁ ω' b := cutTape_congr_unstopped h.stop₁ _
  have E₁ : S.End₁ ω (S.cut₁ ω b) := cutTape_end (S.stop₁ ω) b.1
  have hnot : ∀ ω₀, (S.go₁ ω₀ (S.cut₁ ω₀ b) = false ∨
      S.go₂ ω₀ (S.cut₁ ω₀ b) (S.cut₂ ω₀ b) = false) →
      forgetView good (openViewOf P S ω₀ b) = none := by
    intro ω₀ hg
    have : good (openViewOf P S ω₀ b) = false := by
      by_contra hc
      obtain ⟨g₁, g₂⟩ := hgood _ _ _ _ (Bool.not_eq_false _ ▸ hc)
      rcases hg with hg | hg
      · exact absurd g₁ (by simp [hg])
      · exact absurd g₂ (by simp [hg])
    simp [forgetView, this]
  by_cases hg₁ : S.go₁ ω (S.cut₁ ω b) = true
  swap
  · have hg₁' : S.go₁ ω' (S.cut₁ ω' b) = false := by
      rw [← e₁, ← h.go₁ _ E₁]
      simpa using hg₁
    rw [hnot ω (Or.inl (by simpa using hg₁)), hnot ω' (Or.inl hg₁')]
  have R₁ : S.Reach₁ ω (S.cut₁ ω b) := ⟨E₁, hg₁⟩
  have e₂ : S.cut₂ ω b = S.cut₂ ω' b := by
    unfold OpenRules.cut₂
    rw [← e₁]
    exact cutTape_congr_unstopped (h.stop₂ _ R₁) _
  have E₂ : S.End₂ ω (S.cut₁ ω b) (S.cut₂ ω b) := cutTape_end (S.stop₂ ω (S.cut₁ ω b)) b.2.1
  by_cases hg₂ : S.go₂ ω (S.cut₁ ω b) (S.cut₂ ω b) = true
  swap
  · have hg₂' : S.go₂ ω' (S.cut₁ ω' b) (S.cut₂ ω' b) = false := by
      rw [← e₁, ← e₂, ← h.go₂ _ _ R₁ E₂]
      simpa using hg₂
    rw [hnot ω (Or.inr (by simpa using hg₂)), hnot ω' (Or.inr hg₂')]
  have R₂ : S.Reach₂ ω (S.cut₁ ω b) (S.cut₂ ω b) := ⟨R₁, E₂, hg₂⟩
  have e₃ : S.cut₃ ω b = S.cut₃ ω' b := by
    unfold OpenRules.cut₃
    rw [← e₁, ← e₂]
    exact cutTape_congr_unstopped (h.stop₃ _ _ R₂) _
  have E₃ : S.End₃ ω (S.cut₁ ω b) (S.cut₂ ω b) (S.cut₃ ω b) :=
    cutTape_end (S.stop₃ ω (S.cut₁ ω b) (S.cut₂ ω b)) b.2.2
  obtain ⟨hv₁, hv₂⟩ := h.view _ _ _ R₂ E₃
  unfold openViewOf forgetView
  rw [← e₁, ← e₂, ← e₃, ← hv₁]
  split_ifs with hg
  · rw [hv₂ hg]
  · rfl

/-- **The kept honest view reads the state through its runs only.** If every state `ω` has the
same runs as `π ω`, the views of an attempt kept by `forgetView` have the same law under `μ`
and under its image by `π`. -/
theorem openView_forget_congr [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
    [∀ i, Nonempty (spec.range i)]
    (hgood : ∀ ω b₁ b₂ b₃, good (P.view ω b₁ b₂ b₃) = true →
      S.go₁ ω b₁ = true ∧ S.go₂ ω b₁ b₂ = true)
    (π : Ω → Ω) (h : ∀ ω, SameRuns P S P S good ω (π ω)) (μ : PMF Ω) :
    (openView P S μ).map (forgetView good) = (openView P S (μ.map π)).map (forgetView good) := by
  unfold openView openDraw
  simp only [PMF.map_comp, PMF.map_bind, PMF.bind_map, Function.comp_def]
  refine congrArg μ.bind (funext fun ω => ?_)
  refine congrArg (PMF.map · _) (funext fun b => ?_)
  exact openViewOf_forget_congr hgood (h ω) b

/-- **The kept honest view does not read shadow blocks that no reachable run reads.** A state
drawn with uniform shadows and the state with constant shadows have the same kept view. -/
theorem openView_forget_shadow_free [Fintype Salt] [Nonempty Salt]
    [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]
    {Ω₀ A : Type} [Fintype A] [Nonempty A] {n₂ n₃ : ℕ}
    {P : FSProver₃ F ((Ω₀ × A) × (Fin n₂ → Block) × (Fin n₃ → Block))}
    {S : OpenRules ((Ω₀ × A) × (Fin n₂ → Block) × (Fin n₃ → Block)) (spec.range τ)}
    (hgood : ∀ ω b₁ b₂ b₃, good (P.view ω b₁ b₂ b₃) = true →
      S.go₁ ω b₁ = true ∧ S.go₂ ω b₁ b₂ = true)
    (a₀ : A) (s₂ : Fin n₂ → Block) (s₃ : Fin n₃ → Block)
    (h : ∀ ω a t₂ t₃, SameRuns P S P S good ((ω, a), t₂, t₃) ((ω, a₀), s₂, s₃)) (μ : PMF Ω₀) :
    (openView P S (loopState (prodLaw μ (uniform A)) n₂ n₃)).map (forgetView good) =
      (openView P S (μ.map fun ω => ((ω, a₀), s₂, s₃))).map (forgetView good) := by
  rw [openView_forget_congr hgood (fun ω => ((ω.1.1, a₀), s₂, s₃))
    (fun ω => h ω.1.1 ω.1.2 ω.2.1 ω.2.2), loopState_map_const μ fun ω => ((ω, a₀), s₂, s₃)]

end View

/-! ## Derived salts -/

section Seed

variable {ι : Type*} {spec : OracleSpec ι} {τ ℓ κ : ι}
  {Salt Row V Tr₁ Tr₂ R₁ R₂ Out : Type} {m₁ m₂ : ℕ}
  {F : FSFormat₃ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂} {Ω Sd Aux β : Type}
  [Fintype Salt] [Nonempty Salt] [Fintype Sd] [Nonempty Sd] [DecidableEq ι]
  [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

/-- **The real game with derived salts when the first tree has no salts.** As
`fsPlainRealGame`, but each attempt draws a seed, asks the stream oracle `κ` for `nb` blocks,
and takes the salts of the second tree as `expand` of the blocks. The columns of the first tree
are hashed with `leaf₀` and have no salt. The seed is not published. -/
noncomputable def fsPlainSeededGame (leaf₀ : Row → spec.domain ℓ)
    (kin : Sd → ℕ → spec.domain κ) (nb : ℕ) (expand : List (spec.range κ) → Fin (0 + m₂) → Salt)
    (P : FSProver₃ F Ω) (S : OpenRules Ω (spec.range τ)) (c : ℕ) (μ : PMF Ω) (good : V → Bool)
    (pre : MultiOracleComp spec Aux) (post : Option Out → Aux → MultiOracleComp spec β) :
    PMF (Option β) :=
  seededGame kin nb expand
    (fun ω => honestTry₃ F.enc Fin.elim0 (plainChoose₁ leaf₀ P S ω) (plainChoose₂ P S ω)
      (plainChoose₃ P S good ω))
    Option.isSome c μ pre fun o aux => post (o.join.map (plainOutput F)) aux

variable {kin : Sd → ℕ → spec.domain κ} {nb : ℕ}
  {expand : List (spec.range κ) → Fin (0 + m₂) → Salt} {δ δ₂ : ℝ≥0∞}

/-- **Derived salts in the real game whose first tree has no salts.** The game with derived
salts and `fsPlainRealGame` with uniform salts are within the bound of
`seed_salts_error_bound`. The stream oracle `κ` is neither the transcript oracle nor the leaf
oracle, and the trees do not ask it. -/
theorem fsPlainSeededGame_error_bound (leaf₀ : Row → spec.domain ℓ) (P : FSProver₃ F Ω)
    (S : OpenRules Ω (spec.range τ)) (c : ℕ) (μ : PMF Ω) (good : V → Bool)
    (hinj : (uniform Sd).toOuterMeasure {s | ¬ Function.Injective (kin s)} ≤ δ₂)
    (hδ : ∀ t, (uniform Sd).toOuterMeasure {s | ∃ i, kin s i = t} ≤ δ)
    (hexp : (uniform (Fin nb → spec.range κ)).map (fun t => expand (List.ofFn t)) =
      uniform (Fin (0 + m₂) → Salt))
    (hκτ : κ ≠ τ) (hκℓ : κ ≠ ℓ) {qT₁ qT₂ : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hTκ₁ : qT₁ κ = 0)
    (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂) (hTκ₂ : qT₂ κ = 0) {q₁ q₃ : ι → ℕ}
    {pre : MultiOracleComp spec Aux} {post : Option Out → Aux → MultiOracleComp spec β}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃) :
    EventClose (fsPlainSeededGame leaf₀ kin nb expand P S c μ good pre post)
      (fsPlainRealGame leaf₀ P S c μ good pre post)
      (c * (((q₁ κ + (c - 1) * nb : ℕ) : ℝ≥0∞) * δ + δ₂) +
        (c * (((q₁ κ + (c - 1) * nb : ℕ) : ℝ≥0∞) * δ + δ₂) + 0 +
          c * (((q₁ κ + q₃ κ : ℕ) : ℝ≥0∞) * δ))) := by
  have hreal : fsPlainRealGame leaf₀ P S c μ good pre post =
      uniformSaltGame (fun ω => honestTry₃ F.enc Fin.elim0 (plainChoose₁ leaf₀ P S ω)
        (plainChoose₂ P S ω) (plainChoose₃ P S good ω)) Option.isSome c μ pre
        fun o aux => post (o.join.map (plainOutput F)) aux :=
    honestLoop₃_twoPhase_eq_uniformSaltGame F.enc c μ (fun _ => Fin.elim0) _ _ _ pre
      fun o aux => post (o.map (plainOutput F)) aux
  rw [hreal]
  exact seed_salts_error_bound hinj hδ hexp
    (fun ω Sl => honestTry₃_queryBound F.enc
      (fun d => plainChoose₁_queryBound leaf₀ P S ω hT₁ d)
      (fun d a => plainChoose₂_queryBound P S ω hT₂ d a)
      (fun σ a => plainChoose₃_queryBound P S good ω σ a) Fin.elim0 Sl)
    (by simp [Function.update_of_ne hκℓ, Function.update_of_ne hκτ, hTκ₁, hTκ₂])
    hpre fun o aux => hpost _ aux

end Seed

end PQZcash.Hinoki.ZK
