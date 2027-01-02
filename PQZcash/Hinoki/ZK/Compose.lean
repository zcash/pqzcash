module

public import Mathlib.Algebra.Field.ZMod
public import PQZcash.Hinoki.ZK.Ideal
public import PQZcash.Hinoki.ZK.Mask
public import PQZcash.Hinoki.ZK.Trace
public import PQZcash.Hinoki.ZK.Xor

@[expose] public section

/-!
# Chaining stages of different kinds

The stage files `Mask`, `Triple`, `Xor` and `Trace` each prove `StageHVZK` for one kind of message.
They differ in the states they read, in the data of an abort, and in their coins. This file gives
the forms that `Schedule.lean` runs one after another as a single stage on two tapes.

## The parts

1. **Aborts.** `mapAbort` changes the abort data of a stage. It commutes with laws and views and
   keeps `StageHVZK`.
2. **Coins.** `Triple`, `Xor` and `Trace` get a `coinStage`, a function of the prover's draws and
   the verifier's coins. `coinStage_law` says that its law is the existing `stage`.
   `coinStage_hvzk_capstone` is its `StageHVZK`. `Mask.coinStage` exists already.

`Schedule.lean` takes `mapAbort` and the coin forms from this file and composes with `CoinStage` and
`StageHVZK` directly.

## The common states

For a long schedule one fixed type for each state is simplest:

* **Public: `Log Ev R`.** It holds the list of all messages and challenges in order, and a record
  `R` of public values that later stages read, for example the current claim. A list has one type
  for a schedule of any length, so rounds can be iterated. A nested product would grow with each
  message. The record spares later stages from searching the list.
* **Private.** Any type that holds the witness and has a slot for each mask. A stage writes its own
  slots.

## Invariants

An invariant relates the public and the private state, and does not mention the tapes. A statement
about the tape of one run, such as "the private state records the masks of the tape", follows from
the equations `coinStage_done` and `CoinStage.compTapes_done`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle

/-! ## Changing the abort data -/

section MapAbort

variable {α β E E' E'' P P' P'' S S' S'' C C₁ C₂ : Type*}

/-- Apply a function to the data of an abort. A completed value is unchanged. -/
def Result.mapAbort (f : E → E') : Result E α → Result E' α
  | .done a => .done a
  | .abort e => .abort (f e)

/-- `mapAbort` keeps a completed value. -/
@[simp] theorem Result.mapAbort_done (f : E → E') (a : α) :
    (Result.done a : Result E α).mapAbort f = .done a := rfl

/-- `mapAbort` applies the function to the abort data. -/
@[simp] theorem Result.mapAbort_abort (f : E → E') (e : E) :
    (Result.abort e : Result E α).mapAbort f = .abort (f e) := rfl

/-- The maps on values and on aborts commute. -/
theorem Result.map_mapAbort (f : E → E') (g : α → β) (r : Result E α) :
    (r.mapAbort f).map g = (r.map g).mapAbort f := by
  cases r <;> rfl

/-- A result completes with `a` after `mapAbort` exactly when it did before. -/
@[simp] theorem Result.mapAbort_eq_done {f : E → E'} {r : Result E α} {a : α} :
    r.mapAbort f = .done a ↔ r = .done a := by
  cases r <;> simp

/-- A real stage with its abort data mapped by `f`. -/
noncomputable def Stage.mapAbort (f : E → E') (st : Stage P S E P' S') : Stage P S E' P' S' :=
  fun p s => (st p s).map (Result.mapAbort f)

/-- The law of a simulated stage with its abort data mapped by `f`. -/
noncomputable def SimLaw.mapAbort (f : E → E') (sim : SimLaw P E P') : SimLaw P E' P' :=
  fun p => (sim p).map (Result.mapAbort f)

/-- A simulated stage on coins with its abort data mapped by `f`. -/
def SimStage.mapAbort (f : E → E') (sim : SimStage P C E P') : SimStage P C E' P' :=
  fun p c => (sim p c).mapAbort f

/-- A real stage on coins with its abort data mapped by `f`. -/
def CoinStage.mapAbort (f : E → E') (st : CoinStage P S C E P' S') : CoinStage P S C E' P' S' :=
  fun p s c => (st p s c).mapAbort f

/-- The law of a simulated stage commutes with `mapAbort`. -/
theorem SimStage.law_mapAbort (f : E → E') (sim : SimStage P C E P') (μ : PMF C) :
    (sim.mapAbort f).law μ = (sim.law μ).mapAbort f :=
  funext fun _ => (PMF.map_comp _ _ _).symm

/-- The law of a real stage on coins commutes with `mapAbort`. -/
theorem CoinStage.law_mapAbort (f : E → E') (st : CoinStage P S C E P' S') (μ : PMF C) :
    (st.mapAbort f).law μ = (st.law μ).mapAbort f :=
  funext fun _ => funext fun _ => (PMF.map_comp _ _ _).symm

/-- The view of a stage commutes with `mapAbort`. -/
theorem Stage.view_mapAbort (f : E → E') (st : Stage P S E P' S') (p : P) (s : S) :
    (st.mapAbort f).view p s = (st.view p s).map (Result.mapAbort f) := by
  simp only [Stage.view, Stage.mapAbort, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun r => Result.map_mapAbort f _ r)

/-- **A simulated stage stays simulated when its abort data are mapped.** Any function `f` is
allowed. A function that is not injective hides part of the view, so the function should keep
everything that is public. -/
theorem StageHVZK.mapAbort (f : E → E') {Inv : P → S → Prop} {Inv' : P' → S' → Prop}
    {st : Stage P S E P' S'} {sim : SimLaw P E P'} (h : StageHVZK Inv st sim Inv') :
    StageHVZK Inv (st.mapAbort f) (sim.mapAbort f) Inv' where
  view_eq p s hp := by rw [Stage.view_mapAbort, h.view_eq p s hp, SimLaw.mapAbort]
  inv p s hp p' s' hmem := by
    rw [Stage.mapAbort, PMF.mem_support_map_iff] at hmem
    obtain ⟨r, hr, hdone⟩ := hmem
    rw [Result.mapAbort_eq_done] at hdone
    exact h.inv p s hp p' s' (hdone ▸ hr)

end MapAbort

/-! ## Running a stage inside larger states -/

section Lift

variable {P P' S S' E C Q Q' T T' X : Type*}

/-- **The outgoing invariant, checked on coins.** The equation of views does not depend on the
outgoing invariant. So any `Inv'` may replace it that holds after every completed run on possible
coins. The hypothesis sees the coins, and with them the verifier's challenge. -/
theorem StageHVZK.of_done {Inv : P → S → Prop} {Inv₀ Inv' : P' → S' → Prop}
    {st : CoinStage P S C E P' S'} {μ : PMF C} {sim : SimLaw P E P'}
    (h : StageHVZK Inv (st.law μ) sim Inv₀)
    (hstep : ∀ p s, Inv p s → ∀ c ∈ μ.support, ∀ p' s', st p s c = .done (p', s') → Inv' p' s') :
    StageHVZK Inv (st.law μ) sim Inv' where
  view_eq := h.view_eq
  inv p s hp p' s' hmem := by
    rw [CoinStage.law, PMF.mem_support_map_iff] at hmem
    obtain ⟨c, hc, hdone⟩ := hmem
    exact hstep p s hp c hc p' s' hdone

/-- A completed run of two stages on tapes is a completed run of the first, on the first part of
each tape, and then one of the second, on the second part. -/
theorem CoinStage.compTapes_done {P'' S'' C₁ C₂ D₁ D₂ : Type*}
    {f₁ : CoinStage P S (C₁ × D₁) E P' S'} {f₂ : CoinStage P' S' (C₂ × D₂) E P'' S''} {p : P}
    {s : S} {c : (C₁ × C₂) × (D₁ × D₂)} {p'' : P''} {s'' : S''}
    (h : f₁.compTapes f₂ p s c = .done (p'', s'')) :
    ∃ p' s', f₁ p s (c.1.1, c.2.1) = .done (p', s') ∧
      f₂ p' s' (c.1.2, c.2.2) = .done (p'', s'') := by
  rw [CoinStage.compTapes] at h
  cases h₁ : f₁ p s (c.1.1, c.2.1) with
  | abort e => rw [h₁] at h; exact absurd h (by simp)
  | done y => rw [h₁] at h; exact ⟨y.1, y.2, rfl, h⟩

end Lift

/-! ## The stages on explicit coins

Each `coinStage` reads a pair: the prover's fresh draws and the verifier's coins. The
`coinStage_done` lemmas describe a completed run on given coins. The step hypothesis of each
`coinStage_hvzk_capstone` holds the equation for the verifier's challenge, so an invariant may use
what the verifier's rule says about it. -/

section CoinForms

variable {E V σ σ' : Type*}

namespace Mask

variable {G U R P P' : Type*} [AddCommGroup G] [AddCommGroup U]

/-- A completed masked message on the pad `c.1` and the verifier's tape `c.2`. -/
theorem coinStage_done {challenge : P → G → V → Result E R} {φ : U →+ G} {clear : P → σ → G}
    {step : P → G → R → P'} {next : σ → U → R → σ'} {p : P} {s : σ} {c : U × V} {p' : P'} {s' : σ'}
    (h : coinStage challenge φ clear step next p s c = .done (p', s')) :
    ∃ r, challenge p (announce φ clear p s c.1) c.2 = .done r ∧
      p' = step p (announce φ clear p s c.1) r ∧ s' = next s c.1 r := by
  simp only [coinStage, finish] at h
  split at h
  · rename_i r hr
    simp only [Result.done.injEq, Prod.mk.injEq] at h
    exact ⟨r, hr, h.1.symm, h.2.symm⟩
  · cases h

/-- **A masked message on coins is simulated.** The form of `mask_stage_hvzk_capstone` for
`coinStage`. -/
theorem coinStage_hvzk_capstone [Fintype G] [Fintype U] (vcoins : PMF V)
    (challenge : P → G → V → Result E R) (φ : U →+ G) (hφ : Function.Surjective φ)
    (clear : P → σ → G) (step : P → G → R → P') (next : σ → U → R → σ') {Inv : P → σ → Prop}
    {Inv' : P' → σ' → Prop}
    (hstep : ∀ p s, Inv p s → ∀ u v r, challenge p (announce φ clear p s u) v = .done r →
      Inv' (step p (announce φ clear p s u) r) (next s u r)) :
    StageHVZK Inv ((coinStage challenge φ clear step next).law (prodLaw (uniform U) vcoins))
      ((simStage challenge step).law (prodLaw (uniform G) vcoins)) Inv' := by
  refine StageHVZK.of_done (Inv₀ := fun _ _ => True) ?_ fun p s hp c _ p' s' hdone => ?_
  · rw [coinStage_law]
    exact mask_stage_hvzk_capstone vcoins challenge φ hφ clear step next fun _ _ _ _ _ => trivial
  · obtain ⟨r, hr, rfl, rfl⟩ := coinStage_done hdone
    exact hstep p s hp c.1 c.2 r hr

end Mask

namespace Triple

variable {K Pref : Type*} [Field K]

section Sacrifice

variable [DecidableEq K]

/-- The real sacrificed multiplication on explicit coins: the four factors and the verifier's
tape. -/
def coinStage (challenge : Pref → K × K → V → K) (extend : Pref → K × K → K → K × K → Pref)
    (l r : σ → K) (next : σ → Factors K → K → σ') :
    CoinStage Pref σ (Factors K × V) (Abort Pref K) Pref σ' :=
  fun pre s c => finish extend next pre s
    (reply (announce l r s c.1) (challenge pre (announce l r s c.1) c.2)
      (respond (challenge pre (announce l r s c.1) c.2) c.1), c.1)

/-- On uniform factors and an independent tape, `coinStage` has the law of `stage`. -/
theorem coinStage_law [Fintype K] (vcoins : PMF V) (challenge : Pref → K × K → V → K)
    (extend : Pref → K × K → K → K × K → Pref) (l r : σ → K) (next : σ → Factors K → K → σ') :
    (coinStage challenge extend l r next).law (prodLaw (uniform (Factors K)) vcoins) =
      stage (publicCoin vcoins challenge) extend l r next := by
  funext pre s
  simp only [CoinStage.law, stage, real, publicCoin, prodLaw_map, PMF.map_bind, PMF.map_comp]
  rfl

/-- A completed multiplication on the factors `c.1` and the verifier's tape `c.2`. The challenge is
not zero. -/
theorem coinStage_done {challenge : Pref → K × K → V → K}
    {extend : Pref → K × K → K → K × K → Pref} {l r : σ → K} {next : σ → Factors K → K → σ'}
    {pre : Pref} {s : σ} {c : Factors K × V} {pre' : Pref} {s' : σ'}
    (h : coinStage challenge extend l r next pre s c = .done (pre', s')) :
    ∃ τ, challenge pre (announce l r s c.1) c.2 = τ ∧ τ ≠ 0 ∧
      pre' = extend pre (announce l r s c.1) τ (respond τ c.1) ∧ s' = next s c.1 τ := by
  refine ⟨_, rfl, ?_⟩
  by_cases hτ : challenge pre (announce l r s c.1) c.2 = 0
  · simp [coinStage, finish, reply, hτ] at h
  · simp only [coinStage, finish, reply, hτ, ↓reduceIte, Result.done.injEq, Prod.mk.injEq] at h
    exact ⟨hτ, h.1.symm, h.2.symm⟩

/-- **The sacrificed multiplication on coins is simulated.** The form of
`triple_stage_hvzk_capstone` for `coinStage`. -/
theorem coinStage_hvzk_capstone [Fintype K] (vcoins : PMF V) (challenge : Pref → K × K → V → K)
    (extend : Pref → K × K → K → K × K → Pref) (l r : σ → K) (next : σ → Factors K → K → σ')
    {Inv : Pref → σ → Prop} {Inv' : Pref → σ' → Prop}
    (hstep : ∀ pre s, Inv pre s → ∀ w v τ, challenge pre (announce l r s w) v = τ → τ ≠ 0 →
      Inv' (extend pre (announce l r s w) τ (respond τ w)) (next s w τ)) :
    StageHVZK Inv
      ((coinStage challenge extend l r next).law (prodLaw (uniform (Factors K)) vcoins))
      ((simStage challenge extend).law (coins vcoins)) Inv' := by
  refine StageHVZK.of_done (Inv₀ := fun _ _ => True) ?_ fun p s hp c _ p' s' hdone => ?_
  · rw [coinStage_law]
    exact triple_stage_hvzk_capstone vcoins challenge extend l r next fun _ _ _ _ _ _ => trivial
  · obtain ⟨τ, hτ, hne, rfl, rfl⟩ := coinStage_done hdone
    exact hstep p s hp c.1 c.2 τ hτ hne

end Sacrifice

end Triple

namespace Xor

variable {ι : Type*} {w : ι → ℕ} {P S C P' S' : Type*}

variable (w) in
/-- The real XOR stage on explicit coins: the pads and the verifier's tape. -/
def coinStage (challenge : P → Words w → C → Result E V) (extend : P → Words w → V → P')
    (clear : S → ι → ℕ) (next : S → Words w → V → S') :
    CoinStage P S (Words w × C) (Abort P w E) P' S' :=
  fun p s c => finish extend next p s (maskAll (encode w (clear s)) c.1) c.1
    (challenge p (maskAll (encode w (clear s)) c.1) c.2)

/-- A completed XOR stage on the pads `c.1` and the verifier's tape `c.2`. -/
theorem coinStage_done {challenge : P → Words w → C → Result E V} {extend : P → Words w → V → P'}
    {clear : S → ι → ℕ} {next : S → Words w → V → S'} {p : P} {s : S} {c : Words w × C} {p' : P'}
    {s' : S'} (h : coinStage w challenge extend clear next p s c = .done (p', s')) :
    ∃ r, challenge p (maskAll (encode w (clear s)) c.1) c.2 = .done r ∧
      p' = extend p (maskAll (encode w (clear s)) c.1) r ∧ s' = next s c.1 r := by
  rw [coinStage] at h
  cases hr : challenge p (maskAll (encode w (clear s)) c.1) c.2 with
  | abort e => rw [hr] at h; cases h
  | done r =>
    rw [hr] at h
    simp only [finish, Result.done.injEq, Prod.mk.injEq] at h
    exact ⟨r, rfl, h.1.symm, h.2.symm⟩

variable [Fintype ι] [DecidableEq ι]

/-- On uniform pads and an independent tape, `coinStage` has the law of `stage`. -/
theorem coinStage_law (vcoins : PMF C) (challenge : P → Words w → C → Result E V)
    (extend : P → Words w → V → P') (clear : S → ι → ℕ) (next : S → Words w → V → S') :
    (coinStage w challenge extend clear next).law (prodLaw (uniform (Words w)) vcoins) =
      stage w clear (publicCoin vcoins challenge) extend next := by
  funext p s
  simp only [CoinStage.law, stage, publicCoin, prodLaw_map, PMF.map_comp]
  rfl

/-- **The XOR stage on coins is simulated.** The form of `stage_hvzk` for `coinStage`, for any
update `next` of the private state. -/
theorem coinStage_hvzk_capstone (vcoins : PMF C) (challenge : P → Words w → C → Result E V)
    (extend : P → Words w → V → P') (clear : S → ι → ℕ) (next : S → Words w → V → S')
    {Inv : P → S → Prop} {Inv' : P' → S' → Prop}
    (hstep : ∀ p s, Inv p s → ∀ pad v r,
      challenge p (maskAll (encode w (clear s)) pad) v = .done r →
        Inv' (extend p (maskAll (encode w (clear s)) pad) r) (next s pad r)) :
    StageHVZK Inv
      ((coinStage w challenge extend clear next).law (prodLaw (uniform (Words w)) vcoins))
      ((simStage w challenge extend).law (prodLaw (uniform (Words w)) vcoins)) Inv' := by
  refine StageHVZK.of_done (Inv₀ := fun _ _ => True) ?_ fun p s hp c _ p' s' hdone => ?_
  · rw [coinStage_law, simStage_law]
    exact stage_hvzk clear _ extend next fun _ _ _ _ _ => trivial
  · obtain ⟨r, hr, rfl, rfl⟩ := coinStage_done hdone
    exact hstep p s hp c.1 c.2 r hr

end Xor

namespace Trace

variable {ι B Pref P' V₁ V₂ : Type*}

/-- The run after the verifier's first answer, on the verifier's second tape `b`. The prover
answers batch weights `δ` with `respond δ`. For a constant `respond` this is `settle`. -/
def settleWith (scalar : Pref → (ι → B) → (ι → B) → B → V₂ → Result E B) (pre : Pref)
    (values : ι → B) (respond : (ι → B) → B) (b : V₂) :
    Result E (ι → B) → Result (Abort ι B E) (Transcript ι B)
  | .done delta => close values delta (respond delta) (scalar pre values delta (respond delta) b)
  | .abort e => .abort (.weights values e)

/-- The verifier's side of trace packing on its two tapes: `interact` as a function. It checks the
traces of the words first. -/
def interactCoins [CommRing B] [DecidableEq B] [Fintype ι] (n : ℕ)
    (weights : Pref → (ι → B) → V₁ → Result E (ι → B))
    (scalar : Pref → (ι → B) → (ι → B) → B → V₂ → Result E B) (pre : Pref) (values : ι → B)
    (respond : (ι → B) → B) (v : V₁ × V₂) : Result (Abort ι B E) (Transcript ι B) :=
  if ∀ i, tr n (values i) = 0 then
    settleWith scalar pre values respond v.2 (weights pre values v.1)
  else .abort (.trace values)

/-- For a verifier with two independent tapes, `interact` is the law of `interactCoins`. -/
theorem interact_publicCoin [CommRing B] [DecidableEq B] [Fintype ι] (n : ℕ) (v₁ : PMF V₁)
    (v₂ : PMF V₂) (weights : Pref → (ι → B) → V₁ → Result E (ι → B))
    (scalar : Pref → (ι → B) → (ι → B) → B → V₂ → Result E B) (pre : Pref) (values : ι → B)
    (respond : (ι → B) → B) :
    interact n (weightsKernel v₁ weights) (scalarKernel v₂ scalar) pre values respond =
      (prodLaw v₁ v₂).map (interactCoins n weights scalar pre values respond) := by
  by_cases h : ∀ i, tr n (values i) = 0
  · -- After the first answer the second tape decides the rest. On an abort it is not read.
    have hsettle : ∀ res : Result E (ι → B),
        afterWeights (scalarKernel v₂ scalar) pre values respond res =
          v₂.map fun b => settleWith scalar pre values respond b res := by
      intro res
      cases res with
      | done delta => exact PMF.map_comp _ _ _
      | abort e => exact (PMF.map_const _ _).symm
    rw [interact_of_tr_eq_zero _ _ _ _ h, converse, weightsKernel, PMF.bind_map, prodLaw_map]
    simp only [Function.comp_def, hsettle, interactCoins, ite_eq_left h]
  · have hconst : interactCoins n weights scalar pre values respond =
        fun _ => .abort (.trace values) := funext fun v => ite_eq_right h
    rw [interact, ite_eq_right h, hconst]
    exact (PMF.map_const _ _).symm

section CommRing

variable [CommRing B] [DecidableEq B] [Fintype ι]

/-- The real trace packing on explicit coins: the seeds with the blind, and the verifier's two
tapes. -/
def coinStage (n : ℕ) (weights : Pref → (ι → B) → V₁ → Result E (ι → B))
    (scalar : Pref → (ι → B) → (ι → B) → B → V₂ → Result E B)
    (extend : Pref → Transcript ι B → P') (Z : Pref → σ → ι → B)
    (next : σ → (ι → B) × B → Transcript ι B → σ') :
    CoinStage Pref σ (((ι → B) × B) × (V₁ × V₂)) (Pref × Abort ι B E) P' σ' :=
  fun p s c => finish extend next p s
    (interactCoins n weights scalar p (announce (Z p s) c.1.1) (respond c.1) c.2, c.1)

/-- A completed trace packing on the draws `c.1` and the verifier's tapes `c.2`: the transcript is
the honest one for the two answers of the verifier. -/
theorem coinStage_done {n : ℕ} {weights : Pref → (ι → B) → V₁ → Result E (ι → B)}
    {scalar : Pref → (ι → B) → (ι → B) → B → V₂ → Result E B}
    {extend : Pref → Transcript ι B → P'} {Z : Pref → σ → ι → B}
    {next : σ → (ι → B) × B → Transcript ι B → σ'} {p : Pref} {s : σ}
    {c : ((ι → B) × B) × (V₁ × V₂)} {p' : P'} {s' : σ'}
    (h : coinStage n weights scalar extend Z next p s c = .done (p', s')) :
    ∃ delta eta, weights p (announce (Z p s) c.1.1) c.2.1 = .done delta ∧
      scalar p (announce (Z p s) c.1.1) delta (respond c.1 delta) c.2.2 = .done eta ∧
      p' = extend p (honest (Z p s) c.1 delta eta) ∧
      s' = next s c.1 (honest (Z p s) c.1 delta eta) := by
  by_cases htr : ∀ i, tr n (announce (Z p s) c.1.1 i) = 0
  · rw [coinStage, interactCoins, ite_eq_left htr] at h
    cases hw : weights p (announce (Z p s) c.1.1) c.2.1 with
    | abort e => simp [hw, settleWith, finish] at h
    | done delta =>
      cases hs : scalar p (announce (Z p s) c.1.1) delta (respond c.1 delta) c.2.2 with
      | abort e => simp [hw, hs, settleWith, close, finish] at h
      | done eta =>
        simp only [hw, hs, settleWith, close, finish, Result.done.injEq, Prod.mk.injEq] at h
        exact ⟨delta, eta, rfl, hs, h.1.symm, h.2.symm⟩
  · rw [coinStage, interactCoins, ite_eq_right htr] at h
    simp [finish] at h

end CommRing

variable [Fintype ι] [DecidableEq ι] [Field B] [CharP B 2] [Fintype B] [DecidableEq B] {n : ℕ}

omit [CharP B 2] in
/-- On uniform draws and two independent tapes, `coinStage` has the law of `stage`. -/
theorem coinStage_law (v₁ : PMF V₁) (v₂ : PMF V₂)
    (weights : Pref → (ι → B) → V₁ → Result E (ι → B))
    (scalar : Pref → (ι → B) → (ι → B) → B → V₂ → Result E B)
    (extend : Pref → Transcript ι B → P') (Z : Pref → σ → ι → B)
    (next : σ → (ι → B) × B → Transcript ι B → σ') :
    (coinStage n weights scalar extend Z next).law
        (prodLaw (uniform ((ι → B) × B)) (prodLaw v₁ v₂)) =
      stage n (weightsKernel v₁ weights) (scalarKernel v₂ scalar) extend Z next := by
  funext p s
  rw [CoinStage.law, prodLaw_map]
  simp only [stage, real, interact_publicCoin, PMF.map_bind, PMF.map_comp]
  rfl

/-- **Trace packing on coins is simulated.** The form of `stage_hvzk` for `coinStage`. The incoming
invariant must give every clear word trace zero (`hZ`). -/
theorem coinStage_hvzk_capstone (hn : Fintype.card B = 2 ^ n) (v₁ : PMF V₁) (v₂ : PMF V₂)
    (weights : Pref → (ι → B) → V₁ → Result E (ι → B))
    (scalar : Pref → (ι → B) → (ι → B) → B → V₂ → Result E B)
    (extend : Pref → Transcript ι B → P') (Z : Pref → σ → ι → B)
    (next : σ → (ι → B) × B → Transcript ι B → σ') {Inv : Pref → σ → Prop}
    {Inv' : P' → σ' → Prop} (hZ : ∀ p s, Inv p s → ∀ i, tr n (Z p s i) = 0)
    (hstep : ∀ p s, Inv p s → ∀ (pad : (ι → B) × B) b₁ b₂ delta eta,
      weights p (announce (Z p s) pad.1) b₁ = .done delta →
      scalar p (announce (Z p s) pad.1) delta (respond pad delta) b₂ = .done eta →
        Inv' (extend p (honest (Z p s) pad delta eta))
          (next s pad (honest (Z p s) pad delta eta))) :
    StageHVZK Inv
      ((coinStage n weights scalar extend Z next).law
        (prodLaw (uniform ((ι → B) × B)) (prodLaw v₁ v₂)))
      ((simStage weights scalar extend).law (prodLaw (uniform ((ι → B) × B)) (prodLaw v₁ v₂)))
      Inv' := by
  refine StageHVZK.of_done (Inv₀ := fun _ _ => True) ?_ fun p s hp c _ p' s' hdone => ?_
  · rw [coinStage_law, simStage_law]
    exact stage_hvzk hn _ _ extend Z next hZ fun _ _ _ _ _ _ => trivial
  · obtain ⟨delta, eta, hw, hs, rfl, rfl⟩ := coinStage_done hdone
    exact hstep p s hp c.1 c.2.1 c.2.2 delta eta hw hs

end Trace

end CoinForms

universe c

/-! ## The common public state and the common abort -/

section Log

variable {Ev R Why E P G Pref K ι B : Type*}

/-- The common public state. `events` holds every message and every challenge so far, the
earliest first. `reg` holds public values that later stages read, such as the current claim. Both
are part of the view. -/
@[ext]
structure Log (Ev R : Type*) where
  /-- The messages and challenges, in order. -/
  events : List Ev
  /-- Public values derived from them. -/
  reg : R

/-- Append events and keep the registers. -/
def Log.push (l : Log Ev R) (es : List Ev) : Log Ev R := ⟨l.events ++ es, l.reg⟩

end Log

end PQZcash.Hinoki.ZK
