module

public import PQZcash.Hinoki.ZK.Ideal

@[expose] public section

/-!
# The compact interactive game

This file joins the ideal-opening game of `Ideal` with the two-call opening of `JointView`. The
commitment is now a word `E D + P p` of the committed data `D` and uniform compact pads `p`. The
pins are two evaluations of that word, and the opening discloses further rows of it. The theorems
bound how far the real view is from the output of a simulator who never sees `D`.

## The game

A `PrefixGame` supplies the header, the real prefix on tapes, the simulated prefix and the claim.
An `OpeningLayout` supplies, for each header `hd`, the linear maps `E hd`, `P hd`, `J hd` and an
optional right inverse `C hd` of the pin map `J hd ∘ P hd`. It also gives the later rows `L pub`
and a data vector `unit pub`, both from the final public state. All coins are explicit.

* `Interactive.realRun` is the **baseline prover**. It draws its tape and pads, forms the word,
  publishes the pins `J (E D + P p)`, runs the prefix on those pins, and discloses
  `L pub (E D + P p)`. It never looks at `C hd`. If no right inverse exists it continues.
* `Interactive.realRunChecked` is the **prover with a pin check**. It publishes the header. If
  `C hd` is `none` it stops there, before any pin. Otherwise it continues as the baseline prover.
* `Interactive.simRun` is the **simulator**, with `Interactive.simFinish` as its second half. It
  stops after the header if `C hd` is `none`. Otherwise it draws uniform pins, runs the simulated
  prefix, takes the dummy data `target pub • unit pub`, corrects fresh pads to the pins
  (`pinnedWord`), and opens the dummy word honestly.

A `Disclose` function decides what a completed run shows of its later disclosures.
`Interactive.lateCheck good` shows them only if the public predicate `good hd h pub` holds, and
otherwise records a public abort after the prefix.

## Results

`pinFailure` is the probability that the header has no right inverse. `jointFailure Bad` is the
probability, under the simulator's own public law, of a header with a right inverse and a
completed prefix in `Bad`.

* `interactive_late_checked_hvzk_capstone`: with a late check `good` that implies coverage, the
  views are equal, including the prefix and the late abort.

The statements named `_of_reachable` ask only that the pads absorb the one difference that occurs,
`D - target pub • unit pub` (`OpeningLayout.Absorbs`). The others derive that from `Covers`.

## Which form can apply to Hinoki

Without a late check, coverage is needed at every completed prefix that the simulator can reach. For
Hinoki's seeded witness masking this fails inside an explicit class of public coins: every fold
challenge is `0` or `1`, and an opened column is at the zero point. The evidence is an experiment
and a written analysis (`notes/coverage.md`), not a Lean theorem. So for that masking only the forms
with a set `Bad` or with a late check can apply. This file has no `OpeningLayout` for Hinoki and
estimates neither error term.

`CompactS.lean` has an `OpeningLayout` for a structured placement of the pads and applies the
form with a late check to it. That form draws all coins of the opening before any later row.
Hinoki's prover sends rows between these coins, so for a failed attempt only the success-only
statement `staged_successOnly_hvzk_capstone` of that file applies.

## What the late check does not give

The view of the late-checked game contains the whole prefix, whether or not the check passes. That
is right for one interactive attempt: the verifier has seen those messages. The theorem says
nothing about a prover that discards a failed attempt and starts again. `Retry.lean` gives the
interactive restart. `FiatShamirTry.lean` and `FiatShamirForget.lean` give the Fiat–Shamir
restart, where a failed attempt leaves oracle queries, for a protocol with one commitment. The
late check also includes the pin check.

## Named assumptions

* `PrefixGame.Simulated`: the prefix is simulated and the committed data satisfy the claim.
* `OpeningLayout.Sound`: a returned `C hd` is a right inverse of `J hd ∘ P hd`.
* `hunit`: `query pub (unit pub) = 1` at reachable prefixes, so the dummy has the target as claim.
* `hcov` or `hreach`: coverage, or absorption of the difference that occurs, outside `Bad`.

Whether a layout is covered, and how likely `Bad` and a missing right inverse are, is not decided
here.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle
open scoped ENNReal

/-! ## Mixtures of close laws -/

/-- **A mixture of close laws.** If `f ω` and `g ω` are `ε ω`-close for every possible first draw
`ω`, the two experiments are close with the average of `ε` as the bound. -/
theorem eventClose_bind {Ω β : Type*} (μ : PMF Ω) {f g : Ω → PMF β} (ε : Ω → ℝ≥0∞)
    (h : ∀ ω ∈ μ.support, EventClose (f ω) (g ω) (ε ω)) :
    EventClose (μ.bind f) (μ.bind g) (∑' ω, μ ω * ε ω) := by
  have key : ∀ f g : Ω → PMF β,
      (∀ ω ∈ μ.support, ∀ T, (f ω).toOuterMeasure T ≤ (g ω).toOuterMeasure T + ε ω) →
      ∀ T : Set β, (μ.bind f).toOuterMeasure T ≤
        (μ.bind g).toOuterMeasure T + ∑' ω, μ ω * ε ω := by
    intro f g h T
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun ω => ?_
    by_cases hω : ω ∈ μ.support
    · rw [← mul_add]
      exact mul_le_mul_right (h ω hω T) _
    · rw [(μ.apply_eq_zero_iff ω).mpr hω, zero_mul, zero_mul, zero_mul, zero_add]
  exact fun T => ⟨key f g (fun ω hω T => (h ω hω T).1) T, key g f (fun ω hω T => (h ω hω T).2) T⟩

/-! ## Two calls, then a public function of the view -/

section TwoCallMap

variable {B Data Pads Words Pins : Type*} [CommRing B]
  [AddCommGroup Data] [Module B Data] [AddCommGroup Pads] [Module B Pads]
  [AddCommGroup Words] [Module B Words] [AddCommGroup Pins] [Module B Pins]
  [Fintype Pads] [Fintype Pins] {S Pre View : Type*} {Rest : Pre → Type*}
  [∀ x, AddCommGroup (Rest x)] [∀ x, Module B (Rest x)]
  {E : Data →ₗ[B] Words} {P : Pads →ₗ[B] Words} {J : Words →ₗ[B] Pins} {C : Pins →ₗ[B] Pads}
  {σ : PMF S} {data : S → Data} {preReal : S → Pins → PMF Pre} {pre : Pins → PMF Pre}
  {dummy : Pre → Data} {L : ∀ x, Words →ₗ[B] Rest x}

/-- **Two-call composition under a public function of the view.** Apply one function `F` to the
real and to the simulated two-call view. Outside `Bad`, at each prefix that occurs, assume one of:

* `F` does not read the later disclosures at that prefix;
* the pads absorb the difference of the true data and the dummy.

Then the two images differ on every event by at most the probability of `Bad` under
`pinsPrefixLaw pre`. One case of `F` is a public check that withholds the disclosures. -/
theorem two_call_map_error_bound_of_reachable (F : Pins × (Σ x, Rest x) → View)
    (hC : (J ∘ₗ P) ∘ₗ C = LinearMap.id)
    (hpre : (σ.bind fun s => pinsPrefixLaw (preReal s)) = pinsPrefixLaw pre)
    (Bad : Set (Pins × Pre))
    (hreach : ∀ s ∈ σ.support, ∀ h, ∀ x ∈ (preReal s h).support, (h, x) ∉ Bad →
      (∀ u u' : Rest x, F (h, ⟨x, u⟩) = F (h, ⟨x, u'⟩)) ∨
        J.prod (L x) (E (data s - dummy x)) ∈ LinearMap.range (J.prod (L x) ∘ₗ P)) :
    EventClose ((twoCallReal E P J σ data preReal L).map F)
      ((twoCallSim E P J C pre dummy L).map F) ((pinsPrefixLaw pre).toOuterMeasure Bad) := by
  have hbad : (pinsPrefixLaw pre).toOuterMeasure Bad =
      (hiddenPrefixLaw σ preReal).toOuterMeasure (Prod.snd ⁻¹' Bad) := by
    rw [← PMF.toOuterMeasure_map_apply, map_snd_hiddenPrefixLaw, hpre]
  rw [twoCallReal_eq_bind hC, twoCallSim_eq_bind hpre, hbad, PMF.map_bind, PMF.map_bind]
  refine eventClose_bind_of_eq_off _ _ fun ω hω hgood => ?_
  obtain ⟨hs, hx⟩ := mem_support_hiddenPrefixLaw hω
  rcases hreach _ hs _ _ hx hgood with hconst | hmem
  · rw [PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun z => hconst _ _)
  · rw [map_simOpening_eq hmem C]

end TwoCallMap

/-! ## The opening layout -/

universe uPub uRest

variable {B Stmt Wit HC Hd Pins TP TV CS Ab : Type*} {Pub : Type uPub} {Data Pads Words : Type*}
  {Rest : Pub → Type uRest} {Out : Pub → Type*} [CommRing B]
  [AddCommGroup Data] [Module B Data] [AddCommGroup Pads] [Module B Pads]
  [AddCommGroup Words] [Module B Words] [AddCommGroup Pins] [Module B Pins]
  [∀ pub, AddCommGroup (Rest pub)] [∀ pub, Module B (Rest pub)]

/-- An opening layout. For each public header `hd` the committed word of data `D` and pads `p`
is `E hd D + P hd p`, and the pins are `J hd` of it. `C hd` is a computed right inverse of the pin
map `J hd ∘ P hd` on pads, or `none` when the computation finds none. The final public state `pub`
fixes the rows `L pub` that the second call discloses and a data vector `unit pub` on which the
query is `1`. The public state starts from the header and the pins, so `L pub` may use them. -/
structure OpeningLayout (B Hd Pub Data Pads Words Pins : Type*) (Rest : Pub → Type*) [CommRing B]
    [AddCommGroup Data] [Module B Data] [AddCommGroup Pads] [Module B Pads]
    [AddCommGroup Words] [Module B Words] [AddCommGroup Pins] [Module B Pins]
    [∀ pub, AddCommGroup (Rest pub)] [∀ pub, Module B (Rest pub)] where
  /-- Where the data sit in the word. -/
  E : Hd → Data →ₗ[B] Words
  /-- Where the compact pads sit in the word. -/
  P : Hd → Pads →ₗ[B] Words
  /-- The pins of a word. -/
  J : Hd → Words →ₗ[B] Pins
  /-- A right inverse of `J hd ∘ P hd`, or an explicit failure. -/
  C : Hd → Option (Pins →ₗ[B] Pads)
  /-- The later disclosures of a word, for a final public state. -/
  L : ∀ pub, Words →ₗ[B] Rest pub
  /-- A data vector with `query pub (unit pub) = 1`. The dummy data are a multiple of it. -/
  unit : Pub → Data

namespace OpeningLayout

variable (O : OpeningLayout B Hd Pub Data Pads Words Pins Rest)

/-- Every right inverse that the layout returns is one: `(J hd ∘ P hd) ∘ c = id` whenever
`C hd = some c`. -/
def Sound : Prop :=
  ∀ hd c, O.C hd = some c → (O.J hd ∘ₗ O.P hd) ∘ₗ c = LinearMap.id

/-- The pads absorb the data difference `d` at the header `hd` and the public state `pub`: in the
pins and the later disclosures together, `d` is seen exactly as some change of pads is. -/
def Absorbs (hd : Hd) (pub : Pub) (d : Data) : Prop :=
  (O.J hd).prod (O.L pub) (O.E hd d) ∈ LinearMap.range ((O.J hd).prod (O.L pub) ∘ₗ O.P hd)

end OpeningLayout

namespace Interactive

/-! ## Views and the three algorithms -/

/-- The view of the interactive game. After the header comes `none` if the run stopped before any
pin was published. Otherwise come the pins and either a public abort of the prefix or the final
public state with what the run shows of its later disclosures. -/
abbrev View (Hd Pins Ab : Type*) {Pub : Type*} (Out : Pub → Type*) :=
  Hd × Option (Pins × Result Ab (Σ pub, Out pub))

/-- What a completed run shows of its later disclosures: a public function of the header, the
pins, the final public state and the disclosures. -/
abbrev Disclose (Hd Pins : Type*) {Pub : Type*} (Rest Out : Pub → Type*) :=
  Hd → Pins → ∀ pub, Rest pub → Out pub

/-- A late public check. After the prefix, the public predicate `good` is evaluated on the
header, the pins and the final public state. If it fails, the run shows `none` in place of the
later disclosures: a public abort after the prefix, which stays in the view. -/
def lateCheck (good : Hd → Pins → Pub → Bool) :
    Disclose Hd Pins Rest (fun pub => Option (Rest pub)) :=
  fun hd h pub u => if good hd h pub then some u else none

variable (G : PrefixGame B Stmt Wit HC Hd Pins TP TV CS Ab Pub Data)
  (O : OpeningLayout B Hd Pub Data Pads Words Pins Rest) (τ : Tapes HC TP TV CS)
  (disc : Disclose Hd Pins Rest Out)

/-- The baseline prover, on explicit coins: header coins, the prover's tape, the compact pads
and the verifier's coins. It commits to the word `E D + P p`, publishes its pins, runs the prefix
with those pins, and discloses the later rows of the same word. It does not read `C`. -/
def realRun (x : Stmt) (w : Wit) (c : HC × TP × Pads × TV) : View Hd Pins Ab Out :=
  let hd := G.header x c.1
  let word := O.E hd (G.data x w c.2.1) + O.P hd c.2.2.1
  let h := O.J hd word
  (hd, some (h, (G.real x w hd h c.2.1 c.2.2.2).map fun pub =>
    ⟨pub, disc hd h pub (O.L pub word)⟩))

/-- The prover with a pin check. If the header has no computed right inverse, it stops after
the header and publishes no pin. Otherwise it is the baseline prover. One attempt, no retry. -/
def realRunChecked (x : Stmt) (w : Wit) (c : HC × TP × Pads × TV) : View Hd Pins Ab Out :=
  if (O.C (G.header x c.1)).isSome then realRun G O disc x w c else (G.header x c.1, none)

/-- The second half of the simulator, after the header and the pins. From the pins `h` that it
published and a right inverse `c`, it runs the simulated prefix, takes the dummy data
`target pub • unit pub`, corrects the fresh pads `z` to the pins, and opens the dummy word. -/
def simFinish (x : Stmt) (hd : Hd) (c : Pins →ₗ[B] Pads) (h : Pins) (cs : CS) (z : Pads) :
    Pins × Result Ab (Σ pub, Out pub) :=
  (h, (G.sim x hd h cs).map fun pub =>
    ⟨pub, disc hd h pub
      (O.L pub (pinnedWord (O.E hd) (O.P hd) (O.J hd) c (G.target pub • O.unit pub) h z))⟩)

/-- The simulator, on explicit coins: header coins, pins, the coins of the simulated prefix
and fresh pads. It computes the header and `C`. If there is no right inverse it stops after the
header. Otherwise it publishes the pins and runs `simFinish`. It has no witness and no tape of the
prover among its arguments. -/
def simRun (x : Stmt) (c : HC × Pins × CS × Pads) : View Hd Pins Ab Out :=
  (G.header x c.1,
    (O.C (G.header x c.1)).map fun ci =>
      simFinish G O disc x (G.header x c.1) ci c.2.1 c.2.2.1 c.2.2.2)

variable [Fintype Pads] [Fintype Pins]

/-- The law of the baseline prover's view: `realRun` on independent coins with uniform pads. -/
noncomputable def realLaw (x : Stmt) (w : Wit) : PMF (View Hd Pins Ab Out) :=
  (prodLaw τ.header (prodLaw τ.prover (prodLaw (uniform Pads) τ.verifier))).map
    (realRun G O disc x w)

/-- The law of the view of the prover with a pin check. -/
noncomputable def realCheckedLaw (x : Stmt) (w : Wit) : PMF (View Hd Pins Ab Out) :=
  (prodLaw τ.header (prodLaw τ.prover (prodLaw (uniform Pads) τ.verifier))).map
    (realRunChecked G O disc x w)

/-- The simulator with its coins: header coins, uniform pins, prefix coins and uniform pads, all
independent. -/
noncomputable def simulator : Simulator Stmt (HC × Pins × CS × Pads) (View Hd Pins Ab Out) where
  coins := prodLaw τ.header (prodLaw (uniform Pins) (prodLaw τ.sim (uniform Pads)))
  run := simRun G O disc

/-! ## The two error terms -/

/-- The probability, under the law of the public header, that the layout returns no right
inverse. -/
noncomputable def pinFailure (x : Stmt) : ℝ≥0∞ :=
  (τ.header.map (G.header x)).toOuterMeasure {hd | O.C hd = none}

/-- The event of `jointFailure`: the header has a right inverse, the prefix completed, and the
header, the pins and the final public state are in `Bad`. -/
def jointBad (Bad : Set (Hd × Pins × Pub)) : Set (Hd × Pins × Result Ab Pub) :=
  {ω | (O.C ω.1).isSome ∧ ∃ pub, ω.2.2 = .done pub ∧ (ω.1, ω.2.1, pub) ∈ Bad}

/-- The probability of `jointBad Bad` under the simulator's public law of the header, the pins and
the prefix. A header without a right inverse and an aborted prefix do not count. -/
noncomputable def jointFailure (x : Stmt) (Bad : Set (Hd × Pins × Pub)) : ℝ≥0∞ :=
  (G.simPublicLaw τ x).toOuterMeasure (jointBad (Ab := Ab) O Bad)

omit [Fintype Pads] in
/-- With no bad prefix the joint failure is zero. -/
theorem jointFailure_empty (x : Stmt) : jointFailure G O τ x ∅ = 0 := by
  have hempty : jointBad (Ab := Ab) O (∅ : Set (Hd × Pins × Pub)) = ∅ := by
    ext ω
    simp [jointBad]
  rw [jointFailure, hempty, MeasureTheory.measure_empty]

/-! ## The games as two-call experiments

For a fixed header the real game is `twoCallReal` and the simulator is `twoCallSim`, followed by a
change of notation. The prefix of the two-call experiment is the result of the prefix game: a
final public state or an abort. After an abort nothing more is disclosed. -/

/-- The later disclosures after a prefix: those of the final public state, and nothing after an
abort. -/
def Disc (Ab : Type*) (Rest : Pub → Type uRest) : Result Ab Pub → Type uRest
  | .done pub => Rest pub
  | .abort _ => PUnit

instance instAddCommGroupDisc : ∀ r : Result Ab Pub, AddCommGroup (Disc Ab Rest r)
  | .done pub => inferInstanceAs (AddCommGroup (Rest pub))
  | .abort _ => inferInstanceAs (AddCommGroup PUnit)

instance instModuleDisc : ∀ r : Result Ab Pub, Module B (Disc Ab Rest r)
  | .done pub => inferInstanceAs (Module B (Rest pub))
  | .abort _ => inferInstanceAs (Module B PUnit)

/-- The later rows after a prefix: `L pub` for a final public state, and the zero map after an
abort. -/
def rows : ∀ r : Result Ab Pub, Words →ₗ[B] Disc Ab Rest r
  | .done pub => O.L pub
  | .abort _ => 0

/-- The simulator's dummy data after a prefix: `target pub • unit pub`, and `0` after an abort. -/
def dummyOf : Result Ab Pub → Data
  | .done pub => G.target pub • O.unit pub
  | .abort _ => 0

/-- The second part of a two-call view in the notation of `View`, showing `d` of the later
disclosures. -/
def discView (d : ∀ pub, Rest pub → Out pub) :
    (Σ r : Result Ab Pub, Disc Ab Rest r) → Result Ab (Σ pub, Out pub)
  | ⟨.done pub, u⟩ => .done ⟨pub, d pub u⟩
  | ⟨.abort a, _⟩ => .abort a

omit [Fintype Pads] [Fintype Pins] in
/-- `discView` of the later rows of one word: the disclosures of a completed prefix, or the
abort. -/
theorem discView_rows (d : ∀ pub, Rest pub → Out pub) (r : Result Ab Pub) (word : Words) :
    discView d ⟨r, rows O r word⟩ = r.map fun pub => ⟨pub, d pub (O.L pub word)⟩ := by
  cases r <;> rfl

omit [Fintype Pads] [Fintype Pins] in
/-- `discView` of the later rows of the pinned word of the dummy data. -/
theorem discView_rows_pinnedWord (d : ∀ pub, Rest pub → Out pub) (r : Result Ab Pub)
    (E : Data →ₗ[B] Words) (P : Pads →ₗ[B] Words) (J : Words →ₗ[B] Pins) (c : Pins →ₗ[B] Pads)
    (h : Pins) (z : Pads) :
    discView d ⟨r, rows O r (pinnedWord E P J c (dummyOf G O r) h z)⟩ =
      r.map fun pub =>
        ⟨pub, d pub (O.L pub (pinnedWord E P J c (G.target pub • O.unit pub) h z))⟩ := by
  cases r <;> rfl

/-- The real view for a fixed header: the two-call experiment with the prover's tape as hidden
state, in the notation of `View`. -/
noncomputable def realGiven (x : Stmt) (w : Wit) (hd : Hd) : PMF (View Hd Pins Ab Out) :=
  (twoCallReal (O.E hd) (O.P hd) (O.J hd) τ.prover (G.data x w)
    (fun s h => τ.verifier.map (G.real x w hd h s)) (rows O)).map
      fun y => (hd, some (y.1, discView (disc hd y.1) y.2))

/-- The simulated view for a fixed header with the right inverse `c`: the simulated two-call
experiment, in the notation of `View`. -/
noncomputable def simGivenAt (x : Stmt) (hd : Hd) (c : Pins →ₗ[B] Pads) :
    PMF (View Hd Pins Ab Out) :=
  (twoCallSim (O.E hd) (O.P hd) (O.J hd) c (fun h => τ.sim.map (G.sim x hd h)) (dummyOf G O)
    (rows O)).map fun y => (hd, some (y.1, discView (disc hd y.1) y.2))

/-- The simulated view for a fixed header: a stop after the header if there is no right inverse,
and `simGivenAt` otherwise. -/
noncomputable def simGiven (x : Stmt) (hd : Hd) : PMF (View Hd Pins Ab Out) :=
  match O.C hd with
  | none => PMF.pure (hd, none)
  | some c => simGivenAt G O τ disc x hd c

omit [Fintype Pins] in
/-- For fixed header coins, the baseline prover's view is `realGiven` of the header. -/
theorem map_realRun (x : Stmt) (w : Wit) (hc : HC) :
    (prodLaw τ.prover (prodLaw (uniform Pads) τ.verifier)).map
        (fun c => realRun G O disc x w (hc, c)) =
      realGiven G O τ disc x w (G.header x hc) := by
  simp only [realGiven, twoCallReal, prodLaw_map, PMF.map_bind, PMF.map_comp]
  refine congrArg _ (funext fun s => congrArg _ (funext fun p =>
    congrArg (PMF.map · _) (funext fun v => ?_)))
  simp only [Function.comp_apply, discView_rows]
  rfl

omit [Fintype Pins] in
/-- The view of the prover with a pin check: the header, then `realGiven` if the header has a
right inverse, and a stop otherwise. -/
theorem realCheckedLaw_eq (x : Stmt) (w : Wit) :
    realCheckedLaw G O τ disc x w = τ.header.bind fun hc =>
      if (O.C (G.header x hc)).isSome then realGiven G O τ disc x w (G.header x hc)
      else PMF.pure (G.header x hc, none) := by
  rw [realCheckedLaw, prodLaw_map]
  refine congrArg _ (funext fun hc => ?_)
  by_cases hC : (O.C (G.header x hc)).isSome
  · simp only [realRunChecked, hC, ↓reduceIte]
    exact map_realRun G O τ disc x w hc
  · simp only [realRunChecked, hC, Bool.false_eq_true, ↓reduceIte]
    exact PMF.map_const _ _

/-- The simulator's view: the header, then `simGiven`. -/
theorem simulator_law_eq (x : Stmt) :
    (simulator G O τ disc).law x =
      τ.header.bind fun hc => simGiven G O τ disc x (G.header x hc) := by
  rw [Simulator.law, simulator, prodLaw_map]
  refine congrArg _ (funext fun hc => ?_)
  cases hC : O.C (G.header x hc) with
  | none =>
    simp only [simGiven, simRun, hC, Option.map_none]
    exact PMF.map_const _ _
  | some c =>
    simp only [simGiven, simGivenAt, twoCallSim, simRun, simOpening, hC, Option.map_some,
      prodLaw_map, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def,
      discView_rows_pinnedWord]
    rfl

omit [Fintype Pads] [Module B Pins] in
/-- The simulator's public law: the header, then uniform pins and the simulated prefix. -/
theorem simPublicLaw_eq (x : Stmt) :
    G.simPublicLaw τ x = τ.header.bind fun hc =>
      (pinsPrefixLaw fun h => τ.sim.map (G.sim x (G.header x hc) h)).map
        (Prod.mk (G.header x hc)) := by
  simp only [PrefixGame.simPublicLaw, pinsPrefixLaw, prodLaw_map, PMF.map_bind, PMF.map_comp]
  rfl

variable {G O τ disc} {Satisfies : Stmt → Wit → Prop}

/-- **One header.** For a header with a right inverse `c`, the real and the simulated view are
close, with the probability of `BadAt` under uniform pins and the simulated prefix as the bound.
Outside `BadAt`, at each completed real prefix, either `disc` withholds the disclosures or the
pads absorb the difference of the committed data and the dummy. -/
theorem realGiven_close (hsim : G.Simulated τ Satisfies) {x : Stmt} {w : Wit}
    (hw : Satisfies x w) {hd : Hd} {c : Pins →ₗ[B] Pads}
    (hc : (O.J hd ∘ₗ O.P hd) ∘ₗ c = LinearMap.id) (BadAt : Set (Pins × Result Ab Pub))
    (hreach : ∀ s ∈ τ.prover.support, ∀ h, ∀ v ∈ τ.verifier.support, ∀ pub,
      G.real x w hd h s v = .done pub → (h, Result.done pub) ∉ BadAt →
        (∀ u u' : Rest pub, disc hd h pub u = disc hd h pub u') ∨
          O.Absorbs hd pub (G.data x w s - G.target pub • O.unit pub)) :
    EventClose (realGiven G O τ disc x w hd) (simGivenAt G O τ disc x hd c)
      ((pinsPrefixLaw fun h => τ.sim.map (G.sim x hd h)).toOuterMeasure BadAt) := by
  refine two_call_map_error_bound_of_reachable _ hc (hsim.pinsPrefixLaw_eq hw hd) BadAt
    fun s hs h r hr hgood => ?_
  rw [PMF.mem_support_map_iff] at hr
  obtain ⟨v, hv, hr⟩ := hr
  cases r with
  | abort a => exact Or.inl fun _ _ => rfl
  | done pub =>
    rcases hreach s hs h v hv pub hr hgood with hconst | habs
    · exact Or.inl fun u u' => congrArg
        (fun o : Out pub => ((hd, some (h, Result.done ⟨pub, o⟩)) : View Hd Pins Ab Out))
        (hconst u u')
    · exact Or.inr habs

end Interactive

open Interactive

variable {G : PrefixGame B Stmt Wit HC Hd Pins TP TV CS Ab Pub Data}
  {O : OpeningLayout B Hd Pub Data Pads Words Pins Rest} {τ : Tapes HC TP TV CS}
  {Satisfies : Stmt → Wit → Prop} [Fintype Pads] [Fintype Pins]

/-! ## The prover with a pin check -/

/-- **The checked prover and the simulator, for the difference that occurs.** Let the prefix be
simulated (`hsim`) and the layout sound (`hO`). Let `Bad` be a set of headers, pins and final
public states. At every reachable completed prefix outside `Bad` whose header has a right inverse,
assume that `disc` withholds the later disclosures or that the pads absorb
`D - target pub • unit pub` (`hreach`). Then the view of the prover with a pin check and the
simulated view differ on every event by at most `jointFailure Bad`. -/
theorem interactive_checked_hvzk_error_bound_of_reachable (hsim : G.Simulated τ Satisfies)
    (hO : O.Sound) (disc : Disclose Hd Pins Rest Out) {x : Stmt} {w : Wit} (hw : Satisfies x w)
    (Bad : Set (Hd × Pins × Pub))
    (hreach : ∀ hd h s pub, G.RealReachable τ x w hd h s pub → (O.C hd).isSome →
      (hd, h, pub) ∉ Bad →
        (∀ u u' : Rest pub, disc hd h pub u = disc hd h pub u') ∨
          O.Absorbs hd pub (G.data x w s - G.target pub • O.unit pub)) :
    EventClose (realCheckedLaw G O τ disc x w) ((simulator G O τ disc).law x)
      (jointFailure G O τ x Bad) := by
  rw [realCheckedLaw_eq, simulator_law_eq, jointFailure, simPublicLaw_eq,
    PMF.toOuterMeasure_bind_apply]
  refine eventClose_bind _ _ fun hc hhc => ?_
  cases hC : O.C (G.header x hc) with
  | none =>
    simp only [simGiven, hC, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact (EventClose.refl _).mono zero_le
  | some c =>
    simp only [simGiven, hC, Option.isSome_some, ↓reduceIte]
    rw [PMF.toOuterMeasure_map_apply]
    refine realGiven_close hsim hw (hO _ c hC) _ fun s hs h v hv pub hpub hgood =>
      hreach _ h s pub ⟨⟨hc, hhc, rfl⟩, hs, v, hv, hpub⟩ (by rw [hC]; rfl)
        fun hbad => hgood ⟨by rw [hC]; rfl, pub, rfl, hbad⟩

omit [Fintype Pads] [Fintype Pins] in
/-- Coverage at a completed real prefix gives absorption of the difference that occurs: the
committed data and the dummy `target pub • unit pub` have the same claim. -/
theorem OpeningLayout.absorbs_of_covers {hd : Hd} {pub : Pub} {D : Data}
    (hcov : Covers (G.query pub) (O.E hd) (O.P hd) ((O.J hd).prod (O.L pub)))
    (hclaim : G.query pub D = G.target pub) (hunit : G.query pub (O.unit pub) = 1) :
    O.Absorbs hd pub (D - G.target pub • O.unit pub) :=
  hcov.mem_range (by rw [hclaim, map_smul, hunit, smul_eq_mul, mul_one])

/-! ## The prover with a late coverage check -/

/-- **The late-checked prover and the simulator, with a bad set.** Both worlds run the pin check
and, after the prefix, the public check `good`. Let the prefix be simulated, the layout sound, and
`query pub (unit pub) = 1` at reachable prefixes. If `good` implies coverage at every reachable
completed prefix outside `Bad` whose header has a right inverse, the two views differ on every
event by at most `jointFailure Bad`. -/
theorem interactive_late_checked_hvzk_error_bound (hsim : G.Simulated τ Satisfies) (hO : O.Sound)
    (good : Hd → Pins → Pub → Bool) {x : Stmt} {w : Wit} (hw : Satisfies x w)
    (Bad : Set (Hd × Pins × Pub))
    (hunit : ∀ hd h pub, G.SimReachable τ x hd h pub → G.query pub (O.unit pub) = 1)
    (hcov : ∀ hd h pub, G.SimReachable τ x hd h pub → (O.C hd).isSome → (hd, h, pub) ∉ Bad →
      good hd h pub = true → Covers (G.query pub) (O.E hd) (O.P hd) ((O.J hd).prod (O.L pub))) :
    EventClose (realCheckedLaw G O τ (lateCheck good) x w)
      ((simulator G O τ (lateCheck good)).law x) (jointFailure G O τ x Bad) :=
  interactive_checked_hvzk_error_bound_of_reachable hsim hO (lateCheck good) hw Bad
    fun hd h s pub hr hsome hgood => by
      have hsr := hsim.simReachable hw hr
      cases hg : good hd h pub with
      | false =>
        exact Or.inl fun u u' => by simp only [lateCheck, hg, Bool.false_eq_true, ↓reduceIte]
      | true =>
        exact Or.inr (O.absorbs_of_covers (hcov hd h pub hsr hsome hgood hg)
          (hsim.claim x w hw hd h s hr.2.1 _ hr.2.2.choose_spec.1 pub hr.2.2.choose_spec.2)
          (hunit hd h pub hsr))

/-- **Perfect HVZK with a late coverage check, one attempt.** As
`interactive_late_checked_hvzk_error_bound` with `Bad = ∅`: if `good` implies coverage at every
reachable completed prefix whose header has a right inverse, the view of the real prover has the
law of the simulator's output. The view holds the prefix and the late abort. See
`§ What the late check does not give`. -/
theorem interactive_late_checked_hvzk_capstone (hsim : G.Simulated τ Satisfies) (hO : O.Sound)
    (good : Hd → Pins → Pub → Bool)
    (hunit : ∀ x hd h pub, G.SimReachable τ x hd h pub → G.query pub (O.unit pub) = 1)
    (hcov : ∀ x hd h pub, G.SimReachable τ x hd h pub → (O.C hd).isSome → good hd h pub = true →
      Covers (G.query pub) (O.E hd) (O.P hd) ((O.J hd).prod (O.L pub))) :
    PerfectHVZK Satisfies (realCheckedLaw G O τ (lateCheck good))
      (simulator G O τ (lateCheck good)) := by
  intro x w hw
  have hclose := interactive_late_checked_hvzk_error_bound hsim hO good hw ∅ (hunit x)
    fun hd h pub hr hsome _ hg => hcov x hd h pub hr hsome hg
  rw [jointFailure_empty] at hclose
  exact eventClose_zero_iff.mp hclose

end PQZcash.Hinoki.ZK
