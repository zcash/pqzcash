module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

/-!
# Views and honest-verifier zero knowledge

A proof system is honest-verifier zero knowledge (HVZK) when one fixed algorithm, the simulator,
produces the verifier's view of an honest proof from the public input alone. This file fixes the
vocabulary for that statement. It has no protocol content.

## The view

A view is everything that the honest verifier sees: messages, its own coins, and how the run
ended. `Result ε α` is the end of a run with a public abort. It is either a completed value or an
abort that carries public data. An abort is part of the view, so both worlds must produce it with
the same probability.

## Two layers

A `Simulator` is a function `run` from the public input and a tape of coins to a view, with the
law `coins` of the tape. The function is the algorithm. It can be inspected for what it reads, and
a concrete one is a computable `def`. `Simulator.law` is the law of its output.

* `PerfectHVZK`: for every public input and every witness that satisfies the relation, the law of
  the real view equals the law of the simulated view.
* `StatisticalHVZK`: the two laws give every event the same probability up to `ε`. The distance is
  `EventClose`, which is equality when `ε = 0` (`eventClose_zero_iff`) and adds up along a chain of
  games (`EventClose.trans`).

The real experiment is a parameter. A theorem that takes the simulator's own law for it is true
and says nothing. A real experiment has to compute its messages from the witness.
-/

namespace PQZcash.Hinoki.ZK

open scoped ENNReal

universe u v w

/-! ## Runs that may abort -/

/-- How a run with a public abort ends. `done a` is a completed run with value `a`. `abort e` is
a run that stopped early. The data `e` is public: it holds the reason and whatever the verifier had
seen by then. -/
inductive Result (ε : Type u) (α : Type v) where
  /-- The run completed. -/
  | done (a : α)
  /-- The run stopped early, and `e` is what is public about it. -/
  | abort (e : ε)
  deriving DecidableEq, Repr

namespace Result

variable {ε : Type u} {α : Type v} {β : Type w} {γ : Type*}

/-- Apply a function to the value of a completed run. An abort is unchanged. -/
def map (f : α → β) : Result ε α → Result ε β
  | done a => done (f a)
  | abort e => abort e

/-- Continue a completed run with `f`. An abort is unchanged, so later steps do not run. -/
def bind (r : Result ε α) (f : α → Result ε β) : Result ε β :=
  match r with
  | done a => f a
  | abort e => abort e

/-- `map` applies the function to a completed value. -/
@[simp] theorem map_done (f : α → β) (a : α) : (done a : Result ε α).map f = done (f a) := rfl

/-- `map` keeps an abort. -/
@[simp] theorem map_abort (f : α → β) (e : ε) : (abort e : Result ε α).map f = abort e := rfl

/-- `bind` runs the continuation on a completed value. -/
@[simp] theorem bind_done (a : α) (f : α → Result ε β) : (done a).bind f = f a := rfl

/-- `bind` keeps an abort and does not run the continuation. -/
@[simp] theorem bind_abort (e : ε) (f : α → Result ε β) : (abort e).bind f = abort e := rfl

end Result

/-! ## Closeness of two laws -/

section EventClose

variable {α β : Type*}

/-- Two laws are `ε`-close on events: neither gives any event more than `ε` above the other. This
is the bound "the absolute difference of the two probabilities of every event is at most `ε`"
(`eventClose_iff_abs`), without subtraction in `ℝ≥0∞`. -/
def EventClose (p q : PMF α) (ε : ℝ≥0∞) : Prop :=
  ∀ s : Set α, p.toOuterMeasure s ≤ q.toOuterMeasure s + ε ∧
    q.toOuterMeasure s ≤ p.toOuterMeasure s + ε

/-- A law is `0`-close to itself. -/
theorem EventClose.refl (p : PMF α) : EventClose p p 0 :=
  fun _ => ⟨le_self_add, le_self_add⟩

/-- Closeness on events does not depend on the order of the two laws. -/
theorem EventClose.symm {p q : PMF α} {ε : ℝ≥0∞} (h : EventClose p q ε) : EventClose q p ε :=
  fun s => (h s).symm

/-- A larger bound still holds. -/
theorem EventClose.mono {p q : PMF α} {ε ε' : ℝ≥0∞} (h : EventClose p q ε) (hε : ε ≤ ε') :
    EventClose p q ε' :=
  fun s => ⟨(h s).1.trans (add_le_add_right hε _), (h s).2.trans (add_le_add_right hε _)⟩

/-- **Triangle inequality.** Along a chain of games the bounds add. -/
theorem EventClose.trans {p q r : PMF α} {ε₁ ε₂ : ℝ≥0∞} (h₁ : EventClose p q ε₁)
    (h₂ : EventClose q r ε₂) : EventClose p r (ε₁ + ε₂) := by
  intro s
  constructor
  · calc p.toOuterMeasure s ≤ q.toOuterMeasure s + ε₁ := (h₁ s).1
      _ ≤ r.toOuterMeasure s + ε₂ + ε₁ := add_le_add_left (h₂ s).1 _
      _ = r.toOuterMeasure s + (ε₁ + ε₂) := by rw [add_assoc, add_comm ε₂]
  · calc r.toOuterMeasure s ≤ q.toOuterMeasure s + ε₂ := (h₂ s).2
      _ ≤ p.toOuterMeasure s + ε₁ + ε₂ := add_le_add_left (h₁ s).2 _
      _ = p.toOuterMeasure s + (ε₁ + ε₂) := by rw [add_assoc]

/-- Applying one function to both laws does not move them apart. -/
theorem EventClose.map {p q : PMF α} {ε : ℝ≥0∞} (h : EventClose p q ε) (f : α → β) :
    EventClose (p.map f) (q.map f) ε := by
  intro s
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  exact h _

/-- Two laws are `0`-close on events exactly when they are equal. -/
theorem eventClose_zero_iff {p q : PMF α} : EventClose p q 0 ↔ p = q := by
  refine ⟨fun h => PMF.toOuterMeasure_injective (MeasureTheory.OuterMeasure.ext fun s => ?_), ?_⟩
  · exact le_antisymm (by simpa using (h s).1) (by simpa using (h s).2)
  · rintro rfl
    exact EventClose.refl p

/-- The probability of an event is at most `1`. -/
theorem toOuterMeasure_apply_le_one (p : PMF α) (s : Set α) : p.toOuterMeasure s ≤ 1 :=
  (p.toOuterMeasure.mono (Set.subset_univ s)).trans
    ((p.toOuterMeasure_apply_eq_one_iff _).mpr (Set.subset_univ _)).le

/-- Closeness on events, as a bound on the absolute difference of two real probabilities. -/
theorem eventClose_iff_abs {p q : PMF α} {ε : ℝ≥0∞} (hε : ε ≠ ∞) :
    EventClose p q ε ↔
      ∀ s : Set α, |(p.toOuterMeasure s).toReal - (q.toOuterMeasure s).toReal| ≤ ε.toReal := by
  have hfin : ∀ (r : PMF α) (s : Set α), r.toOuterMeasure s ≠ ∞ := fun r s =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_apply_le_one r s)
  have hle : ∀ a b : ℝ≥0∞, a ≠ ∞ → b ≠ ∞ → (a ≤ b + ε ↔ a.toReal - b.toReal ≤ ε.toReal) := by
    intro a b ha hb
    rw [sub_le_iff_le_add', ← ENNReal.toReal_add hb hε,
      ENNReal.toReal_le_toReal ha (ENNReal.add_ne_top.mpr ⟨hb, hε⟩)]
  refine forall_congr' fun s => ?_
  rw [abs_sub_le_iff, hle _ _ (hfin p s) (hfin q s), hle _ _ (hfin q s) (hfin p s)]

end EventClose

/-! ## The simulator and the two definitions -/

section HVZK

variable {Public Witness Coins View : Type*}

/-- A simulator: an algorithm `run` that computes a view from the public input and a tape of
coins, and the law `coins` of the tape. It has no access to a witness. -/
structure Simulator (Public Coins View : Type*) where
  /-- The law of the simulator's coins. It does not depend on the public input. -/
  coins : PMF Coins
  /-- The algorithm, on explicit coins. -/
  run : Public → Coins → View

/-- The law of the simulated view for the public input `x`. -/
noncomputable def Simulator.law (S : Simulator Public Coins View) (x : Public) : PMF View :=
  S.coins.map (S.run x)

/-- Perfect honest-verifier zero knowledge. For every public input `x` and every witness `w` that
satisfies the relation, the real view has the same law as the simulated view. The simulator is
fixed before `x` and `w`. -/
def PerfectHVZK (Satisfies : Public → Witness → Prop) (real : Public → Witness → PMF View)
    (S : Simulator Public Coins View) : Prop :=
  ∀ x w, Satisfies x w → real x w = S.law x

/-- Statistical honest-verifier zero knowledge with error `ε`. For every public input and every
satisfying witness, the real and the simulated view are `ε`-close on events. -/
def StatisticalHVZK (Satisfies : Public → Witness → Prop) (real : Public → Witness → PMF View)
    (S : Simulator Public Coins View) (ε : ℝ≥0∞) : Prop :=
  ∀ x w, Satisfies x w → EventClose (real x w) (S.law x) ε

end HVZK

end PQZcash.Hinoki.ZK
