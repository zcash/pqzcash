module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.DeriveFintype
public import PQZcash.Hinoki.ZK.GoodProb
public import PQZcash.Hinoki.ZK.NovelCoins

@[expose] public section

/-!
# The law of the coins of an honest opening

The bounds on how often the public check `Prune.goodCheckPruned` fails are over the coins of the
honest verifier. This file states their law, as a `PMF` on `NovelCoins.Raw`. It is a model of
`prove_or_verify` (zakura-core `common/crates/hinoki/src/pcs/beep/mod.rs:740-995`), in which the
transcript hash is replaced by independent uniform draws. This file is about completeness of the
retry policy. It says nothing about hiding.

## The law

* Every coin that the Rust draws with `transcript.points` or `challenger.field` is a field
  element from 16 bytes of the transcript hash (`transcript/mod.rs:75-83`): the batching scalars
  (`mod.rs:773`, `:852`, `:954`), the DEEP points (`:796`), the fold challenges (`:833`) and the
  binding points at the switch (`:886-890`). Each is uniform in the field and they are
  independent. They are the coordinates of `FieldIdx G → B`.
* The binding points before the opening are a hash of the root under another domain
  (`Policy::binding_points`, `:250-254`). They are modelled as uniform too.
* The opened positions of a level are drawn by `Transcript::positions` (`:687-693`): indices
  `field().bits() & (positions - 1)` are inserted into a `BTreeSet` until it has `count`
  elements, and the set is read in increasing order. So the positions are distinct by
  construction, and by symmetry the set is a uniform subset of size `count`: `posLaw`. The
  field element of an index is `F::from_bits(index)` (`binary_field.rs:13`), and the basis
  element `b` is `F::from_bits(1 << b)` (`pcs/commitment.rs:207`), so the field element is
  `bitsPoint β index`.

`coinLaw β P₀ P₁` is the law of `rawOf f (posOf β s₀) (posOf β s₁)` for independent uniform
`f`, `s₀` and `s₁`. The proofs of work (`transcript.work`) are not modelled: the model draws the
coins once, and the Rust searches a nonce before some of them.

## Results

* `coinLaw_prob_le`: an event of the coins has probability at most the probability that the
  positions are in a set `Struct` plus a bound on the event over the field coins that holds for
  all positions outside `Struct`.
* `structLow`: a pattern, found by numerical sampling, that makes `Level.Good` fail for all
  the singles: position `0` at level 1 with a position in
  `2 .. 2 ^ lanes₁ - 1` at level 0, or position `1` at level 1 with a position in
  `2 ^ lanes₁ .. 2 ^ (lanes₁ + 1) - 1` at level 0. The public check drops a single on each of
  these patterns (`Prune.recovery_structLow_exists_pruned`), so no bound here counts them.
* `coinLawPins`, `freshOff_withPins`: the law for given binding points, as the frame of the
  game reads them from the header, and the fact that every other field coin is fresh under it.
-/

namespace PQZcash.Hinoki.ZK.GoodProb

open PQZcash.Oracle Disclosures NovelCoins
open scoped ENNReal

/-! ## The field coins -/

/-- The names of the field elements that an opening draws uniformly. -/
inductive FieldIdx (G : Geometry) : Type
  | pinPoint (i : Fin G.pins)
  | pinScale
  | pinCoeff (i : Fin G.pins)
  | x₀ (k : Fin G.lanes₀)
  | scale₀ (k : Fin G.lanes₀)
  | deepPoint₀ (k : Fin G.lanes₀) (m : Fin (G.deep₀ k))
  | coeff₀ (k : Fin G.lanes₀) (m : Fin (G.deep₀ k))
  | switchScale
  | switchPoint (i : Fin G.switchPins)
  | switchCoeff (i : Fin G.switchPins)
  | columnCoeff (a : Fin G.queries₀)
  | x₁ (k : Fin G.lanes₁)
  | scale₁ (k : Fin G.lanes₁)
  | deepPoint₁ (k : Fin G.lanes₁) (m : Fin (G.deep₁ k))
  | coeff₁ (k : Fin G.lanes₁) (m : Fin (G.deep₁ k))
  deriving DecidableEq, Fintype

variable {B : Type*} {G : Geometry}

/-- The field elements of an opening, from its uniform field coins `f` and the field elements
`p₀`, `p₁` of its opened positions. -/
def rawOf (f : FieldIdx G → B) (p₀ : Fin G.queries₀ → B) (p₁ : Fin G.queries₁ → B) :
    Raw B G where
  pinPoint := fun i => f (.pinPoint i)
  pinScale := f .pinScale
  pinCoeff := fun i => f (.pinCoeff i)
  x₀ := fun k => f (.x₀ k)
  scale₀ := fun k => f (.scale₀ k)
  deepPoint₀ := fun k m => f (.deepPoint₀ k m)
  coeff₀ := fun k m => f (.coeff₀ k m)
  switchScale := f .switchScale
  switchPoint := fun i => f (.switchPoint i)
  switchCoeff := fun i => f (.switchCoeff i)
  pos₀ := p₀
  columnCoeff := fun a => f (.columnCoeff a)
  x₁ := fun k => f (.x₁ k)
  scale₁ := fun k => f (.scale₁ k)
  deepPoint₁ := fun k m => f (.deepPoint₁ k m)
  coeff₁ := fun k m => f (.coeff₁ k m)
  pos₁ := p₁

/-- The field coins `f` with the binding points replaced by `z`. In the Rust and in the game the
binding points are fixed before the opening: they are a function of the header. -/
def withPins (z : Fin G.pins → B) (f : FieldIdx G → B) : FieldIdx G → B
  | .pinPoint i => z i
  | j => f j

/-- `withPins` changes only the binding points: off them it reads the field coins `f`. Used in
`freshOff_withPins`. -/
theorem withPins_of_notMem (z : Fin G.pins → B) (f : FieldIdx G → B) {i : FieldIdx G}
    (hi : i ∉ Set.range (FieldIdx.pinPoint (G := G))) : withPins z f i = f i := by
  cases i <;> first | rfl | exact absurd ⟨_, rfl⟩ hi

/-- With the binding points given and the other field coins uniform, every coin other than a
binding point is fresh. -/
theorem freshOff_withPins [Fintype B] [Nonempty B] (z : Fin G.pins → B) :
    FreshOff ((uniform (FieldIdx G → B)).map (withPins z))
      (Set.range (FieldIdx.pinPoint (G := G))) := by
  intro i hi R hR d hd
  have hupd : ∀ (b : FieldIdx G → B) (t : B),
      withPins z (Function.update b i t) = Function.update (withPins z b) i t := by
    intro b t
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, withPins_of_notMem z _ hi, Function.update_self]
    · rw [Function.update_of_ne hj]
      cases j <;> first | rfl | exact Function.update_of_ne hj _ _
  have hset : withPins z ⁻¹' {f | R f (f i)} = {f | R (withPins z f) (f i)} := by
    ext f
    change R (withPins z f) (withPins z f i) ↔ R (withPins z f) (f i)
    rw [withPins_of_notMem z f hi]
  rw [PMF.toOuterMeasure_map_apply, hset]
  exact coord_event_prob_le i (fun b s => R (withPins z b) s)
    (fun b t s => by rw [hupd]; exact hR _ t s) d fun b => hd _

/-! ## The positions -/

/-- The sets of `q` positions among `P`. -/
abbrev PosSet (P q : ℕ) : Type := {s : Finset (Fin P) // s.card = q}

/-- There is a set of `q` positions among `P` when `q ≤ P`, so the uniform law `posLaw` on
these sets is defined. -/
theorem posSet_nonempty {P q : ℕ} (h : q ≤ P) : Nonempty (PosSet P q) := by
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin P)))
    (n := q) (by simpa using h)
  exact ⟨⟨s, hs⟩⟩

/-- The law of the opened positions of a level: a uniform set of `q` positions among `P`. -/
noncomputable def posLaw (P q : ℕ) (h : q ≤ P) : PMF (PosSet P q) :=
  haveI := posSet_nonempty h
  uniform (PosSet P q)

/-- The field element of an index: the sum of the basis elements of its set bits. With
`β b = F::from_bits(1 << b)` this is `F::from_bits(index)`. -/
def bitsPoint [AddCommMonoid B] (β : ℕ → B) (i : ℕ) : B :=
  ∑ b ∈ Finset.range i, if i.testBit b then β b else 0

/-- The field elements of a set of positions, in increasing order of the index. -/
def posOf [AddCommMonoid B] (β : ℕ → B) {P q : ℕ} (s : PosSet P q) : Fin q → B :=
  fun a => bitsPoint β (s.1.orderEmbOfFin s.2 a)

/-! ## The law of the coins -/

section Law

variable [Field B] [Fintype B] (β : ℕ → B) (P₀ P₁ : ℕ) (h₀ : G.queries₀ ≤ P₀)
  (h₁ : G.queries₁ ≤ P₁)

/-- The law of the two sets of opened positions: independent and uniform. -/
noncomputable def patternLaw : PMF (PosSet P₀ G.queries₀ × PosSet P₁ G.queries₁) :=
  prodLaw (posLaw P₀ G.queries₀ h₀) (posLaw P₁ G.queries₁ h₁)

/-- **The law of the coins of an honest opening.** The opened positions of the two levels are
uniform sets of `G.queries₀` among `P₀` and of `G.queries₁` among `P₁` indices, every other coin
is a uniform field element, and all are independent. The module docstring says where each coin
is drawn in the Rust and what the model leaves out. -/
noncomputable def coinLaw : PMF (Raw B G) :=
  (prodLaw (patternLaw P₀ P₁ h₀ h₁) (uniform (FieldIdx G → B))).map fun x =>
    rawOf x.2 (posOf β x.1.1) (posOf β x.1.2)

/-- **An event of the coins, split by the positions.** If for all positions outside `Struct`
the event `E` has probability at most `ε` over the field coins, then `E` has probability at
most the probability of `Struct` plus `ε`. -/
theorem coinLaw_prob_le (E : Set (Raw B G))
    (Struct : Set (PosSet P₀ G.queries₀ × PosSet P₁ G.queries₁)) {ε : ℝ≥0∞}
    (h : ∀ s, s ∉ Struct → (uniform (FieldIdx G → B)).toOuterMeasure
      {f | rawOf f (posOf β s.1) (posOf β s.2) ∈ E} ≤ ε) :
    (coinLaw β P₀ P₁ h₀ h₁).toOuterMeasure E ≤
      (patternLaw P₀ P₁ h₀ h₁).toOuterMeasure Struct + ε := by
  rw [coinLaw, PMF.toOuterMeasure_map_apply]
  exact prodLaw_prob_le _ _ _ Struct h

/-- **The law of the coins of an honest opening, given its binding points `z`.** As `coinLaw`,
with the binding points fixed and not drawn. This is the law of the coins that a frame reads
from one header. -/
noncomputable def coinLawPins (z : Fin G.pins → B) : PMF (Raw B G) :=
  (prodLaw (patternLaw P₀ P₁ h₀ h₁) (uniform (FieldIdx G → B))).map fun x =>
    rawOf (withPins z x.2) (posOf β x.1.1) (posOf β x.1.2)

/-- An event of the coins with given binding points, split by the positions. -/
theorem coinLawPins_prob_le (z : Fin G.pins → B) (E : Set (Raw B G))
    (Struct : Set (PosSet P₀ G.queries₀ × PosSet P₁ G.queries₁)) {ε : ℝ≥0∞}
    (h : ∀ s, s ∉ Struct → (uniform (FieldIdx G → B)).toOuterMeasure
      {f | rawOf (withPins z f) (posOf β s.1) (posOf β s.2) ∈ E} ≤ ε) :
    (coinLawPins β P₀ P₁ h₀ h₁ z).toOuterMeasure E ≤
      (patternLaw P₀ P₁ h₀ h₁).toOuterMeasure Struct + ε := by
  rw [coinLawPins, PMF.toOuterMeasure_map_apply]
  exact prodLaw_prob_le _ _ _ Struct h

end Law

/-! ## The structural pattern found by sampling -/

section Struct

variable (G) (P₀ P₁ : ℕ)

/-- The positions at which sampling saw `Level.Good` fail for honest coins: position `0` is opened
at level 1 and a position in `2 .. 2 ^ lanes₁ - 1` at level 0, or position `1` at level 1 and a
position in `2 ^ lanes₁ .. 2 ^ (lanes₁ + 1) - 1` at level 0. In both cases the upper functional
of the column of level 0 at the first round of level 1 is a combination of the lanes of that column
of level 1, and equal to none of them. -/
def structLow : Set (PosSet P₀ G.queries₀ × PosSet P₁ G.queries₁) :=
  {s | ((∃ j ∈ s.2.1, (j : ℕ) = 0) ∧ ∃ i ∈ s.1.1, 2 ≤ (i : ℕ) ∧ (i : ℕ) < 2 ^ G.lanes₁) ∨
    ((∃ j ∈ s.2.1, (j : ℕ) = 1) ∧
      ∃ i ∈ s.1.1, 2 ^ G.lanes₁ ≤ (i : ℕ) ∧ (i : ℕ) < 2 ^ (G.lanes₁ + 1))}

end Struct

/-- Two independent events have at most the product of their probabilities. -/
theorem prodLaw_prob_prod_le {α β : Type*} (μ : PMF α) (ν : PMF β) (S : Set α) (T : Set β) :
    (prodLaw μ ν).toOuterMeasure {x | x.1 ∈ S ∧ x.2 ∈ T} ≤
      μ.toOuterMeasure S * ν.toOuterMeasure T := by
  classical
  rw [prodLaw, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply μ, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun a => ?_
  rw [PMF.toOuterMeasure_map_apply]
  by_cases ha : a ∈ S
  · rw [Set.indicator_of_mem ha]
    exact mul_le_mul_right (prob_mono ν fun b hb => hb.2) _
  · rw [Set.indicator_of_notMem ha, zero_mul]
    have : (Prod.mk a ⁻¹' {x : α × β | x.1 ∈ S ∧ x.2 ∈ T}) = ∅ := by
      ext b
      simp [ha]
    rw [this]
    simp

end PQZcash.Hinoki.ZK.GoodProb
