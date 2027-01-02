module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Range
public import PQZcash.Hinoki.ZK.Peel

@[expose] public section

/-!
# One level of the opening: its rounds, its weights and its peeling

A level of the BEEP opening folds the `L` lane bits of a table, one bit per round
(`prove_or_verify`, zakura-core `common/crates/hinoki/src/pcs/beep/mod.rs:796-857`, cited below
as `pcs/beep/mod.rs`). This file describes one level for a table with values in any module `M`,
so that the two levels of the opening are two instances (`Disclosures.lean`).

## Objects

A table on `L + 1` bits is a pair of tables on `L` bits (`Fold.unconsTable`), and one round is
`fold1`. An evaluation vector is a tensor point `(a, ψ)`: the tensor of `(1, a b)` over the lane
bits, times a functional `ψ` of the values (`tens`). `Coins` holds the challenges of a level.
A round discloses two values per DEEP point (`deepRow`) and two sumcheck coefficients
(`coeffRow0`, `coeffRow2`), and it replaces the weight functional `h` by `stepWeight`.
`foldRows` lists what the rounds of a level disclose, in transcript order.

## What is proved

* `level_peel`: under the public predicate `Good`, a functional in the span `Gen` of the
  generators of a level that vanishes on the tables with entries in `N` that fold to zero
  factors through the folds of the level. `Good` asks, at each round, that the fold challenge
  and the batching scalar are nonzero and that the distinct upper functionals, with the two
  halves of the weights, are linearly independent on the tables with entries in `N`.

`Good` groups equal upper functionals. A single whose upper functional is shared with a single
of another direction is carried to the next round (`Carries`, `nextSingles`).
-/

namespace PQZcash.Hinoki.ZK.Level

open LinearMap Module Submodule Fold Peel

/-- Tables on `k` index bits with values in `M`. -/
abbrev Tab (k : ℕ) (M : Type*) := (Fin k → Fin 2) → M

section Ring

variable {B V M : Type*} [CommRing B] [AddCommGroup V] [Module B V] [AddCommGroup M] [Module B M]

/-- `bracket F g ψ` is additive in the coefficient pair `g`. With `bracket_smul_left` it lets a
combination of generators be regrouped as one bracket per upper functional in `round_peel`. -/
theorem bracket_add_left (F : V →ₗ[B] (Fin 2 → M)) (g g' : Fin 2 → B) (ψ : Dual B M) :
    bracket F (g + g') ψ = bracket F g ψ + bracket F g' ψ := by
  rw [bracket, pairDual_add, LinearMap.add_comp]; rfl

/-- `bracket F g ψ` is homogeneous in the coefficient pair `g`; the scalar half of
`bracket_add_left`. -/
theorem bracket_smul_left (F : V →ₗ[B] (Fin 2 → M)) (a : B) (g : Fin 2 → B) (ψ : Dual B M) :
    bracket F (a • g) ψ = a • bracket F g ψ := by
  rw [bracket, pairDual_smul, LinearMap.smul_comp]; rfl

/-- The zero coefficient pair gives the zero functional. Used to drop the terms off one index
in `sum_bracket_single` and the zero terms of `round_peel`. -/
@[simp] theorem bracket_zero_left (F : V →ₗ[B] (Fin 2 → M)) (ψ : Dual B M) :
    bracket F (0 : Fin 2 → B) ψ = 0 := by
  rw [bracket, pairDual_zero, LinearMap.zero_comp]

/-- A table of coefficient pairs that is zero off one index sums to one bracket. -/
theorem sum_bracket_single {κ : Type*} [Fintype κ] [DecidableEq κ] (F : V →ₗ[B] (Fin 2 → M))
    (up : κ → Dual B M) (i₀ : κ) (g : Fin 2 → B) :
    ∑ i, bracket F ((Pi.single i₀ g : κ → Fin 2 → B) i) (up i) = bracket F g (up i₀) := by
  rw [Finset.sum_eq_single i₀]
  · rw [Pi.single_eq_same]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi, bracket_zero_left]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Reassembling a table from its two halves: entry `lam` is entry `Fin.tail lam` of the half
selected by the lowest bit `lam 0`. Used to check entrywise that a table built from halves has
its entries in `N`. -/
theorem unconsTable_symm_apply (L : ℕ) (p : Fin 2 → Tab L M) (lam : Fin (L + 1) → Fin 2) :
    (unconsTable (B := B) L).symm p lam = p (lam 0) (Fin.tail lam) := by
  have h := unconsTable_apply (B := B) L ((unconsTable (B := B) L).symm p) (lam 0) (Fin.tail lam)
  rw [LinearEquiv.apply_symm_apply, Fin.cons_self_tail] at h
  exact h.symm

/-- One round on a table: pair up on the lowest bit and fold the pair. -/
def fold1 {L : ℕ} (x : B) : Tab (L + 1) M →ₗ[B] Tab L M :=
  foldPair x ∘ₗ (unconsTable L).toLinearMap

/-- Folding all `L + 1` bits is one round `fold1` on the lowest bit followed by folding the
rest. This is how `level_peel` passes from a level to its later rounds. -/
theorem foldN_eq_comp_fold1 {L : ℕ} (x : Fin (L + 1) → B) :
    (foldN x : Tab (L + 1) M →ₗ[B] M) = foldN (Fin.tail x) ∘ₗ fold1 (x 0) :=
  foldN_succ_eq_comp x

/-- A table on no bits is its one value. -/
def tab0 : Tab 0 M ≃ₗ[B] M := LinearEquiv.funUnique (Fin 0 → Fin 2) B M

/-- On a table with no bits, folding is reading its one value. The base case of `level_peel`. -/
theorem foldN_eq_tab0 (x : Fin 0 → B) :
    (foldN x : Tab 0 M →ₗ[B] M) = (tab0 (B := B)).toLinearMap :=
  LinearMap.ext fun v => (foldN_zero x v).trans (congrArg v (Subsingleton.elim _ _))

/-- The functional of a tensor point: the tensor of `(1, a b)` over the lane bits `b`, lowest
bit first, times `ψ` on the values. `notes/coverage.md` writes `⊗_b (1, a_b)`. -/
def tens : {L : ℕ} → (Fin L → B) → Dual B M → Dual B (Tab L M)
  | 0, _, ψ => ψ ∘ₗ (tab0 (B := B)).toLinearMap
  | _ + 1, a, ψ => bracket (unconsTable _).toLinearMap ![1, a 0] (tens (Fin.tail a) ψ)

/-- The value of lane `lam` under `ρ`: one opened word of a column. -/
def openColumn {L : ℕ} (ρ : Dual B M) (lam : Fin L → Fin 2) : Dual B (Tab L M) :=
  ρ ∘ₗ LinearMap.proj lam

/-- An opened lane whose lowest bit is `b` is the bracket of `Pi.single b 1` with the opened
lane of the half table: the shape `round_peel` needs to treat opened lanes as upper functionals
paired with a coefficient. -/
theorem openColumn_cons {L : ℕ} (ρ : Dual B M) (b : Fin 2) (mu : Fin L → Fin 2) :
    openColumn ρ (Fin.cons b mu : Fin (L + 1) → Fin 2) =
      bracket (unconsTable L).toLinearMap (Pi.single b 1) (openColumn ρ mu) := by
  refine LinearMap.ext fun v => ?_
  fin_cases b <;> simp [openColumn, bracket_apply]

/-- The two halves of a functional of a table, as functionals of the half tables. For the weight
functional these are the even and the odd weights. -/
def halves {L : ℕ} (h : Dual B (Tab (L + 1) M)) : Fin 2 → Dual B (Tab L M) := fun b =>
  h ∘ₗ (unconsTable L).symm.toLinearMap ∘ₗ LinearMap.single B (fun _ : Fin 2 => Tab L M) b

/-- A functional of a table is recovered by pairing its two `halves` on the split table. This is
how `round_peel` and `Level0` write the weights `h` through their two halves. -/
theorem pairing_halves {L : ℕ} (h : Dual B (Tab (L + 1) M)) :
    pairing (halves h) ∘ₗ (unconsTable L).toLinearMap = h := by
  refine LinearMap.ext fun v => ?_
  have hv : (Pi.single 0 (unconsTable (B := B) L v 0) + Pi.single 1 (unconsTable (B := B) L v 1) :
      Fin 2 → Tab L M) = unconsTable (B := B) L v := by
    funext b
    fin_cases b <;> simp
  simp only [pairing, halves, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.coe_single, LinearEquiv.coe_coe]
  rw [← map_add, ← map_add, hv, LinearEquiv.symm_apply_apply]

end Ring

variable {B M : Type*} [Field B] [AddCommGroup M] [Module B M]

/-! ## The coins and the rounds of a level -/

/-- The challenges of a level with `L` rounds and `deep k` DEEP points in round `k`: the fold
challenges `x`, the batching scalars `scale` (`gamma[0]`) and `coeff` (`gamma[1..]`,
`pcs/beep/mod.rs:852-856`), and each DEEP point as a tensor point with directions `dir` and
base functional `base`. Round `k` reads `dir k m` on the bits above `k` only. -/
structure Coins (B M : Type*) [Field B] [AddCommGroup M] [Module B M] (L : ℕ)
    (deep : Fin L → ℕ) where
  /-- The fold challenge of each round. -/
  x : Fin L → B
  /-- The scalar that multiplies the weights after each round. -/
  scale : Fin L → B
  /-- The scalar of each DEEP point. -/
  coeff : (k : Fin L) → Fin (deep k) → B
  /-- The tensor directions of each DEEP point. -/
  dir : (k : Fin L) → Fin (deep k) → Fin L → B
  /-- The functional of the values at each DEEP point. -/
  base : (k : Fin L) → Fin (deep k) → Dual B M

/-- The coins of the rounds after the first. -/
def Coins.tail {L : ℕ} {deep : Fin (L + 1) → ℕ} (c : Coins B M (L + 1) deep) :
    Coins B M L (Fin.tail deep) where
  x := Fin.tail c.x
  scale := Fin.tail c.scale
  coeff := fun k m => c.coeff k.succ m
  dir := fun k m => Fin.tail (c.dir k.succ m)
  base := fun k m => c.base k.succ m

/-- A tensor point on `L` lane bits: its directions and its functional of the values. -/
abbrev Point (B M : Type*) [Field B] [AddCommGroup M] [Module B M] (L : ℕ) :=
  (Fin L → B) × Dual B M

/-- The functional of a tensor point. -/
def evalPt {L : ℕ} (p : Point B M L) : Dual B (Tab L M) := tens p.1 p.2

/-- A tensor point without its lowest bit: the upper functional of the point. -/
def tailPt {L : ℕ} (p : Point B M (L + 1)) : Point B M L := (Fin.tail p.1, p.2)

/-- A tensor point unfolds one bit: its functional is the bracket of `(1, a 0)` with the
functional of its upper point `tailPt p`. Definitional; stated to rewrite with. -/
theorem evalPt_eq_bracket {L : ℕ} (p : Point B M (L + 1)) :
    evalPt p = bracket (unconsTable L).toLinearMap ![1, p.1 0] (evalPt (tailPt p)) := rfl

section Round

variable {L : ℕ} {deep : Fin (L + 1) → ℕ}

/-- DEEP point `m` of the first round, as a tensor point of the folded table. -/
def deepPt (c : Coins B M (L + 1) deep) (m : Fin (deep 0)) : Point B M L :=
  (Fin.tail (c.dir 0 m), c.base 0 m)

/-- A DEEP value of the first round: the DEEP weights against the even (`b = 0`) or odd
(`b = 1`) half of the table (`pcs/beep/mod.rs:811-824`). -/
def deepRow (c : Coins B M (L + 1) deep) (m : Fin (deep 0)) (b : Fin 2) :
    Dual B (Tab (L + 1) M) :=
  bracket (unconsTable L).toLinearMap (Pi.single b 1) (evalPt (deepPt c m))

/-- The first sumcheck coefficient of a round with weights `h` (`pcs/beep/mod.rs:829`). -/
def coeffRow0 (h : Dual B (Tab (L + 1) M)) : Dual B (Tab (L + 1) M) :=
  coeffZero (halves h) ∘ₗ (unconsTable L).toLinearMap

/-- The second sumcheck coefficient of a round with weights `h` (`pcs/beep/mod.rs:830`). -/
def coeffRow2 (h : Dual B (Tab (L + 1) M)) : Dual B (Tab (L + 1) M) :=
  coeffTwo (halves h) ∘ₗ (unconsTable L).toLinearMap

/-- The weights after the first round: the folded weights times `scale`, plus the batched DEEP
weights (`bind_low` at `pcs/beep/mod.rs:846`, `batch_weights` at `:866`). -/
def stepWeight (c : Coins B M (L + 1) deep) (h : Dual B (Tab (L + 1) M)) : Dual B (Tab L M) :=
  c.scale 0 • foldPair (c.x 0) (halves h) + ∑ m, c.coeff 0 m • evalPt (deepPt c m)

/-- What the first round discloses, in transcript order: two values per DEEP point, then the
two sumcheck coefficients. -/
def roundRows (c : Coins B M (L + 1) deep) (h : Dual B (Tab (L + 1) M)) :
    List (Dual B (Tab (L + 1) M)) :=
  ((List.finRange (deep 0)).flatMap fun m => [deepRow c m 0, deepRow c m 1]) ++
    [coeffRow0 h, coeffRow2 h]

/-- One round discloses `2 * deep 0 + 2` values: two per DEEP point and two sumcheck
coefficients. The step of `length_foldRows`. -/
theorem length_roundRows (c : Coins B M (L + 1) deep) (h : Dual B (Tab (L + 1) M)) :
    (roundRows c h).length = 2 * deep 0 + 2 := by
  simp [roundRows, List.length_flatMap, mul_comm]

end Round

/-- The weights after all rounds of a level, as a functional of the folded table. -/
def endWeight : {L : ℕ} → {deep : Fin L → ℕ} → Coins B M L deep → Dual B (Tab L M) → Dual B M
  | 0, _, _, h => h ∘ₗ (tab0 (B := B)).symm.toLinearMap
  | _ + 1, _, c, h => endWeight c.tail (stepWeight c h)

/-- What the rounds of a level disclose, in transcript order, as functionals of the table
before the level. -/
def foldRows : {L : ℕ} → {deep : Fin L → ℕ} → Coins B M L deep → Dual B (Tab L M) →
    List (Dual B (Tab L M))
  | 0, _, _, _ => []
  | _ + 1, _, c, h =>
      roundRows c h ++ (foldRows c.tail (stepWeight c h)).map (· ∘ₗ fold1 (c.x 0))

/-- A level discloses `∑ k, (2 * deep k + 2)` values over its rounds. The row counts of the
view in `Disclosures` and `ColumnSlices` are sums of these. -/
theorem length_foldRows : ∀ {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep)
    (h : Dual B (Tab L M)), (foldRows c h).length = ∑ k, (2 * deep k + 2)
  | 0, _, _, _ => by simp [foldRows]
  | L + 1, deep, c, h => by
      rw [foldRows, List.length_append, List.length_map, length_roundRows, length_foldRows,
        Fin.sum_univ_succ]
      rfl

/-! ## The generators of a level and the public predicate -/

section Peel

variable {ι : Type*}

/-- The tables whose entries all lie in `N`. With `N` the values that the pads reach freely,
these are the slices of the note's Lemma T. -/
def cube (N : Submodule B M) (L : ℕ) : Submodule B (Tab L M) :=
  Submodule.pi Set.univ fun _ => N

/-- A single is carried to the next round if its direction on the folded bit is the fold
direction, or if another single has the same upper functional and another direction on that
bit. Two such singles span both halves, so one combination of them survives the fold. -/
def Carries {L : ℕ} (x : B) (S : Set (Point B M (L + 1))) (p : Point B M (L + 1)) : Prop :=
  skew x ![1, p.1 0] = 0 ∨
    ∃ p' ∈ S, evalPt (tailPt p') = evalPt (tailPt p) ∧ p'.1 0 ≠ p.1 0

/-- The singles of the next round: the DEEP points of this round and the carried singles. -/
def nextSingles {L : ℕ} {deep : Fin (L + 1) → ℕ} (c : Coins B M (L + 1) deep)
    (S : Set (Point B M (L + 1))) : Set (Point B M L) :=
  Set.range (deepPt c) ∪ tailPt '' {p | p ∈ S ∧ Carries (c.x 0) S p}

/-- The upper functionals of a round that come in pairs: the opened lanes and the DEEP points. -/
def pairUppers {L : ℕ} {deep : Fin (L + 1) → ℕ} (ρ : ι → Dual B M) (c : Coins B M (L + 1) deep) :
    Set (Dual B (Tab L M)) :=
  (Set.range fun p : ι × (Fin L → Fin 2) => openColumn (ρ p.1) p.2) ∪
    Set.range fun m => evalPt (deepPt c m)

/-- The distinct upper functionals of a round, without those of the weights: of the opened
lanes, of the DEEP points and of the singles `S`. Equal functionals are one element. -/
def uppers {L : ℕ} {deep : Fin (L + 1) → ℕ} (ρ : ι → Dual B M) (c : Coins B M (L + 1) deep)
    (S : Set (Point B M (L + 1))) : Set (Dual B (Tab L M)) :=
  pairUppers ρ c ∪ (fun p => evalPt (tailPt p)) '' S

/-- The functionals of the table that a round can contribute to the view: the opened lanes of
the columns `ρ`, the DEEP values, the singles `S`, the weights `h` and the two sumcheck
coefficients. -/
def roundGens {L : ℕ} {deep : Fin (L + 1) → ℕ} (ρ : ι → Dual B M) (c : Coins B M (L + 1) deep)
    (h : Dual B (Tab (L + 1) M)) (S : Set (Point B M (L + 1))) : Set (Dual B (Tab (L + 1) M)) :=
  (Set.range fun p : ι × (Fin (L + 1) → Fin 2) => openColumn (ρ p.1) p.2) ∪
    (Set.range fun p : Fin (deep 0) × Fin 2 => deepRow c p.1 p.2) ∪ evalPt '' S ∪
    {h, coeffRow0 h, coeffRow2 h}

/-- The span of the generators of a level with columns `ρ`, weights `h` and singles `S`: the
generators of the first round, and those of the later rounds on the folded table. After the
last round every functional of the value is a generator. -/
def Gen (ρ : ι → Dual B M) : {L : ℕ} → {deep : Fin L → ℕ} → Coins B M L deep →
    Dual B (Tab L M) → Set (Point B M L) → Submodule B (Dual B (Tab L M))
  | 0, _, _, _, _ => ⊤
  | _ + 1, _, c, h, S =>
      span B (roundGens ρ c h S) ⊔
        (Gen ρ c.tail (stepWeight c h) (nextSingles c S)).map (fold1 (c.x 0)).dualMap

/-- The public predicate of a level, for the values `N` that the pads reach: at each round the
fold challenge and the batching scalar are nonzero, and the distinct upper functionals together
with the even and the odd weights are linearly independent on the tables with entries in `N`.
This is the note's `(I_t)` with equal upper functionals grouped. -/
def Good (N : Submodule B M) (ρ : ι → Dual B M) : {L : ℕ} → {deep : Fin L → ℕ} →
    Coins B M L deep → Dual B (Tab L M) → Set (Point B M L) → Prop
  | 0, _, _, _, _ => True
  | L + 1, _, c, h, S =>
      c.x 0 ≠ 0 ∧ c.scale 0 ≠ 0 ∧
        LinearIndependent B (fun i : ↥(uppers ρ c S) ⊕ Fin 2 =>
          (Sum.elim (fun ψ : ↥(uppers ρ c S) => (ψ : Dual B (Tab L M))) (halves h) i).domRestrict
            (cube N L)) ∧
        Good N ρ c.tail (stepWeight c h) (nextSingles c S)

/-- Every opened lane is a generator of the level, at every round. -/
theorem openColumn_mem_Gen (ρ : ι → Dual B M) : ∀ {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep)
    (h : Dual B (Tab L M)) (S : Set (Point B M L)) (i : ι) (lam : Fin L → Fin 2),
    openColumn (ρ i) lam ∈ Gen ρ c h S
  | 0, _, _, _, _, _, _ => Submodule.mem_top
  | _ + 1, _, _, _, _, i, lam =>
      mem_sup_left (subset_span (Or.inl (Or.inl (Or.inl ⟨(i, lam), rfl⟩))))

/-- The functional of every single in `S` is a generator of the level. -/
theorem evalPt_mem_Gen (ρ : ι → Dual B M) : ∀ {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep)
    (h : Dual B (Tab L M)) (S : Set (Point B M L)) (p : Point B M L), p ∈ S →
    evalPt p ∈ Gen ρ c h S
  | 0, _, _, _, _, _, _ => Submodule.mem_top
  | _ + 1, _, _, _, _, p, hp =>
      mem_sup_left (subset_span (Or.inl (Or.inr ⟨p, hp, rfl⟩)))

/-- The weights `h` of a level are among its generators. With `openColumn_mem_Gen` and
`evalPt_mem_Gen` this places the disclosed rows inside `Gen` in `GoodS` and in `level_peel`. -/
theorem weight_mem_Gen (ρ : ι → Dual B M) : ∀ {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep)
    (h : Dual B (Tab L M)) (S : Set (Point B M L)), h ∈ Gen ρ c h S
  | 0, _, _, _, _ => Submodule.mem_top
  | _ + 1, _, _, _, _ => mem_sup_left (subset_span (Or.inr (Or.inl rfl)))

/-- The singles of the next round stay finite: the DEEP points of the round plus the image of
the carried singles. `level_peel` needs a finite `S` at every round to apply `round_peel`. -/
theorem nextSingles_finite {L : ℕ} {deep : Fin (L + 1) → ℕ} (c : Coins B M (L + 1) deep)
    {S : Set (Point B M (L + 1))} (hS : S.Finite) : (nextSingles c S).Finite :=
  (Set.finite_range _).union ((hS.subset fun _ hp => hp.1).image _)

/-- The tables with entries in `N` lie in the even slice of those that fold to zero. -/
theorem cube_le_evenSlice [CharP B 2] (N : Submodule B M) {L : ℕ} {x : B} (hx : x ≠ 0) :
    cube N L ≤ evenSlice (unconsTable (B := B) L).toLinearMap
      (cube N (L + 1) ⊓ ker (fold1 x)) := by
  intro u hu
  refine mem_evenSlice.mpr ⟨(unconsTable (B := B) L).symm ![u, ((1 + x) / x) • u],
    Submodule.mem_inf.mpr ⟨?_, LinearMap.mem_ker.mpr ?_⟩, ?_⟩
  · refine Submodule.mem_pi.mpr fun lam _ => ?_
    rw [unconsTable_symm_apply]
    have h2 : ∀ b : Fin 2, (![u, ((1 + x) / x) • u] b) (Fin.tail lam) ∈ N := by
      intro b
      fin_cases b
      · exact Submodule.mem_pi.mp hu _ trivial
      · exact N.smul_mem _ (Submodule.mem_pi.mp hu _ trivial)
    exact h2 _
  · rw [fold1, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, foldPair_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul, mul_div_cancel₀ _ hx]
    rw [← add_smul, CharTwo.add_self_eq_zero, zero_smul]
  · rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rfl

/-- **One round of the peeling of a level.** If the fold challenge and the batching scalar are
nonzero and the distinct upper functionals with the two halves of the weights are independent on
the tables with entries in `N`, then a combination of the generators of the round that vanishes
on the tables with entries in `N` that fold to zero is a generator of the later rounds on the
folded table. -/
theorem round_peel [CharP B 2] [Finite ι] (N : Submodule B M) {L : ℕ} {deep : Fin (L + 1) → ℕ}
    (ρ : ι → Dual B M) (c : Coins B M (L + 1) deep) (h : Dual B (Tab (L + 1) M))
    (S : Set (Point B M (L + 1))) (hS : S.Finite) (hx : c.x 0 ≠ 0) (hs : c.scale 0 ≠ 0)
    (hind : LinearIndependent B (fun i : ↥(uppers ρ c S) ⊕ Fin 2 =>
      (Sum.elim (fun ψ : ↥(uppers ρ c S) => (ψ : Dual B (Tab L M))) (halves h) i).domRestrict
        (cube N L))) :
    span B (roundGens ρ c h S) ⊓ (cube N (L + 1) ⊓ ker (fold1 (c.x 0))).dualAnnihilator ≤
      (Gen ρ c.tail (stepWeight c h) (nextSingles c S)).map (fold1 (c.x 0)).dualMap := by
  classical
  set F : Tab (L + 1) M →ₗ[B] (Fin 2 → Tab L M) := (unconsTable L).toLinearMap with hF
  set Y : Submodule B (Tab (L + 1) M) := cube N (L + 1) ⊓ ker (fold1 (c.x 0)) with hY
  set G' := Gen ρ c.tail (stepWeight c h) (nextSingles c S) with hG'
  have hUfin : (uppers ρ c S).Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union (hS.image _)
  have : Finite ↥(uppers ρ c S) := hUfin.to_subtype
  cases nonempty_fintype ↥(uppers ρ c S)
  have hind' := linearIndependent_domRestrict_mono (cube_le_evenSlice N hx) hind
  -- Every combination of generators is a sum of brackets over the distinct upper functionals.
  let Tf : (↥(uppers ρ c S) → Fin 2 → B) → (Fin 2 → Fin 2 → B) → Dual B (Tab (L + 1) M) :=
    fun gU gW => ∑ ψ, bracket F (gU ψ) ψ.val +
      (bracket F (gW 0) (halves h 0) + bracket F (gW 1) (halves h 1))
  let ok : (↥(uppers ρ c S) → Fin 2 → B) → (Fin 2 → Fin 2 → B) → Prop := fun gU gW =>
    (∀ ψ : ↥(uppers ρ c S), ψ.val ∉ pairUppers ρ c → gU ψ ∈ span B
      ((fun p : Point B M (L + 1) => ![1, p.1 0]) '' {p | p ∈ S ∧ evalPt (tailPt p) = ψ.val})) ∧
      gW 0 1 = gW 1 0
  have hone : ∀ (ψ₀ : ↥(uppers ρ c S)) (g : Fin 2 → B), (ψ₀.val ∈ pairUppers ρ c ∨ g ∈ span B
      ((fun p : Point B M (L + 1) => ![1, p.1 0]) '' {p | p ∈ S ∧ evalPt (tailPt p) = ψ₀.val})) →
      ok (Pi.single ψ₀ g) 0 ∧ Tf (Pi.single ψ₀ g) 0 = bracket F g ψ₀.val := by
    intro ψ₀ g hg
    refine ⟨⟨fun ψ hψ => ?_, rfl⟩, ?_⟩
    · by_cases e : ψ = ψ₀
      · subst e
        rw [Pi.single_eq_same]
        exact hg.resolve_left hψ
      · rw [Pi.single_eq_of_ne e]
        exact zero_mem _
    · simp only [Tf, Pi.zero_apply, bracket_zero_left, add_zero]
      exact sum_bracket_single F (fun ψ : ↥(uppers ρ c S) => ψ.val) ψ₀ g
  have hrep : ∀ r ∈ span B (roundGens ρ c h S), ∃ gU gW, ok gU gW ∧ r = Tf gU gW := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem r hr =>
        rcases hr with ((⟨⟨i, lam⟩, rfl⟩ | ⟨⟨m, b⟩, rfl⟩) | ⟨p, hp, rfl⟩) | hr
        · have hmem : openColumn (ρ i) (Fin.tail lam) ∈ uppers ρ c S :=
            Or.inl (Or.inl ⟨(i, Fin.tail lam), rfl⟩)
          obtain ⟨h1, h2⟩ := hone ⟨_, hmem⟩ (Pi.single (lam 0) 1)
            (Or.inl (Or.inl ⟨(i, Fin.tail lam), rfl⟩))
          refine ⟨_, _, h1, ?_⟩
          rw [h2, ← openColumn_cons, Fin.cons_self_tail]
        · have hmem : evalPt (deepPt c m) ∈ uppers ρ c S := Or.inl (Or.inr ⟨m, rfl⟩)
          obtain ⟨h1, h2⟩ := hone ⟨_, hmem⟩ (Pi.single b 1) (Or.inl (Or.inr ⟨m, rfl⟩))
          exact ⟨_, _, h1, h2.symm⟩
        · have hmem : evalPt (tailPt p) ∈ uppers ρ c S := Or.inr ⟨p, hp, rfl⟩
          obtain ⟨h1, h2⟩ := hone ⟨_, hmem⟩ ![1, p.1 0]
            (Or.inr (subset_span ⟨p, ⟨hp, rfl⟩, rfl⟩))
          exact ⟨_, _, h1, h2.symm⟩
        · rcases hr with rfl | rfl | rfl
          · refine ⟨0, ![![1, 0], ![0, 1]], ⟨fun ψ _ => zero_mem _, rfl⟩, ?_⟩
            simp only [Tf, Pi.zero_apply, bracket_zero_left, Finset.sum_const_zero, zero_add,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [bracket, bracket, ← LinearMap.add_comp, ← pairing_eq_pairDual]
            exact (pairing_halves r).symm
          · refine ⟨0, ![![1, 0], 0], ⟨fun ψ _ => zero_mem _, rfl⟩, ?_⟩
            simp only [Tf, Pi.zero_apply, bracket_zero_left, Finset.sum_const_zero, zero_add,
              Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
            rw [bracket, ← coeffZero_eq_pairDual]
            rfl
          · refine ⟨0, ![![1, 1], ![1, 1]], ⟨fun ψ _ => zero_mem _, rfl⟩, ?_⟩
            simp only [Tf, Pi.zero_apply, bracket_zero_left, Finset.sum_const_zero, zero_add,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [bracket, bracket, ← LinearMap.add_comp, ← pairDual_add_right,
              ← coeffTwo_eq_pairDual]
            rfl
    | zero =>
        refine ⟨0, 0, ⟨fun ψ _ => zero_mem _, rfl⟩, ?_⟩
        simp [Tf]
    | add r₁ r₂ _ _ ih₁ ih₂ =>
        obtain ⟨gU₁, gW₁, ⟨hU₁, hW₁⟩, rfl⟩ := ih₁
        obtain ⟨gU₂, gW₂, ⟨hU₂, hW₂⟩, rfl⟩ := ih₂
        refine ⟨gU₁ + gU₂, gW₁ + gW₂, ⟨fun ψ hψ => add_mem (hU₁ ψ hψ) (hU₂ ψ hψ), ?_⟩, ?_⟩
        · simp only [Pi.add_apply, hW₁, hW₂]
        · simp only [Tf, Pi.add_apply, bracket_add_left, Finset.sum_add_distrib]
          abel
    | smul a r _ ih =>
        obtain ⟨gU, gW, ⟨hU, hW⟩, rfl⟩ := ih
        refine ⟨a • gU, a • gW, ⟨fun ψ hψ => smul_mem _ _ (hU ψ hψ), ?_⟩, ?_⟩
        · simp only [Pi.smul_apply, hW]
        · simp only [Tf, Pi.smul_apply, bracket_smul_left, smul_add, Finset.smul_sum]
  rintro r ⟨hr, hann⟩
  obtain ⟨gU, gW, ⟨hokU, hokW⟩, rfl⟩ := hrep r hr
  -- The peeling step: every coefficient pair is parallel to the fold direction.
  have hvan : ∀ y ∈ Y, (∑ i : ↥(uppers ρ c S) ⊕ Fin 2, bracket F (Sum.elim gU gW i)
      (Sum.elim (fun ψ : ↥(uppers ρ c S) => (ψ : Dual B (Tab L M))) (halves h) i)) y = 0 := by
    intro y hy
    have h0 := (mem_dualAnnihilator _).mp hann y hy
    simpa [Tf, Fintype.sum_sum_type, Fin.sum_univ_two] using h0
  have hsk := (peel_fold hx F Y inf_le_right _ hind' _).mp hvan
  have hterm : ∀ (g : Fin 2 → B) (ψ : Dual B (Tab L M)), skew (c.x 0) g = 0 → ψ ∈ G' →
      bracket F g ψ ∈ G'.map (fold1 (c.x 0)).dualMap := by
    intro g ψ hg hψ
    have : bracket F g ψ = (g 0 + g 1) • (fold1 (c.x 0)).dualMap ψ := by
      rw [bracket, pairDual_of_skew_eq_zero hg, LinearMap.smul_comp]
      rfl
    rw [this]
    exact smul_mem _ _ (mem_map_of_mem hψ)
  refine add_mem (sum_mem fun ψ _ => ?_) ?_
  · have hskψ : skew (c.x 0) (gU ψ) = 0 := hsk (Sum.inl ψ)
    by_cases hp : ψ.val ∈ pairUppers ρ c
    · refine hterm _ _ hskψ ?_
      rcases hp with ⟨⟨i, lam⟩, e⟩ | ⟨m, e⟩
      · rw [← e]
        exact openColumn_mem_Gen ρ _ _ _ i lam
      · rw [← e]
        exact evalPt_mem_Gen ρ _ _ _ _ (Or.inl ⟨m, rfl⟩)
    · by_cases hc : ∃ p ∈ S, evalPt (tailPt p) = ψ.val ∧ Carries (c.x 0) S p
      · obtain ⟨p, hpS, e, hcar⟩ := hc
        refine hterm _ _ hskψ ?_
        rw [← e]
        exact evalPt_mem_Gen ρ _ _ _ _ (Or.inr ⟨p, ⟨hpS, hcar⟩, rfl⟩)
      · have hzero : gU ψ = 0 := by
          obtain ⟨p₀, hp₀, e₀⟩ : ∃ p₀ ∈ S, evalPt (tailPt p₀) = ψ.val :=
            (ψ.property.resolve_left hp)
          have hdead : ¬ Carries (c.x 0) S p₀ := fun hcar => hc ⟨p₀, hp₀, e₀, hcar⟩
          have hle : span B ((fun p : Point B M (L + 1) => ![1, p.1 0]) ''
              {p | p ∈ S ∧ evalPt (tailPt p) = ψ.val}) ≤ span B {![1, p₀.1 0]} := by
            refine span_le.mpr ?_
            rintro _ ⟨p, ⟨hpS, e⟩, rfl⟩
            have : p.1 0 = p₀.1 0 := by
              by_contra hne
              exact hdead (Or.inr ⟨p, hpS, e.trans e₀.symm, hne⟩)
            refine SetLike.mem_coe.mpr ?_
            simp only [this]
            exact mem_span_singleton_self _
          obtain ⟨t, ht⟩ := mem_span_singleton.mp (hle (hokU ψ hp))
          have h1 : t * skew (c.x 0) ![1, p₀.1 0] = 0 := by
            rw [← skew_smul, ht]
            exact hskψ
          have h2 : skew (c.x 0) ![1, p₀.1 0] ≠ 0 := fun h0 => hdead (Or.inl h0)
          rw [← ht, (mul_eq_zero.mp h1).resolve_right h2, zero_smul]
        rw [hzero, bracket_zero_left]
        exact zero_mem _
  · -- The weights: the two halves combine to the folded weights on the folded table.
    have hsk0 : skew (c.x 0) (gW 0) = 0 := hsk (Sum.inr 0)
    have hsk1 : skew (c.x 0) (gW 1) = 0 := hsk (Sum.inr 1)
    have hfold : foldPair (c.x 0) (halves h) ∈ G' := by
      have : foldPair (c.x 0) (halves h) =
          (c.scale 0)⁻¹ • (stepWeight c h - ∑ m, c.coeff 0 m • evalPt (deepPt c m)) := by
        rw [stepWeight, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hs, one_smul]
      rw [this]
      exact smul_mem _ _ (sub_mem (weight_mem_Gen ρ _ _ _) (sum_mem fun m _ => smul_mem _ _
        (evalPt_mem_Gen ρ _ _ _ _ (Or.inl ⟨m, rfl⟩))))
    have hcomb : ∀ cc : B, gW 0 0 + gW 0 1 = cc * (1 + c.x 0) → gW 1 0 + gW 1 1 = cc * c.x 0 →
        bracket F (gW 0) (halves h 0) + bracket F (gW 1) (halves h 1) =
          cc • (fold1 (c.x 0)).dualMap (foldPair (c.x 0) (halves h)) := by
      intro cc e0 e1
      rw [bracket, bracket, pairDual_of_skew_eq_zero hsk0, pairDual_of_skew_eq_zero hsk1, e0, e1]
      refine LinearMap.ext fun v => ?_
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.dualMap_apply, foldPair_apply, smul_eq_mul, fold1, hF]
      ring
    have e0 : gW 0 0 + gW 0 1 = (gW 1 0 + gW 1 1) / c.x 0 * (1 + c.x 0) := by
      rw [div_mul_eq_mul_div, eq_div_iff hx]
      simp only [skew] at hsk0 hsk1
      linear_combination hsk0 - hsk1 - hokW - gW 1 0 * CharTwo.two_eq_zero (R := B)
    rw [hcomb _ e0 (div_mul_cancel₀ _ hx).symm]
    exact smul_mem _ _ (mem_map_of_mem hfold)

/-- **The peeling of a level.** Under `Good`, a functional in the span of the generators of a
level that vanishes on the tables with entries in `N` that fold to zero factors through the
folds of the level. -/
theorem level_peel [CharP B 2] [Finite ι] (N : Submodule B M) (ρ : ι → Dual B M) :
    ∀ {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep) (h : Dual B (Tab L M))
      (S : Set (Point B M L)), S.Finite → Good N ρ c h S →
      Gen ρ c h S ⊓ (cube N L ⊓ ker (foldN c.x)).dualAnnihilator ≤ range (foldN c.x).dualMap
  | 0, _, c, _, _, _, _ => by
      intro φ _
      refine ⟨φ ∘ₗ (tab0 (B := B)).symm.toLinearMap, ?_⟩
      rw [foldN_eq_tab0]
      exact LinearMap.ext fun v => congrArg φ ((tab0 (B := B)).symm_apply_apply v)
  | L + 1, deep, c, h, S, hS, hgood => by
      obtain ⟨hx, hs, hind, hnext⟩ := hgood
      rintro φ ⟨hφ, hann⟩
      obtain ⟨r, hr, q, hq, rfl⟩ := Submodule.mem_sup.mp hφ
      obtain ⟨φ₁, hφ₁, rfl⟩ := hq
      have hfold : (foldN c.x : Tab (L + 1) M →ₗ[B] M) =
          foldN c.tail.x ∘ₗ fold1 (c.x 0) := foldN_eq_comp_fold1 c.x
      -- The part from the first round vanishes on the tables of `N` that the round folds to 0.
      have hrann : r ∈ (cube N (L + 1) ⊓ ker (fold1 (c.x 0))).dualAnnihilator := by
        refine (mem_dualAnnihilator _).mpr fun y hy => ?_
        have hy' : y ∈ cube N (L + 1) ⊓ ker (foldN c.x) := by
          refine Submodule.mem_inf.mpr ⟨hy.1, LinearMap.mem_ker.mpr ?_⟩
          rw [hfold, LinearMap.comp_apply, LinearMap.mem_ker.mp hy.2, map_zero]
        have h0 := (mem_dualAnnihilator _).mp hann y hy'
        rw [LinearMap.add_apply, LinearMap.dualMap_apply, LinearMap.mem_ker.mp hy.2, map_zero,
          add_zero] at h0
        exact h0
      obtain ⟨φ₂, hφ₂, rfl⟩ := round_peel N ρ c h S hS hx hs hind ⟨hr, hrann⟩
      have hsum : φ₂ + φ₁ ∈ Gen ρ c.tail (stepWeight c h) (nextSingles c S) ⊓
          (cube N L ⊓ ker (foldN c.tail.x)).dualAnnihilator := by
        refine ⟨add_mem hφ₂ hφ₁, (mem_dualAnnihilator _).mpr fun u hu => ?_⟩
        set y : Tab (L + 1) M := (unconsTable (B := B) L).symm fun _ => u with hy
        have hy1 : fold1 (c.x 0) y = u := by
          rw [fold1, LinearMap.comp_apply, LinearEquiv.coe_coe, hy, LinearEquiv.apply_symm_apply]
          exact foldPair_replicated _ fun _ => rfl
        have hy2 : y ∈ cube N (L + 1) ⊓ ker (foldN c.x) := by
          refine Submodule.mem_inf.mpr ⟨Submodule.mem_pi.mpr fun lam _ => ?_,
            LinearMap.mem_ker.mpr ?_⟩
          · rw [hy, unconsTable_symm_apply]
            exact Submodule.mem_pi.mp hu.1 _ trivial
          · rw [hfold, LinearMap.comp_apply, hy1]
            exact LinearMap.mem_ker.mp hu.2
        have h0 := (mem_dualAnnihilator _).mp hann y hy2
        rw [LinearMap.add_apply, LinearMap.dualMap_apply, LinearMap.dualMap_apply, hy1] at h0
        rw [LinearMap.add_apply]
        exact h0
      obtain ⟨ψ, hψ⟩ := level_peel N ρ c.tail (stepWeight c h) (nextSingles c S)
        (nextSingles_finite c hS) hnext hsum
      refine ⟨ψ, ?_⟩
      rw [hfold, ← map_add, ← hψ]
      rfl

end Peel

end PQZcash.Hinoki.ZK.Level
