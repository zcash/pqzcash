module

public import PQZcash.Hinoki.ZK.Level

@[expose] public section

/-!
# A level read through a map of its values

A level of the opening (`Level.lean`) works on tables with values in a module `M'`. Let
`e : M → M'` be linear, and read every table of `M` through `e`, entry by entry
(`LinearMap.compLeft e`). This file shows that what the level discloses, read this way, is what
the level discloses for the coins whose functionals of the values are read through `e`
(`Coins.comap`). With `e` the extension of a final vector by zeros, this is how the disclosures
of the Rust's message relate to those of the prefix model (`ZeroSuffixRows.lean`).

## Results

* `tens_comp`, `openColumn_comp`, `fold1_comp`: the functional of a tensor point, an opened lane
  and one fold commute with reading the values through `e`.
* `stepWeight_comap`, `roundRows_comap`, `endWeight_comap`, `foldRows_comap`: the weights after
  a round, the rows of a round, the weights after a level and the rows of a level, for the coins
  `c.comap e` and the weights `h ∘ compLeft e`, are those for `c` and `h`, read through `e`.

Every statement holds for any `e` and any coins: no hypothesis on either.
-/

namespace PQZcash.Hinoki.ZK.Level

open LinearMap Module Fold Peel

section Ring

variable {B M M' : Type*} [CommRing B] [AddCommGroup M] [Module B M] [AddCommGroup M']
  [Module B M'] (e : M →ₗ[B] M')

/-- Splitting a table on its lowest bit commutes with a map of the values. Definitional; the
step of `bracket_comp`. -/
theorem unconsTable_compLeft (L : ℕ) (v : Tab (L + 1) M) :
    unconsTable (B := B) L (LinearMap.compLeft e (Fin (L + 1) → Fin 2) v) =
      LinearMap.compLeft (LinearMap.compLeft e (Fin L → Fin 2)) (Fin 2)
        (unconsTable (B := B) L v) :=
  rfl

/-- Reassembling a table from its halves commutes with a map of the values. The step of
`halves_comp`. -/
theorem compLeft_unconsTable_symm (L : ℕ) (p : Fin 2 → Tab L M) :
    LinearMap.compLeft e (Fin (L + 1) → Fin 2) ((unconsTable (B := B) L).symm p) =
      (unconsTable (B := B) L).symm fun b => LinearMap.compLeft e _ (p b) := by
  funext lam
  simp only [LinearMap.compLeft_apply, Function.comp_apply, unconsTable_symm_apply]

/-- A bracket on the split table, read through `e`, is the bracket of the functional read
through `e`. The step of `tens_comp` and of `deepRow_comap`. -/
theorem bracket_comp (L : ℕ) (g : Fin 2 → B) (ψ : Dual B (Tab L M')) :
    bracket (unconsTable L).toLinearMap g ψ ∘ₗ LinearMap.compLeft e (Fin (L + 1) → Fin 2) =
      bracket (unconsTable L).toLinearMap g (ψ ∘ₗ LinearMap.compLeft e _) :=
  LinearMap.ext fun _ => rfl

/-- **The functional of a tensor point does not see how the values are read.** Read through
`e`, the tensor of the directions `a` with `ψ` is the tensor of `a` with `ψ ∘ e`. -/
theorem tens_comp : ∀ {L : ℕ} (a : Fin L → B) (ψ : Dual B M'),
    tens a ψ ∘ₗ LinearMap.compLeft e (Fin L → Fin 2) = tens a (ψ ∘ₗ e)
  | 0, _, _ => LinearMap.ext fun _ => rfl
  | L + 1, a, ψ => by
      rw [tens, tens, bracket_comp, tens_comp]

/-- An opened lane, read through `e`, is the lane opened by the column read through `e`. -/
theorem openColumn_comp {L : ℕ} (ρ : Dual B M') (lam : Fin L → Fin 2) :
    openColumn ρ lam ∘ₗ LinearMap.compLeft e (Fin L → Fin 2) = openColumn (ρ ∘ₗ e) lam :=
  LinearMap.ext fun _ => rfl

/-- The halves of a functional read through `e` are its halves read through `e`. The step of
`stepWeight_comap` and of the sumcheck rows. -/
theorem halves_comp {L : ℕ} (h : Dual B (Tab (L + 1) M')) (b : Fin 2) :
    halves (h ∘ₗ LinearMap.compLeft e _) b = halves h b ∘ₗ LinearMap.compLeft e _ := by
  refine LinearMap.ext fun u => ?_
  simp only [halves, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_single,
    compLeft_unconsTable_symm]
  congr 2
  funext c
  exact Pi.apply_single (fun _ => LinearMap.compLeft e _) (fun _ => map_zero _) b u c

/-- The folded weights of a round, read through `e`. -/
theorem foldPair_halves_comp {L : ℕ} (x : B) (h : Dual B (Tab (L + 1) M')) :
    foldPair x (halves (h ∘ₗ LinearMap.compLeft e _)) =
      foldPair x (halves h) ∘ₗ LinearMap.compLeft e _ := by
  rw [foldPair_apply, foldPair_apply, halves_comp, halves_comp, LinearMap.add_comp,
    LinearMap.smul_comp, LinearMap.smul_comp]

/-- **One fold commutes with a map of the values**: folding the lowest bit is a combination of
the entries. -/
theorem fold1_comp {L : ℕ} (x : B) :
    fold1 x ∘ₗ LinearMap.compLeft e (Fin (L + 1) → Fin 2) =
      LinearMap.compLeft e (Fin L → Fin 2) ∘ₗ fold1 (M := M) x := by
  refine LinearMap.ext fun v => funext fun mu => ?_
  simp [fold1, foldPair_apply]

end Ring

variable {B M M' : Type*} [Field B] [AddCommGroup M] [Module B M] [AddCommGroup M']
  [Module B M'] (e : M →ₗ[B] M')

/-- The coins of a level on tables of `M'`, read on tables of `M` through `e`: the same
challenges and directions, and every functional of the values composed with `e`. -/
def Coins.comap {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M' L deep) : Coins B M L deep where
  x := c.x
  scale := c.scale
  coeff := c.coeff
  dir := c.dir
  base k m := c.base k m ∘ₗ e

/-- The first sumcheck coefficient of the weights read through `e` is the coefficient read
through `e`. -/
theorem coeffRow0_comp {L : ℕ} (h : Dual B (Tab (L + 1) M')) :
    coeffRow0 (h ∘ₗ LinearMap.compLeft e _) = coeffRow0 h ∘ₗ LinearMap.compLeft e _ := by
  refine LinearMap.ext fun v => ?_
  simp only [coeffRow0, coeffZero, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.proj_apply, halves_comp]
  rfl

/-- The second sumcheck coefficient of the weights read through `e` is the coefficient read
through `e`. -/
theorem coeffRow2_comp {L : ℕ} (h : Dual B (Tab (L + 1) M')) :
    coeffRow2 (h ∘ₗ LinearMap.compLeft e _) = coeffRow2 h ∘ₗ LinearMap.compLeft e _ := by
  refine LinearMap.ext fun v => ?_
  simp only [coeffRow2, coeffTwo, LinearMap.comp_apply, LinearEquiv.coe_coe, halfSum_apply,
    halves_comp, LinearMap.add_apply, map_add]
  rfl

/-- The functional of a tensor point, read through `e`, is that of the point whose functional
of the values is read through `e`. -/
theorem evalPt_comp {L : ℕ} (p : Point B M' L) :
    evalPt p ∘ₗ LinearMap.compLeft e (Fin L → Fin 2) = evalPt ((p.1, p.2 ∘ₗ e) : Point B M L) :=
  tens_comp e p.1 p.2

/-- The later rounds of the coins read through `e` are the later rounds read through `e`.
Definitional; stated to rewrite with in `foldRows_comap` and `endWeight_comap`. -/
theorem Coins.comap_tail {L : ℕ} {deep : Fin (L + 1) → ℕ} (c : Coins B M' (L + 1) deep) :
    (c.comap e).tail = c.tail.comap e :=
  rfl

/-- A DEEP value of the coins read through `e` is the DEEP value read through `e`. -/
theorem deepRow_comap {L : ℕ} {deep : Fin (L + 1) → ℕ} (c : Coins B M' (L + 1) deep)
    (m : Fin (deep 0)) (b : Fin 2) :
    deepRow (c.comap e) m b = deepRow c m b ∘ₗ LinearMap.compLeft e _ := by
  rw [deepRow, deepRow, bracket_comp, evalPt_comp]
  rfl

/-- **The weights after a round, read through `e`.** For the coins `c.comap e` and the weights
`h ∘ compLeft e`, the next weights are those of `c` and `h`, read through `e`. -/
theorem stepWeight_comap {L : ℕ} {deep : Fin (L + 1) → ℕ} (c : Coins B M' (L + 1) deep)
    (h : Dual B (Tab (L + 1) M')) :
    stepWeight (c.comap e) (h ∘ₗ LinearMap.compLeft e _) =
      stepWeight c h ∘ₗ LinearMap.compLeft e _ := by
  refine LinearMap.ext fun v => ?_
  rw [stepWeight, stepWeight, foldPair_halves_comp]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  congr 1
  refine Finset.sum_congr rfl fun m _ => congrArg _ ?_
  exact (LinearMap.congr_fun (evalPt_comp e (deepPt c m)) v).symm

/-- **The rows of a round, read through `e`**, are the rows of the round for the coins and the
weights read through `e`. -/
theorem roundRows_comap {L : ℕ} {deep : Fin (L + 1) → ℕ} (c : Coins B M' (L + 1) deep)
    (h : Dual B (Tab (L + 1) M')) :
    (roundRows c h).map (· ∘ₗ LinearMap.compLeft e _) =
      roundRows (c.comap e) (h ∘ₗ LinearMap.compLeft e _) := by
  simp only [roundRows, List.map_append, List.map_flatMap, List.map_cons, List.map_nil,
    deepRow_comap, coeffRow0_comp, coeffRow2_comp]

/-- **The weights after a level, read through `e`.** For the coins `c.comap e` and the weights
`h ∘ compLeft e`, the weights after the last round are those of `c` and `h` composed with `e`.
This carries the weights of level 0 into the batch at the switch. -/
theorem endWeight_comap : ∀ {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M' L deep)
    (h : Dual B (Tab L M')),
    endWeight (c.comap e) (h ∘ₗ LinearMap.compLeft e _) = endWeight c h ∘ₗ e
  | 0, _, _, _ => LinearMap.ext fun _ => rfl
  | _ + 1, _, c, h => by
      rw [endWeight, endWeight, Coins.comap_tail, stepWeight_comap, endWeight_comap c.tail]

/-- **The rows of a level, read through `e`.** Everything the rounds of a level disclose about
tables of `M'`, read on tables of `M` through `e`, is what they disclose for the coins
`c.comap e` and the weights `h ∘ compLeft e`, in the same order. -/
theorem foldRows_comap : ∀ {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M' L deep)
    (h : Dual B (Tab L M')),
    (foldRows c h).map (· ∘ₗ LinearMap.compLeft e _) =
      foldRows (c.comap e) (h ∘ₗ LinearMap.compLeft e _)
  | 0, _, _, _ => rfl
  | _ + 1, _, c, h => by
      rw [foldRows, foldRows, List.map_append, roundRows_comap, stepWeight_comap,
        Coins.comap_tail, ← foldRows_comap c.tail, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun φ _ => ?_
      simp only [Function.comp_apply, LinearMap.comp_assoc, fold1_comp]
      rfl

end PQZcash.Hinoki.ZK.Level
