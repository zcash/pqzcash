module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-!
# A checker for linear independence, by elimination

The public predicate of the placement S has parts that ask for the linear independence of a
finite family of functionals on a subspace (`Level0.Indep`, `Level.Good`). This file gives the
test that a prover would run for such a part, and proves that a passing test implies
independence. The test is Gaussian elimination without division.

## Objects

A row is a list of field elements, read as the vector `vec r` that is `0` past the end of the
list. `indepCheck rows` takes the first row, finds its first nonzero entry `a` at index `j`,
replaces every later row `r` by `a • r - r j • p`, and goes on with the later rows. It returns
`false` when it meets a zero row.

## What is proved

* `linearIndependent_of_indepCheck`: if `indepCheck rows = true`, the vectors of the rows are
  linearly independent.
* `linearIndependent_domRestrict_of_indepCheck`, `linearIndependent_domRestrict_of_keyed`: so
  are functionals on a subspace `U` whose values on some vectors of `U` are distinct rows of a
  passing list. This is the form the public predicate uses.

Only this direction is proved. A list of independent rows also passes, since each step keeps
the span of the rows up to the pivot row, but that is not shown here and nothing depends on it.
-/

namespace PQZcash.Hinoki.ZK.RankCheck

open Module

variable {B : Type*}

/-! ## The elimination -/

section Defs

variable [Field B]

/-- The vector of a row: entry `j` of the list, and `0` past its end. -/
def vec (r : List B) : ℕ → B := fun j => r.getD j 0

/-- The row `a • r - b • p`, entry by entry. A shorter row counts as padded with zeros. -/
def comb (a b : B) : List B → List B → List B
  | [], r => r.map (a * ·)
  | x :: p, [] => (-(b * x)) :: comb a b p []
  | x :: p, y :: r => (a * y - b * x) :: comb a b p r

variable [DecidableEq B]

/-- The first nonzero entry of a row, with its index. -/
def pivot : List B → Option (ℕ × B)
  | [] => none
  | x :: p => if x = 0 then (pivot p).map fun q => (q.1 + 1, q.2) else some (0, x)

/-- Elimination on the first `n` rows: the first row must have a nonzero entry, which is then
cleared from the later rows. With `n = 0` the list must be empty. -/
def indepAux : ℕ → List (List B) → Bool
  | 0, rows => rows.isEmpty
  | _ + 1, [] => true
  | n + 1, p :: rest =>
      match pivot p with
      | none => false
      | some (j, a) => indepAux n (rest.map fun r => comb a (r.getD j 0) p r)

/-- The test of linear independence of a list of rows, by elimination without division. -/
def indepCheck (rows : List (List B)) : Bool := indepAux rows.length rows

end Defs

/-! ## Soundness -/

section Sound

variable [Field B]

/-- The empty row is the zero vector. -/
theorem vec_nil : vec ([] : List B) = 0 := by
  funext j
  simp [vec]

/-- Entry `0` of the vector of `x :: r` is `x`. -/
theorem vec_cons_zero (x : B) (r : List B) : vec (x :: r) 0 = x := rfl

/-- Entry `j + 1` of the vector of `x :: r` is entry `j` of the vector of `r`. -/
theorem vec_cons_succ (x : B) (r : List B) (j : ℕ) : vec (x :: r) (j + 1) = vec r j := rfl

/-- Scaling the entries of a row scales its vector. With the three lemmas above it gives
`vec_comb`: `comb` computes `a • r - b • p` on vectors. -/
theorem vec_map_mul (a : B) (r : List B) : vec (r.map (a * ·)) = a • vec r := by
  funext j
  induction r generalizing j with
  | nil => simp [vec]
  | cons y r ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

/-- The vector of `comb a b p r` is `a • vec r - b • vec p`. -/
theorem vec_comb (a b : B) (p r : List B) : vec (comb a b p r) = a • vec r - b • vec p := by
  induction p generalizing r with
  | nil => rw [comb, vec_map_mul, vec_nil, smul_zero, sub_zero]
  | cons x p ih =>
    cases r with
    | nil =>
      funext j
      cases j with
      | zero => simp [comb, vec_cons_zero, vec_nil]
      | succ j =>
        have h := congrFun (ih []) j
        simp only [comb, vec_cons_succ]
        rw [h]
        simp [vec_nil, vec_cons_succ]
    | cons y r =>
      funext j
      cases j with
      | zero => simp [comb, vec_cons_zero]
      | succ j =>
        have h := congrFun (ih r) j
        simp only [comb, vec_cons_succ]
        rw [h]
        simp [vec_cons_succ]

/-- A vector `p` that a linear map `T` kills, followed by vectors whose images under `T` are
independent, makes an independent family. One elimination step has this form, with
`T u = a • u - u j • p`. -/
theorem linearIndependent_cons_of_map {V : Type*} [AddCommGroup V] [Module B V] {n : ℕ}
    (v : Fin n → V) (p : V) (T : V →ₗ[B] V) (hT : T p = 0) (hp : p ≠ 0)
    (h : LinearIndependent B (T ∘ v)) : LinearIndependent B (Fin.cons p v : Fin (n + 1) → V) := by
  refine linearIndependent_finCons.mpr ⟨LinearIndependent.of_comp T h, fun hmem => hp ?_⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hmem
  have h0 : ∑ i, c i • (T ∘ v) i = 0 := by
    rw [← hT, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul T (c i) (v i)).symm
  have hc := Fintype.linearIndependent_iff.mp h c h0
  exact Finset.sum_eq_zero fun i _ => by rw [hc i, zero_smul]

/-- One elimination step with pivot row `p`, as a linear map of the row. -/
def elimMap (p : List B) (j : ℕ) (a : B) : (ℕ → B) →ₗ[B] (ℕ → B) :=
  a • LinearMap.id - (LinearMap.proj j : (ℕ → B) →ₗ[B] B).smulRight (vec p)

/-- `elimMap p j a` sends `u` to `a • u - u j • vec p`, the elimination step on vectors. -/
theorem elimMap_apply (p : List B) (j : ℕ) (a : B) (u : ℕ → B) :
    elimMap p j a u = a • u - u j • vec p := rfl

variable [DecidableEq B]

/-- A returned pivot is the entry at its index, and it is nonzero. -/
theorem pivot_spec : ∀ {p : List B} {j : ℕ} {a : B}, pivot p = some (j, a) → vec p j = a ∧ a ≠ 0
  | [], _, _, h => by simp [pivot] at h
  | x :: p, j, a, h => by
    by_cases hx : x = 0
    · simp only [pivot, hx, ↓reduceIte] at h
      obtain ⟨⟨j', a'⟩, hq, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have ih := pivot_spec hq
      exact ih
    · simp only [pivot, hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, hx⟩

/-- If the elimination `indepAux n rows` succeeds, the vectors of the rows are linearly
independent. Each step clears the pivot column from the later rows by the linear map `elimMap`,
which kills the pivot row; independence of the images then gives independence of the rows.
`linearIndependent_of_indepCheck` is the case `n = rows.length`. -/
theorem linearIndependent_of_indepAux : ∀ (n : ℕ) (rows : List (List B)),
    indepAux n rows = true → LinearIndependent B fun i : Fin rows.length => vec rows[i]
  | 0, rows, h => by
    have : rows = [] := List.isEmpty_iff.mp h
    subst this
    have : IsEmpty (Fin ([] : List (List B)).length) := Fin.isEmpty
    exact linearIndependent_empty_type
  | _ + 1, [], _ => by
    have : IsEmpty (Fin ([] : List (List B)).length) := Fin.isEmpty
    exact linearIndependent_empty_type
  | n + 1, p :: rest, h => by
    rw [indepAux] at h
    cases hp : pivot p with
    | none => simp [hp] at h
    | some q =>
      obtain ⟨j, a⟩ := q
      rw [hp] at h
      obtain ⟨hj, ha⟩ := pivot_spec hp
      have ih := linearIndependent_of_indepAux n _ h
      -- The rows after the step are the images of the later rows under `elimMap`.
      have hmap : LinearIndependent B (elimMap p j a ∘ fun i : Fin rest.length => vec rest[i]) := by
        have e : (elimMap p j a ∘ fun i : Fin rest.length => vec rest[i]) =
            (fun i : Fin (rest.map fun r => comb a (r.getD j 0) p r).length =>
              vec (rest.map fun r => comb a (r.getD j 0) p r)[i]) ∘
              Fin.cast (List.length_map _).symm := by
          funext i
          simp only [Function.comp_apply, Fin.getElem_fin, Fin.val_cast, List.getElem_map,
            vec_comb, elimMap_apply]
          rfl
        rw [e]
        exact ih.comp _ (Fin.cast_injective _)
      have hTp : elimMap p j a (vec p) = 0 := by
        rw [elimMap_apply, hj, sub_self]
      have hp0 : vec p ≠ 0 := fun h0 => ha (by rw [← hj, h0]; rfl)
      have hcons := linearIndependent_cons_of_map _ (vec p) (elimMap p j a) hTp hp0 hmap
      have e : (fun i : Fin (p :: rest).length => vec (p :: rest)[i]) =
          Fin.cons (vec p) fun i : Fin rest.length => vec rest[i] := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i <;> rfl
      rw [e]
      exact hcons

/-- **Soundness of the independence test.** If `indepCheck rows = true`, the vectors of the rows
are linearly independent. -/
theorem linearIndependent_of_indepCheck {rows : List (List B)} (h : indepCheck rows = true) :
    LinearIndependent B fun i : Fin rows.length => vec rows[i] :=
  linearIndependent_of_indepAux _ rows h

/-- The values of a functional on the vectors `us`. -/
def rowOn {V : Type*} [AddCommGroup V] [Module B V] (us : List V) (ψ : Dual B V) : List B :=
  us.map ψ

/-- A functional on `U` to its values on the vectors `us` of `U`, and `0` past their end. -/
def valuesOn {V : Type*} [AddCommGroup V] [Module B V] (U : Submodule B V) (us : List V)
    (hus : ∀ u ∈ us, u ∈ U) : Dual B U →ₗ[B] (ℕ → B) :=
  LinearMap.pi fun j =>
    if h : j < us.length then Dual.eval B U ⟨us[j], hus _ (List.getElem_mem h)⟩ else 0

omit [DecidableEq B] in
/-- The values on `us` of a functional restricted to `U` are the vector of the row
`rowOn us ψ`. This links the test, which sees rows, to functionals on `U`. -/
theorem valuesOn_domRestrict {V : Type*} [AddCommGroup V] [Module B V] (U : Submodule B V)
    (us : List V) (hus : ∀ u ∈ us, u ∈ U) (ψ : Dual B V) :
    valuesOn U us hus (ψ.domRestrict U) = vec (rowOn us ψ) := by
  funext j
  by_cases h : j < us.length
  · simp [valuesOn, h, vec, rowOn]
  · simp [valuesOn, h, vec, rowOn]

/-- **Independence of functionals on a subspace, from the test.** Let `us` be vectors of `U`,
and let the values of each functional `F i` on `us` be row `idx i` of `rows`, for an injective
`idx`. If `indepCheck rows = true`, the `F i` are linearly independent on `U`. The vectors `us`
need not span `U`. -/
theorem linearIndependent_domRestrict_of_indepCheck {V I : Type*} [AddCommGroup V] [Module B V]
    (U : Submodule B V) (us : List V) (hus : ∀ u ∈ us, u ∈ U) (F : I → Dual B V)
    (rows : List (List B)) (idx : I → ℕ) (hidx : Function.Injective idx)
    (hrow : ∀ i, rows[idx i]? = some (rowOn us (F i))) (h : indepCheck rows = true) :
    LinearIndependent B fun i => (F i).domRestrict U := by
  have hlt : ∀ i, idx i < rows.length := fun i => by
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp (hrow i)
    exact hlt
  have hget : ∀ i, rows[idx i]'(hlt i) = rowOn us (F i) := fun i => by
    obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.mp (hrow i)
    exact he
  have h1 := (linearIndependent_of_indepCheck h).comp (fun i => (⟨idx i, hlt i⟩ : Fin rows.length))
    fun i i' hi => hidx (congrArg Fin.val hi)
  refine LinearIndependent.of_comp (valuesOn U us hus) ?_
  have e : (valuesOn U us hus ∘ fun i => (F i).domRestrict U) =
      (fun i : Fin rows.length => vec rows[i]) ∘ fun i => (⟨idx i, hlt i⟩ : Fin rows.length) := by
    funext i
    simp only [Function.comp_apply, valuesOn_domRestrict, Fin.getElem_fin, hget]
  rw [e]
  exact h1

/-- **Independence from a keyed list of rows.** Let each functional `F i` have a key `key i`,
with `key` injective, and let the pair of `key i` and the values of `F i` on `us` be in `rows`.
If the rows pass the test, the `F i` are linearly independent on `U`. Rows that belong to no
`F i` are allowed. -/
theorem linearIndependent_domRestrict_of_keyed {V I K : Type*} [AddCommGroup V] [Module B V]
    (U : Submodule B V) (us : List V) (hus : ∀ u ∈ us, u ∈ U) (F : I → Dual B V) (key : I → K)
    (hkey : Function.Injective key) (rows : List (K × List B))
    (hmem : ∀ i, (key i, rowOn us (F i)) ∈ rows) (h : indepCheck (rows.map Prod.snd) = true) :
    LinearIndependent B fun i => (F i).domRestrict U := by
  choose idx hidx using fun i => List.mem_iff_getElem?.mp (hmem i)
  refine linearIndependent_domRestrict_of_indepCheck U us hus F (rows.map Prod.snd) idx ?_ ?_ h
  · intro i i' e
    have h1 := hidx i
    rw [e, hidx i', Option.some.injEq, Prod.mk.injEq] at h1
    exact hkey h1.1.symm
  · intro i
    rw [List.getElem?_map, hidx i]
    rfl

end Sound

end PQZcash.Hinoki.ZK.RankCheck
