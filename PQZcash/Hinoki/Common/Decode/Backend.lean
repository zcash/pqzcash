module

public import PQZcash.Hinoki.Common.Decode.Dense
public import PQZcash.Hinoki.Common.Decode.Work
public import PQZcash.Hinoki.Common.Decode.Walk

@[expose] public section

/-!
# The packed decoder in the weighted arithmetic model

Charge interpolation by matrix size and root search by the actual
residual tree, including failed prefixes, and all trace refinements.
Degrees set the prices for arithmetic on packed polynomials. The meter
returns the same ordered list as CompPoly followed by deduplication.
-/

namespace PQZcash.Hinoki.Common.Decode

open PQZcash.Fields Beep Beep.Analysis CompPoly CompPoly.GuruswamiSudan
open _root_.Polynomial

namespace RR

section Prices

variable {R : Type} [CommSemiring R]

/-- Price one residual with degree bounds x and y. Allow y+1 child
substitutions with a dense coefficient update for each binomial term.
The field-root product and each factor refinement are charged for
128 modular steps and dense polynomial gcds. -/
def nodePrice (k x y refinements : R) : R :=
  let w := y + 1
  let update := (x + 1) * w^2 * ((x + y + 1) * w + w^2)
  let split := 128 * w^2 + 2 * w^3
  w * (update + k + 1) + (refinements + 1) * split + w^2

/-- Check composition and distance for every leaf and allow pairwise
comparisons for deduplication, even if all candidates survive. -/
def filterPrice (n k d count : R) : R :=
  count * ((d + 1) * (d + k * d + 1)^2 + n * (k + 1) + (count + 1) * (k + 1))

def rootLimit (b : R) : R :=
  (b + 1) * nodePrice b (b + b * b) b (128 * (b + 1)) * (b + 1) +
    filterPrice b b b (b + 1)

end Prices

def charge (k : ℕ) (Q : Bi) (f : ℕ) : ℕ :=
  nodePrice k (Q.natWeightedDegree 1 0) (Q.natWeightedDegree 0 1) f

theorem charge_le {Q : Bi} {k x y f : ℕ} (h : Fits Q x y) (hf : f ≤ 128 * (y + 1)) :
    charge k Q f ≤ nodePrice k x y (128 * (y + 1)) := by
  have hx : Q.natWeightedDegree 1 0 ≤ x := by
    rw [CBivariate.natWeightedDegree_le_iff_coeff]
    intro i j ne
    rw [← CBivariate.coeff_toPoly] at ne
    simpa using (h i j ne).1
  have hy : Q.natWeightedDegree 0 1 ≤ y := by
    rw [CBivariate.natWeightedDegree_le_iff_coeff]
    intro i j ne
    rw [← CBivariate.coeff_toPoly] at ne
    simpa using (h i j ne).2
  unfold charge nodePrice
  dsimp only
  gcongr

def search (k : ℕ) (Q : Bi) := walk (charge k) k Q 0 default

theorem search_bound {n k d b : ℕ} {Q : Bi} (h : Fits Q d d)
    (hn : n ≤ b) (hk : k ≤ b) (hd : d ≤ b) :
    (search k Q).2 + filterPrice n k d (search k Q).1.length ≤ rootLimit b := by
  have hm : mass Q ≤ b + 1 :=
    max_le (Nat.succ_pos _) (h.weight_le.trans (by omega))
  have hl : (search k Q).1.length ≤ b + 1 := (leaves_le _ _ _ _ _).trans hm
  have cost : (search k Q).2 ≤
      (k + 1) * nodePrice k (d + k * d) d (128 * (d + 1)) * mass Q :=
    work_le _ (fun _ _ fit hf => charge_le fit hf) k Q 0 default h le_rfl
  unfold rootLimit
  apply Nat.add_le_add
  · apply cost.trans
    apply Nat.mul_le_mul _ hm
    apply Nat.mul_le_mul (Nat.add_le_add_right hk _)
    unfold nodePrice
    dsimp only
    gcongr
  · unfold filterPrice
    gcongr

end RR

open RR (rootLimit filterPrice search)

noncomputable def backendPrice : Polynomial ℕ := rootLimit X

theorem backendPrice_eval (b : ℕ) : backendPrice.eval b = rootLimit b := by
  simp [backendPrice, rootLimit, RR.nodePrice, filterPrice]

def timedLane (s : Setting) (u : Fin s.code.positions → F128) : List Poly × ℕ :=
  let points := (received s u).points
  let k := 2 ^ s.rank
  let solved := Dense.solve s u
  let price := matrixPrice s.code.positions (m s) (degree s) (rows s) (cols s) + solved.2
  match solved.1 with
  | none => ([], price)
  | some Q =>
    let result := search k Q
    let exactRoots := result.1.filter (isRootYDegreeLtBool Q k)
    let close := exactRoots.filter (passesCandidateDistance points s.outside)
    (close.dedup, price + (result.2 + filterPrice s.code.positions k (degree s) result.1.length))

theorem timedLane_eq (s : Setting) (u : Fin s.code.positions → F128) :
    (timedLane s u).1 = decode s u := by
  unfold decode
  change _ = (gsFilteredCore (received s u).points (denseInterpContext F128)
    (rothRuckensteinRootContext F128 roots) (interpolation s) s.outside).toList.dedup
  unfold timedLane gsFilteredCore gsCore
  dsimp only
  rw [Dense.solve_eq]
  cases (denseInterpContext F128).interpolate (received s u).points (interpolation s) with
  | none => rfl
  | some Q =>
    simp only [Array.toList_filter, RR.search, RR.walk_eq, rothRuckensteinRootContext,
      rothRuckensteinRootsYDegreeLt, transformedRothRuckensteinRootsYDegreeLt,
      transformedRothRuckensteinRootPrefixes]
    rfl

def packedBackend : BackendWork := ⟨timedLane, timedLane_eq⟩

theorem packedBackend_bound : BackendBound packedBackend backendPrice := by
  intro s _ hk u
  rw [backendPrice_eval]
  change (timedLane s u).2 ≤ _
  unfold timedLane
  dsimp only
  rw [Dense.solve_eq]
  have dense := Dense.solve_bound s u hk
  unfold gsPrice
  split
  · exact (Nat.add_le_add_left dense _).trans (Nat.le_add_right ..)
  · rename_i Q he
    have valid := (denseInterpContext F128).sound _ _ _ he
    have fit : RR.Fits Q (degree s) (degree s) := by
      apply RR.Fits.of_weighted (w := yWeight (interpolation s)) _ valid.2.1
      change 1 ≤ 2 ^ s.rank - 1
      omega
    apply Nat.add_le_add (Nat.add_le_add_left dense _)
    exact RR.search_bound fit (by unfold backendSize; omega)
      (by unfold backendSize; omega) (by unfold backendSize; omega)

/-- Count every recursive call made before root and distance filtering. -/
def visits (s : Setting) (u : Fin s.code.positions → F128) : ℕ :=
  match (Dense.solve s u).1 with
  | none => 0
  | some Q => (RR.walk (fun _ _ => 1) (2 ^ s.rank) Q 0 default).2

/-- The interpolation weight on Y gives a tighter width than the full
weighted degree. This bound can be evaluated without decoding a word. -/
def visitBound (s : Setting) : ℕ :=
  let k := 2 ^ s.rank
  (k + 1) * max 1 (degree s / (k - 1))

theorem visits_le (s : Setting) (hk : 1 < 2 ^ s.rank) (u : Fin s.code.positions → F128) :
    visits s u ≤ visitBound s := by
  unfold visits
  rw [Dense.solve_eq]
  split
  · exact Nat.zero_le _
  · rename_i Q he
    let k := 2 ^ s.rank
    let y := degree s / (k - 1)
    have hd : Q.natWeightedDegree 1 (k - 1) ≤ degree s :=
      ((denseInterpContext F128).sound _ _ _ he).2.1
    have fit : RR.Fits Q (degree s) y := by
      intro i j ne
      rw [CBivariate.coeff_toPoly] at ne
      have h := (CBivariate.natWeightedDegree_le_iff_coeff _ _ _ _).mp hd i j ne
      rw [one_mul, Nat.mul_comm (k - 1)] at h
      exact ⟨by omega, (Nat.le_div_iff_mul_le (show 0 < k - 1 by unfold k; omega)).mpr (by omega)⟩
    have hw := RR.work_le (fun _ _ => 1) (rate := 1)
      (fun _ _ _ _ => le_rfl) k Q 0 default fit le_rfl
    rw [mul_one] at hw
    exact hw.trans (Nat.mul_le_mul_left _ (max_le_max le_rfl fit.weight_le))

end PQZcash.Hinoki.Common.Decode
