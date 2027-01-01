module

public import PQZcash.Hinoki.Soundness.Pallas.Batch

@[expose] public section

/-!
# The check of the products in one batch: its sumcheck and its forms

A key with four products or more checks the triples of all its products at once, at the end of
the exchange (`checkBatchedProducts` in `Hinoki/Pallas.lean`). A mix from the transcript weighs
the triples, a sumcheck over the products reduces the claim that the mixed third pads are the
mixed products of the first two to one product of two forms in the pads, and that product has
a triple and a sacrifice of its own. This file has the sumcheck and the forms that its
soundness is stated with.

* `productSumcheck` is the honest side of a sumcheck of the products of the entries of two
  tables, with the tables that the challenges leave (`tableAt`). Its polynomials have degree at
  most 2, and it is of a sum (`isSum_productSumcheck`).
* `batchClaim`, `batchLeft` and `batchRight` are the forms of the check, and `eval_batchClaim`,
  `eval_batchLeft` and `eval_batchRight` give their values at the pads as batches of the pads of
  the triples (`triplePad`).
* `batchRoundClaim` is the claim after a round of the check's sumcheck, `batchSacrificeStart`
  the first pad of the triple of its last product, and `tripleErrors` the errors of the
  triples, which a coordinate of the mix weighs.

The soundness of the check, with each challenge as what the exchange sampled, is
`Composition.triplesAt_or_sampled_of_checkBatchedProducts`
(`PQZcash/Hinoki/Soundness/Composition/Verifier/PallasBatched.lean`).
-/

namespace PQZcash.Hinoki.Pallas

open CompPoly CompElliptic.Fields.Pasta
open PQZcash.Polynomial
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

local notation "Fp" => PallasBaseField

variable {O : blake3.Tables}

/-! ## The sumcheck of the products of two tables -/

/-- A sum over an even number of indices, pair by pair. -/
theorem sum_range_two_mul_pairs (f : ℕ → Fp) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), f i = ∑ j ∈ Finset.range m, (f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

/-- The entry of a folded table, as a polynomial in the challenge. -/
noncomputable def foldPolynomial (table : ℕ → Fp) (j : ℕ) : Polynomial Fp :=
  Polynomial.C (table (2 * j)) * (1 - Polynomial.X)
    + Polynomial.C (table (2 * j + 1)) * Polynomial.X

/-- The value of the polynomial at `x` is the entry of the table folded at `x`. -/
theorem eval_foldPolynomial (table : ℕ → Fp) (j : ℕ) (x : Fp) :
    (foldPolynomial table j).eval x = foldAt x table j := by
  simp only [foldPolynomial, foldAt, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  ring

/-- The entry of a folded table has degree at most 1 in the challenge. -/
theorem natDegree_foldPolynomial_le (table : ℕ → Fp) (j : ℕ) :
    (foldPolynomial table j).natDegree ≤ 1 := by
  rw [foldPolynomial]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le

/-- **The sumcheck of the products of the entries of two tables** of `2 ^ bits` entries. After
the challenges so far, the true claim is the sum of the products of the entries of the two
tables that the challenges leave, and the honest polynomial folds both at the next
challenge. -/
noncomputable def productSumcheck (bits : ℕ) (a b : ℕ → Fp) : Sumcheck Fp 2 where
  rounds := bits
  claim := fun rs =>
    ∑ j ∈ Finset.range (2 ^ (bits - rs.length)), tableAt rs a j * tableAt rs b j
  poly := fun rs => ∑ j ∈ Finset.range (2 ^ (bits - rs.length - 1)),
    foldPolynomial (tableAt rs a) j * foldPolynomial (tableAt rs b) j
  natDegree_poly := by
    intro rs _
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (natDegree_foldPolynomial_le _ _) (natDegree_foldPolynomial_le _ _))
  eval_poly := by
    intro rs x _
    rw [Polynomial.eval_finsetSum, List.length_append, List.length_singleton, Nat.sub_add_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_mul, eval_foldPolynomial, eval_foldPolynomial, tableAt_append,
      tableAt_append]

/-- The sumcheck of the products is of a sum. -/
theorem isSum_productSumcheck (bits : ℕ) (a b : ℕ → Fp) : (productSumcheck bits a b).IsSum := by
  intro rs hrs
  have hrs' : rs.length < bits := hrs
  show (∑ j ∈ Finset.range (2 ^ (bits - rs.length - 1)),
      foldPolynomial (tableAt rs a) j * foldPolynomial (tableAt rs b) j).eval 0
    + (∑ j ∈ Finset.range (2 ^ (bits - rs.length - 1)),
      foldPolynomial (tableAt rs a) j * foldPolynomial (tableAt rs b) j).eval 1
    = ∑ j ∈ Finset.range (2 ^ (bits - rs.length)), tableAt rs a j * tableAt rs b j
  have hpow : 2 ^ (bits - rs.length) = 2 * 2 ^ (bits - rs.length - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hpow, sum_range_two_mul_pairs, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.eval_mul, eval_foldPolynomial, foldAt]
  ring

/-- With no challenge, the true claim is the sum of the products of the entries. -/
theorem claim_productSumcheck_nil (bits : ℕ) (a b : ℕ → Fp) :
    (productSumcheck bits a b).claim [] = ∑ j ∈ Finset.range (2 ^ bits), a j * b j := by
  show ∑ j ∈ Finset.range (2 ^ (bits - 0)), tableAt [] a j * tableAt [] b j = _
  rw [tableAt_nil, tableAt_nil, Nat.sub_zero]

/-- With all the challenges, the true claim is the product of the batches of the two tables at
the challenges. -/
theorem claim_productSumcheck_all (bits : ℕ) (a b : ℕ → Fp) {point : List Fp}
    (h : point.length = bits) :
    (productSumcheck bits a b).claim point = tableAt point a 0 * tableAt point b 0 := by
  show ∑ j ∈ Finset.range (2 ^ (bits - point.length)), tableAt point a j * tableAt point b j = _
  rw [h, Nat.sub_self, pow_zero, Finset.sum_range_one]

/-! ## The forms of the batch of the products -/

/-- The first pads of the triples of the products. -/
def productStarts (layout : PallasLayout) : Array ℕ :=
  (Array.range layout.products).map layout.productStart

/-- **The claim that the batch of the products starts with**: the third pads of the triples,
with the weights of the mix. -/
def batchClaim (layout : PallasLayout) (mix : List Fp) : Affine where
  announced := 0
  terms := Array.zipWith (fun start weight => { pad := start + 2, weight := weight })
    (productStarts layout) (eqTable mix)

/-- The left form of the batch's last product: the first pads of the triples, with the weights
of the point. -/
def batchLeft (layout : PallasLayout) (point : List Fp) : Affine where
  announced := 0
  terms := Array.zipWith (fun start weight => { pad := start, weight := weight })
    (productStarts layout) (eqTable point)

/-- The right form of the batch's last product: the second pads of the triples, with the
weights of the point times those of the mix. -/
def batchRight (layout : PallasLayout) (mix point : List Fp) : Affine where
  announced := 0
  terms := Array.zipWith
    (fun term mixed => { pad := term.pad + 1, weight := term.weight * mixed })
    (batchLeft layout point).terms (eqTable mix)

/-- The pad at an offset in the triple of a product, and zero past the products. -/
def triplePad (layout : PallasLayout) (pads : ℕ → Fp) (offset : ℕ) : ℕ → Fp :=
  fun j => if j < layout.products then pads (layout.productStart j + offset) else 0

/-- The sum of the list of a function's values below `n` is its sum over the range. -/
theorem sum_map_range (f : ℕ → Fp) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ, List.map_singleton, List.sum_singleton]

/-- A list by index, zipped with a list that is long enough. -/
theorem zipWith_map_range {α β γ : Type} (f : α → β → γ) (s : ℕ → α) (d : β) (n : ℕ)
    (l : List β) (h : n ≤ l.length) :
    List.zipWith f ((List.range n).map s) l = (List.range n).map fun j => f (s j) (l.getD j d)
    := by
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (lt_of_lt_of_le hi h)]

/-- A sum over the products, with their triples' pads, as a sum over the cube. -/
theorem sum_triplePad (layout : PallasLayout) (pads : ℕ → Fp) (offset : ℕ) (w : ℕ → Fp)
    {bits : ℕ} (h : layout.products ≤ 2 ^ bits) :
    ∑ j ∈ Finset.range layout.products, w j * pads (layout.productStart j + offset)
      = ∑ j ∈ Finset.range (2 ^ bits), w j * triplePad layout pads offset j := by
  have hsub : Finset.range layout.products ⊆ Finset.range (2 ^ bits) :=
    Finset.range_subset_range.mpr h
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj => ?_
    simp only [triplePad, Finset.mem_range.mp hj, ↓reduceIte]
  · intro j _ hj
    have hge : ¬j < layout.products := by simpa using hj
    simp only [triplePad, hge, ↓reduceIte, mul_zero]

/-- The first pads of the triples, as a list: the start of each product, in order. -/
theorem toList_productStarts (layout : PallasLayout) :
    (productStarts layout).toList = (List.range layout.products).map layout.productStart := by
  simp [productStarts]

/-- The value of the first claim of the batch: the batch at the mix of the third pads. -/
theorem eval_batchClaim (layout : PallasLayout) (pads : ℕ → Fp) {mix : List Fp}
    (h : layout.products ≤ 2 ^ mix.length) :
    (batchClaim layout mix).eval pads
      = ∑ j ∈ Finset.range (2 ^ mix.length),
        (eqTable mix).getD j 0 * triplePad layout pads 2 j := by
  rw [← sum_triplePad layout pads 2 _ h]
  simp only [Affine.eval, batchClaim, Array.toList_zipWith, toList_productStarts, zero_add]
  rw [zipWith_map_range _ _ 0 _ _ (by rw [Array.length_toList, size_eqTable]; exact h),
    List.map_map, sum_map_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- The value of the left form of the batch's last product: the batch at the point of the first
pads. -/
theorem eval_batchLeft (layout : PallasLayout) (pads : ℕ → Fp) {point : List Fp}
    (h : layout.products ≤ 2 ^ point.length) :
    (batchLeft layout point).eval pads = tableAt point (triplePad layout pads 0) 0 := by
  have hsum := sum_triplePad layout pads 0 (fun j => (eqTable point).getD j 0) h
  simp only [tableAt, Nat.mul_zero, Nat.add_zero] at hsum ⊢
  rw [← hsum]
  simp only [Affine.eval, batchLeft, Array.toList_zipWith, toList_productStarts, zero_add]
  rw [zipWith_map_range _ _ 0 _ _ (by rw [Array.length_toList, size_eqTable]; exact h),
    List.map_map, sum_map_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- The value of the right form of the batch's last product: the batch at the point of the
second pads, each with its weight of the mix. -/
theorem eval_batchRight (layout : PallasLayout) (pads : ℕ → Fp) {mix point : List Fp}
    (hmix : layout.products ≤ 2 ^ mix.length) (hpoint : layout.products ≤ 2 ^ point.length) :
    (batchRight layout mix point).eval pads
      = tableAt point (fun j => (eqTable mix).getD j 0 * triplePad layout pads 1 j) 0 := by
  have hsum := sum_triplePad layout pads 1
    (fun j => (eqTable point).getD j 0 * (eqTable mix).getD j 0) hpoint
  simp only [tableAt, Nat.mul_zero, Nat.add_zero] at hsum ⊢
  have hassoc : ∀ j, (eqTable point).getD j 0 * ((eqTable mix).getD j 0
      * triplePad layout pads 1 j) = (eqTable point).getD j 0 * (eqTable mix).getD j 0
        * triplePad layout pads 1 j := fun j => (mul_assoc _ _ _).symm
  simp only [hassoc]
  rw [← hsum]
  simp only [Affine.eval, batchRight, batchLeft, Array.toList_zipWith, toList_productStarts,
    zero_add]
  rw [zipWith_map_range _ _ 0 _ _ (by rw [Array.length_toList, size_eqTable]; exact hpoint),
    zipWith_map_range _ _ 0 _ _ (by rw [Array.length_toList, size_eqTable]; exact hmix),
    List.map_map, sum_map_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-! ## The rounds of the batch of the products -/

/-- **The claim after a round of the batch's sumcheck**, for the claim before it, the two masked
coefficients that the round read and its challenge: what a round of `checkBatchedProducts`
computes. -/
def batchRoundClaim (claim : Affine) (masked : Affine × Affine) (x : Fp) : Affine :=
  ((claim.scale x).addScaled masked.1 (1 - 2 * x)).addScaled masked.2 (x * (x - 1))

/-- Reading a masked message leaves the products, the layout and the forms. -/
theorem reads_of_maskAt {index : ℕ} {e last : Exchange} {a : Affine}
    (h : (maskAt index).result O e = .ok (a, last)) : Reads e last := by
  unfold maskAt at h
  obtain ⟨sent, state, hread, hpure⟩ := Step.of_result_bind h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hpure
  rw [← hpure.2]
  exact reads_of_read hread

/-- The first pad of the triple of the batch's last product: after the triples of the products
and the pads of the batch's rounds. -/
def batchSacrificeStart (layout : PallasLayout) : ℕ :=
  layout.productStart layout.products + 2 * arity layout.products

/-! ## The errors of the triples -/

/-- The error of the triple of each product at the pads: the third pad less the product of the
first two, and zero past the products. -/
def tripleErrors (layout : PallasLayout) (pads : ℕ → Fp) : ℕ → Fp :=
  fun j => triplePad layout pads 2 j - triplePad layout pads 0 j * triplePad layout pads 1 j

end PQZcash.Hinoki.Pallas
