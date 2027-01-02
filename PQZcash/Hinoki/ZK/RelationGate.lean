module

public import PQZcash.Hinoki.ZK.RelationModel
public import PQZcash.Hinoki.ZK.PallasRows
public import Mathlib.Data.List.SplitBy

@[expose] public section

/-!
# The batched Pallas gate of a relation record

The profile bounds take the batched Pallas relation at an equation point as a parameter `gate`
with the hypothesis `hrel`: on the slot values of a satisfying witness, the gate sum of the
factor tables is minus the constant and the linear part. This file defines the gate as a
function of a relation record `Spec.Relation`, and proves `hrel` for it from a statement about
the equations of the record.

## The objects

* `equationVal R pub v i`: the value of equation `i` on the slot values `v` and the public cells
  `pub`: its constant, its linear part, its products, minus its public cells. The bit products
  and the selections of the optional section are not in it.
* `PallasHolds R pub v`: every equation has value zero.
* `gateOf R pub w`: the batch of the equations with the weights `w`, in the layout of
  `PallasRun.readGates`: one group for each run of products of one degree, one row for each
  product, and the coefficient of the product times the weight of its equation on the last
  factor.
* `eqWeight e i`: the weight of equation `i` at the equation point `e`, the equality polynomial
  with index bit `k` on coordinate `k` (`PallasRun.equality`). `gate R pub e` is
  `gateOf R pub (eqWeight e)`.

## The result

`gateSum_gateOf`: for a relation with no bit product and no selection (`Relation.plain`) that
passes `Relation.WF p d`, if `PallasHolds R pub v` then, for every weights `w`, the gate sum of
`gateOf R pub w` on `v` over the groups `d.groups` and `2 ^ d.rounds` rows is minus the
constant and the linear part. The weights play no role in the proof: it is the sum of the
equations with the weights `w`.

## What is not shown

That the equations hold on the slot values of a witness that satisfies the executable
specification (`Spec.Satisfies`) is not proved here; `PallasHolds` is the hypothesis. It is
`pallasHolds_of_satisfies` in `RelationSatisfies.lean`, for the record that `Spec.parse`
returns when it has no bit product and no selection. The gate of a
relation with bit products or selections (the JS2 key) is not defined here: for such a record
`gateOf` leaves them out, and `gateSum_gateOf` does not apply. It is `gateOfExtra` in
`RelationGateExtra.lean`, with its gate sum. That the factor tables of `gateOf` are those
which `PallasRun.readGates` builds is a theorem for such a record
(`table_readGates_of_plain`, `RelationTablesPlain.lean`), and so are its linear part and its
constant (`lin_readGates_of_plain`, `constant_readGates_of_plain`,
`RelationMessagesPlain.lean`). That the Rust prover forms the batch of `readGates` is by
reading, not by a theorem.
-/

namespace PQZcash.Hinoki.ZK.RelationModel

open PQZcash.Hinoki.Spec (Relation Profile Dimensions ceilLg)
open PQZcash.Hinoki.ZK.Checks PQZcash.Hinoki.ZK.Recovery Finset

/-! ## Sums over lists by index -/

section Lists

variable {M : Type} [AddCommMonoid M] {α : Type}

/-- The sum over the indices below `N` of the entries of a list of at most `N` entries. -/
theorem sum_range_getElem? (F : α → M) : ∀ (l : List α) (N : ℕ), l.length ≤ N →
    ∑ r ∈ range N, ((l[r]?).map F).getD 0 = (l.map F).sum
  | [], N, _ => by simp
  | a :: l, 0, h => by simp at h
  | a :: l, N + 1, h => by
    rw [sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [sum_range_getElem? F l N (by simpa using h)]
    simp [add_comm]

/-- The product over the indices of a list of a function of its entries. -/
theorem prod_range_getD {K : Type} [CommMonoid K] (F : α → K) (d : α) : ∀ l : List α,
    ∏ j ∈ range l.length, F ((l[j]?).getD d) = (l.map F).prod
  | [] => by simp
  | a :: l => by
    rw [List.length_cons, prod_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [prod_range_getD F d l]
    simp [mul_comm]

/-- A sum over indices of a sum over the entries of a list that name the index is the sum over
the entries. -/
theorem sum_range_indicator {K : Type} [CommSemiring K] (w : ℕ → K) (key : α → ℕ) (X : α → K)
    (n : ℕ) : ∀ l : List α, (∀ a ∈ l, key a < n) →
    ∑ i ∈ range n, w i * (l.map fun a => if key a = i then X a else 0).sum =
      (l.map fun a => w (key a) * X a).sum
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib]
    rw [sum_range_indicator w key X n l fun x hx => h x (List.mem_cons_of_mem _ hx)]
    congr 1
    rw [sum_eq_single (key a)]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · intro hn
      exact absurd (mem_range.mpr (h a (List.mem_cons_self ..))) hn

/-- In a chain for equality of `f`, `f` is constant. -/
theorem chain_const (f : α → ℕ) : ∀ (l : List α) (a : α),
    (a :: l).IsChain (fun x y => (f x == f y) = true) → ∀ x ∈ l, f x = f a
  | [], _, _, _, hx => by simp at hx
  | b :: l, a, h, x, hx => by
    rw [List.isChain_cons_cons] at h
    have hab : f a = f b := by simpa using h.1
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hab.symm
    · exact (chain_const f l b h.2 x hx).trans hab.symm

end Lists

/-! ## The equations -/

section Pallas

variable (K : Type) [CommRing K] (R : Relation)

/-- The coefficient with index `i` of the coefficient table, in `K`. -/
def coeff (i : ℕ) : K := ((R.coeffs.getD i 0 : ℕ) : K)

variable {K}

/-- The value of a linear form over the slots on the slot values `v`. -/
def termsVal (ts : List Relation.Term) (v : ℕ → K) : K :=
  (ts.map fun t => coeff K R t.coeff * v t.slot).sum

/-- The coefficient of slot `s` in a linear form over the slots. -/
def termsCoef (ts : List Relation.Term) (s : ℕ) : K :=
  (ts.map fun t => if t.slot = s then coeff K R t.coeff else 0).sum

/-- The value of a linear form is the sum of its coefficients times the slot values. -/
theorem termsVal_eq_sum (v : ℕ → K) (n : ℕ) : ∀ ts : List Relation.Term,
    (∀ t ∈ ts, t.slot < n) →
    termsVal R ts v = ∑ s ∈ range n, termsCoef R ts s * v s
  | [], _ => by simp [termsVal, termsCoef]
  | t :: ts, h => by
    have ih := termsVal_eq_sum v n ts fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [termsVal, termsCoef, List.map_cons, List.sum_cons, add_mul, sum_add_distrib] at ih ⊢
    rw [ih]
    congr 1
    rw [sum_eq_single t.slot]
    · simp
    · intro s _ hs
      simp [Ne.symm hs]
    · intro hn
      exact absurd (mem_range.mpr (h t (List.mem_cons_self ..))) hn

/-- The value of a product: its coefficient times the values of its factors. -/
def productVal (v : ℕ → K) (P : Relation.Product) : K :=
  coeff K R P.coeff * (P.factors.toList.map fun f => termsVal R f.toList v).prod

/-- The value of equation `i` on the slot values `v` and the public cells `pub`, without the
bit products and the selections of the optional section: the constant, the linear part, the
products of the equation, minus its public cells. -/
def equationVal (pub v : ℕ → K) (i : ℕ) : K :=
  coeff K R (R.equations.getD i default).constant +
      termsVal R (R.equations.getD i default).linear.toList v +
      (R.products.toList.map fun P => if P.eq = i then productVal R v P else 0).sum -
    (R.publics.toList.map fun c => if c.eq = i then pub c.cell else 0).sum

/-- Every equation of the relation has value zero on the slot values `v` and the public cells
`pub`. For a relation with bit products or selections this leaves their terms out, and is not
the relation of the key. -/
def PallasHolds (pub v : ℕ → K) : Prop := ∀ i < R.equations.size, equationVal R pub v i = 0

/-! ## The gate -/

/-- Row `r` of group `g`: product `r` of run `g`. -/
def row (g r : ℕ) : Option Relation.Product := (R.runs[g]?).bind (·[r]?)

/-- What factor `j` of a product is multiplied by in its row: the coefficient of the product
times the weight of its equation on the last factor, and one elsewhere. -/
def factorScale (w : ℕ → K) (P : Relation.Product) (j : ℕ) : K :=
  if j + 1 = P.factors.size then coeff K R P.coeff * w P.eq else 1

/-- The batch of the equations with the weights `w`, in the layout of `PallasRun.readGates`.
The bit products and the selections of the optional section are left out. -/
def gateOf (pub : ℕ → K) (w : ℕ → K) : Gate K where
  words s := ∑ i ∈ range R.equations.size,
    w i * termsCoef R (R.equations.getD i default).linear.toList s
  constant := (∑ i ∈ range R.equations.size,
      w i * coeff K R (R.equations.getD i default).constant) -
    (R.publics.toList.map fun c => w c.eq * pub c.cell).sum
  coef g j r s := ((row R g r).map fun P =>
    factorScale R w P j * termsCoef R (P.factors.getD j #[]).toList s).getD 0

/-- The weight of equation `i` at the equation point `e`: the equality polynomial, with bit `k`
of the index on coordinate `k`. -/
def eqWeight {m : ℕ} (e : Fin m → K) (i : ℕ) : K :=
  ∏ k : Fin m, if i.testBit k then e k else 1 - e k

/-- The batched gate of the relation at the equation point `e`. -/
def gate {m : ℕ} (pub : ℕ → K) (e : Fin m → K) : Gate K := gateOf R pub (eqWeight e)

end Pallas

/-! ## The gate sum -/

section GateSum

variable {K : Type} [CommRing K] {p : Spec.Profile} {d : Dimensions} {R : Relation}

/-- What the gate sum uses of the field test. -/
structure FieldFacts (R : Relation) : Prop where
  /-- The slots of the linear part of each equation exist. -/
  linear_slot : ∀ q ∈ R.equations.toList, ∀ t ∈ q.linear.toList, t.slot < R.slots.size
  /-- The equation of each product exists. -/
  product_eq : ∀ P ∈ R.products.toList, P.eq < R.equations.size
  /-- Each product has at least two factors. -/
  product_degree : ∀ P ∈ R.products.toList, 2 ≤ P.factors.size
  /-- The slots of each factor exist. -/
  factor_slot : ∀ P ∈ R.products.toList, ∀ f ∈ P.factors.toList, ∀ t ∈ f.toList,
    t.slot < R.slots.size
  /-- The equation of each public cell exists. -/
  public_eq : ∀ c ∈ R.publics.toList, c.eq < R.equations.size

/-- A relation that passes the field test has the facts above. -/
theorem fieldFacts (h : R.fieldOk p = true) : FieldFacts R := by
  simp only [Relation.fieldOk, Relation.termsOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, h5⟩, h6⟩, h7⟩, -⟩, -⟩ := h
  exact ⟨fun q hq t ht =>
      ((h5 q (Array.mem_toList_iff.mp hq)).2 t (Array.mem_toList_iff.mp ht)).1,
    fun P hP => (h6 P (Array.mem_toList_iff.mp hP)).1.1.1.1,
    fun P hP => (h6 P (Array.mem_toList_iff.mp hP)).1.1.1.2,
    fun P hP f hf t ht => ((h6 P (Array.mem_toList_iff.mp hP)).2 f (Array.mem_toList_iff.mp hf) t
      (Array.mem_toList_iff.mp ht)).1,
    fun c hc => (h7 c (Array.mem_toList_iff.mp hc)).1.1⟩

/-- A run is a nonempty list of products of the relation, all of the degree of its first. -/
theorem mem_runs {run : List Relation.Product} (h : run ∈ R.runs) :
    (∀ P ∈ run, P ∈ R.products.toList) ∧
      ∃ P₀ ∈ run, run.head? = some P₀ ∧ ∀ P ∈ run, P.factors.size = P₀.factors.size := by
  have hne := List.ne_nil_of_mem_splitBy h
  have hch := List.isChain_of_mem_splitBy h
  refine ⟨fun P hP => ?_, ?_⟩
  · rw [← List.flatten_splitBy (fun a b : Relation.Product => a.factors.size == b.factors.size)
      R.products.toList]
    exact List.mem_flatten.mpr ⟨run, h, hP⟩
  · cases run with
    | nil => exact absurd rfl hne
    | cons a l =>
      refine ⟨a, List.mem_cons_self .., rfl, fun P hP => ?_⟩
      rcases List.mem_cons.mp hP with rfl | hP
      · rfl
      · exact chain_const (fun P : Relation.Product => P.factors.size) l a hch P hP

/-- Without the optional section, the groups are the runs of products. -/
theorem groupRows_plain (h : R.plain = true) :
    R.groupRows =
      R.runs.map fun run => ((run.head?.map (·.factors.size)).getD 0, run.length) := by
  simp only [Relation.plain, Bool.and_eq_true, Array.isEmpty_iff] at h
  unfold Relation.groupRows
  rw [h.1, h.2]
  simp only [List.map_nil, List.append_nil, List.splitBy_nil, List.length_nil, Nat.add_zero]
  split <;> simp_all

/-- A fold of maxima is at least its start and each of its terms. -/
theorem le_foldl_max {α : Type} (f : α → ℕ) : ∀ (l : List α) (r : ℕ),
    r ≤ l.foldl (fun r g => max r (f g)) r ∧ ∀ x ∈ l, f x ≤ l.foldl (fun r g => max r (f g)) r
  | [], r => ⟨le_rfl, by simp⟩
  | a :: l, r => by
    obtain ⟨h1, h2⟩ := le_foldl_max f l (max r (f a))
    refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x hx

/-- The slots of factor `j` of a product exist, also when the product has no such factor. -/
theorem factor_getD_slot (F : FieldFacts R) {P : Relation.Product} (hP : P ∈ R.products.toList)
    (j : ℕ) : ∀ t ∈ (P.factors.getD j #[]).toList, t.slot < R.slots.size := by
  intro t ht
  by_cases hj : j < P.factors.size
  · have hm : P.factors.getD j #[] ∈ P.factors.toList := by simp [Array.getD, hj]
    exact F.factor_slot P hP _ hm t ht
  · simp [Array.getD, hj] at ht

/-- The scales of the factors of a product multiply to its coefficient times the weight. -/
theorem prod_factorScale (w : ℕ → K) (P : Relation.Product) (h : 0 < P.factors.size) :
    ∏ j ∈ range P.factors.size, factorScale R w P j = coeff K R P.coeff * w P.eq := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  unfold factorScale
  rw [hn, prod_range_succ, prod_eq_one, one_mul]
  · simp
  · intro j hj
    have := mem_range.mp hj
    simp only [ite_eq_right_iff]
    omega

/-- A row of the gate is a product of the relation, in a run. -/
theorem row_eq_some {g r : ℕ} {P : Relation.Product} (h : row R g r = some P) :
    ∃ run ∈ R.runs, R.runs[g]? = some run ∧ run[r]? = some P := by
  unfold row at h
  obtain ⟨run, hrun, hP⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨run, List.mem_of_getElem? hrun, hrun, hP⟩

/-- The table of the gate at a row: the scale of the factor times its value. -/
theorem table_gateOf (F : FieldFacts R) (pub v w : ℕ → K) (g j r : ℕ) :
    (gateOf R pub w).table R.slots.size v g j r =
      ((row R g r).map fun P =>
        factorScale R w P j * termsVal R (P.factors.getD j #[]).toList v).getD 0 := by
  unfold Gate.table gateOf
  dsimp only
  cases hrow : row R g r with
  | none => simp
  | some P =>
    obtain ⟨run, hrun, -, hP⟩ := row_eq_some hrow
    have hmem := (mem_runs hrun).1 P (List.mem_of_getElem? hP)
    simp only [Option.map_some, Option.getD_some, mul_assoc, ← mul_sum]
    rw [termsVal_eq_sum R v _ _ (factor_getD_slot F hmem j)]

/-- The sum of the products of the rows of one group is the sum over its run of the weighted
values of the products. -/
theorem sum_group (F : FieldFacts R) (pub v w : ℕ → K) {g m : ℕ} {run : List Relation.Product}
    (hg : R.runs[g]? = some run) (hm : run.length ≤ 2 ^ m) :
    ∑ i ∈ range (2 ^ m), ∏ j ∈ range ((run.head?.map (·.factors.size)).getD 0),
        (gateOf R pub w).table R.slots.size v g j i =
      (run.map fun P => w P.eq * productVal R v P).sum := by
  have hrun := List.mem_of_getElem? hg
  obtain ⟨hmem, P₀, hP₀, hhead, hdeg⟩ := mem_runs hrun
  rw [← sum_range_getElem? (fun P => w P.eq * productVal R v P) run (2 ^ m) hm, hhead]
  refine sum_congr rfl fun i _ => ?_
  simp only [table_gateOf F, Option.map_some, Option.getD_some]
  have hrow : row R g i = run[i]? := by simp [row, hg]
  rw [hrow]
  cases hP : run[i]? with
  | none =>
    have hpos : 0 < P₀.factors.size := by
      have := F.product_degree P₀ (hmem P₀ hP₀)
      omega
    exact prod_eq_zero (mem_range.mpr hpos) (by simp)
  | some P =>
    have hPr := List.mem_of_getElem? hP
    have hpos : 0 < P.factors.size := by
      have := F.product_degree P (hmem P hPr)
      omega
    simp only [Option.map_some, Option.getD_some]
    rw [← hdeg P hPr, prod_mul_distrib, prod_factorScale w P hpos, productVal,
      ← prod_range_getD (fun f : Array Relation.Term => termsVal R f.toList v) #[]
        P.factors.toList]
    simp [mul_comm, mul_assoc]

/-- **The gate sum of the batch.** Let `R` have no bit product and no selection and pass the
test at the profile `p` and the dimensions `d`. If every equation of `R` has value zero on the
slot values `v` and the public cells `pub`, then for every weights `w` the gate sum of
`gateOf R pub w` on `v`, over the groups and the rounds of `d`, is minus its constant and its
linear part. This is `hrel` of the circuit records for the gate `gateOf`.

The hypothesis `PallasHolds` is about the record `R`; that it holds for a witness of the
executable specification is `pallasHolds_of_satisfies`, for the record of the sections. -/
theorem gateSum_gateOf (hplain : R.plain = true) (hwf : R.WF p d) {pub v : ℕ → K}
    (hv : PallasHolds R pub v) (w : ℕ → K) :
    gateSum d.groups d.rounds ((gateOf R pub w).table R.slots.size v) =
      -(gateOf R pub w).constant - (gateOf R pub w).linear R.slots.size v := by
  obtain ⟨hf, -, hd⟩ := wf_iff.mp hwf
  have F := fieldFacts hf
  have hrows := groupRows_plain hplain
  have hgroups : d.groups = R.runs.map fun run => (run.head?.map (·.factors.size)).getD 0 := by
    rw [← hd]
    simp [Relation.dimensions, hrows]
  have hrounds : ∀ run ∈ R.runs, run.length ≤ 2 ^ d.rounds := by
    intro run hrun
    have hr : d.rounds = R.groupRows.foldl (fun r g => max r (ceilLg g.2)) 0 := by
      rw [← hd]
      rfl
    rw [hr, hrows]
    refine le_trans (le_two_pow_ceilLg _) (Nat.pow_le_pow_right (by norm_num) ?_)
    exact (le_foldl_max (fun g : ℕ × ℕ => ceilLg g.2) _ 0).2 (_, run.length)
      (List.mem_map.mpr ⟨run, hrun, rfl⟩)
  -- The gate sum is the sum of the weighted products.
  have hgs : gateSum d.groups d.rounds ((gateOf R pub w).table R.slots.size v) =
      (R.products.toList.map fun P => w P.eq * productVal R v P).sum := by
    have hflat : R.runs.flatten = R.products.toList := List.flatten_splitBy _ _
    unfold gateSum
    rw [hgroups, List.length_map]
    rw [← hflat, List.map_flatten, List.sum_flatten, List.map_map,
      ← sum_range_getElem? _ R.runs R.runs.length le_rfl]
    refine sum_congr rfl fun g hg => ?_
    have hg' : g < R.runs.length := mem_range.mp hg
    have hget : R.runs[g]? = some R.runs[g] := List.getElem?_eq_getElem hg'
    have hm := hrounds _ (List.getElem_mem hg')
    rw [hget]
    simp only [Option.map_some, Option.getD_some, Function.comp_apply]
    rw [← sum_group F pub v w hget hm]
    simp [hg']
  -- The weighted sum of the equations.
  have hsum : ∑ i ∈ range R.equations.size, w i * equationVal R pub v i = 0 :=
    sum_eq_zero fun i hi => by rw [hv i (mem_range.mp hi), mul_zero]
  have hlin : (gateOf R pub w).linear R.slots.size v =
      ∑ i ∈ range R.equations.size,
        w i * termsVal R (R.equations.getD i default).linear.toList v := by
    unfold Gate.linear gateOf
    dsimp only
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i < R.equations.size := mem_range.mp hi
    have hmem : R.equations.getD i default ∈ R.equations.toList := by simp [Array.getD, hi']
    rw [termsVal_eq_sum R v _ _ (F.linear_slot _ hmem), mul_sum]
    exact sum_congr rfl fun s _ => mul_assoc _ _ _
  have hprod := sum_range_indicator w (fun P : Relation.Product => P.eq) (productVal R v)
    R.equations.size R.products.toList F.product_eq
  have hpub := sum_range_indicator w (fun c : Relation.PublicCell => c.eq) (fun c => pub c.cell)
    R.equations.size R.publics.toList F.public_eq
  have hconst : (gateOf R pub w).constant =
      (∑ i ∈ range R.equations.size, w i * coeff K R (R.equations.getD i default).constant) -
        (R.publics.toList.map fun c => w c.eq * pub c.cell).sum := rfl
  simp only [equationVal, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] at hsum
  rw [hprod, hpub] at hsum
  rw [hgs, hlin, hconst]
  linear_combination hsum

end GateSum

end PQZcash.Hinoki.ZK.RelationModel
