module

public import PQZcash.Hinoki.Soundness.Pallas.Selections

@[expose] public section

/-!
# The projection of the gate sumcheck's end onto the slots

The gate sumcheck of the masked Pallas reduction ends with the values of the forms of the
products at a point. `project` gives each value a power of a challenge `eta`, adds the values to
the claim with their powers, and adds to the weights of the slots what the values should be as
weighted sums of the slots, with the same powers. This file says what it computes, and proves
the step sound.

* `project_eq` writes `project` as two folds, over the gate groups (`addGateGroup`) and over the
  point selections (`addSelection`).
* `of_project` is what it computes, for values of the slots that are zero past the weights. The
  claim grows by the values that were sent, each with its power of `eta` (`sentValues`). The sum
  of the slots' values with the weights grows by the values of the gate's tables at the point,
  each with the same power (`tableValues`).
* `projectionSet` is the set of the challenge: the points where the two polynomials with those
  coefficients agree without being the same. It has at most as many elements as the terminal
  products have factors (`card_projectionSet_le_gateDegrees`).
* `eq_or_mem_of_project` is the soundness of the step. If the projected claim has the value of
  the sum of the slots' values with the projected weights, then *either* the claim that
  `project` took has the value of the sum with the weights that it took, and each value that
  was sent is the value of its table at the point, *or* `eta` is in the set.

What is taken of a point selection is `SelectionTables.Fit`, which the split lookup's result
gives (`fit_selectionTables`). That every product has a form is assumed (`ProductsHaveForms`).
-/

namespace PQZcash.Hinoki.Pallas

open CompPoly CompElliptic.Fields.Pasta
open PQZcash.Polynomial
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

local notation "Fp" => PallasBaseField

variable {O : blake3.Tables}

/-! ## The projection's loops as folds -/

/-- **The state of the loop that gives the values of a group their powers of `eta`**: the claim,
the number of the next value, the power, and the weights. -/
structure WeighState where
  /-- The claim. -/
  claim : Affine
  /-- The number of the next value. -/
  next : ℕ
  /-- The power of `eta`. -/
  power : Fp
  /-- The weights: the powers that the values of the group have so far. -/
  weights : Array Fp

/-- One value of the gate sumcheck's end gets the next power of `eta`: the power is a weight of
its group, and the value is added to the claim with it. The state is the claim, the number of
the next value, the power and the weights. -/
def weighStep (eta : Fp) (factors : Array Affine) (s : WeighState) : WeighState :=
  { claim := s.claim.addScaled (factors[s.next]?.getD (Affine.public 0)) (s.power * eta),
    next := s.next + 1, power := s.power * eta, weights := s.weights.push (s.power * eta) }

/-- The next `n` values get their powers of `eta`. -/
def weigh (eta : Fp) (factors : Array Affine) (n : ℕ) (s : WeighState) : WeighState :=
  (List.range' 0 n).foldl (fun s _ => weighStep eta factors s) s

/-- The forms of a product add their terms to the weights of the slots: a term's coefficient
with the weight of its form's value, and the product's weight `w` at the point, or `last` for
the last form of the group's degree. The state is the weights and the number of the form. -/
def addForms (weights : Array Fp) (degree : ℕ) (w last : Fp) (words : Array Fp)
    (forms : List (List Relation.Term)) : Array Fp × ℕ :=
  forms.foldl (fun (s : Array Fp × ℕ) form =>
    (form.foldl (fun words term => words.modify term.slot
      (· + weights.getD s.2 0 * (if s.2 + 1 = degree then last else w) * term.coefficient)) s.1,
      s.2 + 1)) (words, 0)

/-- The product of a row of a gate group adds its forms. -/
def addProduct (r : Relation) (point : List Fp) (batch : Batch) (weights : Array Fp)
    (degree first : ℕ) (words : Array Fp) (index : ℕ) : Array Fp :=
  match r.products[first + index]? with
  | some product =>
    (addForms weights degree ((eqTable point).getD index 0)
      ((eqTable point).getD index 0 * batch.equations.getD product.equation 0
        * product.coefficient) words product.forms).1
  | none => words

/-- A run of bit products adds its right bit with the first weight and its left bits with the
second and the weights of their equations. The state is the weights and the row of the run. -/
def addRun (point : List Fp) (batch : Batch) (weights : Array Fp) (s : Array Fp × ℕ)
    (run : List Relation.BitProduct) : Array Fp × ℕ :=
  (run.foldl (fun words product => words.modify product.left
      (· + weights.getD 1 0 * (eqTable point).getD s.2 0
        * batch.equations.getD product.equation 0))
    (match run.head? with
      | some head => s.1.modify head.right (· + weights.getD 0 0 * (eqTable point).getD s.2 0)
      | none => s.1), s.2 + 1)

/-- **The state of the loop of `project` over the gate groups**: the weights of the slots, the
claim, the number of the next value, the power of `eta`, and the group's first product. -/
structure GroupsState where
  /-- The weights of the slots. -/
  words : Array Fp
  /-- The claim. -/
  claim : Affine
  /-- The number of the next value. -/
  next : ℕ
  /-- The power of `eta`. -/
  power : Fp
  /-- The group's first product. -/
  first : ℕ

/-- What `project` does for a gate group. The state is the weights of the slots, the claim, the
number of the next value, the power of `eta` and the group's first product. -/
def addGateGroup (r : Relation) (point : List Fp) (eta : Fp) (batch : Batch)
    (factors : Array Affine) (s : GroupsState) (group : Relation.GateGroup) : GroupsState :=
  let weighed := weigh eta factors group.degree
    { claim := s.claim, next := s.next, power := s.power, weights := #[] }
  let words := (List.range' 0 group.terms).foldl
    (addProduct r point batch weighed.weights group.degree s.first) s.words
  { words :=
      if group.bitGroups ≠ 0 then
        ((bitRuns r).foldl (addRun point batch weighed.weights) (words, group.terms)).1
      else words,
    claim := weighed.claim, next := weighed.next, power := weighed.power,
    first := s.first + group.terms }

/-- **The state of the loop of `project` over the point selections**: the claim, the number of
the next value, the power of `eta`, and the batch. -/
structure SelectionsState where
  /-- The claim. -/
  claim : Affine
  /-- The number of the next value. -/
  next : ℕ
  /-- The power of `eta`. -/
  power : Fp
  /-- The batch. -/
  batch : Batch

/-- What `project` does for a point selection. The state is the claim, the number of the next
value, the power of `eta` and the batch. -/
def addSelection (point : List Fp) (eta : Fp) (factors : Array Affine) (s : SelectionsState)
    (selection : Relation.Selection) : SelectionsState :=
  let weighed := weigh eta factors 3
    { claim := s.claim, next := s.next, power := s.power, weights := #[] }
  { claim := weighed.claim, next := weighed.next, power := weighed.power,
    batch := projectSelection selection point (weighed.weights.getD 0 0)
      (weighed.weights.getD 1 0) (weighed.weights.getD 2 0) s.batch }

/-- What `project` does for the gate groups, from the batch's weights and the claim. -/
def projectGroups (r : Relation) (point : List Fp) (eta : Fp) (batch : Batch)
    (factors : Array Affine) (claim : Affine) : GroupsState :=
  r.gateGroups.foldl (addGateGroup r point eta batch factors)
    { words := batch.words, claim := claim, next := 0, power := 1, first := 0 }

/-- What `project` does for the point selections, after the gate groups. -/
def projectSelections (r : Relation) (point : List Fp) (eta : Fp) (batch : Batch)
    (factors : Array Affine) (s : GroupsState) : SelectionsState :=
  r.selections.toList.foldl (addSelection point eta factors)
    { claim := s.claim, next := s.next, power := s.power, batch := { batch with words := s.words } }

/-- **`project` is two folds**, over the gate groups and then over the point selections. The
lemmas below are about the folds, and the loops are not unfolded again. -/
theorem project_eq (r : Relation) (point : List Fp) (eta : Fp) (batch : Batch)
    (factors : Array Affine) (claim : Affine) :
    project r point eta batch factors claim
      = ((projectSelections r point eta batch factors
            (projectGroups r point eta batch factors claim)).batch,
          (projectSelections r point eta batch factors
            (projectGroups r point eta batch factors claim)).claim) := by
  unfold project
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    ← Array.forIn_toList, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, pure_bind]
  rw [forIn_eq_foldl _ _ _
    (fun t group =>
      (fun s : GroupsState => (s.words, s.claim, s.next, s.power, s.first))
        (addGateGroup r point eta batch factors
          { words := t.1, claim := t.2.1, next := t.2.2.1, power := t.2.2.2.1,
            first := t.2.2.2.2 }
          group))]
  · rw [List.foldl_hom (fun s : GroupsState => (s.words, s.claim, s.next, s.power, s.first))
      (g₁ := addGateGroup r point eta batch factors) (init := ⟨_, _, _, _, _⟩)]
    · simp only [map_pure]
      rw [List.foldl_hom (fun s : SelectionsState => (s.claim, s.next, s.power, s.batch))
        (g₁ := addSelection point eta factors) (init := ⟨_, _, _, _⟩)]
      · rfl
      · intro _ _
        rw [List.foldl_hom (fun s : WeighState => (s.claim, s.next, s.power, s.weights))
          (g₁ := fun s _ => weighStep eta factors s) (init := ⟨_, _, _, _⟩)]
        · rfl
        · intro _ _
          rfl
    · intro _ _
      rfl
  · rintro group ⟨words, claim, next, power, first⟩
    rw [List.foldl_hom (fun s : WeighState => (s.claim, s.next, s.power, s.weights))
      (g₁ := fun s _ => weighStep eta factors s) (init := ⟨_, _, _, _⟩)]
    · rw [forIn_eq_foldl _ _ _
        (addProduct r point batch (weigh eta factors group.degree
          { claim := claim, next := next, power := power, weights := #[] }).weights group.degree
          first)
        (by
          intro index words
          unfold addProduct
          cases r.products[first + index]? <;> rfl), pure_bind,
        forIn_eq_foldl _ _ _
          (addRun point batch (weigh eta factors group.degree
            { claim := claim, next := next, power := power, weights := #[] }).weights)
          (by
            intro run state
            unfold addRun
            cases run.head? <;> rfl), map_pure]
      by_cases hzero : group.bitGroups = 0
      · simp only [addGateGroup, ne_eq, hzero, not_true_eq_false, ↓reduceIte]
        rfl
      · simp only [addGateGroup, ne_eq, hzero, not_false_eq_true, ↓reduceIte]
        rfl
    · intro _ _
      rfl

/-! ## Polynomials from their coefficients -/

/-- The value of the polynomial of two lists of coefficients, one after the other. -/
theorem eval_ofCoefficients_append (A B : List Fp) (x : Fp) :
    (ofCoefficients (A ++ B)).eval x
      = (ofCoefficients A).eval x + x ^ A.length * (ofCoefficients B).eval x := by
  induction A with
  | nil => simp [ofCoefficients]
  | cons a A ih =>
    simp only [List.cons_append, ofCoefficients, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, ih, List.length_cons, pow_succ]
    ring

/-- The value of the polynomial with the coefficients `g 0`, ..., `g (d - 1)`. -/
theorem eval_ofCoefficients_map_range (g : ℕ → Fp) (d : ℕ) (x : Fp) :
    (ofCoefficients ((List.range d).map g)).eval x = ∑ i ∈ Finset.range d, g i * x ^ i := by
  induction d with
  | zero => simp [ofCoefficients]
  | succ d ih =>
    rw [List.range_succ, List.map_append, eval_ofCoefficients_append, ih, Finset.sum_range_succ,
      List.length_map, List.length_range]
    simp only [List.map_cons, List.map_nil, ofCoefficients, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]
    ring

/-- Lists of the same length with the same polynomial are the same. -/
theorem ofCoefficients_injective : ∀ {A B : List Fp}, A.length = B.length →
    ofCoefficients A = ofCoefficients B → A = B
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => absurd h (by simp)
  | _ :: _, [], h, _ => absurd h (by simp)
  | a :: A, b :: B, hlength, h => by
    rw [ofCoefficients, ofCoefficients] at h
    have hconstant : a = b := by
      have := congrArg (fun p => p.coeff 0) h
      simpa using this
    rw [hconstant, add_right_inj] at h
    have hrest := mul_left_cancel₀ Polynomial.X_ne_zero h
    rw [hconstant, ofCoefficients_injective (by simpa using hlength) hrest]

/-! ## The weights of a group -/

/-- Weighing `n + 1` values is one step and then weighing `n`. -/
theorem weigh_succ (eta : Fp) (factors : Array Affine) (n : ℕ) (s : WeighState) :
    weigh eta factors (n + 1) s = weigh eta factors n (weighStep eta factors s) := by
  have key : ∀ (n start : ℕ) (s : WeighState),
      (List.range' start n).foldl (fun s _ => weighStep eta factors s) s
        = (List.range' 0 n).foldl (fun s _ => weighStep eta factors s) s := by
    intro n
    induction n with
    | zero => intro start s; rfl
    | succ n ih =>
      intro start s
      rw [List.range'_succ, List.foldl_cons, List.range'_succ, List.foldl_cons, ih, ih (0 + 1)]
  unfold weigh
  rw [List.range'_succ, List.foldl_cons, key]

/-- **What the weights of a group are.** After `n` values: the number of the next value is `n`
more, the power has `n` more factors `eta`, the weights are the powers on the way, and the
claim has grown by the values with their weights. -/
theorem of_weigh (eta : Fp) (factors : Array Affine) (pads : ℕ → Fp) :
    ∀ (n : ℕ) (claim : Affine) (next : ℕ) (power : Fp) (weights : Array Fp),
      (weigh eta factors n
          { claim := claim, next := next, power := power, weights := weights }).next = next + n
        ∧ (weigh eta factors n
            { claim := claim, next := next, power := power, weights := weights }).power
          = power * eta ^ n
        ∧ (weigh eta factors n
            { claim := claim, next := next, power := power, weights := weights }).weights.toList
          = weights.toList ++ ((List.range n).map fun i => power * eta ^ (i + 1))
        ∧ (weigh eta factors n
            { claim := claim, next := next, power := power, weights := weights }).claim.eval pads
          = claim.eval pads + power * eta * (ofCoefficients ((List.range n).map fun i =>
              (factors[next + i]?.getD (Affine.public 0)).eval pads)).eval eta
  | 0, claim, next, power, weights => by
    simp [weigh, ofCoefficients]
  | n + 1, claim, next, power, weights => by
    have hstep : weighStep eta factors
          { claim := claim, next := next, power := power, weights := weights }
        = { claim := claim.addScaled (factors[next]?.getD (Affine.public 0)) (power * eta),
            next := next + 1, power := power * eta, weights := weights.push (power * eta) } :=
      rfl
    rw [weigh_succ, hstep]
    obtain ⟨hnext, hpower, hweights, hclaim⟩ := of_weigh eta factors pads n
      (claim.addScaled (factors[next]?.getD (Affine.public 0)) (power * eta)) (next + 1)
      (power * eta) (weights.push (power * eta))
    refine ⟨by rw [hnext]; omega, by rw [hpower]; ring, ?_, ?_⟩
    · rw [hweights, Array.toList_push, List.append_assoc, List.singleton_append,
        List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ _ rfl (congrArg₂ _ (by ring) (List.map_congr_left fun i _ => ?_))
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      ring
    · have hlist : ((List.range n).map fun i =>
            (factors[next + 1 + i]?.getD (Affine.public 0)).eval pads)
          = (List.range n).map ((fun i => (factors[next + i]?.getD (Affine.public 0)).eval pads)
            ∘ Nat.succ) :=
        List.map_congr_left fun i _ => by
          simp only [Function.comp_apply, Nat.succ_eq_add_one]
          rw [Nat.add_assoc, Nat.add_comm 1 i]
      rw [hclaim, Affine.eval_addScaled, hlist, List.range_succ_eq_map, List.map_cons,
        List.map_map, ofCoefficients]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Nat.add_zero]
      ring

/-! ## What the folds add to the sum of the slots' values -/

/-- A fold of steps that each keep the number of the weights and add to the sum of the slots'
values keeps the number and adds the steps' sums. -/
theorem wordsValue_foldl {α : Type} (step : Array Fp → α → Array Fp) (delta : α → Fp)
    {slots : ℕ → Fp} {n : ℕ}
    (hstep : ∀ words a, words.size = n → (step words a).size = n
      ∧ wordsValue (step words a) slots = wordsValue words slots + delta a) :
    ∀ (l : List α) (words : Array Fp), words.size = n →
      (l.foldl step words).size = n
        ∧ wordsValue (l.foldl step words) slots = wordsValue words slots + (l.map delta).sum
  | [], words, hsize => ⟨hsize, by simp⟩
  | a :: l, words, hsize => by
    obtain ⟨hsize', hvalue'⟩ := hstep words a hsize
    obtain ⟨hsizeRest, hvalueRest⟩ := wordsValue_foldl step delta hstep l (step words a) hsize'
    exact ⟨hsizeRest, by
      rw [List.foldl_cons, hvalueRest, hvalue', List.map_cons, List.sum_cons, add_assoc]⟩

/-- The forms of a product, from the form `start` on, add their values with their weights. -/
theorem of_foldl_forms (weights : Array Fp) (degree : ℕ) (w last : Fp) {slots : ℕ → Fp} {n : ℕ}
    (hslots : ∀ i, n ≤ i → slots i = 0) :
    ∀ (forms : List (List Relation.Term)) (words : Array Fp) (start : ℕ), words.size = n →
      (forms.foldl (fun (s : Array Fp × ℕ) form =>
          (form.foldl (fun words term => words.modify term.slot
            (· + weights.getD s.2 0 * (if s.2 + 1 = degree then last else w)
              * term.coefficient)) s.1, s.2 + 1)) (words, start)).1.size = n
        ∧ wordsValue (forms.foldl (fun (s : Array Fp × ℕ) form =>
          (form.foldl (fun words term => words.modify term.slot
            (· + weights.getD s.2 0 * (if s.2 + 1 = degree then last else w)
              * term.coefficient)) s.1, s.2 + 1)) (words, start)).1 slots
          = wordsValue words slots + ∑ j ∈ Finset.range forms.length,
            weights.getD (start + j) 0 * (if start + j + 1 = degree then last else w)
              * linearValue (forms.getD j []) slots
  | [], words, start, hsize => by simp [hsize]
  | form :: forms, words, start, hsize => by
    rw [List.foldl_cons]
    dsimp only
    obtain ⟨hsize', hvalue'⟩ := wordsValue_foldl_modify (slots := slots)
      (fun term : Relation.Term => term.slot)
      (fun term x => x + weights.getD start 0 * (if start + 1 = degree then last else w)
        * term.coefficient)
      (fun term => weights.getD start 0 * (if start + 1 = degree then last else w)
        * term.coefficient)
      (fun _ _ => rfl) form words (by rw [hsize]; exact hslots)
    obtain ⟨hsizeRest, hvalueRest⟩ := of_foldl_forms weights degree w last hslots forms _
      (start + 1) (hsize'.trans hsize)
    refine ⟨hsizeRest, ?_⟩
    rw [hvalueRest, hvalue', List.length_cons, Finset.sum_range_succ']
    have h1 : ∀ j, start + 1 + j = start + (j + 1) := fun j => by omega
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, h1, mul_assoc,
      List.sum_map_mul_left, linearValue]
    ring

/-- What the forms of the product of a row add to the sum of the slots' values. -/
def productDelta (r : Relation) (point : List Fp) (batch : Batch) (slots : ℕ → Fp)
    (weights : Array Fp) (degree first index : ℕ) : Fp :=
  match r.products[first + index]? with
  | some product => ∑ j ∈ Finset.range product.forms.length,
      weights.getD j 0 * (if j + 1 = degree then (eqTable point).getD index 0
          * batch.equations.getD product.equation 0 * product.coefficient
        else (eqTable point).getD index 0) * linearValue (product.forms.getD j []) slots
  | none => 0

/-- The product of a row keeps the number of the weights and adds `productDelta`. -/
theorem of_addProduct (r : Relation) (point : List Fp) (batch : Batch) (weights : Array Fp)
    (degree first : ℕ) {slots : ℕ → Fp} {n : ℕ} (hslots : ∀ i, n ≤ i → slots i = 0)
    (words : Array Fp) (index : ℕ) (hsize : words.size = n) :
    (addProduct r point batch weights degree first words index).size = n
      ∧ wordsValue (addProduct r point batch weights degree first words index) slots
        = wordsValue words slots
          + productDelta r point batch slots weights degree first index := by
  unfold addProduct productDelta
  cases r.products[first + index]? with
  | none => exact ⟨hsize, (add_zero _).symm⟩
  | some product =>
    have h := of_foldl_forms weights degree ((eqTable point).getD index 0)
      ((eqTable point).getD index 0 * batch.equations.getD product.equation 0
        * product.coefficient) hslots product.forms words 0 hsize
    simpa only [addForms, Nat.zero_add] using h

/-- The left bits of a run add their values with the second weight and the weights of their
equations. -/
theorem of_foldl_left (point : List Fp) (batch : Batch) (weights : Array Fp) {slots : ℕ → Fp}
    {n : ℕ} (hslots : ∀ i, n ≤ i → slots i = 0) (index : ℕ) (run : List Relation.BitProduct)
    (start : Array Fp) (hsize : start.size = n) :
    (run.foldl (fun words product => words.modify product.left
        (· + weights.getD 1 0 * (eqTable point).getD index 0
          * batch.equations.getD product.equation 0)) start).size = n
      ∧ wordsValue (run.foldl (fun words product => words.modify product.left
        (· + weights.getD 1 0 * (eqTable point).getD index 0
          * batch.equations.getD product.equation 0)) start) slots
        = wordsValue start slots + weights.getD 1 0 * (eqTable point).getD index 0
          * (run.map fun product =>
            batch.equations.getD product.equation 0 * slots product.left).sum := by
  obtain ⟨hsize', hvalue'⟩ := wordsValue_foldl_modify (slots := slots)
    (fun product : Relation.BitProduct => product.left)
    (fun product x => x + weights.getD 1 0 * (eqTable point).getD index 0
      * batch.equations.getD product.equation 0)
    (fun product => weights.getD 1 0 * (eqTable point).getD index 0
      * batch.equations.getD product.equation 0)
    (fun _ _ => rfl) run start (by rw [hsize]; exact hslots)
  refine ⟨hsize'.trans hsize, ?_⟩
  rw [hvalue']
  simp only [mul_assoc, List.sum_map_mul_left]

/-- What the run of a row adds to the sum of the slots' values. -/
def runDelta (point : List Fp) (batch : Batch) (slots : ℕ → Fp) (weights : Array Fp) (x : ℕ) :
    Option (List Relation.BitProduct) → Fp
  | some run => (eqTable point).getD x 0
      * (weights.getD 0 0 * (match run.head? with
          | some head => slots head.right
          | none => 0)
        + weights.getD 1 0 * (run.map fun product =>
          batch.equations.getD product.equation 0 * slots product.left).sum)
  | none => 0

/-- A run keeps the number of the weights, goes on to the next row and adds `runDelta`. -/
theorem of_addRun (point : List Fp) (batch : Batch) (weights : Array Fp) {slots : ℕ → Fp}
    {n : ℕ} (hslots : ∀ i, n ≤ i → slots i = 0) (words : Array Fp) (index : ℕ)
    (run : List Relation.BitProduct) (hsize : words.size = n) :
    (addRun point batch weights (words, index) run).1.size = n
      ∧ (addRun point batch weights (words, index) run).2 = index + 1
      ∧ wordsValue (addRun point batch weights (words, index) run).1 slots
        = wordsValue words slots + runDelta point batch slots weights index (some run) := by
  unfold addRun runDelta
  dsimp only
  cases run.head? with
  | none =>
    obtain ⟨hsize', hvalue'⟩ := of_foldl_left point batch weights hslots index run words hsize
    refine ⟨hsize', rfl, ?_⟩
    rw [hvalue']
    ring
  | some head =>
    obtain ⟨hsize', hvalue'⟩ := of_foldl_left point batch weights hslots index run
      (words.modify head.right (· + weights.getD 0 0 * (eqTable point).getD index 0))
      (by rw [Array.size_modify]; exact hsize)
    refine ⟨hsize', rfl, ?_⟩
    rw [hvalue', wordsValue_modify _ _ _ (by rw [hsize]; exact hslots)]
    ring

/-- The runs of the bit products, from a row on, add `runDelta` for each. -/
theorem of_foldl_addRun (point : List Fp) (batch : Batch) (weights : Array Fp) {slots : ℕ → Fp}
    {n : ℕ} (hslots : ∀ i, n ≤ i → slots i = 0) :
    ∀ (runs : List (List Relation.BitProduct)) (words : Array Fp) (index : ℕ),
      words.size = n →
      (runs.foldl (addRun point batch weights) (words, index)).1.size = n
        ∧ wordsValue (runs.foldl (addRun point batch weights) (words, index)).1 slots
          = wordsValue words slots + ∑ k ∈ Finset.range runs.length,
            runDelta point batch slots weights (index + k) runs[k]?
  | [], words, index, hsize => by simp [hsize]
  | run :: runs, words, index, hsize => by
    obtain ⟨hsize1, hindex1, hvalue1⟩ := of_addRun point batch weights hslots words index run hsize
    have heta : addRun point batch weights (words, index) run
        = ((addRun point batch weights (words, index) run).1, index + 1) := by
      rw [← hindex1]
    obtain ⟨hsizeRest, hvalueRest⟩ := of_foldl_addRun point batch weights hslots runs _
      (index + 1) hsize1
    rw [List.foldl_cons, heta]
    refine ⟨hsizeRest, ?_⟩
    rw [hvalueRest, hvalue1, List.length_cons, Finset.sum_range_succ']
    have h1 : ∀ k, index + 1 + k = index + (k + 1) := fun k => by omega
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Nat.add_zero, h1]
    ring

/-! ## A gate group -/

/-- The batch of a table of a gate group at a point of the whole cube: the rows of the products,
and the rows of the runs of the bit products. The other rows are zero. -/
theorem tableAt_groupTable (r : Relation) (equations : Array Fp) (slots : ℕ → Fp)
    (group : Relation.GateGroup) (first i : ℕ) (point : List Fp)
    (hbits : group.bitGroups ≠ 0 → group.bitGroups = (bitRuns r).length)
    (hrows : group.terms + group.bitGroups ≤ 2 ^ point.length) :
    tableAt point (groupTable r equations slots group first i) 0
      = ∑ x ∈ Finset.range group.terms,
          (eqTable point).getD x 0 * groupTable r equations slots group first i x
        + ∑ k ∈ Finset.range group.bitGroups, (eqTable point).getD (group.terms + k) 0
          * groupTable r equations slots group first i (group.terms + k) := by
  rw [tableAt_zero]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hrows
  rw [hm, Finset.sum_range_add, Finset.sum_range_add]
  have hrest : ∑ x ∈ Finset.range m, (eqTable point).getD (group.terms + group.bitGroups + x) 0
      * groupTable r equations slots group first i (group.terms + group.bitGroups + x) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have hzero : groupTable r equations slots group first i
        (group.terms + group.bitGroups + x) = 0 := by
      unfold groupTable
      have hlt : ¬ group.terms + group.bitGroups + x < group.terms := by omega
      simp only [hlt, ↓reduceIte]
      by_cases hbit : group.bitGroups = 0
      · simp only [ne_eq, hbit, not_true_eq_false, ↓reduceIte]
      · simp only [ne_eq, hbit, not_false_eq_true, ↓reduceIte]
        rw [List.getElem?_eq_none (by have := hbits hbit; omega)]
    rw [hzero, mul_zero]
  rw [hrest, add_zero]

/-- **What a gate group adds is the values of its tables at the point, with their weights.** The
products of the group's rows and the runs of the bit products add to the sum of the slots'
values what the polynomial of the values of the group's tables at the point is at `eta`, times
the group's first weight. -/
theorem sum_deltas_eq (r : Relation) (point : List Fp) (batch : Batch) (slots : ℕ → Fp)
    (group : Relation.GateGroup) (first : ℕ) (W : Array Fp) (power eta : Fp)
    (hW : ∀ i < group.degree, W.getD i 0 = power * eta ^ (i + 1))
    (hproducts : ∀ x < group.terms, ∃ product,
      r.products[first + x]? = some product ∧ product.forms.length = group.degree)
    (hbits : group.bitGroups ≠ 0 →
      group.degree = 2 ∧ group.bitGroups = (bitRuns r).length)
    (hrows : group.terms + group.bitGroups ≤ 2 ^ point.length) :
    ∑ x ∈ Finset.range group.terms, productDelta r point batch slots W group.degree first x
        + (if group.bitGroups ≠ 0 then ∑ k ∈ Finset.range (bitRuns r).length,
            runDelta point batch slots W (group.terms + k) (bitRuns r)[k]? else 0)
      = power * eta * (ofCoefficients ((groupTables r batch.equations slots group first).map
          fun table => tableAt point table 0)).eval eta := by
  have hproductsPart : ∑ x ∈ Finset.range group.terms,
        productDelta r point batch slots W group.degree first x
      = ∑ i ∈ Finset.range group.degree, W.getD i 0 * ∑ x ∈ Finset.range group.terms,
          (eqTable point).getD x 0 * groupTable r batch.equations slots group first i x := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨product, hproduct, hlength⟩ := hproducts x (Finset.mem_range.mp hx)
    simp only [productDelta, hproduct]
    rw [hlength]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [groupTable, Finset.mem_range.mp hx, ↓reduceIte, hproduct]
    by_cases hc : j + 1 = group.degree
    · simp only [hc, ↓reduceIte]
      ring
    · simp only [hc, ↓reduceIte]
      ring
  have hbitsPart : (if group.bitGroups ≠ 0 then ∑ k ∈ Finset.range (bitRuns r).length,
        runDelta point batch slots W (group.terms + k) (bitRuns r)[k]? else 0)
      = ∑ i ∈ Finset.range group.degree, W.getD i 0 * ∑ k ∈ Finset.range group.bitGroups,
          (eqTable point).getD (group.terms + k) 0
            * groupTable r batch.equations slots group first i (group.terms + k) := by
    by_cases hbit : group.bitGroups = 0
    · simp only [ne_eq, hbit, not_true_eq_false, ↓reduceIte, Finset.range_zero,
        Finset.sum_empty, mul_zero, Finset.sum_const_zero]
    · obtain ⟨hdegree, hlength⟩ := hbits hbit
      simp only [ne_eq, hbit, not_false_eq_true, ↓reduceIte]
      rw [hdegree, hlength, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      have hlt : ¬ group.terms + k < group.terms := by omega
      simp only [runDelta, groupTable, hlt, ↓reduceIte, ne_eq, hbit, not_false_eq_true,
        Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk', one_ne_zero]
      cases (bitRuns r)[k].head? <;> dsimp only <;> ring
  rw [hproductsPart, hbitsPart, ← Finset.sum_add_distrib, groupTables, List.map_map,
    eval_ofCoefficients_map_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Function.comp_apply, tableAt_groupTable r batch.equations slots group first i point
    (fun h => (hbits h).2) hrows, hW i (Finset.mem_range.mp hi)]
  ring

/-- **What `project` does for a gate group.** The number of the weights of the slots is kept,
the group's values get the next powers of `eta`, the claim grows by the values with their
powers, and the sum of the slots' values grows by the values of the group's tables at the point
with the same powers. -/
theorem of_addGateGroup (r : Relation) (point : List Fp) (eta : Fp) (batch : Batch)
    (factors : Array Affine) {slots : ℕ → Fp} (pads : ℕ → Fp)
    (hslots : ∀ i, batch.words.size ≤ i → slots i = 0) (group : Relation.GateGroup)
    (words : Array Fp) (claim : Affine) (next : ℕ) (power : Fp) (first : ℕ)
    (hsize : words.size = batch.words.size)
    (hproducts : ∀ x < group.terms, ∃ product,
      r.products[first + x]? = some product ∧ product.forms.length = group.degree)
    (hbits : group.bitGroups ≠ 0 →
      group.degree = 2 ∧ group.bitGroups = (bitRuns r).length)
    (hrows : group.terms + group.bitGroups ≤ 2 ^ point.length) :
    (addGateGroup r point eta batch factors
          { words := words, claim := claim, next := next, power := power, first := first }
          group).words.size
        = batch.words.size
      ∧ (addGateGroup r point eta batch factors
          { words := words, claim := claim, next := next, power := power, first := first }
          group).next
        = next + group.degree
      ∧ (addGateGroup r point eta batch factors
          { words := words, claim := claim, next := next, power := power, first := first }
          group).power
        = power * eta ^ group.degree
      ∧ (addGateGroup r point eta batch factors
          { words := words, claim := claim, next := next, power := power, first := first }
          group).first = first + group.terms
      ∧ (addGateGroup r point eta batch factors
          { words := words, claim := claim, next := next, power := power, first := first }
          group).claim.eval pads
        = claim.eval pads + power * eta * (ofCoefficients ((List.range group.degree).map
            fun i => (factors[next + i]?.getD (Affine.public 0)).eval pads)).eval eta
      ∧ wordsValue (addGateGroup r point eta batch factors
          { words := words, claim := claim, next := next, power := power, first := first }
          group).words slots
        = wordsValue words slots + power * eta * (ofCoefficients
            ((groupTables r batch.equations slots group first).map
              fun table => tableAt point table 0)).eval eta := by
  obtain ⟨hnext, hpower, hweights, hclaim⟩ :=
    of_weigh eta factors pads group.degree claim next power #[]
  generalize hweighed : weigh eta factors group.degree
    { claim := claim, next := next, power := power, weights := #[] } = weighed
    at hnext hpower hweights hclaim
  have hW : ∀ i < group.degree, weighed.weights.getD i 0 = power * eta ^ (i + 1) := by
    intro i hi
    rw [← Lookup.getD_toList, hweights]
    simp [List.getD_eq_getElem?_getD, hi]
  obtain ⟨hsize2, hvalue2⟩ := wordsValue_foldl
    (addProduct r point batch weighed.weights group.degree first)
    (productDelta r point batch slots weighed.weights group.degree first)
    (fun words index h => of_addProduct r point batch _ group.degree first hslots words index h)
    (List.range' 0 group.terms) words hsize
  have hrange : ((List.range' 0 group.terms).map
        (productDelta r point batch slots weighed.weights group.degree first)).sum
      = ∑ x ∈ Finset.range group.terms,
        productDelta r point batch slots weighed.weights group.degree first x := by
    rw [← List.range_eq_range', sum_map_range]
  rw [hrange] at hvalue2
  obtain ⟨hsize3, hvalue3⟩ := of_foldl_addRun point batch weighed.weights hslots (bitRuns r) _
    group.terms hsize2
  have hsum := sum_deltas_eq r point batch slots group first _ power eta hW hproducts hbits hrows
  have hfst : (addGateGroup r point eta batch factors
        { words := words, claim := claim, next := next, power := power, first := first }
        group).words
      = if group.bitGroups ≠ 0 then
          ((bitRuns r).foldl (addRun point batch weighed.weights)
            ((List.range' 0 group.terms).foldl
              (addProduct r point batch weighed.weights group.degree first) words,
              group.terms)).1
        else (List.range' 0 group.terms).foldl
          (addProduct r point batch weighed.weights group.degree first) words := by
    rw [← hweighed]
    rfl
  have hrest : (addGateGroup r point eta batch factors
        { words := words, claim := claim, next := next, power := power, first := first }
        group).next = weighed.next
      ∧ (addGateGroup r point eta batch factors
        { words := words, claim := claim, next := next, power := power, first := first }
        group).power = weighed.power
      ∧ (addGateGroup r point eta batch factors
        { words := words, claim := claim, next := next, power := power, first := first }
        group).claim = weighed.claim := by
    rw [← hweighed]
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨?_, hrest.1.trans hnext, hrest.2.1.trans hpower, rfl,
    (congrArg (·.eval pads) hrest.2.2).trans hclaim, ?_⟩
  · rw [hfst]
    by_cases hbit : group.bitGroups = 0
    · simp only [ne_eq, hbit, not_true_eq_false, ↓reduceIte]
      exact hsize2
    · simp only [ne_eq, hbit, not_false_eq_true, ↓reduceIte]
      exact hsize3
  · rw [hfst]
    by_cases hbit : group.bitGroups = 0
    · simp only [ne_eq, hbit, not_true_eq_false, ↓reduceIte, add_zero] at hsum ⊢
      rw [hvalue2, hsum]
    · simp only [ne_eq, hbit, not_false_eq_true, ↓reduceIte] at hsum ⊢
      rw [hvalue3, hvalue2, add_assoc, hsum]

/-- The groups after a group take the products after its own. -/
theorem covers_cons {r : Relation} {first : ℕ} {group : Relation.GateGroup}
    {groups : List Relation.GateGroup} (h : Covers r first (group :: groups)) :
    1 ≤ group.degree
      ∧ (∀ x < group.terms, ∃ product,
        r.products[first + x]? = some product ∧ product.forms.length = group.degree)
      ∧ Covers r (first + group.terms) groups := h

/-- **What `project` does for the gate groups**, from any state: the number of the weights of
the slots is kept, the claim grows by the values of the gate sumcheck's end with their powers
of `eta`, and the sum of the slots' values grows by the values of the groups' tables at the
point with the same powers. -/
theorem of_foldl_addGateGroup (r : Relation) (point : List Fp) (eta : Fp) (batch : Batch)
    (factors : Array Affine) {slots : ℕ → Fp} (pads : ℕ → Fp)
    (hslots : ∀ i, batch.words.size ≤ i → slots i = 0) :
    ∀ (groups : List Relation.GateGroup) (words : Array Fp) (claim : Affine) (next : ℕ)
      (power : Fp) (first : ℕ), Covers r first groups →
      (∀ group ∈ groups, group.bitGroups ≠ 0 →
        group.degree = 2 ∧ group.bitGroups = (bitRuns r).length) →
      (∀ group ∈ groups, group.terms + group.bitGroups ≤ 2 ^ point.length) →
      words.size = batch.words.size →
      (groups.foldl (addGateGroup r point eta batch factors)
          { words := words, claim := claim, next := next, power := power,
            first := first }).words.size = batch.words.size
        ∧ (groups.foldl (addGateGroup r point eta batch factors)
          { words := words, claim := claim, next := next, power := power,
            first := first }).next = next + (groups.map (·.degree)).sum
        ∧ (groups.foldl (addGateGroup r point eta batch factors)
          { words := words, claim := claim, next := next, power := power,
            first := first }).power
            = power * eta ^ (groups.map (·.degree)).sum
        ∧ (groups.foldl (addGateGroup r point eta batch factors)
          { words := words, claim := claim, next := next, power := power,
            first := first }).claim.eval pads
            = claim.eval pads + power * eta * (ofCoefficients
              ((List.range (groups.map (·.degree)).sum).map fun i =>
                (factors[next + i]?.getD (Affine.public 0)).eval pads)).eval eta
        ∧ wordsValue (groups.foldl (addGateGroup r point eta batch factors)
          { words := words, claim := claim, next := next, power := power,
            first := first }).words slots
            = wordsValue words slots + power * eta * (ofCoefficients
              ((groupTablesFrom r batch.equations slots first groups).flatten.map
                fun table => tableAt point table 0)).eval eta
  | [], words, claim, next, power, first, _, _, _, hsize => by
    simp [hsize, groupTablesFrom, ofCoefficients]
  | group :: groups, words, claim, next, power, first, hcovers, hbits, hrows, hsize => by
    obtain ⟨-, hproducts, hrest⟩ := covers_cons hcovers
    obtain ⟨hsize1, hnext1, hpower1, hfirst1, hclaim1, hvalue1⟩ :=
      of_addGateGroup r point eta batch factors pads hslots group words claim next power first
        hsize hproducts (hbits group List.mem_cons_self) (hrows group List.mem_cons_self)
    have heta : addGateGroup r point eta batch factors
          { words := words, claim := claim, next := next, power := power, first := first } group
        = { words := (addGateGroup r point eta batch factors
              { words := words, claim := claim, next := next, power := power, first := first }
              group).words,
            claim := (addGateGroup r point eta batch factors
              { words := words, claim := claim, next := next, power := power, first := first }
              group).claim,
            next := next + group.degree, power := power * eta ^ group.degree,
            first := first + group.terms } := by
      rw [← hnext1, ← hpower1, ← hfirst1]
    obtain ⟨hsizeR, hnextR, hpowerR, hclaimR, hvalueR⟩ :=
      of_foldl_addGateGroup r point eta batch factors pads hslots groups _ _
        (next + group.degree) (power * eta ^ group.degree) (first + group.terms) hrest
        (fun g hg => hbits g (List.mem_cons_of_mem _ hg))
        (fun g hg => hrows g (List.mem_cons_of_mem _ hg)) hsize1
    rw [List.foldl_cons, heta]
    refine ⟨hsizeR, ?_, ?_, ?_, ?_⟩
    · rw [hnextR, List.map_cons, List.sum_cons]
      omega
    · rw [hpowerR, List.map_cons, List.sum_cons, pow_add]
      ring
    · have hlist : ((List.range (groups.map (·.degree)).sum).map fun i =>
            (factors[next + group.degree + i]?.getD (Affine.public 0)).eval pads)
          = (List.range (groups.map (·.degree)).sum).map
            ((fun i => (factors[next + i]?.getD (Affine.public 0)).eval pads)
              ∘ fun x => group.degree + x) :=
        List.map_congr_left fun i _ => by simp only [Function.comp_apply, Nat.add_assoc]
      rw [hclaimR, hclaim1, hlist, List.map_cons, List.sum_cons, List.range_add,
        List.map_append, eval_ofCoefficients_append, List.length_map, List.length_range,
        List.map_map]
      ring
    · rw [hvalueR, hvalue1, groupTablesFrom, List.flatten_cons, List.map_append,
        eval_ofCoefficients_append, List.length_map, groupTables, List.length_map,
        List.length_range]
      ring

/-! ## The point selections -/

/-- **What `project` does for the point selections**, from any state whose batch is the batch
that `project` took with other weights of the slots: the batch stays so, the claim grows by the
next values with their powers of `eta`, and the sum of the slots' values grows by the values of
the selections' tables at the point with the same powers. -/
theorem of_foldl_addSelection (point : List Fp) (eta : Fp) (factors : Array Affine)
    (batch : Batch) (tables : Relation.Selection → SelectionTables) {slots : ℕ → Fp} {bits : ℕ}
    (pads : ℕ → Fp) (hpoint : point.length = bits) :
    ∀ (selections : List Relation.Selection) (claim : Affine) (next : ℕ) (power : Fp)
      (words : Array Fp),
      (∀ selection ∈ selections, (tables selection).Fit selection batch bits slots) →
      words.size = batch.words.size →
      ∃ words' : Array Fp,
        (selections.foldl (addSelection point eta factors)
            { claim := claim, next := next, power := power,
              batch := { batch with words := words } }).batch
          = { batch with words := words' }
        ∧ words'.size = batch.words.size
        ∧ (selections.foldl (addSelection point eta factors)
            { claim := claim, next := next, power := power,
              batch := { batch with words := words } }).claim.eval pads
          = claim.eval pads + power * eta * (ofCoefficients
            ((List.range (3 * selections.length)).map fun i =>
              (factors[next + i]?.getD (Affine.public 0)).eval pads)).eval eta
        ∧ wordsValue words' slots
          = wordsValue words slots + power * eta * (ofCoefficients
            ((selections.map fun selection => (tables selection).toList).flatten.map
              fun table => tableAt point table 0)).eval eta
  | [], claim, next, power, words, _, hsize =>
    ⟨words, rfl, hsize, by simp [ofCoefficients], by simp [ofCoefficients]⟩
  | selection :: selections, claim, next, power, words, hfit, hsize => by
    obtain ⟨hnext, hpower, hweights, hclaim⟩ := of_weigh eta factors pads 3 claim next power #[]
    have hstep : addSelection point eta factors
          { claim := claim, next := next, power := power, batch := { batch with words := words } }
          selection
        = { claim := (weigh eta factors 3
              { claim := claim, next := next, power := power, weights := #[] }).claim,
            next := (weigh eta factors 3
              { claim := claim, next := next, power := power, weights := #[] }).next,
            power := (weigh eta factors 3
              { claim := claim, next := next, power := power, weights := #[] }).power,
            batch := projectSelection selection point
              ((weigh eta factors 3
                { claim := claim, next := next, power := power, weights := #[] }).weights.getD 0 0)
              ((weigh eta factors 3
                { claim := claim, next := next, power := power, weights := #[] }).weights.getD 1 0)
              ((weigh eta factors 3
                { claim := claim, next := next, power := power, weights := #[] }).weights.getD 2 0)
              { batch with words := words } } := rfl
    generalize weigh eta factors 3
      { claim := claim, next := next, power := power, weights := #[] } = weighed
      at hnext hpower hweights hclaim hstep
    have hW : ∀ i < 3, weighed.weights.getD i 0 = power * eta ^ (i + 1) := by
      intro i hi
      rw [← Lookup.getD_toList, hweights]
      simp [List.getD_eq_getElem?_getD, hi]
    have hbatch : projectSelection selection point (weighed.weights.getD 0 0)
          (weighed.weights.getD 1 0) (weighed.weights.getD 2 0) { batch with words := words }
        = { batch with words := (projectSelection selection point (weighed.weights.getD 0 0)
          (weighed.weights.getD 1 0) (weighed.weights.getD 2 0)
          { batch with words := words }).words } := by
      rw [Lookup.projectSelection_eq]
    rw [hnext, hpower, hbatch] at hstep
    obtain ⟨words', hbatch', hsize', hclaim', hvalue'⟩ :=
      of_foldl_addSelection point eta factors batch tables pads hpoint selections
        weighed.claim (next + 3) (power * eta ^ 3)
        (projectSelection selection point (weighed.weights.getD 0 0)
          (weighed.weights.getD 1 0) (weighed.weights.getD 2 0)
          { batch with words := words }).words
        (fun s hs => hfit s (List.mem_cons_of_mem _ hs))
        ((Lookup.projectSelection_same selection point _ _ _ _).2.2.2.trans hsize)
    refine ⟨words', ?_, hsize', ?_, ?_⟩
    · rw [List.foldl_cons, hstep]
      exact hbatch'
    · have h3 : 3 * (selections.length + 1) = 3 + 3 * selections.length := by ring
      have hlist : ((List.range (3 * selections.length)).map fun i =>
            (factors[next + 3 + i]?.getD (Affine.public 0)).eval pads)
          = (List.range (3 * selections.length)).map
            ((fun i => (factors[next + i]?.getD (Affine.public 0)).eval pads)
              ∘ fun x => 3 + x) :=
        List.map_congr_left fun i _ => by simp only [Function.comp_apply, Nat.add_assoc]
      rw [List.foldl_cons, hstep, hclaim', hclaim, hlist, List.length_cons, h3, List.range_add,
        List.map_append, eval_ofCoefficients_append, List.length_map, List.length_range,
        List.map_map]
      ring
    · rw [hvalue', (hfit selection List.mem_cons_self).words point _ _ _ words hpoint hsize,
        hW 0 (by norm_num), hW 1 (by norm_num), hW 2 (by norm_num), List.map_cons,
        List.flatten_cons, List.map_append, eval_ofCoefficients_append]
      simp only [SelectionTables.toList, List.map_cons, List.map_nil, List.length_cons,
        List.length_nil, ofCoefficients, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]
      ring

/-! ## What `project` computes -/

/-- The values that the gate sumcheck ended with, at the pads, in the order in which `project`
takes them. A value that was not sent counts as zero. -/
def sentValues (factors : Array Affine) (pads : ℕ → Fp) (n : ℕ) : List Fp :=
  (List.range n).map fun i => (factors[i]?.getD (Affine.public 0)).eval pads

/-- **The values of the gate's tables at the point**, in the order of the terminal products'
factors: what the values that the gate sumcheck ended with should be. -/
def tableValues (r : Relation) (equations : Array Fp)
    (tables : Relation.Selection → SelectionTables) (slots : ℕ → Fp) (point : List Fp) :
    List Fp :=
  (gateTables r equations tables slots).flatten.map fun table => tableAt point table 0

/-- The gate degrees of a relation sum to the forms of its gate groups and three for each selection.
-/
theorem sum_gateDegrees (r : Relation) :
    r.gateDegrees.sum = (r.gateGroups.map (·.degree)).sum + 3 * r.selections.toList.length := by
  rw [Relation.gateDegrees, List.sum_append, List.sum_replicate, smul_eq_mul,
    Array.length_toList, Nat.mul_comm]

/-- There are as many values of the gate's tables as factors of the terminal products. -/
theorem length_tableValues (r : Relation) (equations : Array Fp)
    (tables : Relation.Selection → SelectionTables) (slots : ℕ → Fp) (point : List Fp) :
    (tableValues r equations tables slots point).length = r.gateDegrees.sum := by
  rw [tableValues, List.length_map, List.length_flatten, map_length_gateTables]

/-- **What `project` computes.** Fix the values of the slots, zero past the weights of the
batch, and the pads. `project` keeps the number of the weights. Its claim is the claim that it
took plus the values that the gate sumcheck ended with, each with its power of `eta`. And the
sum of the slots' values with its weights is that with the weights of the batch that it took
plus the values of the gate's tables at the point, each with the same power of `eta`. Every
product has a form, the point is one of the gate's cube, and the tables of the point selections
fit. -/
theorem of_project (r : Relation) (point : List Fp) (eta : Fp) (batch : Batch)
    (factors : Array Affine) (linear : Affine) (tables : Relation.Selection → SelectionTables)
    {slots : ℕ → Fp} (pads : ℕ → Fp) (hslots : ∀ i, batch.words.size ≤ i → slots i = 0)
    (hpoint : point.length = r.gateRounds) (hforms : ProductsHaveForms r)
    (hfit : ∀ selection ∈ r.selections.toList,
      (tables selection).Fit selection batch r.gateRounds slots) :
    (project r point eta batch factors linear).1.words.size = batch.words.size
      ∧ (project r point eta batch factors linear).2.eval pads
        = linear.eval pads
          + eta * (ofCoefficients (sentValues factors pads r.gateDegrees.sum)).eval eta
      ∧ wordsValue (project r point eta batch factors linear).1.words slots
        = wordsValue batch.words slots
          + eta * (ofCoefficients (tableValues r batch.equations tables slots point)).eval eta
    := by
  obtain ⟨hsizeG, hnextG, hpowerG, hclaimG, hvalueG⟩ :=
    of_foldl_addGateGroup r point eta batch factors pads hslots r.gateGroups batch.words linear
      0 1 0 (covers_gateGroups r hforms) (of_mem_gateGroups r)
      (fun group hgroup => hpoint ▸ rows_le_two_pow_gateRounds r hgroup) rfl
  obtain ⟨words', hbatch, hsizeS, hclaimS, hvalueS⟩ :=
    of_foldl_addSelection point eta factors batch tables pads hpoint r.selections.toList
      (projectGroups r point eta batch factors linear).claim
      (projectGroups r point eta batch factors linear).next
      (projectGroups r point eta batch factors linear).power
      (projectGroups r point eta batch factors linear).words hfit hsizeG
  have hnext : (projectGroups r point eta batch factors linear).next
      = (r.gateGroups.map (·.degree)).sum := by
    rw [projectGroups, hnextG, Nat.zero_add]
  have hpower : (projectGroups r point eta batch factors linear).power
      = eta ^ (r.gateGroups.map (·.degree)).sum := by
    rw [projectGroups, hpowerG, one_mul]
  have hclaimG' : (projectGroups r point eta batch factors linear).claim.eval pads
      = linear.eval pads + eta * (ofCoefficients ((List.range
        (r.gateGroups.map (·.degree)).sum).map fun i =>
          (factors[i]?.getD (Affine.public 0)).eval pads)).eval eta := by
    rw [projectGroups, hclaimG, one_mul]
    simp only [Nat.zero_add]
  have hvalueG' : wordsValue (projectGroups r point eta batch factors linear).words slots
      = wordsValue batch.words slots + eta * (ofCoefficients
        ((groupTablesFrom r batch.equations slots 0 r.gateGroups).flatten.map
          fun table => tableAt point table 0)).eval eta := by
    rw [projectGroups, hvalueG, one_mul]
  have hfst : (project r point eta batch factors linear).1 = { batch with words := words' } := by
    rw [project_eq]
    exact hbatch
  have hsnd : (project r point eta batch factors linear).2
      = (r.selections.toList.foldl (addSelection point eta factors)
        { claim := (projectGroups r point eta batch factors linear).claim,
          next := (projectGroups r point eta batch factors linear).next,
          power := (projectGroups r point eta batch factors linear).power,
          batch :=
            { batch with
              words := (projectGroups r point eta batch factors linear).words } }).claim := by
    rw [project_eq]
    rfl
  rw [hfst, hsnd]
  refine ⟨hsizeS, ?_, ?_⟩
  · have hlist : ((List.range (3 * r.selections.toList.length)).map fun i =>
          (factors[(r.gateGroups.map (·.degree)).sum + i]?.getD (Affine.public 0)).eval pads)
        = (List.range (3 * r.selections.toList.length)).map
          ((fun i => (factors[i]?.getD (Affine.public 0)).eval pads)
            ∘ fun x => (r.gateGroups.map (·.degree)).sum + x) :=
      List.map_congr_left fun i _ => by simp only [Function.comp_apply]
    rw [hclaimS, hclaimG', hnext, hpower, hlist, sentValues, sum_gateDegrees, List.range_add,
      List.map_append, eval_ofCoefficients_append, List.length_map, List.length_range,
      List.map_map]
    ring
  · show wordsValue words' slots = _
    rw [hvalueS, hvalueG', hpower, tableValues, gateTables, List.flatten_append,
      List.map_append, eval_ofCoefficients_append, List.length_map, List.length_flatten,
      map_length_groupTablesFrom]
    ring

/-! ## The challenge of the projection -/

/-- **The set of the projection's challenge**, for the value of the claim that `project` took
and the values that the gate sumcheck ended with, and for the sum of the slots' values with
the weights that `project` took and the values of the gate's tables: the points where the two
polynomials with these coefficients agree without being the same. -/
noncomputable def projectionSet (linear : Fp) (sent : List Fp) (target : Fp)
    (values : List Fp) : Finset Fp :=
  agreeSet (ofCoefficients (linear :: sent)) (ofCoefficients (target :: values))

/-- **The set of the projection has at most as many elements as there are values.** -/
theorem card_projectionSet_le (linear : Fp) (sent : List Fp) (target : Fp) (values : List Fp)
    {d : ℕ} (hsent : sent.length ≤ d) (hvalues : values.length ≤ d) :
    (projectionSet linear sent target values).card ≤ d :=
  card_agreeSet_le ((natDegree_ofCoefficients_le _ _).trans hsent)
    ((natDegree_ofCoefficients_le _ _).trans hvalues)

/-- **The powers of the projection separate the values.** If the two sums with the powers of
`eta` are the same, then *either* the first values are the same and so are the others, one by
one, *or* `eta` is in the set of the projection. -/
theorem eq_or_mem_projectionSet {linear target eta : Fp} {sent values : List Fp}
    (hlength : sent.length = values.length)
    (h : linear + eta * (ofCoefficients sent).eval eta
      = target + eta * (ofCoefficients values).eval eta) :
    (linear = target ∧ sent = values) ∨ eta ∈ projectionSet linear sent target values := by
  by_cases heq : ofCoefficients (linear :: sent) = ofCoefficients (target :: values)
  · have hlists := ofCoefficients_injective (by simp [hlength]) heq
    rw [List.cons.injEq] at hlists
    exact .inl hlists
  · refine .inr (mem_agreeSet.mpr ⟨heq, ?_⟩)
    simpa only [ofCoefficients, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] using h

/-- The set of the projection, for the values of `project`, has at most as many elements as the
terminal products have factors. -/
theorem card_projectionSet_le_gateDegrees (r : Relation) (factors : Array Affine)
    (pads : ℕ → Fp) (linear target : Fp) (equations : Array Fp)
    (tables : Relation.Selection → SelectionTables) (slots : ℕ → Fp) (point : List Fp) :
    (projectionSet linear (sentValues factors pads r.gateDegrees.sum) target
      (tableValues r equations tables slots point)).card ≤ r.gateDegrees.sum :=
  card_projectionSet_le _ _ _ _ (by rw [sentValues, List.length_map, List.length_range])
    (by rw [length_tableValues])

/-- **The projection is sound.** Fix the values of the slots, zero past the weights of the
batch, and the pads. If the projected claim has at the pads the value of the sum of the slots'
values with the projected weights, then *either* the claim that `project` took has the value of
the sum with the weights that it took, and each value that the gate sumcheck ended with is the
value of its table at the point, *or* `eta` is in the set of the projection, which has at most
as many elements as the terminal products have factors
(`card_projectionSet_le_gateDegrees`). -/
theorem eq_or_mem_of_project (r : Relation) (point : List Fp) (eta : Fp) (batch : Batch)
    (factors : Array Affine) (linear : Affine) (tables : Relation.Selection → SelectionTables)
    {slots : ℕ → Fp} (pads : ℕ → Fp) (hslots : ∀ i, batch.words.size ≤ i → slots i = 0)
    (hpoint : point.length = r.gateRounds) (hforms : ProductsHaveForms r)
    (hfit : ∀ selection ∈ r.selections.toList,
      (tables selection).Fit selection batch r.gateRounds slots)
    (h : (project r point eta batch factors linear).2.eval pads
      = wordsValue (project r point eta batch factors linear).1.words slots) :
    (linear.eval pads = wordsValue batch.words slots
        ∧ sentValues factors pads r.gateDegrees.sum
          = tableValues r batch.equations tables slots point)
      ∨ eta ∈ projectionSet (linear.eval pads) (sentValues factors pads r.gateDegrees.sum)
        (wordsValue batch.words slots) (tableValues r batch.equations tables slots point) := by
  obtain ⟨-, hclaim, hvalue⟩ :=
    of_project r point eta batch factors linear tables pads hslots hpoint hforms hfit
  rw [hclaim, hvalue] at h
  exact eq_or_mem_projectionSet
    (by rw [sentValues, List.length_map, List.length_range, length_tableValues]) h

end PQZcash.Hinoki.Pallas
