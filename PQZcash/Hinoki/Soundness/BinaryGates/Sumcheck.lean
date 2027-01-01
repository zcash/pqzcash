module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.LinearCombination
public import PQZcash.Hinoki.Soundness.BinaryGates.Gates
public import PQZcash.Polynomial.Agreement

@[expose] public section

/-!
# The sumcheck over the products of the binary circuit

The sixth stage of Hinoki's verifier starts with a sumcheck over the products of the binary
circuit's gates (`binarySumcheck` in `PQZcash/Hinoki/RingSwitch/Claim.lean`). This file has the
soundness of its steps, each in the form that the reductions share: what the step leaves is true
only if what it took is true, or its challenge is in a set that is fixed before the challenge is
sampled. The sets are named here, and their sizes bounded.

* **The rounds.** A round takes a claim about the sum of the products of two tables to a claim
  about the tables folded at its challenge. A wrong claim becomes a true one only at a challenge
  where the prover's polynomial agrees with the one that the tables give: `roundSet`, of two
  elements at most (`card_roundSet_le`). `claim_of_binaryRounds` is the rounds together, for the
  verifier's own `binaryRounds`.
* **The end.** The four forms of the end say that the claim is the product of the two children,
  unless the first triple of the masks is not a product and passes the sacrifice:
  `sacrificeSet`, of one element at most (`card_sacrificeSet_le`), and `claim_of_layerChecks`.
  The triple that is sacrificed need not be a product.
* **The join.** Three values that are not all zero join to zero, as `k0 + eta k1 + eta ^ 2 k2`,
  only at a root of that polynomial: `joinSet`, of two elements at most (`card_joinSet_le`).
* **A batch.** Values that are not all zero have a given weighted sum only for weights in a
  hyperplane, which is one point in `|F|` of the space (`card_hyperplane_mul_le`).
* **The claim as a value.** What the sumcheck leaves, with the words of its masks, is the linear
  term joined with the two children, plus the four forms of the end, each times its challenge
  (`eval_binarySumcheck`).

Nothing here is about the gates of the circuit: the tables of the rounds are any two tables.
`PQZcash/Hinoki/Soundness/BinaryGates.lean` takes them from the gates.
-/

open Polynomial

namespace PQZcash.Hinoki.RingSwitch.Gates

open PQZcash.Fields PQZcash.Hinoki.Bitz
open Finset

/-! ## A round -/

/-- The sum of the products of the first `2 ^ n` entries of two tables. -/
def total (f h : ℕ → F128) (n : ℕ) : F128 := ∑ j ∈ range (2 ^ n), f j * h j

/-- A sum over the first `2 m` indices, by pairs. -/
theorem sum_range_two_mul (t : ℕ → F128) (m : ℕ) :
    ∑ k ∈ range (2 * m), t k = ∑ j ∈ range m, (t (2 * j) + t (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

/-- The line through the entries `2 j` and `2 j + 1` of a table, as a polynomial. -/
private noncomputable def line (f : ℕ → F128) (j : ℕ) : F128[X] :=
  C (f (2 * j)) + C (f (2 * j) + f (2 * j + 1)) * X

/-- The value of the line at `x` is the entry of the table folded at `x`. -/
private theorem eval_line (f : ℕ → F128) (j : ℕ) (x : F128) : (line f j).eval x = fold x f j := by
  simp only [line, fold, eval_add, eval_C, eval_mul, eval_X]
  ring

/-- The line has degree at most 1. -/
private theorem natDegree_line_le (f : ℕ → F128) (j : ℕ) : (line f j).natDegree ≤ 1 := by
  unfold line
  compute_degree

/-- The polynomial of a round that two tables give: the sum of the products of their lines. -/
private noncomputable def summed (f h : ℕ → F128) (n : ℕ) : F128[X] :=
  ∑ j ∈ range (2 ^ n), line f j * line h j

/-- The value of a round's polynomial at `x` is the sum of the products of the tables folded at
`x`. -/
private theorem eval_summed (f h : ℕ → F128) (n : ℕ) (x : F128) :
    (summed f h n).eval x = total (fold x f) (fold x h) n := by
  simp only [summed, total, eval_finsetSum, eval_mul, eval_line]

/-- A round's polynomial has degree at most 2: it is a sum of products of two lines. -/
private theorem natDegree_summed_le (f h : ℕ → F128) (n : ℕ) : (summed f h n).natDegree ≤ 2 :=
  natDegree_sum_le_of_forall_le _ _ fun j _ =>
    natDegree_mul_le_of_le (natDegree_line_le f j) (natDegree_line_le h j)

/-- The sums of the products of two tables folded at 0 and at 1 add up to the sum of the
products of the tables. -/
theorem total_fold_zero_add_one (f h : ℕ → F128) (n : ℕ) :
    total (fold 0 f) (fold 0 h) n + total (fold 1 f) (fold 1 h) n = total f h (n + 1) := by
  have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
  simp only [total, pow_succ', sum_range_two_mul, ← sum_add_distrib, fold]
  refine sum_congr rfl fun j _ => ?_
  linear_combination (2 * f (2 * j) * h (2 * j) + f (2 * j) * h (2 * j + 1)
    + f (2 * j + 1) * h (2 * j)) * h2

/-- The polynomial of a round that the prover's two coefficients give, for the claim `v`. -/
private noncomputable def sent (v c0 c2 : F128) : F128[X] := C c0 + C (v + c2) * X + C c2 * X ^ 2

/-- The value at `x` of the polynomial that the prover's two coefficients give. -/
private theorem eval_sent (v c0 c2 x : F128) :
    (sent v c0 c2).eval x = c0 + (v + c2) * x + c2 * x ^ 2 := by
  simp only [sent, eval_add, eval_C, eval_mul, eval_X, eval_pow]

/-- The polynomial that the prover's two coefficients give has degree at most 2. -/
private theorem natDegree_sent_le (v c0 c2 : F128) : (sent v c0 c2).natDegree ≤ 2 := by
  unfold sent
  compute_degree

/-- **The challenges at which a wrong claim of a round passes.** The round is over the tables
`f` and `h`, with `2 ^ (n + 1)` entries each. The claim `v` before the round is not the sum of
their products, and the value at the challenge of the polynomial that the prover's coefficients
`c0` and `c2` give is the sum of the products of the tables folded at the challenge. -/
noncomputable def roundSet (f h : ℕ → F128) (n : ℕ) (v c0 c2 : F128) : Finset F128 :=
  {x | v ≠ total f h (n + 1) ∧ c0 + (v + c2) * x + c2 * x ^ 2 = total (fold x f) (fold x h) n}

/-- **A wrong claim of a round passes at two challenges at most.** The prover's polynomial and
the one that the tables give have degree two at most, and they differ, since their values at 0
and 1 have different sums. -/
theorem card_roundSet_le (f h : ℕ → F128) (n : ℕ) (v c0 c2 : F128) :
    #(roundSet f h n v c0 c2) ≤ 2 := by
  by_cases hv : v = total f h (n + 1)
  · rw [roundSet, filter_false_of_mem fun x _ hx => hx.1 hv]
    simp
  · have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
    refine (card_le_card ?_).trans (PQZcash.Polynomial.card_agree_le_of_sum_ne
      (natDegree_sent_le v c0 c2) (natDegree_summed_le f h n) ?_)
    · intro x hx
      rw [roundSet, mem_filter] at hx
      rw [mem_filter, eval_sent, eval_summed]
      exact ⟨mem_univ x, hx.2.2⟩
    · rw [eval_summed, eval_summed, total_fold_zero_add_one, eval_sent, eval_sent]
      intro hsum
      exact hv (by linear_combination hsum - (c0 + c2) * h2)

/-! ## The rounds -/

/-- The claim after a round is the value at the challenge of the polynomial that the prover's
two coefficients give for the claim before it. -/
theorem eval_binaryRound_eq (claim : Affine) (round : Round) (word : ℕ) (masks : ℕ → F128) :
    (binaryRound (· * ·) claim round word).eval masks
      = round.endpoint + masks word
        + (claim.eval masks + (round.high + masks (word + 1))) * round.challenge
        + (round.high + masks (word + 1)) * round.challenge ^ 2 := by
  have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
  refine eval_binaryRound ?_ rfl rfl
  linear_combination (-(round.endpoint + masks word) - (round.high + masks (word + 1))) * h2

/-- **A challenge of the rounds is in its set.** The rounds are over the tables `f` and `h`,
with the claim `v` before the first of them, whose two masked fields are at the words `word` and
`word + 1` of the masks. The first round has the set `roundSet` of the tables and of the claim.
The rounds after it are over the tables folded at its challenge, with the claim that it
leaves. So the set of a round is fixed by the masks and by what comes before its challenge. -/
def RoundHit (masks : ℕ → F128) : (ℕ → F128) → (ℕ → F128) → F128 → List Round → ℕ → Prop
  | _, _, _, [], _ => False
  | f, h, v, first :: rest, word =>
    first.challenge
        ∈ roundSet f h rest.length v (first.endpoint + masks word)
          (first.high + masks (word + 1))
      ∨ RoundHit masks (fold first.challenge f) (fold first.challenge h)
          (first.endpoint + masks word + (v + (first.high + masks (word + 1))) * first.challenge
            + (first.high + masks (word + 1)) * first.challenge ^ 2)
          rest (word + 2)

/-- **The rounds of the sumcheck over the products.** If the claim after the rounds is the
product of the two tables folded at the challenges, then *either* the claim before them is the
sum of the products of the tables, *or* the challenge of a round is in its set. -/
theorem claim_of_binaryRounds (masks : ℕ → F128) (f h : ℕ → F128) (claim : Affine)
    (rounds : List Round) (word : ℕ)
    (hend : (binaryRounds (· * ·) claim rounds word).eval masks
      = total (foldAll (rounds.map (·.challenge)) f) (foldAll (rounds.map (·.challenge)) h) 0) :
    claim.eval masks = total f h rounds.length
      ∨ RoundHit masks f h (claim.eval masks) rounds word := by
  induction rounds generalizing f h claim word with
  | nil => exact Or.inl hend
  | cons round rounds ih =>
    rw [binaryRounds, List.map_cons, foldAll, List.foldl_cons] at hend
    rw [RoundHit]
    rcases ih (fold round.challenge f) (fold round.challenge h) _ _ hend with hnext | hhit
    · rw [eval_binaryRound_eq] at hnext
      by_cases hv : claim.eval masks = total f h (rounds.length + 1)
      · exact Or.inl hv
      · refine Or.inr (Or.inl ?_)
        rw [roundSet, mem_filter]
        exact ⟨mem_univ _, hv, hnext⟩
    · rw [eval_binaryRound_eq] at hhit
      exact Or.inr (Or.inr hhit)

/-! ## The end of the sumcheck -/

/-- **The challenges at which a wrong triple passes the sacrifice**, for the six words of the
masks from `start` on: the first triple is not a product, and its error is the challenge times
the error of the second. -/
noncomputable def sacrificeSet (masks : ℕ → F128) (start : ℕ) : Finset F128 :=
  {tau | masks (start + 2) + masks start * masks (start + 1) ≠ 0
    ∧ masks (start + 2) + masks start * masks (start + 1)
        + tau * (masks (start + 5) + masks (start + 3) * masks (start + 4)) = 0}

/-- **A wrong triple passes the sacrifice at one challenge at most.** -/
theorem card_sacrificeSet_le (masks : ℕ → F128) (start : ℕ) :
    #(sacrificeSet masks start) ≤ 1 := by
  refine card_le_one.mpr fun a ha b hb => ?_
  rw [sacrificeSet, mem_filter] at ha hb
  have hsecond : masks (start + 5) + masks (start + 3) * masks (start + 4) ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero, add_zero] at ha
    exact ha.2.1 ha.2.2
  have hmul : (a - b) * (masks (start + 5) + masks (start + 3) * masks (start + 4)) = 0 := by
    linear_combination ha.2.2 - hb.2.2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hsecond)

/-- **The end of the sumcheck.** If the four forms of the end are zero, then *either* the claim
before it is the product of the two children, *or* the challenge of the sacrifice is in its
set. Nothing is assumed of the triple that is sacrificed. -/
theorem claim_of_layerChecks {claim : Affine} {start : ℕ} {layer : Layer} {masks : ℕ → F128}
    (hproduct : (layerChecks (· * ·) claim start layer).product.eval masks = 0)
    (hfirst : (layerChecks (· * ·) claim start layer).first.eval masks = 0)
    (hsecond : (layerChecks (· * ·) claim start layer).second.eval masks = 0)
    (hthird : (layerChecks (· * ·) claim start layer).third.eval masks = 0) :
    claim.eval masks = (layer.left + masks start) * (layer.right + masks (start + 1))
      ∨ layer.tau ∈ sacrificeSet masks start := by
  have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
  rw [eval_third_layerChecks hfirst hsecond] at hthird
  rw [eval_product_layerChecks] at hproduct
  by_cases herror : masks (start + 2) + masks start * masks (start + 1) = 0
  · refine Or.inl ?_
    linear_combination hproduct - herror
      - (layer.left + masks start) * (layer.right + masks (start + 1)) * h2
  · refine Or.inr ?_
    rw [sacrificeSet, mem_filter]
    exact ⟨mem_univ _, herror, hthird⟩

/-! ## The join, and a batch -/

/-- **The challenges at which three values that are not all zero join to zero**: the roots of
`k0 + k1 X + k2 X ^ 2`, if it is not the zero polynomial. -/
noncomputable def joinSet (k0 k1 k2 : F128) : Finset F128 :=
  {eta | (k0 ≠ 0 ∨ k1 ≠ 0 ∨ k2 ≠ 0) ∧ k0 + eta * k1 + eta ^ 2 * k2 = 0}

/-- **Three values that are not all zero join to zero at two challenges at most.** -/
theorem card_joinSet_le (k0 k1 k2 : F128) : #(joinSet k0 k1 k2) ≤ 2 := by
  by_cases hk : k0 ≠ 0 ∨ k1 ≠ 0 ∨ k2 ≠ 0
  · have hne : C k0 + C k1 * X + C k2 * X ^ 2 ≠ (0 : F128[X]) := by
      intro hzero
      have hcoeff (i : ℕ) : (C k0 + C k1 * X + C k2 * X ^ 2 : F128[X]).coeff i = 0 := by
        rw [hzero, coeff_zero]
      have h0 := hcoeff 0
      have h1 := hcoeff 1
      have h2 := hcoeff 2
      simp [coeff_X, coeff_C] at h0 h1 h2
      rcases hk with hk | hk | hk
      · exact hk h0
      · exact hk h1
      · exact hk h2
    refine (card_le_card ?_).trans (PQZcash.Polynomial.card_agree_le hne
      (by compute_degree) (natDegree_zero.trans_le (Nat.zero_le 2)))
    intro eta heta
    rw [joinSet, mem_filter] at heta
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    simp only [eval_add, eval_C, eval_mul, eval_X, eval_pow, eval_zero]
    linear_combination heta.2.2
  · rw [joinSet, filter_false_of_mem fun x _ hx => hk hx.1]
    simp

/-- **The weights at which values that are not all zero have a given weighted sum**: a
hyperplane of the space of the weights. -/
noncomputable def hyperplane {n : ℕ} (d : Fin n → F128) (t : F128) : Finset (Fin n → F128) :=
  {w | d ≠ 0 ∧ ∑ i, w i * d i = t}

/-- **A hyperplane is one point in `|F|` of the space**: its points, times the size of the
field, are no more than the points of the space. -/
theorem card_hyperplane_mul_le {n : ℕ} (d : Fin n → F128) (t : F128) :
    #(hyperplane d t) * Fintype.card F128 ≤ Fintype.card F128 ^ n := by
  by_cases hd : d = 0
  · rw [hyperplane, filter_false_of_mem fun w _ hw => hw.1 hd]
    simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hd
    -- A point of the hyperplane and an element of the field give a point of the space: the
    -- element is added to the coordinate `j`. Different pairs give different points.
    have hinj : Set.InjOn (fun p : (Fin n → F128) × F128 => Function.update p.1 j (p.1 j + p.2))
        (hyperplane d t ×ˢ (univ : Finset F128) : Finset _) := by
      rintro ⟨w, a⟩ hw ⟨w', a'⟩ hw' heq
      rw [mem_coe, mem_product, hyperplane, mem_filter] at hw hw'
      simp only at heq
      have hrest : ∀ i, i ≠ j → w i = w' i := fun i hi => by
        have := congrFun heq i
        rwa [Function.update_of_ne hi, Function.update_of_ne hi] at this
      have hat : w j + a = w' j + a' := by
        have := congrFun heq j
        rwa [Function.update_self, Function.update_self] at this
      have hsum : ∑ i, (w i - w' i) * d i = (w j - w' j) * d j :=
        sum_eq_single j (fun i _ hi => by rw [hrest i hi, sub_self, zero_mul])
          (fun hnot => absurd (mem_univ j) hnot)
      have hzero : (w j - w' j) * d j = 0 := by
        rw [← hsum]
        simp only [sub_mul, sum_sub_distrib]
        rw [hw.1.2.2, hw'.1.2.2, sub_self]
      have hsame : w j = w' j := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hj)
      have hw : w = w' := funext fun i => by
        by_cases hi : i = j
        · rw [hi, hsame]
        · exact hrest i hi
      rw [hsame] at hat
      rw [hw, add_left_cancel hat]
    have hcard := card_le_card_of_injOn _ (fun p _ => mem_univ _) hinj
    rwa [card_product, card_univ, card_univ, Fintype.card_fun, Fintype.card_fin] at hcard

/-! ## The claim of the sumcheck, as a value -/

/-- All the words of the masks that a form has are before `bound`. -/
def Below (a : Affine) (bound : ℕ) : Prop := ∀ term ∈ a.terms.toList, term.word < bound

/-- Words that are before a bound are before a later one. -/
theorem Below.mono {a : Affine} {bound bound' : ℕ} (h : Below a bound) (hle : bound ≤ bound') :
    Below a bound' :=
  fun term hterm => (h term hterm).trans_le hle

/-- A masked field element has the one word that masks it. -/
theorem below_masked (announced : F128) {word bound : ℕ} (h : word < bound) :
    Below (Affine.masked announced word) bound := by
  intro term hterm
  simp only [Affine.masked, List.mem_singleton] at hterm
  rw [hterm]
  exact h

/-- A form times a weight has the words of the form. -/
theorem Below.scale {a : Affine} {bound : ℕ} (h : Below a bound) (weight : F128) :
    Below (Affine.scale (· * ·) a weight) bound := by
  intro term hterm
  simp only [Affine.scale, Array.toList_map, List.mem_map] at hterm
  obtain ⟨t, ht, rfl⟩ := hterm
  exact h t ht

/-- A form plus a weight times another has the words of the two. -/
theorem Below.addScaled {a b : Affine} {bound : ℕ} (ha : Below a bound) (hb : Below b bound)
    (weight : F128) : Below (Affine.addScaled (· * ·) a b weight) bound := by
  intro term hterm
  simp only [Affine.addScaled, Array.toList_append, Array.toList_map, List.mem_append,
    List.mem_map] at hterm
  rcases hterm with hterm | ⟨t, ht, rfl⟩
  · exact ha term hterm
  · exact hb t ht

/-- The claim after some rounds has the words of the claim before them, and two for each
round. -/
theorem below_binaryRounds (claim : Affine) (rounds : List Round) (word : ℕ)
    (h : Below claim word) :
    Below (binaryRounds (· * ·) claim rounds word) (word + 2 * rounds.length) := by
  induction rounds generalizing claim word with
  | nil => exact h
  | cons round rounds ih =>
    rw [binaryRounds]
    refine (ih (binaryRound (· * ·) claim round word) (word + 2) ?_).mono ?_
    · exact (((h.mono (by omega)).scale _).addScaled (below_masked _ (by omega)) _).addScaled
        (below_masked _ (by omega)) _
    · rw [List.length_cons]
      omega

/-- The words of the four forms of a layer's end are the six from `start` on, and those of the
claim. -/
theorem below_layerChecks {claim : Affine} {start bound : ℕ} (layer : Layer)
    (hclaim : Below claim bound) (hstart : start + 6 ≤ bound) :
    Below (layerChecks (· * ·) claim start layer).product bound
      ∧ Below (layerChecks (· * ·) claim start layer).first bound
      ∧ Below (layerChecks (· * ·) claim start layer).second bound
      ∧ Below (layerChecks (· * ·) claim start layer).third bound := by
  refine ⟨Below.addScaled ?_ hclaim _, ?_, ?_, ?_⟩
  all_goals
    intro term hterm
    simp only [layerChecks, List.mem_cons, List.not_mem_nil, or_false] at hterm
    rcases hterm with rfl | rfl | rfl | rfl <;> simp only <;> omega

/-- An entry of a table of zeros is zero. -/
theorem getD_replicate_zero (size k : ℕ) : (Array.replicate size (0 : F128)).getD k 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

/-- Adding to the weight of a word adds the word of the masks, times what is added, to the sum
of the weighted words. -/
theorem sum_modify (weights : Array F128) {word : ℕ} (hword : word < weights.size) (x : F128)
    (masks : ℕ → F128) :
    ∑ k ∈ range weights.size, (weights.modify word (· + x)).getD k 0 * masks k
      = ∑ k ∈ range weights.size, weights.getD k 0 * masks k + x * masks word := by
  have hterm : ∀ k, (weights.modify word (· + x)).getD k 0 * masks k
      = weights.getD k 0 * masks k + if k = word then x * masks word else 0 := by
    intro k
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
    by_cases hk : word = k
    · subst hk
      simp [Array.getElem?_eq_getElem hword]
      ring
    · simp [hk, Ne.symm hk]
  simp only [hterm, sum_add_distrib, sum_ite_eq', mem_range, hword, ite_true]

/-- **The weights of the words of the masks are the form's.** The weights that the terms of a
form add up to, each at its word, give the masks the sum that the terms give them. -/
theorem sum_foldl_modify (terms : List MaskTerm) (weights : Array F128) (masks : ℕ → F128)
    (hbelow : ∀ term ∈ terms, term.word < weights.size) :
    (terms.foldl (fun weights term => weights.modify term.word (· + term.weight)) weights).size
        = weights.size
      ∧ ∑ k ∈ range weights.size,
          (terms.foldl (fun weights term => weights.modify term.word (· + term.weight))
            weights).getD k 0 * masks k
        = ∑ k ∈ range weights.size, weights.getD k 0 * masks k
          + (terms.map fun term => term.weight * masks term.word).sum := by
  induction terms generalizing weights with
  | nil => simp
  | cons term terms ih =>
    have hsize : (weights.modify term.word (· + term.weight)).size = weights.size :=
      Array.size_modify
    have hnext := ih (weights.modify term.word (· + term.weight)) fun t ht => by
      rw [hsize]
      exact hbelow t (List.mem_cons_of_mem _ ht)
    rw [hsize] at hnext
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    refine ⟨hnext.1, ?_⟩
    rw [hnext.2, sum_modify weights (hbelow term List.mem_cons_self)]
    ring

/-- The claim of the sumcheck over the products after its rounds, for the linear term that the
prover sent and the rounds. -/
def lastClaim (linear : F128) (rounds : List Round) : Affine :=
  binaryRounds (· * ·) (Affine.masked linear 0) rounds 1

/-- The four forms that the end of the sumcheck over the products says are zero. -/
def endChecks (linear : F128) (layer : Layer) : LayerChecks :=
  layerChecks (· * ·) (lastClaim linear layer.rounds) (1 + 2 * layer.rounds.length) layer

/-- **The values of the four forms of the end**, at the masks. -/
def checkValues (linear : F128) (layer : Layer) (masks : ℕ → F128) : Fin 4 → F128 :=
  ![(endChecks linear layer).product.eval masks, (endChecks linear layer).first.eval masks,
    (endChecks linear layer).second.eval masks, (endChecks linear layer).third.eval masks]

/-- **The value of the linear term joined with the two children**, at the masks: the linear
term, the left child times `eta`, and the right child times `eta` squared. -/
def joined (linear : F128) (layer : Layer) (masks : ℕ → F128) : F128 :=
  linear + masks 0 + layer.join * (layer.left + masks (1 + 2 * layer.rounds.length))
    + layer.join ^ 2 * (layer.right + masks (1 + 2 * layer.rounds.length + 1))

/-- The form that the sumcheck over the products leaves, for the four challenges of the last
block: the linear term joined with the two children, plus the four forms of the end, each times
its challenge. -/
def batchedForm (m : BinaryMessages) (b0 b1 b2 b3 : F128) : Affine :=
  let roundWords := 1 + 2 * m.layer.rounds.length
  let joined :=
    ((Affine.masked m.linear 0).addScaled (· * ·) (Affine.masked m.layer.left roundWords)
      m.layer.join).addScaled (· * ·) (Affine.masked m.layer.right (roundWords + 1))
        (m.layer.join * m.layer.join)
  (((joined.addScaled (· * ·) (endChecks m.linear m.layer).product b0).addScaled (· * ·)
    (endChecks m.linear m.layer).first b1).addScaled (· * ·) (endChecks m.linear m.layer).second
      b2).addScaled (· * ·) (endChecks m.linear m.layer).third b3

/-- The sumcheck leaves the announced part of its form, and the weights of the form's words. -/
theorem binarySumcheck_eq (m : BinaryMessages) {b0 b1 b2 b3 : F128}
    (hbatch : m.batch = [b0, b1, b2, b3]) :
    binarySumcheck (· * ·) m
      = { target := (batchedForm m b0 b1 b2 b3).announced
          maskWeights :=
            (batchedForm m b0 b1 b2 b3).terms.toList.foldl
              (fun weights term => weights.modify term.word (· + term.weight))
              (Array.replicate (1 + 2 * m.layer.rounds.length + 6) 0) } := by
  simp only [binarySumcheck, hbatch, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons,
    List.foldl_nil, batchedForm, endChecks, lastClaim, Array.foldl_toList]

/-- The words of the sumcheck's form are the words of the sumcheck's masks. -/
theorem below_batchedForm (m : BinaryMessages) (b0 b1 b2 b3 : F128) :
    Below (batchedForm m b0 b1 b2 b3) (1 + 2 * m.layer.rounds.length + 6) := by
  have hlast : Below (lastClaim m.linear m.layer.rounds) (1 + 2 * m.layer.rounds.length + 6) :=
    (below_binaryRounds _ m.layer.rounds 1 (below_masked _ (by omega))).mono (by omega)
  obtain ⟨hproduct, hfirst, hsecond, hthird⟩ :=
    below_layerChecks m.layer hlast (Nat.le_refl _)
  exact ((((((below_masked _ (by omega)).addScaled (below_masked _ (by omega)) _).addScaled
    (below_masked _ (by omega)) _).addScaled hproduct _).addScaled hfirst _).addScaled
      hsecond _).addScaled hthird _

/-- **The claim of the sumcheck over the products, as a value.** With the words of the masks,
what the sumcheck leaves is the linear term joined with the two children, plus the four forms of
the end, each times its challenge of the last block. -/
theorem eval_binarySumcheck (m : BinaryMessages) (hbatch : m.batch.length = 4)
    (masks : ℕ → F128) :
    (binarySumcheck (· * ·) m).target
        + ∑ k ∈ range (binarySumcheck (· * ·) m).maskWeights.size,
            (binarySumcheck (· * ·) m).maskWeights.getD k 0 * masks k
      = joined m.linear m.layer masks
        + ∑ i : Fin 4, m.batch.getD i 0 * checkValues m.linear m.layer masks i := by
  obtain ⟨b0, b1, b2, b3, hb⟩ : ∃ b0 b1 b2 b3, m.batch = [b0, b1, b2, b3] := by
    match m.batch, hbatch with
    | [b0, b1, b2, b3], _ => exact ⟨b0, b1, b2, b3, rfl⟩
  obtain ⟨hsize, hsum⟩ := sum_foldl_modify (batchedForm m b0 b1 b2 b3).terms.toList
    (Array.replicate (1 + 2 * m.layer.rounds.length + 6) 0) masks (by
      rw [Array.size_replicate]
      exact below_batchedForm m b0 b1 b2 b3)
  rw [binarySumcheck_eq m hb]
  simp only [hsize, hsum]
  have hzero : ∑ k ∈ range (Array.replicate (1 + 2 * m.layer.rounds.length + 6) (0 : F128)).size,
      (Array.replicate (1 + 2 * m.layer.rounds.length + 6) (0 : F128)).getD k 0 * masks k = 0 :=
    sum_eq_zero fun k _ => by rw [getD_replicate_zero, zero_mul]
  rw [hzero, zero_add, ← Affine.eval]
  simp only [batchedForm, Affine.eval_addScaled, Affine.eval_masked, joined, checkValues, hb,
    Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.getD_eq_getElem?_getD,
    List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Nat.ofNat_pos, getElem?_pos,
    List.getElem_cons_zero, Option.getD_some, Matrix.cons_val_zero, Nat.one_mod,
    Nat.one_lt_ofNat, List.getElem_cons_succ, Matrix.cons_val_one, Nat.reduceMod, Nat.reduceLT,
    Matrix.cons_val, Nat.mod_succ, Nat.lt_add_one]
  ring

end PQZcash.Hinoki.RingSwitch.Gates
