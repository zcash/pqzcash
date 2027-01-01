module

public import Mathlib.Data.List.GetD
public import PQZcash.Hinoki.Soundness.BinaryGates.Sumcheck
public import PQZcash.Polynomial.Agreement

@[expose] public section

/-!
# The product tree: the challenges of a round and of the end of a layer

The steps of the product tree of the BitZ reduction, each with the set of challenges at which
it hides an error. A set is fixed before its challenge is sampled: it is of the committed
masks, of what the prover sent before, and of the earlier challenges.

* **A round** (`round_sound`). The two fields that the prover sends, with the claim before the
  round, give a polynomial of degree at most 2 (`roundPolynomial`), and the claim after the
  round is its value at the challenge (`eval_roundClaim`). Take any polynomial `truth` of degree
  at most 2. If the claim after the round is the value of `truth` at the challenge, then the
  claim before it is `(1 + y) truth(0) + y truth(1)`, or the challenge is one of at most two
  points where the two polynomials agree (`roundBad`, `ncard_roundBad_le`). The round divides
  the weight of the coordinate `y` out of its polynomial, so the claims of a layer carry no
  weight, and the degree is 2 and not 3.
* **The sacrifice.** The end of a layer is the one that the sumcheck over the binary circuit
  has, so its lemma is the one of `PQZcash/Hinoki/Soundness/BinaryGates/Sumcheck.lean`
  (`RingSwitch.Gates.claim_of_layerChecks`, with `sacrificeSet` and `card_sacrificeSet_le`):
  if the four forms of the end of a layer are zero, then the claim is the product of the two
  children, or the sacrifice challenge is the one value for which the second triple of the
  masks hides the error of the first.
* **The join** (`children_of_join`). If the claim after the end of a layer is the value at the
  challenge of the line through two values, then the two children are those values, or the
  challenge is the one point where two different lines meet (`joinBad`, `ncard_joinBad_le`).
* **The batch** (`batch_sound`). The last block of challenges adds the forms that have to be
  zero to the claim, each with a challenge. If the sum is what the claim has to be, then the
  claim is, and every form is zero, or one challenge of the block is the one value that the
  challenges before it leave (`batchBad`, `ncard_batchBad_le`). The set of a challenge is of
  the challenges before it in the block.
-/

namespace PQZcash.Hinoki.Bitz.ProductTree

open _root_.Polynomial PQZcash.Fields

/-! ## A round -/

/-- **The polynomial that a round's messages give**, for the value of the claim before the
round, the coordinate `y` that the round is for, and the values that the round's two masked
fields stand for. The second is its leading coefficient. The first is its value at 1 if `y` is
zero, where the claim before is its value at 0, and its value at 0 if not. -/
noncomputable def roundPolynomial (before y endpoint high : F128) : F128[X] :=
  if y = 0 then C high * X ^ 2 + C (before + endpoint + high) * X + C before
  else C high * X ^ 2 + C ((before + endpoint) * y⁻¹ + high) * X + C endpoint

/-- The polynomial that a round's messages give has degree at most 2. -/
theorem natDegree_roundPolynomial_le (before y endpoint high : F128) :
    (roundPolynomial before y endpoint high).natDegree ≤ 2 := by
  unfold roundPolynomial
  split <;> exact natDegree_quadratic_le

/-- **The claim after a round is the value at the challenge of the polynomial that the round's
messages give.** -/
theorem eval_roundClaim (claim : Affine) (y : F128) (round : Round) (word : ℕ)
    (masks : ℕ → F128) :
    (roundClaim (· * ·) claim y round word).eval masks
      = (roundPolynomial (claim.eval masks) y (round.endpoint + masks word)
          (round.high + masks (word + 1))).eval round.challenge := by
  unfold roundPolynomial
  split
  · rename_i hy
    subst hy
    simp only [roundClaim, ↓reduceIte, Affine.eval_addScaled, Affine.eval_scale,
      Affine.eval_masked, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    ring
  · rename_i hy
    simp only [roundClaim, hy, ↓reduceIte, Affine.eval_addScaled, Affine.eval_scale,
      Affine.eval_masked, inverse_eq_inv hy, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
    have hinv : y⁻¹ * y = 1 := inv_mul_cancel₀ hy
    linear_combination (round.challenge * (round.endpoint + masks word)) * hinv
      + (round.challenge * (round.endpoint + masks word)) * h2

/-- The polynomial that a round's messages give has the claim before the round for its values
at 0 and at 1, with the weights of the coordinate. -/
theorem roundPolynomial_sum (before y endpoint high : F128) :
    (1 + y) * (roundPolynomial before y endpoint high).eval 0
      + y * (roundPolynomial before y endpoint high).eval 1 = before := by
  unfold roundPolynomial
  split
  · rename_i hy
    subst hy
    simp
  · rename_i hy
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
    have hinv : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
    linear_combination (before + endpoint) * hinv + (endpoint + y * endpoint + y * high) * h2

/-- **The set of a round's challenge**, for a polynomial `truth`: the points where the
polynomial that the round's messages give agrees with `truth`, if the two are not the same. -/
def roundBad (before y endpoint high : F128) (truth : F128[X]) : Set F128 :=
  {x | roundPolynomial before y endpoint high ≠ truth
    ∧ (roundPolynomial before y endpoint high).eval x = truth.eval x}

/-- The set of a round's challenge has at most two elements, for a polynomial of degree at most
2. -/
theorem ncard_roundBad_le (before y endpoint high : F128) {truth : F128[X]}
    (h : truth.natDegree ≤ 2) : (roundBad before y endpoint high truth).ncard ≤ 2 := by
  by_cases hne : roundPolynomial before y endpoint high = truth
  · have hempty : roundBad before y endpoint high truth = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => hx.1 hne
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le 2
  · have hcard := PQZcash.Polynomial.card_agree_le hne
      (natDegree_roundPolynomial_le before y endpoint high) h
    refine le_trans ?_ hcard
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun x hx => ?_) (Finset.finite_toSet _)
    simpa using hx.2

/-- **A round.** If the claim after a round is the value at the challenge of a polynomial
`truth`, then *either* the claim before the round is `(1 + y) truth(0) + y truth(1)`, *or* the
challenge is in the round's set. -/
theorem round_sound {claim : Affine} {y : F128} {round : Round} {word : ℕ} {masks : ℕ → F128}
    {truth : F128[X]}
    (hafter : (roundClaim (· * ·) claim y round word).eval masks = truth.eval round.challenge) :
    claim.eval masks = (1 + y) * truth.eval 0 + y * truth.eval 1
      ∨ round.challenge ∈ roundBad (claim.eval masks) y (round.endpoint + masks word)
        (round.high + masks (word + 1)) truth := by
  by_cases hne : roundPolynomial (claim.eval masks) y (round.endpoint + masks word)
      (round.high + masks (word + 1)) = truth
  · exact Or.inl (by rw [← hne, roundPolynomial_sum])
  · exact Or.inr ⟨hne, by rw [← eval_roundClaim]; exact hafter⟩

/-! ## The end of a layer -/

/-- The claim after the end of a layer, at the six words of the masks from `start` on: the two
children, which the prover sent masked, joined at the layer's last challenge. It does not depend
on the claim before. -/
def joinClaim (start : ℕ) (layer : Layer) : Affine :=
  (Affine.scale (· * ·) (Affine.masked layer.left start) (1 + layer.join)).addScaled (· * ·)
    (Affine.masked layer.right (start + 1)) layer.join

/-- The value of the claim after the end of a layer: the line through the two children, at the
challenge. -/
theorem eval_joinClaim (start : ℕ) (layer : Layer) (masks : ℕ → F128) :
    (joinClaim start layer).eval masks
      = (1 + layer.join) * (layer.left + masks start)
        + layer.join * (layer.right + masks (start + 1)) := by
  simp only [joinClaim, Affine.eval_addScaled, Affine.eval_scale, Affine.eval_masked]
  ring

/-- **The set of a challenge that joins two children**, for the values `left` and `right` that
the prover sent and the two that they have to be: if the two pairs differ, the points where the
lines through them meet. -/
def joinBad (left right trueLeft trueRight : F128) : Set F128 :=
  {j | (left ≠ trueLeft ∨ right ≠ trueRight)
    ∧ (1 + j) * left + j * right = (1 + j) * trueLeft + j * trueRight}

/-- The set of a challenge that joins two children has at most one element. -/
theorem ncard_joinBad_le (left right trueLeft trueRight : F128) :
    (joinBad left right trueLeft trueRight).ncard ≤ 1 := by
  rw [Set.ncard_le_one]
  rintro a ⟨hne, ha⟩ b ⟨-, hb⟩
  by_contra hab
  have hmul : (a - b) * (left + right - trueLeft - trueRight) = 0 := by
    linear_combination ha - hb
  have hsum : left + right - trueLeft - trueRight = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hab)
  have hleft : left = trueLeft := by linear_combination ha - a * hsum
  have hright : right = trueRight := by linear_combination hsum - hleft
  rcases hne with h | h
  · exact h hleft
  · exact h hright

/-- **The join.** If the claim after the end of a layer is the value at the challenge of the
line through `trueLeft` and `trueRight`, then *either* the two children that the prover sent are
those two values, *or* the challenge is in its set. -/
theorem children_of_join {start : ℕ} {layer : Layer} {masks : ℕ → F128}
    {trueLeft trueRight : F128}
    (h : (joinClaim start layer).eval masks
      = (1 + layer.join) * trueLeft + layer.join * trueRight) :
    (layer.left + masks start = trueLeft ∧ layer.right + masks (start + 1) = trueRight)
      ∨ layer.join ∈ joinBad (layer.left + masks start) (layer.right + masks (start + 1))
        trueLeft trueRight := by
  rw [eval_joinClaim] at h
  by_cases hsame : layer.left + masks start = trueLeft ∧ layer.right + masks (start + 1) = trueRight
  · exact Or.inl hsame
  · exact Or.inr ⟨not_and_or.mp hsame, h⟩

/-! ## The batch of the forms that have to be zero -/

/-- The sum of the products of the weights with the values, place by place. -/
def batchSum (weights values : List F128) : F128 := (List.zipWith (· * ·) weights values).sum

/-- Weights with values that are all zero sum to zero. -/
theorem batchSum_zeros : ∀ (weights values : List F128), (∀ v ∈ values, v = 0) →
    batchSum weights values = 0
  | [], _, _ => by simp [batchSum]
  | _ :: _, [], _ => by simp [batchSum]
  | w :: weights, v :: values, h => by
    have htail := batchSum_zeros weights values fun u hu => h u (List.mem_cons_of_mem v hu)
    unfold batchSum at htail ⊢
    rw [List.zipWith_cons_cons, List.sum_cons, htail, h v List.mem_cons_self, mul_zero, add_zero]

/-- The sum over two blocks, one after the other, is the sum of the two sums. -/
theorem batchSum_append {w₁ v₁ : List F128} (w₂ v₂ : List F128) (h : w₁.length = v₁.length) :
    batchSum (w₁ ++ w₂) (v₁ ++ v₂) = batchSum w₁ v₁ + batchSum w₂ v₂ := by
  unfold batchSum
  rw [List.zipWith_append h, List.sum_append]

/-- **The set of a challenge of the batch**, after the challenges `earlier` of the block, for
the values of the forms and the `gap` between the claim and what it has to be: if the form of
this challenge is the last that is not zero, the one challenge that makes the batch hide the
gap. -/
def batchBad (gap : F128) (values earlier : List F128) : Set F128 :=
  {w | ∃ value rest, values.drop earlier.length = value :: rest ∧ value ≠ 0
    ∧ (∀ v ∈ rest, v = 0) ∧ gap + batchSum earlier values + w * value = 0}

/-- The set of a challenge of the batch has at most one element. -/
theorem ncard_batchBad_le (gap : F128) (values earlier : List F128) :
    (batchBad gap values earlier).ncard ≤ 1 := by
  rw [Set.ncard_le_one]
  rintro a ⟨value, rest, hdrop, hne, -, ha⟩ b ⟨value', rest', hdrop', -, -, hb⟩
  rw [hdrop] at hdrop'
  obtain ⟨rfl, -⟩ := List.cons.inj hdrop'
  have hmul : (a - b) * value = 0 := by linear_combination ha - hb
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne)

/-- Values that are not all zero have a last one that is not zero. -/
theorem exists_last_ne_zero : ∀ values : List F128, (∃ v ∈ values, v ≠ 0) →
    ∃ before value rest, values = before ++ value :: rest ∧ value ≠ 0 ∧ ∀ v ∈ rest, v = 0
  | [], h => by simp at h
  | a :: values, h => by
    by_cases htail : ∃ v ∈ values, v ≠ 0
    · obtain ⟨before, value, rest, hvalues, hne, hrest⟩ := exists_last_ne_zero values htail
      exact ⟨a :: before, value, rest, by rw [hvalues, List.cons_append], hne, hrest⟩
    · push Not at htail
      obtain ⟨v, hv, hne⟩ := h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨[], v, values, rfl, hne, htail⟩
      · exact absurd (htail v hv) hne

/-- **The batch.** Let the gap between a claim and what it has to be, plus the values of the
forms with the challenges of the batch for weights, be zero, with a challenge for each form.
Then *either* the gap is zero and every form is zero, *or* a challenge of the batch is in its
set. -/
theorem batch_sound {gap : F128} {weights values : List F128}
    (hlength : values.length ≤ weights.length) (h : gap + batchSum weights values = 0) :
    (gap = 0 ∧ ∀ v ∈ values, v = 0)
      ∨ ∃ k < values.length, weights.getD k 0 ∈ batchBad gap values (weights.take k) := by
  by_cases hzero : ∀ v ∈ values, v = 0
  · rw [batchSum_zeros weights values hzero, add_zero] at h
    exact Or.inl ⟨h, hzero⟩
  · right
    push Not at hzero
    obtain ⟨before, value, rest, hvalues, hne, hrest⟩ := exists_last_ne_zero values hzero
    have hk : before.length < weights.length := by
      rw [hvalues, List.length_append, List.length_cons] at hlength
      omega
    have hsplit : weights
        = weights.take before.length ++ weights.getD before.length 0
          :: weights.drop (before.length + 1) := by
      rw [List.getD_eq_getElem _ _ hk, List.getElem_cons_drop, List.take_append_drop]
    have htake : (weights.take before.length).length = before.length := by
      rw [List.length_take]
      omega
    refine ⟨before.length, by rw [hvalues, List.length_append, List.length_cons]; omega,
      value, rest, ?_, hne, hrest, ?_⟩
    · rw [htake, hvalues, List.drop_left]
    · have hearlier : batchSum (weights.take before.length) values
          = batchSum (weights.take before.length) before := by
        have happend := batchSum_append (w₁ := weights.take before.length) (v₁ := before) []
          (value :: rest) htake
        rw [List.append_nil] at happend
        rw [hvalues, happend]
        simp [batchSum]
      have hwhole : batchSum weights values
          = batchSum (weights.take before.length) before
            + weights.getD before.length 0 * value := by
        conv_lhs => rw [hsplit, hvalues]
        rw [batchSum_append _ _ htake]
        unfold batchSum
        rw [List.zipWith_cons_cons, List.sum_cons]
        have hrestZero := batchSum_zeros (weights.drop (before.length + 1)) rest hrest
        unfold batchSum at hrestZero
        rw [hrestZero, add_zero]
      rw [hearlier]
      linear_combination h - hwhole

end PQZcash.Hinoki.Bitz.ProductTree
