module

public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import PQZcash.Hinoki.Soundness.Beep.Analysis.Encoder

@[expose] public section

/-!
# A fold of the BEEP opening, round by round

A fold of the opening (`Beep.fold`, the BEEP paper's Construction 4.1) has three challenges: the
points at which the prover evaluates the two halves of the message, the challenge at which the
word, the message and the weights are folded, and the challenges that batch the evaluations
with the claim. This file states what the verifier holds around each of them, and proves the
lemma of each round but for one count, which is about the code alone.

## The states

The verifier holds weights and a claim, and the prover is committed to a word in rows of `2 K`
lanes. The state is *alive* if a message near the word has the claim for its sum with the
weights (`Setting.Alive`). A fold leaves the word folded at its challenge, in rows of `K`
lanes, with the weights and the claim that `Fold.weights` and `Fold.claim` compute. Between the
fold's challenge and its batch the state is `Setting.Mid`: a message near the folded word has
the value of the fold's polynomial for its sum with the folded weights, and the folded
evaluations for its sums with the weights of the sampled points.

## The rounds

* **The batch** (`Setting.mid_of_alive`): if the state after the fold is alive, the state
  before the batch is `Mid`, or the batch is in `Beep.batchSet` of the folded word's list.
* **The challenge** (`Valid.alive_of_mid`): if the state is `Mid`, then the state before the
  fold is alive, or the challenge is in one of two sets. `Setting.sumcheckSet` is the
  challenges at which the fold's polynomial has the value of the polynomial of a message of
  the word's list that does not have the claim: two for each message, as the two polynomials
  have the degree 2 and differ (`Valid.encard_sumcheckSet_le`). `Setting.deepSet` is the
  challenges with a *pretender*: a message near the folded word that has the folded
  evaluations at the sampled points, on whose agreement set no message agrees with the word
  before the fold (`Setting.Pretender`). A message near the folded word that is not a
  pretender is the fold of a message near the word (`Valid.lift`).
* **The points** (`Setting.pointsSet`): the lists of points for which some evaluations leave
  more challenges with a pretender than the positions outside the threshold, plus one.

`Valid.fold_step` puts the three together, with `Setting.challengeSet` for the challenge: the
set of the sumcheck, and the challenges with a pretender if they are few.

## What is proved, and what is not

Proved: the lemma of the batch, the lemma of the challenge, and the bounds on the batch's set
(`Beep.encard_batchSet_le`) and on the challenge's (`Valid.encard_challengeSet_le`): the
positions outside the threshold plus one, plus twice the list bound. That is the paper's
`κ₃` and `κ₂` of Theorem 4.3.

Not proved here: the bound on `Setting.pointsSet`, the paper's `κ₁`. It is the count of the
paper's Theorem 3.4, which is about the code and a zero evader alone:
`PQZcash/Hinoki/Soundness/Beep/Analysis/Deep.lean` takes it from
`PQZcash/Coding/Pretenders.lean`. Nothing here is about chance.
-/

namespace PQZcash.Hinoki.Beep.Analysis

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Coding

/-! ## Counting -/

/-- A union of small sets over a small set is small: with at most `L` sets of at most `c`
elements each, it has at most `L * c`. -/
theorem encard_biUnion_le {α β : Type*} {S : Set α} {L c : ℕ} (hS : S.encard ≤ L)
    (f : α → Set β) (hf : ∀ a ∈ S, (f a).encard ≤ c) :
    (⋃ a ∈ S, f a).encard ≤ ((L * c : ℕ) : ℕ∞) := by
  classical
  have hfinite : S.Finite := Set.finite_of_encard_le_coe hS
  have hcard : hfinite.toFinset.card ≤ L := by
    rw [hfinite.encard_eq_coe_toFinset_card] at hS
    exact_mod_cast hS
  have hunion : (⋃ a ∈ S, f a) = ⋃ a ∈ hfinite.toFinset, f a := by
    ext b
    simp
  rw [hunion]
  calc (⋃ a ∈ hfinite.toFinset, f a).encard
      ≤ ∑ a ∈ hfinite.toFinset, (f a).encard := Finset.set_encard_biUnion_le _ _
    _ ≤ hfinite.toFinset.card • ((c : ℕ) : ℕ∞) :=
        Finset.sum_le_card_nsmul _ _ _ fun a ha => hf a (hfinite.mem_toFinset.mp ha)
    _ = ((hfinite.toFinset.card * c : ℕ) : ℕ∞) := by rw [nsmul_eq_mul, Nat.cast_mul]
    _ ≤ ((L * c : ℕ) : ℕ∞) := Nat.cast_le.mpr (Nat.mul_le_mul_right _ hcard)

namespace Setting

variable (s : Setting)

/-! ## The states -/

/-- **A state is alive**: a message near the word, in rows of `K` lanes, has the claim for its
sum with the weights. -/
def Alive (K : ℕ) (u : s.Word) (weights : List F128) (claim : F128) : Prop :=
  ∃ w ∈ s.list K u, dot (· * ·) weights w = claim

end Setting

/-- **The value of a fold's polynomial at a point**: the polynomial of degree 2 with the
constant and the leading coefficient that the prover sent, whose values at 0 and 1 sum to the
claim. -/
def quadratic (constant leading claim α : F128) : F128 :=
  constant + α * (claim + (α + 1) * leading)

/-- The claim after a fold is a batch: the value of the fold's polynomial at the challenge,
times the first challenge of the batch, plus the folded evaluations, each times its
challenge. -/
theorem claim_eq_batch (claim : F128) (fold : Fold) :
    fold.claim (· * ·) claim
      = fold.batch.headD 0 * quadratic fold.constant fold.leading claim fold.challenge
        + dot (· * ·) fold.batch.tail (bindLow (· * ·) fold.challenge fold.evaluations) := by
  simp only [Fold.claim, quadratic]
  ring

namespace Setting

variable (s : Setting)

/-- **The state between a fold's challenge and its batch**: a message near the folded word, in
rows of `K` lanes, has the value of the fold's polynomial at the challenge for its sum with the
folded weights, and the folded evaluations for its sums with the rows of the sampled points. -/
def Mid (K : ℕ) (u : s.Word) (weights : List F128) (claim : F128) (rows : List (List F128))
    (fold : Fold) : Prop :=
  ∃ w ∈ s.list K (foldWord fold.challenge u),
    dot (· * ·) (bindLow (· * ·) fold.challenge weights) w
        = quadratic fold.constant fold.leading claim fold.challenge
      ∧ rows.map (dot (· * ·) · w) = bindLow (· * ·) fold.challenge fold.evaluations

/-! ## The batch -/

/-- **The batch of a fold.** If the state after the fold is alive, then *either* the state
before the batch is `Mid`, *or* the batch is in the set of the folded word's list. -/
theorem mid_of_alive {K : ℕ} {u : s.Word} {weights : List F128} {claim : F128}
    {rows : List (List F128)} {fold : Fold} (hbatch : fold.batch.length = rows.length + 1)
    (h : s.Alive K (foldWord fold.challenge u)
      (batchWeights (· * ·) (bindLow (· * ·) fold.challenge weights) fold.batch rows)
      (fold.claim (· * ·) claim)) :
    s.Mid K u weights claim rows fold
      ∨ fold.batch ∈ batchSet (s.list K (foldWord fold.challenge u))
        (bindLow (· * ·) fold.challenge weights)
        (quadratic fold.constant fold.leading claim fold.challenge) rows
        (bindLow (· * ·) fold.challenge fold.evaluations) := by
  obtain ⟨w, hw, hdot⟩ := h
  by_cases hset : fold.batch ∈ batchSet (s.list K (foldWord fold.challenge u))
      (bindLow (· * ·) fold.challenge weights)
      (quadratic fold.constant fold.leading claim fold.challenge) rows
      (bindLow (· * ·) fold.challenge fold.evaluations)
  · exact Or.inr hset
  · exact Or.inl ⟨w, hw, holds_of_batch hbatch hset hw (hdot.trans (claim_eq_batch claim fold))⟩

/-! ## The sumcheck -/

/-- **The set of a fold's sumcheck**: the challenges at which the fold's polynomial has the
value of the polynomial of a message of the word's list that does not have the claim. The
polynomial of a message is the sum of the folded message with the folded weights. -/
def sumcheckSet (K : ℕ) (u : s.Word) (weights : List F128) (claim constant leading : F128) :
    Set F128 :=
  {α | ∃ w ∈ s.list K u, dot (· * ·) weights w ≠ claim
    ∧ dot (· * ·) (bindLow (· * ·) α weights) (bindLow (· * ·) α w)
      = quadratic constant leading claim α}

/-- **A message that does not have the claim agrees with a fold's polynomial at two challenges
at most.** The polynomial of the message has the sum of the message with the weights for the
sum of its values at 0 and 1, and the fold's polynomial has the claim, so the two polynomials
of degree 2 differ. -/
theorem encard_sumcheck_le {half : ℕ} {weights w : List F128}
    (hweights : weights.length = 2 * half) (hw : w.length = 2 * half)
    {claim : F128} (hne : dot (· * ·) weights w ≠ claim) (constant leading : F128) :
    {α : F128 | dot (· * ·) (bindLow (· * ·) α weights) (bindLow (· * ·) α w)
        = quadratic constant leading claim α}.encard ≤ ((2 : ℕ) : ℕ∞) := by
  set a : F128 := leadingOf (· * ·) w weights - leading with ha
  set c : F128 := constantOf (· * ·) w weights - constant with hc
  set b : F128 := dot (· * ·) weights w - claim + a with hb
  set P : Polynomial F128 :=
    Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c with hP
  have hP0 : P ≠ 0 := by
    intro hzero
    have h0 : P.eval 0 = 0 := by rw [hzero, Polynomial.eval_zero]
    have h1 : P.eval 1 = 0 := by rw [hzero, Polynomial.eval_zero]
    simp only [hP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at h0 h1
    have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
    exact hne (sub_eq_zero.mp (by linear_combination h1 - h0 - a * h2))
  have hsub : {α : F128 | dot (· * ·) (bindLow (· * ·) α weights) (bindLow (· * ·) α w)
      = quadratic constant leading claim α} ⊆ {α | P.eval α = 0} := by
    intro α hα
    have hα' : dot (· * ·) (bindLow (· * ·) α weights) (bindLow (· * ·) α w)
        = quadratic constant leading claim α := hα
    rw [dot_bindLow α hweights hw, quadratic] at hα'
    show P.eval α = 0
    simp only [hP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    linear_combination hα'
  exact (Set.encard_le_encard hsub).trans
    (encard_roots_le hP0 (Polynomial.natDegree_quadratic_le))

variable {s}

/-- **The set of a fold's sumcheck is small**: twice the list bound, at most. -/
theorem Valid.encard_sumcheckSet_le (h : s.Valid) {K half : ℕ} (u : s.Word)
    {weights : List F128} (hweights : weights.length = 2 * half)
    (hK : 2 ^ s.rank * K = 2 * half) (claim constant leading : F128) :
    (s.sumcheckSet K u weights claim constant leading).encard
      ≤ ((s.bound * 2 : ℕ) : ℕ∞) := by
  have hsub : s.sumcheckSet K u weights claim constant leading
      ⊆ ⋃ w ∈ s.list K u, {α | dot (· * ·) weights w ≠ claim
        ∧ dot (· * ·) (bindLow (· * ·) α weights) (bindLow (· * ·) α w)
          = quadratic constant leading claim α} := by
    rintro α ⟨w, hw, hne, heq⟩
    exact Set.mem_iUnion₂.mpr ⟨w, hw, hne, heq⟩
  refine (Set.encard_le_encard hsub).trans
    (encard_biUnion_le (h.encard_list_le K u) _ fun w hw => ?_)
  by_cases hne : dot (· * ·) weights w = claim
  · have hempty : {α : F128 | dot (· * ·) weights w ≠ claim
        ∧ dot (· * ·) (bindLow (· * ·) α weights) (bindLow (· * ·) α w)
          = quadratic constant leading claim α} = ∅ := by
      ext α
      simp [hne]
    rw [hempty]
    simp
  · refine (Set.encard_le_encard ?_).trans
      (encard_sumcheck_le hweights (hw.1.trans hK) hne constant leading)
    exact fun α hα => hα.2

variable (s)

/-! ## Pretenders -/

/-- **A word in rows of `K` lanes agrees with a codeword on a set of positions**: a message has
the word's symbols there, in the first `K` lanes. For the word before a fold, this is the
correlated agreement of its two halves with the code after the fold. -/
def Correlated (K : ℕ) (u : s.Word) (S : Finset (Fin s.code.positions)) : Prop :=
  ∃ w : List F128, w.length = 2 ^ s.rank * K ∧ ∀ x ∈ S, ∀ l < K, s.enc K w x l = u x l

/-- **A pretender** at a challenge (the paper's Definition 3.2): a message in rows of `K` lanes
whose codeword agrees with the folded word on a set of as many positions as the threshold asks
for, on which the word before the fold agrees with no codeword. -/
def Pretender (K : ℕ) (u : s.Word) (α : F128) (w : List F128) : Prop :=
  w.length = 2 ^ s.rank * K ∧ ∃ S : Finset (Fin s.code.positions),
    s.agreement ≤ S.card ∧ (∀ x ∈ S, ∀ l < K, s.enc K w x l = foldWord α u x l)
      ∧ ¬s.Correlated (2 * K) u S

/-- **The challenges with a pretender that has given evaluations** (the paper's Definition 3.3):
those at which some pretender has the folded evaluations for its sums with the rows of the
sampled points. -/
def deepSet (K : ℕ) (u : s.Word) (rows : List (List F128)) (evaluations : List F128) :
    Set F128 :=
  {α | ∃ w, s.Pretender K u α w
    ∧ rows.map (dot (· * ·) · w) = bindLow (· * ·) α evaluations}

variable {s}

/-- **A message near the folded word that is not a pretender is the fold of a message near the
word.** -/
theorem Valid.lift (h : s.Valid) {K : ℕ} {u : s.Word} {α : F128} {w' : List F128}
    (hnear : s.Near K (foldWord α u) w') (hnot : ¬s.Pretender K u α w') :
    ∃ w ∈ s.list (2 * K) u, bindLow (· * ·) α w = w' := by
  obtain ⟨hlength, S, hS, hagree⟩ := hnear
  have hcorrelated : s.Correlated (2 * K) u S := by
    by_contra hnone
    exact hnot ⟨hlength, S, hS, hagree, hnone⟩
  obtain ⟨w, hw, hwagree⟩ := hcorrelated
  have hw2 : w.length = 2 * (2 ^ s.rank * K) := by rw [hw]; ring
  refine ⟨w, ⟨hw, S, hS, hwagree⟩, ?_⟩
  refine h.eq_of_agree (length_bindLow _ _ hw2) hlength hS fun x hx l hl => ?_
  rw [s.enc_bindLow K α hw2 x hl, hagree x hx l hl]
  simp only [foldWord, foldLanes]
  rw [hwagree x hx (2 * l) (by omega), hwagree x hx (2 * l + 1) (by omega)]

/-! ## The challenge -/

/-- **The challenge of a fold.** If the state between the challenge and the batch is `Mid`,
then *either* the state before the fold is alive, *or* the challenge is in the set of the
sumcheck, *or* it has a pretender with the fold's evaluations. -/
theorem Valid.alive_of_mid (h : s.Valid) {K : ℕ} {u : s.Word} {weights : List F128}
    {claim : F128} {rows : List (List F128)} {fold : Fold}
    (hmid : s.Mid K u weights claim rows fold) :
    s.Alive (2 * K) u weights claim
      ∨ fold.challenge ∈ s.sumcheckSet (2 * K) u weights claim fold.constant fold.leading
      ∨ fold.challenge ∈ s.deepSet K u rows fold.evaluations := by
  obtain ⟨w', hw', hclaim, hrows⟩ := hmid
  by_cases hpretender : s.Pretender K u fold.challenge w'
  · exact Or.inr (Or.inr ⟨w', hpretender, hrows⟩)
  · obtain ⟨w, hw, rfl⟩ := h.lift hw' hpretender
    by_cases hdot : dot (· * ·) weights w = claim
    · exact Or.inl ⟨w, hw, hdot⟩
    · exact Or.inr (Or.inl ⟨w, hw, hdot, hclaim⟩)

variable (s)

/-! ## The sets of a fold -/

/-- **The set of a fold's points**: the lists of `m` points for which some evaluations leave
more challenges with a pretender than the positions outside the threshold, plus one. `row`
gives the weights of a point. -/
def pointsSet (K : ℕ) (u : s.Word) (row : F128 → List F128) (m : ℕ) : Set (List F128) :=
  {z | z.length = m ∧ ∃ evaluations : List F128,
    ((s.outside + 2 : ℕ) : ℕ∞) ≤ (s.deepSet K u (z.map row) evaluations).encard}

/-- **The set of a fold's challenge**: the set of the sumcheck, and the challenges with a
pretender that has the fold's evaluations, if they are no more than the positions outside the
threshold, plus one. -/
def challengeSet (K : ℕ) (u : s.Word) (weights : List F128) (claim : F128)
    (rows : List (List F128)) (fold : Fold) : Set F128 :=
  s.sumcheckSet (2 * K) u weights claim fold.constant fold.leading
    ∪ {α | α ∈ s.deepSet K u rows fold.evaluations
      ∧ (s.deepSet K u rows fold.evaluations).encard ≤ ((s.outside + 1 : ℕ) : ℕ∞)}

variable {s}

/-- **The set of a fold's challenge is small**: the positions outside the threshold plus one,
plus twice the list bound, at most. That is the paper's `κ₂`. -/
theorem Valid.encard_challengeSet_le (h : s.Valid) {K half : ℕ} (u : s.Word)
    {weights : List F128} (hweights : weights.length = 2 * half)
    (hK : 2 ^ s.rank * (2 * K) = 2 * half) (claim : F128) (rows : List (List F128))
    (fold : Fold) :
    (s.challengeSet K u weights claim rows fold).encard
      ≤ ((s.outside + 1 + 2 * s.bound : ℕ) : ℕ∞) := by
  have hdeep : {α | α ∈ s.deepSet K u rows fold.evaluations
      ∧ (s.deepSet K u rows fold.evaluations).encard ≤ ((s.outside + 1 : ℕ) : ℕ∞)}.encard
      ≤ ((s.outside + 1 : ℕ) : ℕ∞) := by
    by_cases hsmall : (s.deepSet K u rows fold.evaluations).encard
        ≤ ((s.outside + 1 : ℕ) : ℕ∞)
    · exact (Set.encard_le_encard fun α hα => hα.1).trans hsmall
    · have hempty : {α | α ∈ s.deepSet K u rows fold.evaluations
          ∧ (s.deepSet K u rows fold.evaluations).encard ≤ ((s.outside + 1 : ℕ) : ℕ∞)}
          = ∅ :=
        Set.eq_empty_of_forall_notMem fun α hα => hsmall hα.2
      rw [hempty]
      simp
  calc (s.challengeSet K u weights claim rows fold).encard
      ≤ (s.sumcheckSet (2 * K) u weights claim fold.constant fold.leading).encard
        + {α | α ∈ s.deepSet K u rows fold.evaluations
          ∧ (s.deepSet K u rows fold.evaluations).encard
            ≤ ((s.outside + 1 : ℕ) : ℕ∞)}.encard := Set.encard_union_le _ _
    _ ≤ ((s.bound * 2 : ℕ) : ℕ∞) + ((s.outside + 1 : ℕ) : ℕ∞) :=
        add_le_add (h.encard_sumcheckSet_le u hweights hK claim _ _) hdeep
    _ = ((s.outside + 1 + 2 * s.bound : ℕ) : ℕ∞) := by
        rw [← Nat.cast_add]
        congr 1
        ring

/-! ## A fold -/

/-- **A fold, round by round.** The fold takes a word in rows of `2 K` lanes, weights and a
claim, and leaves the word folded at its challenge, with the weights and the claim that the
verifier computes. If the state after the fold is alive, then *either* the state before it is
alive, *or* the fold's points are in their set, *or* its challenge is in its set, *or* its batch
is in the set of the folded word's list. Each set is fixed by what comes before its
challenge. -/
theorem Valid.fold_step (h : s.Valid) {K : ℕ} {u : s.Word} {weights : List F128} {claim : F128}
    {row : F128 → List F128} {fold : Fold}
    (hbatch : fold.batch.length = fold.points.length + 1)
    (halive : s.Alive K (foldWord fold.challenge u)
      (batchWeights (· * ·) (bindLow (· * ·) fold.challenge weights) fold.batch
        (fold.points.map row))
      (fold.claim (· * ·) claim)) :
    s.Alive (2 * K) u weights claim
      ∨ fold.points ∈ s.pointsSet K u row fold.points.length
      ∨ fold.challenge ∈ s.challengeSet K u weights claim (fold.points.map row) fold
      ∨ fold.batch ∈ batchSet (s.list K (foldWord fold.challenge u))
        (bindLow (· * ·) fold.challenge weights)
        (quadratic fold.constant fold.leading claim fold.challenge) (fold.points.map row)
        (bindLow (· * ·) fold.challenge fold.evaluations) := by
  rcases s.mid_of_alive (by rw [List.length_map]; exact hbatch) halive with hmid | hhit
  · rcases h.alive_of_mid hmid with hbefore | hsumcheck | hdeep
    · exact Or.inl hbefore
    · exact Or.inr (Or.inr (Or.inl (Or.inl hsumcheck)))
    · by_cases hsmall : (s.deepSet K u (fold.points.map row) fold.evaluations).encard
          ≤ ((s.outside + 1 : ℕ) : ℕ∞)
      · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨hdeep, hsmall⟩)))
      · refine Or.inr (Or.inl ⟨rfl, fold.evaluations, ?_⟩)
        have hlt := Order.add_one_le_of_lt (not_le.mp hsmall)
        exact_mod_cast hlt
  · exact Or.inr (Or.inr (Or.inr hhit))

end Setting

end PQZcash.Hinoki.Beep.Analysis
