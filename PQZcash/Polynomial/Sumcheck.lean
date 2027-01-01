module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Combinatorics.Nullstellensatz
public import PQZcash.Polynomial.Agreement
public import PQZcash.Polynomial.SchwartzZippel

@[expose] public section

/-!
# The sumcheck, round by round

A sumcheck reduces a claim about a sum over the Boolean cube to a claim about one value. The
prover says that the values of a polynomial `P` in `n` variables, of degree at most `d` in each,
add up to `c` over the cube. In a round it sends a polynomial `g` of one variable, the verifier
checks that `g(0) + g(1)` is the claim, samples a challenge `x`, and goes on with the claim
`g(x)`. After `n` rounds the claim is about `P` at the point of the challenges.

This file proves the soundness of the rounds in the form of `PQZcash/Polynomial/Agreement.lean`:
if the claim after the last round is true, then *either* the first claim is true *or* the
challenge of some round is in a set that is fixed before that challenge, of at most `d`
elements.

## The honest side

`Sumcheck F d` is what the theorem needs of the true values, and nothing else: for the
challenges `rs` of the rounds so far, the true claim `claim rs`, and the polynomial `poly rs`
that an honest prover would send next. `poly rs` has degree at most `d`, and its value at `x` is
the true claim after one more challenge `x`. `IsSum` says that its values at `0` and `1` add up
to the true claim before it. A reduction with another check of a round, such as the one of a
GKR layer, keeps the first two and replaces `IsSum`.

`Sumcheck.ofMvPolynomial` is the family of a polynomial of Mathlib, `MvPolynomial (Fin n) F`
with `degreeOf` at most `d`: the first variables are set to the challenges and the others are
summed over the cube (`partialSum`, `roundPolynomial`).

## The verifier's side

A verifier does not hold a polynomial. It computes the next claim from the claim, the prover's
message and the challenge. So the theorems take a function `round`: the polynomial that a claim
and a message stand for. `claimAfter round c ms xs` is the claim after the rounds with the
messages `ms` and the challenges `xs`, from the first claim `c`. An instance shows that its own
rounds compute this.

## What is proved

* `Sumcheck.round`: one round. If the claim after it is true, the claim before it is true or the
  challenge is in `agreeSet g (poly rs)`, where the prover's polynomial agrees with the honest
  one without being it. That set has at most `d` elements (`card_agreeSet_le`).
* `Sumcheck.claim_eq_or_mem`: all the rounds, for any check of a round, and
  `Sumcheck.claim_eq_or_mem_of_sum` for the check `g(0) + g(1) = c`. The set of a round is
  `Sumcheck.roundSet`, a function of the challenges before it (`Sumcheck.card_roundSet_le`).
* `sum_eq_or_mem_of_claimAfter`: the same for a polynomial of Mathlib, with the first claim
  the sum over the cube and the last one the value at the point of the challenges.
* `sum_extension_mul`, `degreeOf_extension_mul_le`: the product of the multilinear extensions of
  two tables has degree at most 2 in each variable, and its sum over the cube is the sum of the
  products of the tables' entries. So the theorem applies to a sumcheck of such a product.

Nothing here is about a transcript: how a challenge comes out of an oracle's answer, and the
chance that it is in a set, are for the composition.
-/

namespace PQZcash.Polynomial

open Finset

/-! ## Where a prover's polynomial agrees with the honest one -/

section Agree

variable {F : Type*} [CommRing F] [IsDomain F] [DecidableEq F]

/-- The points where two polynomials agree without being the same polynomial. Two polynomials
that are the same agree everywhere, and their set is empty: a prover that sends the honest
polynomial of a round is not lucky at any challenge. -/
noncomputable def agreeSet (p q : Polynomial F) : Finset F := (p - q).roots.toFinset

/-- A point is in the set exactly if the two polynomials differ and agree at it. -/
theorem mem_agreeSet {p q : Polynomial F} {x : F} :
    x ∈ agreeSet p q ↔ p ≠ q ∧ p.eval x = q.eval x := by
  rw [agreeSet, Multiset.mem_toFinset, Polynomial.mem_roots', Polynomial.IsRoot.def,
    Polynomial.eval_sub, sub_ne_zero, sub_eq_zero]

/-- **The set of a round is small.** Two polynomials of degree at most `d` agree, without being
the same, at no more than `d` points. -/
theorem card_agreeSet_le {p q : Polynomial F} {d : ℕ} (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) : #(agreeSet p q) ≤ d :=
  calc #(agreeSet p q) ≤ Multiset.card (p - q).roots := Multiset.toFinset_card_le _
    _ ≤ (p - q).natDegree := Polynomial.card_roots' _
    _ ≤ d := (Polynomial.natDegree_sub_le p q).trans (max_le hp hq)

end Agree

/-! ## The honest side -/

/-- **The honest side of a sumcheck** of `rounds` rounds and degree `d`. For the challenges `rs`
of the rounds so far, `claim rs` is the true claim, and `poly rs` is the polynomial that an
honest prover sends next: its value at a challenge `x` is the true claim after `x`. -/
structure Sumcheck (F : Type*) [CommRing F] (d : ℕ) where
  /-- The number of rounds. -/
  rounds : ℕ
  /-- The true claim after the challenges of the rounds so far. -/
  claim : List F → F
  /-- The honest polynomial of the round after those challenges. -/
  poly : List F → Polynomial F
  /-- An honest polynomial has degree at most `d`. -/
  natDegree_poly : ∀ rs : List F, rs.length < rounds → (poly rs).natDegree ≤ d
  /-- The value of an honest polynomial at a challenge is the true claim after the challenge. -/
  eval_poly : ∀ (rs : List F) (x : F), rs.length < rounds →
    (poly rs).eval x = claim (rs ++ [x])

namespace Sumcheck

section Round

variable {F : Type*} [CommRing F] [IsDomain F] [DecidableEq F] {d : ℕ}

/-- The check of a round of a sum: the values at `0` and at `1` of each honest polynomial add up
to the true claim before its round. -/
def IsSum (S : Sumcheck F d) : Prop :=
  ∀ rs : List F, rs.length < S.rounds → (S.poly rs).eval 0 + (S.poly rs).eval 1 = S.claim rs

/-- **A round.** After the challenges `rs`, the prover's polynomial is `g`, for the claim `c`.
If its value at the challenge `x` is the true claim after `x`, then *either* `c` is the true
claim before the round *or* `x` is in `agreeSet g (S.poly rs)`. The check of the round enters as
`hcheck`: a prover that sends the honest polynomial has the true claim. -/
theorem round (S : Sumcheck F d) {rs : List F} (hrs : rs.length < S.rounds) {g : Polynomial F}
    {c x : F} (hcheck : g = S.poly rs → c = S.claim rs)
    (hnext : g.eval x = S.claim (rs ++ [x])) :
    c = S.claim rs ∨ x ∈ agreeSet g (S.poly rs) := by
  by_cases hg : g = S.poly rs
  · exact .inl (hcheck hg)
  · exact .inr (mem_agreeSet.mpr ⟨hg, by rw [hnext, S.eval_poly rs x hrs]⟩)

/-- **A round of a sum.** If `g(0) + g(1)` is the claim `c`, and `g(x)` is the true claim after
the challenge `x`, then *either* `c` is the true claim before the round *or* `x` is in
`agreeSet g (S.poly rs)`. -/
theorem round_of_sum (S : Sumcheck F d) (hS : S.IsSum) {rs : List F} (hrs : rs.length < S.rounds)
    {g : Polynomial F} {c x : F} (hsum : g.eval 0 + g.eval 1 = c)
    (hnext : g.eval x = S.claim (rs ++ [x])) :
    c = S.claim rs ∨ x ∈ agreeSet g (S.poly rs) :=
  S.round hrs (fun hg => by rw [← hsum, hg, hS rs hrs]) hnext

/-- The set of a round has at most `d` elements, for a prover's polynomial of degree at most
`d`. -/
theorem card_agreeSet_poly_le (S : Sumcheck F d) {rs : List F} (hrs : rs.length < S.rounds)
    {g : Polynomial F} (hg : g.natDegree ≤ d) : #(agreeSet g (S.poly rs)) ≤ d :=
  card_agreeSet_le hg (S.natDegree_poly rs hrs)

end Round

end Sumcheck

/-! ## The verifier's side -/

section Verifier

variable {F : Type*} [CommRing F] {α : Type*}

/-- **The claim after the rounds**, from the first claim `c`, a message for each round and a
challenge for each round. `round c m` is the polynomial that the message `m` stands for when the
claim is `c`, and the claim after the round is its value at the challenge. Messages without a
challenge and challenges without a message are left out. -/
def claimAfter (round : F → α → Polynomial F) (c : F) : List α → List F → F
  | m :: ms, x :: xs => claimAfter round ((round c m).eval x) ms xs
  | _, _ => c

/-- With no challenge, the claim is the first one. -/
@[simp]
theorem claimAfter_nil_right (round : F → α → Polynomial F) (c : F) (ms : List α) :
    claimAfter round c ms [] = c := by
  cases ms <;> rfl

/-- One more round: the claim after `i + 1` rounds is the value, at challenge `i`, of the
polynomial that message `i` stands for with the claim after `i` rounds. -/
theorem claimAfter_take_succ (round : F → α → Polynomial F) (c : F) (ms : List α) (xs : List F)
    {i : ℕ} (hm : i < ms.length) (hx : i < xs.length) :
    claimAfter round c ms (xs.take (i + 1))
      = (round (claimAfter round c ms (xs.take i)) ms[i]).eval xs[i] := by
  induction ms generalizing c xs i with
  | nil => exact absurd hm (by simp)
  | cons m ms ih =>
    cases xs with
    | nil => exact absurd hx (by simp)
    | cons x xs =>
      cases i with
      | zero => simp [claimAfter]
      | succ i =>
        rw [List.take_succ_cons, claimAfter, ih _ xs (by simpa using hm) (by simpa using hx),
          List.take_succ_cons, claimAfter]
        simp

/-- The claim after the rounds takes a message for each challenge, and no more. -/
theorem claimAfter_take_left (round : F → α → Polynomial F) (c : F) (ms : List α) (xs : List F) :
    claimAfter round c (ms.take xs.length) xs = claimAfter round c ms xs := by
  induction ms generalizing c xs with
  | nil => simp
  | cons m ms ih =>
    cases xs with
    | nil => simp
    | cons x xs => rw [List.length_cons, List.take_succ_cons, claimAfter, claimAfter, ih]

/-- **The message of a round that sends two coefficients** of the round's polynomial. The
linear coefficient is not sent: the claim gives it (`quadraticRound`). -/
structure QuadraticMessage (F : Type*) where
  /-- The constant coefficient of the round's polynomial. -/
  constant : F
  /-- The quadratic coefficient of the round's polynomial. -/
  quadratic : F

/-- **The polynomial of a round that sends two coefficients**: the constant coefficient
`m.constant` and the quadratic one `m.quadratic`, with the linear coefficient that makes the
values at `0` and `1` add up to the claim `c`. -/
noncomputable def quadraticRound (c : F) (m : QuadraticMessage F) : Polynomial F :=
  Polynomial.C m.quadratic * Polynomial.X ^ 2
    + Polynomial.C (c - 2 * m.constant - m.quadratic) * Polynomial.X + Polynomial.C m.constant

/-- The value of the round's polynomial at a challenge `x`: the claim times `x`, plus the two
coefficients with the weights `1 - 2 x` and `x (x - 1)`. -/
theorem eval_quadraticRound (c : F) (m : QuadraticMessage F) (x : F) :
    (quadraticRound c m).eval x
      = c * x + m.constant * (1 - 2 * x) + m.quadratic * (x * (x - 1)) := by
  simp only [quadraticRound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- The values of the round's polynomial at `0` and at `1` add up to the claim. -/
theorem quadraticRound_zero_add_one (c : F) (m : QuadraticMessage F) :
    (quadraticRound c m).eval 0 + (quadraticRound c m).eval 1 = c := by
  rw [eval_quadraticRound, eval_quadraticRound]
  ring

/-- The round's polynomial has degree at most 2. -/
theorem natDegree_quadraticRound_le (c : F) (m : QuadraticMessage F) :
    (quadraticRound c m).natDegree ≤ 2 :=
  Polynomial.natDegree_quadratic_le

end Verifier

namespace Sumcheck

section Rounds

variable {F : Type*} [CommRing F] [IsDomain F] [DecidableEq F] {d : ℕ} {α : Type*}

/-- **The set of a round**, for the challenges `rs` of the rounds before it: where the prover's
polynomial of that round agrees with the honest one without being it. The prover's polynomial is
the one that the round's message stands for with the claim after the rounds before. So the set
depends on the first claim, the messages and the earlier challenges, and not on the challenge
of its own round. It is empty if there is no such round. -/
noncomputable def roundSet (S : Sumcheck F d) (round : F → α → Polynomial F) (c : F) (ms : List α)
    (rs : List F) : Finset F :=
  match ms[rs.length]? with
  | some m => agreeSet (round (claimAfter round c ms rs) m) (S.poly rs)
  | none => ∅

/-- **The set of a round is small**: it has at most `d` elements, if the prover's polynomials
have degree at most `d`. -/
theorem card_roundSet_le (S : Sumcheck F d) {round : F → α → Polynomial F}
    (hdegree : ∀ c m, (round c m).natDegree ≤ d) (c : F) {ms : List α}
    (hms : ms.length ≤ S.rounds) (rs : List F) : #(S.roundSet round c ms rs) ≤ d := by
  unfold roundSet
  split
  · rename_i m hm
    have hrs : rs.length < S.rounds :=
      lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hm).1 hms
    exact card_agreeSet_le (hdegree _ _) (S.natDegree_poly rs hrs)
  · simp

/-- **The set of a round takes the messages up to its own.** It is the same for any messages
that begin with those of the rounds before and of the round itself, so it is fixed when the
round's message is sent. -/
theorem roundSet_take (S : Sumcheck F d) (round : F → α → Polynomial F) (c : F) (ms : List α)
    (rs : List F) :
    S.roundSet round c (ms.take (rs.length + 1)) rs = S.roundSet round c ms rs := by
  have hclaim : claimAfter round c (ms.take (rs.length + 1)) rs = claimAfter round c ms rs := by
    rw [← claimAfter_take_left round c (ms.take (rs.length + 1)) rs, List.take_take,
      min_eq_left (Nat.le_succ _), claimAfter_take_left]
  rw [roundSet, roundSet, hclaim, List.getElem?_take_of_lt (Nat.lt_succ_self _)]

/-- **All the rounds, for any check of a round.** If the claim after the last round is the true
one, then *either* the first claim is the true one *or* the challenge of some round is in that
round's set. The check of a round enters as `hcheck`: in each round, a prover's polynomial that
is the honest one has the true claim before it. -/
theorem claim_eq_or_mem (S : Sumcheck F d) {round : F → α → Polynomial F} {c : F}
    {ms : List α} {xs : List F} (hms : ms.length = S.rounds) (hxs : xs.length = S.rounds)
    (hcheck : ∀ (i : ℕ) (hi : i < ms.length),
      round (claimAfter round c ms (xs.take i)) ms[i] = S.poly (xs.take i) →
        claimAfter round c ms (xs.take i) = S.claim (xs.take i))
    (h : claimAfter round c ms xs = S.claim xs) :
    c = S.claim [] ∨ ∃ (i : ℕ) (hi : i < xs.length),
      xs[i] ∈ S.roundSet round c ms (xs.take i) := by
  -- Going back from the last round: the claim after `k` rounds is true, or a later challenge
  -- is in its set.
  have hback : ∀ k, k ≤ xs.length →
      claimAfter round c ms (xs.take (xs.length - k)) = S.claim (xs.take (xs.length - k))
        ∨ ∃ (i : ℕ) (hi : i < xs.length), xs[i] ∈ S.roundSet round c ms (xs.take i) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero, List.take_length]
      exact .inl h
    | succ k ih =>
      intro hk
      obtain hafter | hhit := ih (by omega)
      · have hi : xs.length - (k + 1) < xs.length := by omega
        have him : xs.length - (k + 1) < ms.length := by omega
        have hnext : xs.length - k = xs.length - (k + 1) + 1 := by omega
        have hlength : (xs.take (xs.length - (k + 1))).length < S.rounds := by
          rw [List.length_take]
          omega
        rw [hnext, claimAfter_take_succ round c ms xs him hi, List.take_succ_eq_append_getElem hi]
          at hafter
        obtain hbefore | hmem := S.round hlength (hcheck _ him) hafter
        · exact .inl hbefore
        · refine .inr ⟨_, hi, ?_⟩
          have hmessage : ms[(xs.take (xs.length - (k + 1))).length]?
              = some ms[xs.length - (k + 1)] := by
            rw [List.getElem?_eq_some_iff]
            have hlen : (xs.take (xs.length - (k + 1))).length = xs.length - (k + 1) := by
              rw [List.length_take]
              omega
            exact ⟨by omega, by simp only [hlen]⟩
          rw [roundSet, hmessage]
          exact hmem
      · exact .inr hhit
  have hfirst := hback xs.length le_rfl
  rwa [Nat.sub_self, List.take_zero, claimAfter_nil_right] at hfirst

/-- **All the rounds of a sum.** The verifier's rounds are of polynomials whose values at `0`
and `1` add up to the claim. If the claim after the last round is the true one, then *either*
the first claim is the true one *or* the challenge of some round is in that round's set
(`roundSet`, with `card_roundSet_le`). -/
theorem claim_eq_or_mem_of_sum (S : Sumcheck F d) (hS : S.IsSum)
    {round : F → α → Polynomial F}
    (hsum : ∀ c m, (round c m).eval 0 + (round c m).eval 1 = c) {c : F} {ms : List α}
    {xs : List F} (hms : ms.length = S.rounds) (hxs : xs.length = S.rounds)
    (h : claimAfter round c ms xs = S.claim xs) :
    c = S.claim [] ∨ ∃ (i : ℕ) (hi : i < xs.length),
      xs[i] ∈ S.roundSet round c ms (xs.take i) := by
  refine S.claim_eq_or_mem hms hxs (fun i hi hg => ?_) h
  have hlength : (xs.take i).length < S.rounds := by
    rw [List.length_take]
    omega
  rw [← hsum (claimAfter round c ms (xs.take i)) ms[i], hg, hS _ hlength]

end Rounds

end Sumcheck

/-! ## The honest side of a polynomial

A polynomial `P` in `n` variables gives a `Sumcheck`. The claim after the challenges `rs` is the
sum, over the Boolean cube of the variables that are left, of `P` with its first variables set to
`rs`. The recursion is on the first variable: `fixFirst x P` sets it to `x`, and `firstRound P`
leaves it free and sums the others. The cube is indexed as the tables of
`PQZcash/Polynomial/SchwartzZippel.lean` are: bit `j` of an index is the value of variable
`j`. -/

section Mv

open MvPolynomial

variable {F : Type*} [Field F] {n : ℕ}

/-- The polynomial with its first variable set to `x`, in the variables that are left. -/
noncomputable def fixFirst (x : F) (P : MvPolynomial (Fin (n + 1)) F) : MvPolynomial (Fin n) F :=
  Polynomial.eval (C x) (finSuccEquiv F n P)

/-- A value of `fixFirst x P` is the value of `P` with `x` for the first variable. -/
theorem eval_fixFirst (x : F) (P : MvPolynomial (Fin (n + 1)) F) (s : Fin n → F) :
    eval s (fixFirst x P) = eval (Fin.cons x s) P := by
  rw [eval_eq_eval_mv_eval', fixFirst, Polynomial.eval_map, ← Polynomial.eval₂_id,
    Polynomial.hom_eval₂, eval_C, RingHom.comp_id]

/-- Setting the first variable does not raise the degree in another one. -/
theorem degreeOf_fixFirst_le (x : F) (P : MvPolynomial (Fin (n + 1)) F) (j : Fin n) :
    (fixFirst x P).degreeOf j ≤ P.degreeOf j.succ := by
  rw [fixFirst, Polynomial.eval_eq_sum_range]
  refine (degreeOf_sum_le j _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [← map_pow]
  refine (degreeOf_mul_le j _ _).trans ?_
  rw [degreeOf_C, add_zero]
  exact degreeOf_coeff_finSuccEquiv P j i

/-- **The honest polynomial of the first round**: the first variable is left free, and the
others are summed over the Boolean cube. -/
noncomputable def firstRound (P : MvPolynomial (Fin (n + 1)) F) : Polynomial F :=
  ∑ i : Fin (2 ^ n), (finSuccEquiv F n P).map (eval (vertex i))

/-- The value of the first round's polynomial at `x` is the sum over the cube with `x` for the
first variable. -/
theorem eval_firstRound (P : MvPolynomial (Fin (n + 1)) F) (x : F) :
    (firstRound P).eval x = ∑ i : Fin (2 ^ n), eval (vertex i) (fixFirst x P) := by
  rw [firstRound, Polynomial.eval_finsetSum]
  exact sum_congr rfl fun i _ => by rw [eval_fixFirst, eval_eq_eval_mv_eval']

/-- The first round's polynomial has the degree of `P` in its first variable, at most. -/
theorem natDegree_firstRound_le (P : MvPolynomial (Fin (n + 1)) F) :
    (firstRound P).natDegree ≤ P.degreeOf 0 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact (Polynomial.natDegree_map_le).trans (natDegree_finSuccEquiv P).le

/-- A sum over the indices below `2 * m`, taken two by two. -/
private theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ k ∈ range (2 * m), f k = ∑ i ∈ range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

/-- The vertex of the index `2 * i + b` has `b` for its first coordinate, and the coordinates
of the vertex `i` after it. -/
private theorem vertex_two_mul_add (i : Fin (2 ^ n)) (b : ℕ) (hb : b < 2)
    (h : 2 * i.val + b < 2 ^ (n + 1)) :
    (vertex ⟨2 * i.val + b, h⟩ : Fin (n + 1) → F)
      = Fin.cons (if b = 1 then 1 else 0) (vertex i) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · have hbit : (2 * i.val + b).testBit 0 = decide (b = 1) := by
      rw [Nat.testBit_zero]
      congr 1
      exact propext ⟨fun h => by omega, fun h => by omega⟩
    simp [vertex, hbit]
  · have hbit : (2 * i.val + b).testBit (j.val + 1) = i.val.testBit j.val := by
      rw [Nat.testBit_add_one]
      congr 1
      omega
    simp [vertex, hbit]

/-- **The sum over the cube, by the first variable**: the sum with the first variable `0`, plus
the sum with the first variable `1`. -/
theorem sum_vertex_succ (P : MvPolynomial (Fin (n + 1)) F) :
    ∑ i : Fin (2 ^ (n + 1)), eval (vertex i) P
      = ∑ i : Fin (2 ^ n), eval (vertex i) (fixFirst 0 P)
        + ∑ i : Fin (2 ^ n), eval (vertex i) (fixFirst 1 P) := by
  have hrange : range (2 ^ (n + 1)) = range (2 * 2 ^ n) := by rw [pow_succ']
  rw [Finset.sum_fin_eq_sum_range, hrange, sum_range_two_mul, Finset.sum_range, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hi : 2 * i.val + 1 < 2 ^ (n + 1) := by
    have := i.isLt
    rw [pow_succ']
    omega
  rw [dite_eq_left (by omega), dite_eq_left hi, eval_fixFirst, eval_fixFirst]
  have h0 := vertex_two_mul_add (F := F) i 0 (by norm_num) (by omega)
  have h1 := vertex_two_mul_add (F := F) i 1 (by norm_num) hi
  simp only [Nat.add_zero, zero_ne_one, ↓reduceIte] at h0 h1
  rw [h0, h1]

/-! ### The claims and the polynomials of the rounds -/

/-- **The true claim after the challenges `rs`**: the sum over the Boolean cube of the variables
that are left, with the first variables set to `rs`. With a challenge for every variable it is
the value of `P` at the challenges (`partialSum_eq_eval`), and challenges past the variables are
left out. -/
noncomputable def partialSum : (n : ℕ) → MvPolynomial (Fin n) F → List F → F
  | n + 1, P, x :: rs => partialSum n (fixFirst x P) rs
  | _, P, _ => ∑ i, eval (vertex i) P

/-- **The honest polynomial of the round after the challenges `rs`**: the first variables are set
to `rs`, the next one is left free, and the others are summed over the Boolean cube. It is zero
if no variable is left. -/
noncomputable def roundPolynomial : (n : ℕ) → MvPolynomial (Fin n) F → List F → Polynomial F
  | n + 1, P, x :: rs => roundPolynomial n (fixFirst x P) rs
  | _ + 1, P, [] => firstRound P
  | 0, _, _ => 0

/-- With no challenge, the true claim is the sum over the whole cube. -/
theorem partialSum_nil (P : MvPolynomial (Fin n) F) :
    partialSum n P [] = ∑ i, eval (vertex i) P := by
  cases n <;> rfl

/-- The value of a round's polynomial at `x` is the true claim after one more challenge `x`. -/
theorem eval_roundPolynomial (P : MvPolynomial (Fin n) F) (rs : List F) (x : F)
    (h : rs.length < n) : (roundPolynomial n P rs).eval x = partialSum n P (rs ++ [x]) := by
  induction n generalizing rs with
  | zero => exact absurd h (by simp)
  | succ n ih =>
    cases rs with
    | nil => rw [roundPolynomial, eval_firstRound, List.nil_append, partialSum, partialSum_nil]
    | cons r rs => exact ih (fixFirst r P) rs (by simpa using h)

/-- The values of a round's polynomial at `0` and at `1` add up to the true claim before the
round. -/
theorem eval_roundPolynomial_zero_add_one (P : MvPolynomial (Fin n) F) (rs : List F)
    (h : rs.length < n) :
    (roundPolynomial n P rs).eval 0 + (roundPolynomial n P rs).eval 1 = partialSum n P rs := by
  induction n generalizing rs with
  | zero => exact absurd h (by simp)
  | succ n ih =>
    cases rs with
    | nil =>
      rw [roundPolynomial, eval_firstRound, eval_firstRound, partialSum_nil, sum_vertex_succ]
    | cons r rs => exact ih (fixFirst r P) rs (by simpa using h)

/-- A round's polynomial has degree at most `d`, if `P` has degree at most `d` in each
variable. -/
theorem natDegree_roundPolynomial_le {d : ℕ} (P : MvPolynomial (Fin n) F)
    (hdegree : ∀ j, P.degreeOf j ≤ d) (rs : List F) (h : rs.length < n) :
    (roundPolynomial n P rs).natDegree ≤ d := by
  induction n generalizing rs with
  | zero => exact absurd h (by simp)
  | succ n ih =>
    cases rs with
    | nil => exact (natDegree_firstRound_le P).trans (hdegree 0)
    | cons r rs =>
      exact ih (fixFirst r P)
        (fun j => (degreeOf_fixFirst_le r P j).trans (hdegree j.succ)) rs (by simpa using h)

/-- **With a challenge for every variable, the true claim is the value at the challenges.** -/
theorem partialSum_eq_eval (P : MvPolynomial (Fin n) F) (xs : List F) (h : xs.length = n) :
    partialSum n P xs = eval (fun j : Fin n => xs.getD j 0) P := by
  induction n generalizing xs with
  | zero =>
    rw [partialSum]
    · rw [Fintype.sum_eq_single (⟨0, by norm_num⟩ : Fin (2 ^ 0))
        fun i hi => absurd (Fin.ext (by omega)) hi]
      exact congrArg (fun s => eval s P) (Subsingleton.elim _ _)
    · intro m Q y rs hn
      exact absurd hn (by simp)
  | succ n ih =>
    cases xs with
    | nil => exact absurd h (by simp)
    | cons x xs =>
      rw [partialSum, ih (fixFirst x P) xs (by simpa using h), eval_fixFirst]
      refine congrArg (fun s => eval s P) (funext fun j => ?_)
      refine Fin.cases ?_ (fun j => ?_) j <;> simp

/-- **The honest side of the sumcheck of a polynomial** in `n` variables, of degree at most `d` in
each: `n` rounds, with the true claims `partialSum` and the honest polynomials
`roundPolynomial`. -/
noncomputable def Sumcheck.ofMvPolynomial {d : ℕ} (P : MvPolynomial (Fin n) F)
    (hdegree : ∀ j, P.degreeOf j ≤ d) : Sumcheck F d where
  rounds := n
  claim := partialSum n P
  poly := roundPolynomial n P
  natDegree_poly := natDegree_roundPolynomial_le P hdegree
  eval_poly := eval_roundPolynomial P

/-- The sumcheck of a polynomial is of a sum: the values at `0` and `1` of each honest
polynomial add up to the true claim before its round. -/
theorem Sumcheck.isSum_ofMvPolynomial {d : ℕ} (P : MvPolynomial (Fin n) F)
    (hdegree : ∀ j, P.degreeOf j ≤ d) : (Sumcheck.ofMvPolynomial P hdegree).IsSum :=
  eval_roundPolynomial_zero_add_one P

/-! ### Products of multilinear extensions

The verifier's sumchecks are of products of the multilinear extensions of tables. Such a product
has degree at most the number of its factors in each variable, and its values on the cube are
the products of the tables' entries. -/

open CompPoly

/-- The product of the extensions of two tables has degree at most 2 in each variable. -/
theorem degreeOf_extension_mul_le (p q : CMlPolynomialEval F n) (j : Fin n) :
    (extension p * extension q).degreeOf j ≤ 2 :=
  (degreeOf_mul_le j _ _).trans
    (add_le_add (degreeOf_extension_le p j) (degreeOf_extension_le q j))

/-- **The sum over the cube of a product of two extensions** is the sum of the products of the
two tables' entries. -/
theorem sum_extension_mul (p q : CMlPolynomialEval F n) :
    ∑ i, eval (vertex i) (extension p * extension q) = ∑ i, p.get i * q.get i :=
  sum_congr rfl fun i _ => by rw [map_mul, eval_vertex, eval_vertex]

/-- A point of the Boolean cube is a vertex. -/
theorem exists_vertex_eq (x : Fin n → F) (h : ∀ j, x j = 0 ∨ x j = 1) :
    ∃ i : Fin (2 ^ n), vertex i = x := by
  classical
  refine ⟨⟨Nat.ofBits fun j => decide (x j = 1), Nat.ofBits_lt_two_pow _⟩, funext fun j => ?_⟩
  rw [vertex, Nat.testBit_ofBits_lt _ _ j.isLt]
  rcases h j with h0 | h1
  · simp [h0]
  · simp [h1]

/-- **A polynomial of degree at most 1 in each variable is the multilinear extension of its
values on the Boolean cube.** -/
theorem eq_extension_of_degreeOf_le (Q : MvPolynomial (Fin n) F) (h : ∀ j, Q.degreeOf j ≤ 1) :
    Q = extension (Vector.ofFn fun i => eval (vertex i) Q) := by
  classical
  rw [← sub_eq_zero]
  refine eq_zero_of_eval_zero_at_prod_finset _ (fun _ => {0, 1}) (fun j => ?_) fun x hx => ?_
  · refine lt_of_le_of_lt
      ((degreeOf_sub_le j _ _).trans (max_le (h j) (degreeOf_extension_le _ j))) ?_
    rw [card_pair zero_ne_one]
    norm_num
  · obtain ⟨i, rfl⟩ := exists_vertex_eq x fun j => by simpa using hx j
    rw [map_sub, eval_vertex, Vector.get_ofFn, sub_self]

/-! ### Soundness -/

variable [DecidableEq F] {α : Type*}

/-- **Soundness of the sumcheck of a polynomial.** `P` has `n` variables and degree at most `d`
in each, and the verifier's rounds are of polynomials whose values at `0` and `1` add up to the
claim. If the claim after the `n` rounds is the value of `P` at the challenges, then *either* the
first claim is the sum of `P` over the Boolean cube *or* the challenge of some round is in that
round's set, which is fixed by the challenges before it and has at most `d` elements
(`Sumcheck.card_roundSet_le`). -/
theorem sum_eq_or_mem_of_claimAfter {d : ℕ} (P : MvPolynomial (Fin n) F)
    (hdegree : ∀ j, P.degreeOf j ≤ d) {round : F → α → Polynomial F}
    (hsum : ∀ c m, (round c m).eval 0 + (round c m).eval 1 = c) {c : F} {ms : List α}
    {xs : List F} (hms : ms.length = n) (hxs : xs.length = n)
    (h : claimAfter round c ms xs = eval (fun j : Fin n => xs.getD j 0) P) :
    c = ∑ i, eval (vertex i) P ∨ ∃ (i : ℕ) (hi : i < xs.length),
      xs[i] ∈ (Sumcheck.ofMvPolynomial P hdegree).roundSet round c ms (xs.take i) := by
  rw [← partialSum_eq_eval P xs hxs] at h
  rw [← partialSum_nil P]
  exact (Sumcheck.ofMvPolynomial P hdegree).claim_eq_or_mem_of_sum
    (Sumcheck.isSum_ofMvPolynomial P hdegree) hsum hms hxs h

/-- **Soundness of the sumcheck of a product of two tables.** The verifier's rounds are of
polynomials whose values at `0` and `1` add up to the claim. If the claim after the `n` rounds is
the product of the two extensions' values at the challenges, then *either* the first claim is the
sum of the products of the tables' entries *or* the challenge of some round is in that round's
set, which has at most 2 elements. -/
theorem dot_eq_or_mem_of_claimAfter (p q : CMlPolynomialEval F n)
    {round : F → α → Polynomial F}
    (hsum : ∀ c m, (round c m).eval 0 + (round c m).eval 1 = c) {c : F} {ms : List α}
    {xs : List F} (hms : ms.length = n) (hxs : xs.length = n)
    (h : claimAfter round c ms xs
      = eval (fun j : Fin n => xs.getD j 0) (extension p)
        * eval (fun j : Fin n => xs.getD j 0) (extension q)) :
    c = ∑ i, p.get i * q.get i ∨ ∃ (i : ℕ) (hi : i < xs.length),
      xs[i] ∈ (Sumcheck.ofMvPolynomial (extension p * extension q)
        (degreeOf_extension_mul_le p q)).roundSet round c ms (xs.take i) := by
  rw [← map_mul] at h
  rw [← sum_extension_mul]
  exact sum_eq_or_mem_of_claimAfter _ _ hsum hms hxs h

end Mv

end PQZcash.Polynomial
