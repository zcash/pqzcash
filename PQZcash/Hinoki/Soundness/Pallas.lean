module

public import PQZcash.Hinoki.Pallas
public import PQZcash.Polynomial.Sumcheck

@[expose] public section

/-!
# The gate sumcheck of the masked Pallas reduction: its rounds, sacrifices and forms

The third stage reduces the equations of the compiled circuit to one claim about the committed
slots (`Hinoki/Pallas.lean`). Its values are affine forms in the pads, and the prover commits to
the pads with the slots, so a claim of the stage holds of the committed message when its form
has the right value at the pads. The forms that the exchange asks to be zero hold of the pads
when they are zero there (`Exchange.Holds`). This file reads a round of the stage's sumcheck
as a round of a sumcheck with polynomials, and proves the sacrifices of its products and the
batch of its forms sound in that sense.

* `roundClaim` is the claim after a round, as `gateRounds` computes it from the masked
  coefficients and the challenge. `sentPolynomial`
  is the polynomial that the coefficients of a round stand for at the pads. The claim after the
  round, at the pads, is its value at the round's challenge (`eval_roundClaim`). Its values at
  0 and at 1 add up to the claim before the round (`sentPolynomial_zero_add_one`), and its
  degree is at most the number of the round's coefficients (`natDegree_sentPolynomial_le`).
* `tripleAt_or_mem_of_sacrifice` is the soundness of a sacrifice. If the forms hold of the pads
  after it, then *either* the triple is right (`TripleAt`) *or* the challenge is in
  `sacrificeSet`, the one value that the pads fix. `of_mul` says the same of a product with its
  own sacrifice, and that the product's form has the value of the product when the triple is
  right.
* `terminalProducts` is the loop of `gateRounds` after its rounds, and `of_terminalProducts`
  what it does: its factors come in one group for each terminal product, and if the forms hold
  of the pads and the triples are right, the terminal products add up to the products of the
  groups' values. `Multiplied` is what its multiplications leave: the count of the forms, and
  with the products' own sacrifices a challenge for each product.
* `Composition.gateMessages`, `gateRound`, `gateRoundsBefore` and `gateProducts` are the parts
  of `gateRounds` (`Composition.gateRounds_eq`), with what each does (`of_gateMessages`,
  `of_gateRound`, `of_gateRoundsBefore`, `of_gateProducts`). `size_checks_of_gateRounds`
  counts the forms that `gateRounds` adds.

* `of_batchChecks` is the soundness of the batch of the forms, the last challenge of the
  exchange. For a value that the claim should have at the pads, if the claim has it, then
  *either* the form that the exchange ended with has it and the forms of the exchange hold of
  the pads, *or* the challenge is in `batchSet`, the roots of a polynomial with the forms'
  values for coefficients, at most as many as there are forms (`card_batchSet_le`). `of_finish`
  states it of `finish`.

The challenges are the field elements that the steps return or use. Only `of_sacrifice`,
`of_batchChecks` and `of_finish` say which state of the transcript gives one.

Not proved in this file: the soundness of the rounds, that the triples are right when the
products are checked in one batch (`checkBatchedProducts`), that the groups' values are those
of a gate polynomial of the relation, the batch of the equations, and the stage as a whole.
The groups' values and the batch are proved in `PQZcash/Hinoki/Soundness/Pallas/Project.lean`
and `Equations.lean`. The rounds, the triples of a batch and the stage as a whole are the
composition's (`Composition.gate_claim_or_round_of_reduce`,
`Composition.triplesAt_or_sampled_of_checkBatchedProducts`,
`Composition.equationsHold_or_pallasWrong`).
-/

namespace PQZcash.Hinoki.Pallas

open CompPoly CompElliptic.Fields.Pasta
open PQZcash.Polynomial
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

local notation "Fp" => PallasBaseField

/-! ## Loops of steps -/

section Loops

variable {σ α β : Type} {O : blake3.Tables}

/-- What holds before a loop of steps and is kept by each turn holds after the loop, when the
loop does not refuse and no turn ends it early. The property may depend on the elements that
the loop has passed. -/
theorem result_forIn (P : List α → β → σ → Prop) (f : α → β → Hinoki.Step σ (ForInStep β))
    (l : List α)
    (hstep : ∀ (passed : List α) (a : α) (b : β) (s : σ) (r : ForInStep β) (s' : σ),
      P passed b s → (f a b).result O s = .ok (r, s') →
        ∃ b', r = .yield b' ∧ P (passed ++ [a]) b' s')
    {init : β} {s : σ} (h0 : P [] init s) {b : β} {last : σ}
    (h : (forIn l init f).result O s = .ok (b, last)) : P l b last := by
  suffices hgen : ∀ (passed rest : List α) (init : β) (s : σ), P passed init s →
      (forIn rest init f).result O s = .ok (b, last) → P (passed ++ rest) b last from
    hgen [] l init s h0 h
  intro passed rest
  induction rest generalizing passed with
  | nil =>
    intro init s hP h
    rw [List.forIn_nil, Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [List.append_nil, ← h.1, ← h.2]
    exact hP
  | cons a rest ih =>
    intro init s hP h
    rw [List.forIn_cons] at h
    obtain ⟨r, s', hf, hrest⟩ := Step.of_result_bind h
    obtain ⟨b', rfl, hP'⟩ := hstep passed a init s r s' hP hf
    have := ih (passed ++ [a]) b' s' hP' hrest
    rwa [List.append_assoc, List.singleton_append] at this

/-- A loop whose turns only compute leaves the state as it is, and its result is the fold. -/
theorem result_forIn_pure (g : α → β → β) (l : List α) (init : β) (s : σ) :
    (forIn l init fun a b =>
        (Pure.pure (ForInStep.yield (g a b)) : Hinoki.Step σ (ForInStep β))).result O s
      = .ok (l.foldl (fun b a => g a b) init, s) := by
  induction l generalizing init with
  | nil => rw [List.forIn_nil, Step.result_pure, List.foldl_nil]
  | cons a l ih =>
    rw [List.forIn_cons, Step.result_bind, Step.result_pure, List.foldl_cons]
    exact ih _

/-- Changing the state leaves the changed state. -/
theorem result_modify (f : σ → σ) (s : σ) :
    (modify f : Hinoki.Step σ PUnit).result O s = .ok (⟨⟩, f s) := rfl

/-- Setting the state leaves the new state. -/
theorem result_set (s' s : σ) : (set s' : Hinoki.Step σ PUnit).result O s = .ok (⟨⟩, s') := rfl

/-- A refusal with a state is that state. -/
theorem result_throw {γ : Type} (s' s : σ) :
    (throw s' : Hinoki.Step σ γ).result O s = .error s' := rfl

/-- A computation with the oracles, as a step, leaves the state as it is. -/
theorem result_lift {γ : Type} (c : Blake3Comp γ) (s : σ) :
    (liftM c : Hinoki.Step σ γ).result O s = .ok (c.runTables O, s) := by
  show (((Except.ok <$> c : Blake3Comp (Except σ γ)) >>= ExceptT.bindCont fun a =>
    (Pure.pure (a, s) : ExceptT σ Blake3Comp (γ × σ))) : Blake3Comp _).runTables O = _
  have hmap : (Except.ok <$> c : Blake3Comp (Except σ γ)).runTables O
      = .ok (c.runTables O) := by
    show (c >>= fun a => Pure.pure (Except.ok a)).runTables O = _
    rw [runTables_bind, runTables_pure]
  rw [runTables_bind, hmap]
  rfl

end Loops

variable {O : blake3.Tables}

/-- Adding a form that has to be zero puts it after the others, and leaves the rest. -/
theorem of_constrain {e last : Exchange} {value : Affine} {u : Unit}
    (h : (constrain value).result O e = .ok (u, last)) :
    last.checks = e.checks.push value ∧ last.messages = e.messages
      ∧ last.products = e.products ∧ last.layout = e.layout := by
  unfold constrain at h
  rw [result_modify, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- What a step leaves as it is when it only reads the stream or the transcript: the count of
the products, the layout, and the forms that have to be zero. -/
structure Reads (e last : Exchange) : Prop where
  /-- The count of the products is the same. -/
  products : last.products = e.products
  /-- The layout is the same. -/
  layout : last.layout = e.layout
  /-- The forms that have to be zero are the same. -/
  checks : last.checks = e.checks

/-- Between an exchange and itself the three are as they are. -/
theorem Reads.refl (e : Exchange) : Reads e e := ⟨rfl, rfl, rfl⟩

/-- Two steps that only read, one after the other, leave the three as they are. -/
theorem Reads.trans {a b c : Exchange} (hab : Reads a b) (hbc : Reads b c) : Reads a c :=
  ⟨hbc.products.trans hab.products, hbc.layout.trans hab.layout, hbc.checks.trans hab.checks⟩

/-- Reading a message leaves the products, the layout and the forms. -/
theorem reads_of_read {e last : Exchange} {v : Fp} (h : read.result O e = .ok (v, last)) :
    Reads e last := by
  unfold read at h
  rw [Step.result_bind, Step.result_get] at h
  dsimp only at h
  split at h
  · split at h
    · obtain ⟨_, state, hset, hpure⟩ := Step.of_result_bind h
      rw [result_set, Except.ok.injEq, Prod.mk.injEq] at hset
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hpure
      rw [← hpure.2, ← hset.2]
      exact ⟨rfl, rfl, rfl⟩
    · rw [Step.result_refuse] at h
      exact absurd h (by simp)
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)

/-- Sampling a challenge leaves the products, the layout and the forms. -/
theorem reads_of_challenge {e last : Exchange} {x : Fp}
    (h : challenge.result O e = .ok (x, last)) : Reads e last := by
  unfold challenge at h
  rw [Step.result_bind, Step.result_get] at h
  dsimp only at h
  obtain ⟨sampled, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨_, state, hset, hpure⟩ := Step.of_result_bind h
  rw [result_set, Except.ok.injEq, Prod.mk.injEq] at hset
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hpure
  rw [← hpure.2, ← hset.2]
  exact ⟨rfl, rfl, rfl⟩

/-- A challenge behind a proof of work leaves the products, the layout and the forms. -/
theorem reads_of_grind {e last : Exchange} {x : Fp} (h : grind.result O e = .ok (x, last)) :
    Reads e last := by
  unfold grind at h
  rw [Step.result_bind, Step.result_get] at h
  dsimp only at h
  split at h
  · obtain ⟨checked, state, -, h⟩ := Step.of_result_bind h
    cases checked with
    | some transcript =>
      obtain ⟨_, state, hset, hchallenge⟩ := Step.of_result_bind h
      rw [result_set, Except.ok.injEq, Prod.mk.injEq] at hset
      rw [← hset.2] at hchallenge
      have hreads := reads_of_challenge hchallenge
      exact ⟨hreads.products, hreads.layout, hreads.checks⟩
    | none =>
      obtain ⟨sampled, state, -, hthrow⟩ := Step.of_result_bind h
      rw [result_throw] at hthrow
      exact absurd hthrow (by simp)
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)

/-- A message of the gate sumcheck leaves the products, the layout and the forms. -/
theorem reads_of_message {e last : Exchange} {a : Affine}
    (h : message.result O e = .ok (a, last)) : Reads e last := by
  unfold message at h
  rw [Step.result_bind, Step.result_get] at h
  dsimp only at h
  split at h
  · obtain ⟨_, state, hrefuse, -⟩ := Step.of_result_bind h
    rw [Step.result_refuse] at hrefuse
    exact absurd hrefuse (by simp)
  · obtain ⟨_, state, hset, hmask⟩ := Step.of_result_bind h
    rw [result_set, Except.ok.injEq, Prod.mk.injEq] at hset
    unfold maskAt at hmask
    obtain ⟨sent, state', hread, hpure⟩ := Step.of_result_bind hmask
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hpure
    have hreads := reads_of_read hread
    rw [← hset.2] at hreads
    rw [← hpure.2]
    exact ⟨hreads.products, hreads.layout, hreads.checks⟩

/-! ## A round of the gate sumcheck -/

/-- **The claim after a round of the gate sumcheck**, for the claim before it, the masked
coefficients that the round read and its challenge: what a round of `gateRounds` computes. The
first coefficient is the constant one, the others are those of the powers from 2 on, and the
claim before the round gives the linear one. -/
def roundClaim (claim : Affine) (masked : Array Affine) (x : Fp) : Affine :=
  ((masked.toList.drop 1).foldl
    (fun s coefficient => (s.1.addScaled coefficient (s.2 - x), s.2 * x))
    ((claim.scale x).addScaled (masked[0]?.getD (Affine.public 0)) (1 - 2 * x), x * x)).1

/-- The part of a round's polynomial with the coefficients of the powers from `power` on, each
less what it adds to the linear coefficient. -/
noncomputable def higherTerms : List Fp → ℕ → Polynomial Fp
  | [], _ => 0
  | c :: coefficients, power =>
    Polynomial.C c * (Polynomial.X ^ power - Polynomial.X) + higherTerms coefficients (power + 1)

/-- **The polynomial that a round sent**, for the claim before the round and the round's
coefficients: the constant one, and those of the powers from 2 on. Its linear coefficient is the
one that makes its values at 0 and at 1 add up to the claim. -/
noncomputable def sentPolynomial (claim : Fp) (coefficients : List Fp) : Polynomial Fp :=
  Polynomial.C claim * Polynomial.X
    + Polynomial.C (coefficients.headD 0) * (1 - Polynomial.C 2 * Polynomial.X)
    + higherTerms (coefficients.drop 1) 2

/-- The values of the higher terms at 0 and at 1 add up to 0, from the first power on: each term is
`X ^ power - X` times a coefficient, which is 0 at both. -/
theorem eval_higherTerms_zero_add_one (coefficients : List Fp) {power : ℕ} (h : 1 ≤ power) :
    (higherTerms coefficients power).eval 0 + (higherTerms coefficients power).eval 1 = 0 := by
  induction coefficients generalizing power with
  | nil => simp [higherTerms]
  | cons c coefficients ih =>
    have hrest := ih (power := power + 1) (by omega)
    simp only [higherTerms, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, one_pow, sub_self, mul_zero,
      zero_pow (by omega : power ≠ 0)] at hrest ⊢
    linear_combination hrest

/-- The values at 0 and at 1 of the polynomial that a round sent add up to the claim before the
round, so the verifier need not test it. -/
theorem sentPolynomial_zero_add_one (claim : Fp) (coefficients : List Fp) :
    (sentPolynomial claim coefficients).eval 0 + (sentPolynomial claim coefficients).eval 1
      = claim := by
  have h := eval_higherTerms_zero_add_one (coefficients.drop 1) (power := 2) (by norm_num)
  simp only [sentPolynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  linear_combination h

/-- The higher terms have degree at most the power of their last coefficient. -/
theorem natDegree_higherTerms_le (coefficients : List Fp) {power : ℕ} (h : 1 ≤ power) :
    (higherTerms coefficients power).natDegree ≤ power + coefficients.length - 1 := by
  induction coefficients generalizing power with
  | nil => simp [higherTerms]
  | cons c coefficients ih =>
    rw [higherTerms]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · rw [Polynomial.natDegree_X_pow]
        simp only [List.length_cons]
        omega
      · rw [Polynomial.natDegree_X]
        simp only [List.length_cons]
        omega
    · refine (ih (power := power + 1) (by omega)).trans ?_
      simp only [List.length_cons]
      omega

/-- **The degree of the polynomial that a round sent** is at most the number of the round's
coefficients, and at most 1 without them. -/
theorem natDegree_sentPolynomial_le (claim : Fp) (coefficients : List Fp) {d : ℕ}
    (hd : 1 ≤ d) (h : coefficients.length ≤ d) :
    (sentPolynomial claim coefficients).natDegree ≤ d := by
  rw [sentPolynomial]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans hd)
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans hd)
  · refine (natDegree_higherTerms_le _ (by norm_num)).trans ?_
    rw [List.length_drop]
    omega

/-- The value at the pads of the claim while the higher coefficients are added. -/
theorem eval_foldl_higher (pads : ℕ → Fp) (x : Fp) (coefficients : List Affine) (a : Affine)
    (power : ℕ) :
    ((coefficients.foldl (fun s coefficient => (s.1.addScaled coefficient (s.2 - x), s.2 * x))
        (a, x ^ power)).1).eval pads
      = a.eval pads + (higherTerms (coefficients.map (·.eval pads)) power).eval x := by
  induction coefficients generalizing a power with
  | nil => simp [higherTerms]
  | cons c coefficients ih =>
    rw [List.foldl_cons, ← pow_succ, ih, Affine.eval_addScaled, List.map_cons, higherTerms]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring

/-- **The claim after a round, at the pads**, is the value at the challenge of the polynomial
that the round sent, for the claim before the round and the coefficients at the pads. -/
theorem eval_roundClaim (claim : Affine) (masked : Array Affine) (x : Fp) (pads : ℕ → Fp) :
    (roundClaim claim masked x).eval pads
      = (sentPolynomial (claim.eval pads) (masked.toList.map (·.eval pads))).eval x := by
  have hhead : (masked[0]?.getD (Affine.public 0)).eval pads
      = (masked.toList.map (·.eval pads)).headD 0 := by
    rw [← Array.getElem?_toList]
    cases masked.toList with
    | nil => simp [Affine.eval_public]
    | cons c rest => simp
  rw [roundClaim, ← pow_two, eval_foldl_higher, Affine.eval_addScaled, Affine.eval_scale, hhead,
    sentPolynomial, List.map_drop]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one]

/-! ## The sacrifice -/

/-- **What `maskedProduct` does**: it reads the two masked operands, asks the two forms that say
so to be zero, and the product is the form of the triple. -/
theorem of_maskedProduct {left right : Affine} {start : ℕ} {e last : Exchange}
    {product : Affine} (h : (maskedProduct left right start).result O e = .ok (product, last)) :
    ∃ x y : Fp, product = productForm x y start
      ∧ last.checks
        = (e.checks.push (operandCheck x start left)).push (operandCheck y (start + 1) right)
      ∧ last.products = e.products ∧ last.layout = e.layout := by
  unfold maskedProduct at h
  obtain ⟨x, s1, hx, h⟩ := Step.of_result_bind h
  obtain ⟨y, s2, hy, h⟩ := Step.of_result_bind h
  obtain ⟨u1, s3, hc1, h⟩ := Step.of_result_bind h
  obtain ⟨u2, s4, hc2, h⟩ := Step.of_result_bind h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  have r1 := reads_of_read hx
  have r2 := reads_of_read hy
  have c1 := of_constrain hc1
  have c2 := of_constrain hc2
  refine ⟨x, y, h.1.symm, ?_, ?_, ?_⟩
  · rw [← h.2, c2.1, c1.1, r2.checks, r1.checks]
  · rw [← h.2, c2.2.2.1, c1.2.2.1, r2.products, r1.products]
  · rw [← h.2, c2.2.2.2, c1.2.2.2, r2.layout, r1.layout]

/-- **What `sacrifice` does**: it samples a challenge from the state that it starts in, reads
two values, and asks the three forms of the sacrifice to be zero. -/
theorem of_sacrifice {start : ℕ} {e last : Exchange} {u : Unit}
    (h : (sacrifice start).result O e = .ok (u, last)) :
    ∃ (tau d e' : Fp) (after : Exchange), challenge.result O e = .ok (tau, after)
      ∧ last.checks = e.checks ++ (sacrificeChecks tau d e' start).toArray
      ∧ last.products = e.products ∧ last.layout = e.layout := by
  unfold sacrifice at h
  obtain ⟨tau, s1, htau, h⟩ := Step.of_result_bind h
  dsimp only at h
  split at h
  · obtain ⟨_, state, hrefuse, -⟩ := Step.of_result_bind h
    rw [Step.result_refuse] at hrefuse
    exact absurd hrefuse (by simp)
  · obtain ⟨d, s2, hd, h⟩ := Step.of_result_bind h
    obtain ⟨e', s3, he, h⟩ := Step.of_result_bind h
    obtain ⟨_, s4, hfor, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    have r1 := reads_of_challenge htau
    have r2 := reads_of_read hd
    have r3 := reads_of_read he
    have hloop := result_forIn
      (P := fun passed (_ : PUnit) (s : Exchange) => s.checks = s3.checks ++ passed.toArray
        ∧ s.products = s3.products ∧ s.layout = s3.layout) _ _ ?_ ?_ hfor
    · refine ⟨tau, d, e', s1, htau, ?_, ?_, ?_⟩
      · rw [← h.2, hloop.1, r3.checks, r2.checks, r1.checks]
      · rw [← h.2, hloop.2.1, r3.products, r2.products, r1.products]
      · rw [← h.2, hloop.2.2, r3.layout, r2.layout, r1.layout]
    · intro passed check b s res s' ⟨hchecks, hproducts, hlayout⟩ hres
      obtain ⟨_, s'', hconstrain, hres⟩ := Step.of_result_bind hres
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hres
      have hc := of_constrain hconstrain
      refine ⟨_, hres.1.symm, ?_, ?_, ?_⟩
      · rw [← hres.2, hc.1, hchecks]
        simp
      · rw [← hres.2, hc.2.2.1, hproducts]
      · rw [← hres.2, hc.2.2.2, hlayout]
    · exact ⟨by simp, rfl, rfl⟩

/-- **The forms of an exchange hold of the pads**: each form that the exchange asks to be zero
is zero at the pads. -/
def Exchange.Holds (e : Exchange) (pads : ℕ → Fp) : Prop :=
  ∀ check ∈ e.checks, check.eval pads = 0

/-- **The triple at `start` is right at the pads**: its third pad is the product of the first
two. -/
def TripleAt (pads : ℕ → Fp) (start : ℕ) : Prop :=
  pads (start + 2) = pads start * pads (start + 1)

/-- The triples of the products from `first` up to `last` are right at the pads. -/
def TriplesAt (layout : PallasLayout) (pads : ℕ → Fp) (first last : ℕ) : Prop :=
  ∀ j, first ≤ j → j < last → TripleAt pads (layout.productStart j)

/-- **The set of a sacrifice**, for the pads and the triple at `start`: the one challenge that
lets a wrong triple pass, the quotient of the triple's error by the error of the sacrificed
one. -/
def sacrificeSet (pads : ℕ → Fp) (start : ℕ) : Finset Fp :=
  {(pads (start + 2) - pads start * pads (start + 1))
    / (pads (start + 5) - pads (start + 3) * pads (start + 4))}

/-- **The set of a sacrifice has one element.** -/
theorem card_sacrificeSet (pads : ℕ → Fp) (start : ℕ) : (sacrificeSet pads start).card = 1 :=
  Finset.card_singleton _

/-- **A sacrifice is sound.** Fix the pads. If the three forms of the sacrifice are zero at the
pads, then *either* the triple at `start` is right *or* the challenge is in the sacrifice's
set. -/
theorem tripleAt_or_mem_sacrificeSet {tau d e : Fp} {start : ℕ} {pads : ℕ → Fp}
    (h : ∀ check ∈ sacrificeChecks tau d e start, check.eval pads = 0) :
    TripleAt pads start ∨ tau ∈ sacrificeSet pads start := by
  by_cases htriple : TripleAt pads start
  · exact .inl htriple
  · exact .inr (Finset.mem_singleton.mpr (challenge_of_wrong_triple h htriple).2)

/-- **The sacrifice of `sacrifice` is sound.** The challenge is the one that the state that it
starts in gives. If the forms that the exchange has after it hold of the pads, then *either*
the triple at `start` is right *or* the challenge is in the sacrifice's set, which the pads
fix. -/
theorem tripleAt_or_mem_of_sacrifice {start : ℕ} {e last : Exchange} {u : Unit}
    (h : (sacrifice start).result O e = .ok (u, last)) :
    ∃ (tau : Fp) (after : Exchange), challenge.result O e = .ok (tau, after)
      ∧ ∀ pads, last.Holds pads → TripleAt pads start ∨ tau ∈ sacrificeSet pads start := by
  obtain ⟨tau, d, e', after, htau, hchecks, -, -⟩ := of_sacrifice h
  refine ⟨tau, after, htau, fun pads hholds => tripleAt_or_mem_sacrificeSet (d := d) (e := e') ?_⟩
  intro check hcheck
  refine hholds check ?_
  rw [hchecks]
  exact Array.mem_append_right _ (List.mem_toArray.mpr hcheck)

/-- **What `mul` does.** It takes the next triple. The forms that have to be zero get 2 more,
and 5 with the product's own sacrifice. If the forms hold of the pads and the triple is right,
the product has the value of the product of the two forms. With its own sacrifice, *either* the
triple is right *or* the challenge of the sacrifice is in its set. -/
theorem of_mul {left right : Affine} {e last : Exchange} {product : Affine}
    (h : (mul left right).result O e = .ok (product, last)) :
    last.products = e.products + 1 ∧ last.layout = e.layout
      ∧ (∃ added : Array Affine, last.checks = e.checks ++ added
        ∧ added.size = if e.layout.batched then 2 else 5)
      ∧ (∀ pads, last.Holds pads → TripleAt pads (e.layout.productStart e.products) →
        product.eval pads = left.eval pads * right.eval pads)
      ∧ (e.layout.batched = false → ∃ tau : Fp, ∀ pads, last.Holds pads →
        TripleAt pads (e.layout.productStart e.products)
          ∨ tau ∈ sacrificeSet pads (e.layout.productStart e.products)) := by
  unfold mul at h
  rw [Step.result_bind, Step.result_get] at h
  dsimp only at h
  split at h
  · obtain ⟨_, state, hrefuse, -⟩ := Step.of_result_bind h
    rw [Step.result_refuse] at hrefuse
    exact absurd hrefuse (by simp)
  · obtain ⟨_, s1, hset, h⟩ := Step.of_result_bind h
    rw [result_set, Except.ok.injEq, Prod.mk.injEq] at hset
    obtain ⟨formed, s2, hproduct, h⟩ := Step.of_result_bind h
    obtain ⟨x, y, hformed, hchecks, hproducts, hlayout⟩ := of_maskedProduct hproduct
    rw [← hset.2] at hchecks hproducts hlayout
    dsimp only at h hchecks hproducts hlayout
    have hvalue : ∀ (final : Exchange), (∀ check ∈ s2.checks, check ∈ final.checks) →
        ∀ pads, final.Holds pads → TripleAt pads (e.layout.productStart e.products) →
          formed.eval pads = left.eval pads * right.eval pads := by
      intro final hkept pads hholds htriple
      rw [hformed]
      refine eval_productForm (hholds _ (hkept _ ?_)) (hholds _ (hkept _ ?_)) htriple
      · rw [hchecks]
        simp
      · rw [hchecks]
        simp
    split at h
    · rename_i hbatched
      have hfalse : e.layout.batched = false := by simpa using hbatched
      obtain ⟨_, s3, hsacrifice, h⟩ := Step.of_result_bind h
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨tau, d, e', after, -, hc, hp, hl⟩ := of_sacrifice hsacrifice
      rw [← h.1, ← h.2]
      refine ⟨by rw [hp, hproducts], by rw [hl, hlayout], ?_, ?_, ?_⟩
      · refine ⟨#[operandCheck x (e.layout.productStart e.products) left,
          operandCheck y (e.layout.productStart e.products + 1) right]
            ++ (sacrificeChecks tau d e' (e.layout.productStart e.products)).toArray, ?_, ?_⟩
        · rw [hc, hchecks]
          simp
        · rw [hfalse]
          simp [sacrificeChecks]
      · exact hvalue s3 (fun check hcheck => by rw [hc]; exact Array.mem_append_left _ hcheck)
      · intro _
        refine ⟨tau, fun pads hholds => tripleAt_or_mem_sacrificeSet (d := d) (e := e') ?_⟩
        intro check hcheck
        refine hholds check ?_
        rw [hc]
        exact Array.mem_append_right _ (List.mem_toArray.mpr hcheck)
    · rename_i hbatched
      have htrue : e.layout.batched = true := by simpa using hbatched
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2]
      refine ⟨hproducts, hlayout, ?_, hvalue s2 (fun check hcheck => hcheck), ?_⟩
      · refine ⟨#[operandCheck x (e.layout.productStart e.products) left,
          operandCheck y (e.layout.productStart e.products + 1) right], ?_, ?_⟩
        · rw [hchecks, ← Array.toList_inj]
          simp
        · rw [htrue]
          simp
      · intro hfalse
        rw [htrue] at hfalse
        exact absurd hfalse (by simp)

/-! ## The multiplications of an exchange -/

/-- **What the multiplications between two states of the exchange leave.** The layout is the
same, and the forms that have to be zero get 2 more for each product, and 5 with the products'
own sacrifices. With the sacrifices there is a challenge for each product, and for pads that
the later forms hold of, *either* the product's triple is right *or* its challenge is in the
set of its sacrifice. -/
structure Multiplied (e s : Exchange) : Prop where
  /-- The layout is the same. -/
  layout : s.layout = e.layout
  /-- No product is taken away. -/
  products : e.products ≤ s.products
  /-- The forms that have to be zero get 2 more for each product, and 5 with the products' own
  sacrifices. -/
  checks : ∃ added : Array Affine, s.checks = e.checks ++ added
    ∧ added.size = (if e.layout.batched then 2 else 5) * (s.products - e.products)
  /-- With the products' own sacrifices there is a challenge for each product: for pads that the
  later forms hold of, the product's triple is right or its challenge is in the set of its
  sacrifice. -/
  sacrificed : e.layout.batched = false → ∃ taus : List Fp,
    taus.length = s.products - e.products ∧ ∀ pads, s.Holds pads →
      ∀ (j : ℕ) (hj : j < taus.length), TripleAt pads (e.layout.productStart (e.products + j))
        ∨ taus[j] ∈ sacrificeSet pads (e.layout.productStart (e.products + j))

/-- Forms that hold of the pads after the multiplications held of them before. -/
theorem Multiplied.holds {e s : Exchange} (h : Multiplied e s) {pads : ℕ → Fp}
    (hs : s.Holds pads) : e.Holds pads := by
  obtain ⟨added, hchecks, -⟩ := h.checks
  intro check hcheck
  refine hs check ?_
  rw [hchecks]
  exact Array.mem_append_left _ hcheck

/-- A step that only reads multiplies nothing: no product, no form and no challenge is added. -/
theorem Multiplied.of_reads {e s : Exchange} (h : Reads e s) : Multiplied e s where
  layout := h.layout
  products := h.products.ge
  checks := ⟨#[], by rw [h.checks, Array.append_empty], by rw [h.products]; simp⟩
  sacrificed := fun _ => ⟨[], by rw [h.products]; simp, fun _ _ j hj => absurd hj (by simp)⟩

/-- Between an exchange and itself nothing is multiplied. -/
theorem Multiplied.refl (e : Exchange) : Multiplied e e := .of_reads (.refl e)

/-- The multiplications of two parts of the exchange, one after the other, are those of the whole:
the added forms and the sacrifices' challenges are put end to end. -/
theorem Multiplied.trans {a b c : Exchange} (hab : Multiplied a b) (hbc : Multiplied b c) :
    Multiplied a c where
  layout := hbc.layout.trans hab.layout
  products := hab.products.trans hbc.products
  checks := by
    obtain ⟨first, hfirst, hsize⟩ := hab.checks
    obtain ⟨second, hsecond, hsize'⟩ := hbc.checks
    refine ⟨first ++ second, by rw [hsecond, hfirst, Array.append_assoc], ?_⟩
    rw [Array.size_append, hsize, hsize', hab.layout, ← Nat.mul_add]
    congr 1
    have := hab.products
    have := hbc.products
    omega
  sacrificed := by
    intro hbatched
    obtain ⟨first, hfirst, hsound⟩ := hab.sacrificed hbatched
    obtain ⟨second, hsecond, hsound'⟩ := hbc.sacrificed (by rw [hab.layout]; exact hbatched)
    have hle := hab.products
    have hle' := hbc.products
    refine ⟨first ++ second, by rw [List.length_append, hfirst, hsecond]; omega, ?_⟩
    intro pads hholds j hj
    by_cases hlt : j < first.length
    · rw [List.getElem_append_left hlt]
      exact hsound pads (hbc.holds hholds) j hlt
    · rw [List.length_append] at hj
      rw [List.getElem_append_right (by omega)]
      have hthis := hsound' pads hholds (j - first.length) (by omega)
      have hindex : b.products + (j - first.length) = a.products + j := by omega
      rw [hab.layout, hindex] at hthis
      exact hthis

/-- A multiplication, as what the multiplications leave. -/
theorem Multiplied.of_mul {left right : Affine} {e last : Exchange} {product : Affine}
    (h : (mul left right).result O e = .ok (product, last)) : Multiplied e last := by
  obtain ⟨hproducts, hlayout, ⟨added, hchecks, hsize⟩, -, hsacrificed⟩ := Pallas.of_mul h
  refine ⟨hlayout, by omega, ⟨added, hchecks, by rw [hsize, hproducts]; simp⟩, ?_⟩
  intro hbatched
  obtain ⟨tau, hsound⟩ := hsacrificed hbatched
  refine ⟨[tau], by rw [hproducts]; simp, ?_⟩
  intro pads hholds j hj
  have hzero : j = 0 := by simpa using hj
  subst hzero
  exact hsound pads hholds

/-- Triples that are right over a range are right over a part of it. -/
theorem TriplesAt.mono {layout : PallasLayout} {pads : ℕ → Fp} {first last first' last' : ℕ}
    (h : TriplesAt layout pads first last) (hfirst : first ≤ first') (hlast : last' ≤ last) :
    TriplesAt layout pads first' last' :=
  fun j hj hj' => h j (hfirst.trans hj) (lt_of_lt_of_le hj' hlast)

/-! ## What `gateRounds` computes -/

/-- The start of a fold by `max` is at most its result. -/
theorem le_foldl_max (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b l ih => exact (le_max_left a b).trans (ih _)

/-- The degree of the gate sumcheck is at least 2. -/
theorem two_le_gateDegree (r : Relation) : 2 ≤ r.gateDegree := by
  unfold Relation.gateDegree
  dsimp only
  split
  · exact le_foldl_max _ _
  · exact (le_foldl_max _ _).trans (le_max_left _ _)

/-- **The terminal products of the gate sumcheck**: the loop of `gateRounds` after its rounds.
For each degree of `r.gateDegrees` the prover sends the values of a group of forms, masked, and
their product is taken with triples; the terminal products are added up. -/
def terminalProducts (r : Relation) : Step (Array Affine × Affine) :=
  forIn r.gateDegrees ((#[] : Array Affine), Affine.public 0) fun degree found =>
    message >>= fun product =>
      (forIn (List.range' 1 (degree - 1)) (found.1.push product, product) fun _ inner =>
          message >>= fun factor =>
            mul inner.2 factor >>= fun multiplied =>
              Pure.pure (ForInStep.yield (inner.1.push factor, multiplied)))
        >>= fun inner => Pure.pure (ForInStep.yield (inner.1, found.2.addScaled inner.2 1))

/-- **What the terminal products do.** The factors come in groups, one for each terminal
product, and a group of a degree has that many factors, and one if the degree is zero. If the
forms hold of the pads and the triples of the products are right, the sum of the terminal
products is the sum of the products of the groups' values. -/
theorem of_terminalProducts {r : Relation} {e last : Exchange} {found : Array Affine}
    {terminal : Affine} (h : (terminalProducts r).result O e = .ok ((found, terminal), last)) :
    Multiplied e last ∧ ∃ groups : List (List Affine), found.toList = groups.flatten
      ∧ groups.map List.length = r.gateDegrees.map (fun degree => 1 + (degree - 1))
      ∧ ∀ pads, last.Holds pads → TriplesAt e.layout pads e.products last.products →
        terminal.eval pads = (groups.map fun group => (group.map (·.eval pads)).prod).sum := by
  unfold terminalProducts at h
  have hproducts := result_forIn
    (P := fun passed (b : Array Affine × Affine) (s : Exchange) => Multiplied e s
      ∧ ∃ groups : List (List Affine), b.1.toList = groups.flatten
        ∧ groups.map List.length = passed.map (fun degree => 1 + (degree - 1))
        ∧ ∀ pads, s.Holds pads → TriplesAt e.layout pads e.products s.products →
          b.2.eval pads = (groups.map fun group => (group.map (·.eval pads)).prod).sum)
    _ _ ?_ ?_ h
  · obtain ⟨hmult, groups, hflat, hlengths, hvalue⟩ := hproducts
    exact ⟨hmult, groups, hflat, hlengths, hvalue⟩
  · intro passed degree b s res s' ⟨hmult, groups, hflat, hlengths, hvalue⟩ hres
    obtain ⟨first, g0, hfirst, hres⟩ := Step.of_result_bind hres
    obtain ⟨inner, s3, hinner, hres⟩ := Step.of_result_bind hres
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hres
    have hreads' := reads_of_message hfirst
    have hgroup := result_forIn
      (P := fun passed (c : Array Affine × Affine) (state : Exchange) => Multiplied g0 state
        ∧ ∃ rest : List Affine, rest.length = passed.length
          ∧ c.1.toList = b.1.toList ++ first :: rest
          ∧ ∀ pads, state.Holds pads →
            TriplesAt g0.layout pads g0.products state.products →
              c.2.eval pads = ((first :: rest).map (·.eval pads)).prod) _ _ ?_ ?_ hinner
    · obtain ⟨hmult', rest, hrest, hlist, hproduct⟩ := hgroup
      rw [List.length_range'] at hrest
      have hstep : Multiplied s s3 := (Multiplied.of_reads hreads').trans hmult'
      refine ⟨_, hres.1.symm, ?_, groups ++ [first :: rest], ?_, ?_, ?_⟩
      · rw [← hres.2]
        exact hmult.trans hstep
      · dsimp only
        rw [hlist, hflat]
        simp
      · rw [List.map_append, List.map_append, hlengths, List.map_singleton,
          List.map_singleton, List.length_cons, hrest, Nat.add_comm]
      · intro pads hholds htriples
        dsimp only
        rw [← hres.2] at hholds htriples
        rw [Affine.eval_addScaled,
          hvalue pads (hstep.holds hholds) (htriples.mono le_rfl hstep.products),
          hproduct pads hholds (by
            rw [hreads'.layout, hmult.layout, hreads'.products]
            exact htriples.mono hmult.products le_rfl)]
        simp
    · intro passed' a c state res state' ⟨hm, rest, hrest, hlist, hproduct⟩ hres
      obtain ⟨factor, t1, hfactor, hres⟩ := Step.of_result_bind hres
      obtain ⟨multiplied, t2, hmul, hres⟩ := Step.of_result_bind hres
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hres
      have hr := reads_of_message hfactor
      obtain ⟨hcount, -, -, hvalue', -⟩ := of_mul hmul
      have hm1 : Multiplied state t1 := .of_reads hr
      have hm2 : Multiplied t1 t2 := .of_mul hmul
      refine ⟨_, hres.1.symm, ?_, rest ++ [factor], ?_, ?_, ?_⟩
      · rw [← hres.2]
        exact (hm.trans hm1).trans hm2
      · rw [List.length_append, List.length_append, hrest]
        rfl
      · dsimp only
        rw [Array.toList_push, hlist]
        simp
      · intro pads hholds htriples
        dsimp only
        rw [← hres.2] at hholds htriples
        have hbefore := hproduct pads ((hm1.trans hm2).holds hholds)
          (htriples.mono le_rfl (hm1.trans hm2).products)
        have htriple : TripleAt pads (t1.layout.productStart t1.products) := by
          rw [hr.layout, hm.layout]
          exact htriples _ (by rw [hr.products]; exact hm.products) (by omega)
        rw [hvalue' pads hholds htriple, hbefore]
        simp [mul_assoc]
    · exact ⟨.refl g0, [], rfl, by simp, fun pads _ _ => by simp⟩
  · exact ⟨.refl e, [], rfl, rfl, fun pads _ _ => by simp [Affine.eval_public]⟩

end Pallas

/-! ## The parts of the gate sumcheck -/

namespace Composition

open CompPoly CompElliptic.Fields.Pasta
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Pallas (Exchange Affine)

/-- **The masked coefficients of a round of the gate sumcheck**: as many messages as the
degree of the sumcheck. -/
def gateMessages (r : Relation) : Pallas.Step (Array Affine) :=
  forIn (List.range' 0 r.gateDegree) (#[] : Array Affine) fun _ found =>
    Pallas.message >>= fun sent => Pure.pure (ForInStep.yield (found.push sent))

/-- **A round of the gate sumcheck**, as a turn of the loop of `Pallas.gateRounds`, from the
claim before it and the challenges of the rounds before: it reads the round's masked
coefficients, samples the challenge behind its proof of work, and leaves the claim after the
round and the challenges with its own. -/
def gateRound (r : Relation) (state : Affine × Array Fp) :
    Pallas.Step (ForInStep (Affine × Array Fp)) :=
  gateMessages r >>= fun masked =>
    Pallas.grind >>= fun raw =>
      let coordinate := r.gateCoordinate raw
      (forIn (List.drop 1 masked.toList)
          ((state.1.scale coordinate).addScaled (masked[0]?.getD (Affine.public 0))
            (1 - 2 * coordinate), coordinate * coordinate)
          fun coefficient s =>
            (Pure.pure (ForInStep.yield
              (s.1.addScaled coefficient (s.2 - coordinate), s.2 * coordinate))
              : Pallas.Step (ForInStep (Affine × Fp))))
        >>= fun folded => Pure.pure (ForInStep.yield (folded.1, state.2.push coordinate))

/-- **The first `i` rounds of the gate sumcheck**, from the claim `claim`. The result is the
claim after them and their challenges. -/
def gateRoundsBefore (r : Relation) (claim : Affine) (i : ℕ) :
    Pallas.Step (Affine × Array Fp) :=
  forIn (List.range' 0 i) (claim, (#[] : Array Fp)) fun _ state => gateRound r state

/-- **The terminal products of the gate sumcheck**, after its rounds: the prover sends the
values of the forms at the point, masked, the products of each group's forms are taken with
triples, and their sum has to be the claim after the rounds. -/
def gateProducts (r : Relation) (state : Affine × Array Fp) :
    Pallas.Step (List Fp × Array Affine) :=
  Pallas.terminalProducts r >>= fun found =>
    Pallas.constrain (found.2.addScaled state.1 (-1)) >>= fun _ =>
      Pure.pure (state.2.toList, found.1)

/-- **The gate sumcheck is its rounds and then its terminal products.** -/
theorem gateRounds_eq (r : Relation) (claim : Affine) :
    Pallas.gateRounds r claim = gateRoundsBefore r claim r.gateRounds >>= gateProducts r := by
  unfold Pallas.gateRounds gateRoundsBefore gateProducts Pallas.terminalProducts gateRound
    gateMessages
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]

section Rounds

variable {O : blake3.Tables} {r : Relation}

/-- The masked coefficients of a round are as many as the degree, and reading them leaves the
products, the layout and the forms. -/
theorem of_gateMessages {e last : Exchange} {masked : Array Affine}
    (h : (gateMessages r).result O e = .ok (masked, last)) :
    Pallas.Reads e last ∧ masked.size = r.gateDegree := by
  unfold gateMessages at h
  have hcount := Pallas.result_forIn
    (P := fun passed (masked : Array Affine) (state : Exchange) => Pallas.Reads e state
      ∧ masked.size = passed.length) _ _ ?_ ?_ h
  · rw [List.length_range'] at hcount
    exact hcount
  · intro passed a found state res last ⟨hr, hfound⟩ hres
    obtain ⟨sent, state', hmessage, hres⟩ := Step.of_result_bind hres
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hres
    exact ⟨_, hres.1.symm, by rw [← hres.2]; exact hr.trans (Pallas.reads_of_message hmessage),
      by rw [Array.size_push, hfound, List.length_append]; rfl⟩
  · exact ⟨.refl e, rfl⟩

/-- **What a round of the gate sumcheck does**: it reads its masked coefficients, samples its
challenge behind a proof of work, and leaves the claim after the round
(`Pallas.roundClaim`) and the challenges with its own. -/
theorem of_gateRound {e last : Exchange} {state : Affine × Array Fp}
    {res : ForInStep (Affine × Array Fp)}
    (h : (gateRound r state).result O e = .ok (res, last)) :
    ∃ (masked : Array Affine) (mid : Exchange) (x : Fp),
      (gateMessages r).result O e = .ok (masked, mid)
        ∧ Pallas.grind.result O mid = .ok (x, last)
        ∧ res = .yield (Pallas.roundClaim state.1 masked (r.gateCoordinate x), state.2.push (r.gateCoordinate x)) := by
  unfold gateRound at h
  obtain ⟨masked, s1, hmessages, h⟩ := Step.of_result_bind h
  obtain ⟨x, s2, hgrind, h⟩ := Step.of_result_bind h
  obtain ⟨folded, s3, hfold, h⟩ := Step.of_result_bind h
  rw [Pallas.result_forIn_pure, Except.ok.injEq, Prod.mk.injEq] at hfold
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  refine ⟨masked, s1, x, hmessages, ?_, ?_⟩
  · rw [← h.2, ← hfold.2]
    exact hgrind
  · rw [← h.1, ← hfold.1]
    rfl

/-- The first `n` rounds of the gate sumcheck sample `n` challenges, and leave the products,
the layout and the forms. -/
theorem of_gateRoundsBefore {claim : Affine} {n : ℕ} {e last : Exchange}
    {found : Affine × Array Fp}
    (h : (gateRoundsBefore r claim n).result O e = .ok (found, last)) :
    found.2.size = n ∧ Pallas.Reads e last := by
  unfold gateRoundsBefore at h
  have hloop := Pallas.result_forIn
    (P := fun passed (b : Affine × Array Fp) (s : Exchange) => b.2.size = passed.length
      ∧ Pallas.Reads e s) _ _ ?_ ?_ h
  · rw [List.length_range'] at hloop
    exact hloop
  · intro passed a b s res s' ⟨hsize, hreads⟩ hres
    obtain ⟨masked, mid, x, hmessages, hgrind, rfl⟩ := of_gateRound hres
    exact ⟨_, rfl, by rw [Array.size_push, hsize, List.length_append]; rfl,
      (hreads.trans (of_gateMessages hmessages).1).trans (Pallas.reads_of_grind hgrind)⟩
  · exact ⟨rfl, .refl e⟩

end Rounds

/-- **What the terminal products of the gate sumcheck do**, for the claim after the rounds
(`Pallas.of_terminalProducts`). The point is the challenges of the rounds. The
factors come in groups, one for each terminal product. The last form that is added to those
that have to be zero is the sum of the terminal products less the claim after the rounds. If
the forms before that one hold of the pads and the triples of the products are right, the sum
of the terminal products is the sum of the products of the groups' values. -/
theorem of_gateProducts {O : blake3.Tables} {r : Relation} {state : Affine × Array Fp}
    {e last : Exchange} {point : List Fp} {factors : Array Affine}
    (h : (gateProducts r state).result O e = .ok ((point, factors), last)) :
    ∃ (terminal : Affine) (groups : List (List Affine)) (before : Exchange),
      point = state.2.toList
        ∧ factors.toList = groups.flatten
        ∧ groups.map List.length = r.gateDegrees.map (fun degree => 1 + (degree - 1))
        ∧ Pallas.Multiplied e before
        ∧ last.checks = before.checks.push (terminal.addScaled state.1 (-1))
        ∧ last.products = before.products ∧ last.layout = before.layout
        ∧ ∀ pads, before.Holds pads →
          Pallas.TriplesAt e.layout pads e.products before.products →
            terminal.eval pads
              = (groups.map fun group => (group.map (·.eval pads)).prod).sum := by
  unfold gateProducts at h
  obtain ⟨⟨found, terminal⟩, before, hterminal, h⟩ := Step.of_result_bind h
  obtain ⟨u, state', hconstrain, h⟩ := Step.of_result_bind h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨hpoint, hfactors⟩, hlast⟩ := h
  have hc := Pallas.of_constrain hconstrain
  rw [hlast] at hc
  dsimp only at hc hpoint hfactors
  obtain ⟨hmult, groups, hflat, hlengths, hvalue⟩ := Pallas.of_terminalProducts hterminal
  exact ⟨terminal, groups, before, hpoint.symm, by rw [← hfactors, hflat], hlengths, hmult,
    hc.1, hc.2.2.1, hc.2.2.2, hvalue⟩

end Composition

namespace Pallas

open CompPoly CompElliptic.Fields.Pasta
open PQZcash.Polynomial
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

local notation "Fp" => PallasBaseField

variable {O : blake3.Tables}

/-- **The forms that `gateRounds` adds**: 2 for each product, and 5 with the products' own
sacrifices, and one more for the sum of the terminal products. -/
theorem size_checks_of_gateRounds {r : Relation} {claim : Affine} {e last : Exchange}
    {point : List Fp} {factors : Array Affine}
    (h : (gateRounds r claim).result O e = .ok ((point, factors), last)) :
    last.layout = e.layout ∧ e.products ≤ last.products
      ∧ last.checks.size = e.checks.size
        + (if e.layout.batched then 2 else 5) * (last.products - e.products) + 1 := by
  rw [Composition.gateRounds_eq] at h
  obtain ⟨found, middle, hbefore, hproducts⟩ := Step.of_result_bind h
  obtain ⟨-, hreads⟩ := Composition.of_gateRoundsBefore hbefore
  obtain ⟨terminal, groups, before, -, -, -, hmult, hchecks, hproducts, hlayout, -⟩ :=
    Composition.of_gateProducts hproducts
  obtain ⟨added, hadded, hsize⟩ := (Multiplied.of_reads hreads |>.trans hmult).checks
  refine ⟨hlayout.trans (Multiplied.of_reads hreads |>.trans hmult).layout,
    hproducts ▸ (Multiplied.of_reads hreads |>.trans hmult).products, ?_⟩
  rw [hchecks, Array.size_push, hadded, Array.size_append, hsize, hproducts]

/-! ## The batch of the forms -/

/-- The polynomial with the given coefficients, from the constant one up. -/
noncomputable def ofCoefficients : List Fp → Polynomial Fp
  | [] => 0
  | c :: coefficients => Polynomial.C c + Polynomial.X * ofCoefficients coefficients

/-- A polynomial with one more coefficient than a list has entries has degree at most the list's
length. -/
theorem natDegree_ofCoefficients_le (c : Fp) (coefficients : List Fp) :
    (ofCoefficients (c :: coefficients)).natDegree ≤ coefficients.length := by
  induction coefficients generalizing c with
  | nil => simp [ofCoefficients]
  | cons c' coefficients ih =>
    rw [ofCoefficients]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine Polynomial.natDegree_mul_le.trans ?_
    refine (Nat.add_le_add Polynomial.natDegree_X_le (ih c')).trans ?_
    rw [List.length_cons, Nat.add_comm]

/-- A polynomial that is zero has its coefficients zero. -/
theorem eq_zero_of_ofCoefficients_eq_zero {coefficients : List Fp}
    (h : ofCoefficients coefficients = 0) : ∀ c ∈ coefficients, c = 0 := by
  induction coefficients with
  | nil => simp
  | cons c coefficients ih =>
    rw [ofCoefficients] at h
    have hconstant : c = 0 := by
      have := congrArg (fun p => p.coeff 0) h
      simpa using this
    rw [hconstant, map_zero, zero_add] at h
    have hrest := (mul_eq_zero.mp h).resolve_left Polynomial.X_ne_zero
    intro c' hc'
    rcases List.mem_cons.mp hc' with rfl | hmem
    · exact hconstant
    · exact ih hrest c' hmem

/-- The value at the pads of a batch, from any power on. -/
theorem eval_batchFrom_eq (value : Affine) (power eta : Fp) (checks : List Affine)
    (pads : ℕ → Fp) :
    (batchFrom value power eta checks).eval pads
      = value.eval pads + power * (ofCoefficients (checks.map (·.eval pads))).eval eta := by
  induction checks generalizing value power with
  | nil => simp [batchFrom, ofCoefficients]
  | cons check checks ih =>
    rw [batchFrom, ih, Affine.eval_addScaled, List.map_cons, ofCoefficients]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring

/-- **The polynomial of a batch**, for the pads, the value that the batch should have, the form
that the forms are added to and the forms: its value at the challenge is what the batch is off
by. -/
noncomputable def batchPolynomial (pads : ℕ → Fp) (target : Fp) (value : Affine)
    (checks : List Affine) : Polynomial Fp :=
  ofCoefficients ((value.eval pads - target) :: checks.map (·.eval pads))

/-- **The set of the batch of the forms**: the roots of the batch's polynomial, when it is not
zero. -/
noncomputable def batchSet (pads : ℕ → Fp) (target : Fp) (value : Affine)
    (checks : List Affine) : Finset Fp :=
  agreeSet (batchPolynomial pads target value checks) 0

/-- **The set of the batch has at most as many elements as there are forms.** -/
theorem card_batchSet_le (pads : ℕ → Fp) (target : Fp) (value : Affine)
    (checks : List Affine) : (batchSet pads target value checks).card ≤ checks.length := by
  refine card_agreeSet_le ?_ (by simp)
  refine (natDegree_ofCoefficients_le _ _).trans ?_
  rw [List.length_map]

/-- **The batch of the forms is sound.** Fix the pads and the value that the batch should have.
If the batch has that value at the pads, then *either* the form that the forms were added to
has it and every form is zero at the pads, *or* the challenge is in the batch's set. -/
theorem eq_and_zero_or_mem_batchSet {value : Affine} {eta : Fp} {checks : List Affine}
    {pads : ℕ → Fp} {target : Fp} (h : (batchFrom value eta eta checks).eval pads = target) :
    (value.eval pads = target ∧ ∀ check ∈ checks, check.eval pads = 0)
      ∨ eta ∈ batchSet pads target value checks := by
  rw [eval_batchFrom_eq] at h
  by_cases hzero : batchPolynomial pads target value checks = 0
  · left
    have hall := eq_zero_of_ofCoefficients_eq_zero hzero
    refine ⟨sub_eq_zero.mp (hall _ (List.mem_cons_self ..)), fun check hcheck => ?_⟩
    exact hall _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hcheck))
  · right
    refine mem_agreeSet.mpr ⟨hzero, ?_⟩
    rw [batchPolynomial, ofCoefficients]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_zero]
    linear_combination h

/-- **The batch of the forms of `batchChecks` is sound.** The challenge is the one that the
state that it starts in gives, behind its proof of work. Fix the pads and the value that the
claim should have at them. If the claim has it, then *either* the form that the exchange ended
with has it and the forms of the exchange hold of the pads, *or* the challenge is in the batch's
set, which the pads, the value, the form and the forms of the exchange fix. -/
theorem of_batchChecks {value : Affine} {words : ℕ} {e last : Exchange} {claim : Claim}
    (h : (batchChecks value words).result O e = .ok (claim, last)) :
    ∃ eta : Fp, grind.result O e = .ok (eta, last)
      ∧ (batchFrom value eta eta e.checks.toList).claim? words = some claim
      ∧ ∀ (pads : ℕ → Fp) (target : Fp), claim.eval pads = target →
        (value.eval pads = target ∧ e.Holds pads)
          ∨ eta ∈ batchSet pads target value e.checks.toList := by
  obtain ⟨eta, state, hgrind, h⟩ := Step.of_result_bind h
  rw [Step.result_bind, Step.result_get] at h
  dsimp only at h
  split at h
  · rename_i found hfound
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hreads := reads_of_grind hgrind
    rw [hreads.checks] at hfound
    refine ⟨eta, hgrind, hfound, fun pads target hclaim => ?_⟩
    rw [Affine.eval_claim? hfound] at hclaim
    rcases eq_and_zero_or_mem_batchSet hclaim with ⟨hvalue, hzero⟩ | hmem
    · exact .inl ⟨hvalue, fun check hcheck => hzero check (Array.mem_toList_iff.mpr hcheck)⟩
    · exact .inr hmem
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)

/-- **The batch of the forms of `finish` is sound.** When `finish` does not refuse, every
message and every product has been read, and the batch starts in the state after the check of
the products in one batch, or in the state that `finish` starts in without that check. -/
theorem of_finish {value : Affine} {e last : Exchange} {claim : Claim}
    (h : (finish value).result O e = .ok (claim, last)) :
    e.messages = e.layout.messages ∧ e.products = e.layout.products
      ∧ ∃ (checked : Exchange) (eta : Fp),
        (e.layout.batched = true → ∃ u, checkBatchedProducts.result O e = .ok (u, checked))
        ∧ (e.layout.batched = false → checked = e)
        ∧ grind.result O checked = .ok (eta, last)
        ∧ ∀ (pads : ℕ → Fp) (target : Fp), claim.eval pads = target →
          (value.eval pads = target ∧ checked.Holds pads)
            ∨ eta ∈ batchSet pads target value checked.checks.toList := by
  unfold finish at h
  rw [Step.result_bind, Step.result_get] at h
  dsimp only at h
  split at h
  · rw [Step.result_bind, Step.result_refuse] at h
    exact absurd h (by simp)
  · rename_i hread
    have hcounts : e.messages = e.layout.messages ∧ e.products = e.layout.products := by
      constructor <;> by_contra hne <;> exact hread (by simp [hne])
    refine ⟨hcounts.1, hcounts.2, ?_⟩
    split at h
    · rename_i hbatched
      obtain ⟨u, checked, hchecked, h⟩ := Step.of_result_bind h
      obtain ⟨eta, hgrind, -, hsound⟩ := of_batchChecks h
      exact ⟨checked, eta, fun _ => ⟨u, hchecked⟩,
        fun hfalse => absurd hbatched (by rw [hfalse]; simp), hgrind, hsound⟩
    · rename_i hbatched
      obtain ⟨eta, hgrind, -, hsound⟩ := of_batchChecks h
      exact ⟨e, eta, fun htrue => absurd htrue hbatched, fun _ => rfl, hgrind, hsound⟩

end PQZcash.Hinoki.Pallas
