module

public import PQZcash.Hinoki.Complete.PallasProver

@[expose] public section

/-!
# Completeness of the gate sumcheck of the masked Pallas reduction

The gate sumcheck (`Pallas.gateRounds`) is the middle of the third stage. From a claim about the
sum of the gate products over the cube, each round reads the masked coefficients of its
polynomial and a challenge behind a proof of work. Then the prover sends the values of the
products' forms at the point, masked, the products of each group are taken with triples, and
their sum has to be the claim.

The honest prover (`honestGateRounds`) follows a sumcheck `S` whose claims are the sums that the
verifier's claim stands for: in each round it sends the coefficients of the honest polynomial
(`roundCoefficient`), masked by the pads of its messages, and at the end the values of the
forms at the point.

## What is proved

* `eval_sentPolynomial_honest`: the polynomial that the verifier rebuilds from the claim and the
  honest coefficients is the honest polynomial.
* `Mirror.gateRounds`: the verifier's rounds follow the prover's.
* `Outcome.gateRounds`: from a claim that has, at the pads, the value of the sumcheck's first
  claim, the prover's rounds either stop where an honest prover can be stopped (`Stuck`), or
  accept and leave a point, the forms whose values at the pads are the values at the point, and
  forms that are all zero at the pads and name the stage's pads only (`Good`). It needs the
  values to be those that the sumcheck ends with (`groupProducts`), the layout to have the
  messages and the products that the relation asks for, and the triples to be right.
* `gateRounds_complete`: the two together, for the verifier's `gateRounds`.

## What is not proved here

Which sumcheck and which values the stage has: `PallasStage.lean` takes the gate's tables
(`Pallas.tablesSumcheck`, `Pallas.tableValues`).
-/

namespace PQZcash.Hinoki.Complete

open CompPoly CompPoly.Bytes CompElliptic.Fields.Pasta
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Pallas

local notation "Fp" => PallasBaseField

/-! ## The honest coefficients of a round -/

/-- **The coefficient that the `k`-th message of a round carries**, for the round's polynomial
`p`: the constant one first, then those of the powers from 2 on. The verifier gets the linear
one from the claim. -/
def roundCoefficient (p : Polynomial Fp) (k : ℕ) : Fp :=
  if k = 0 then p.coeff 0 else p.coeff (k + 1)

/-- The higher terms that the verifier builds from the coefficients of the powers from
`a + 1` on, at a point. -/
theorem eval_higherTerms_coeff (p : Polynomial Fp) (x : Fp) (a n : ℕ) :
    (higherTerms ((List.range' a n).map fun i => p.coeff (i + 1)) (a + 1)).eval x
      = ∑ i ∈ Finset.range n, p.coeff (a + i + 1) * (x ^ (a + i + 1) - x) := by
  induction n generalizing a with
  | zero => simp [higherTerms]
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, higherTerms, Polynomial.eval_add, ih (a + 1),
      Finset.sum_range_succ']
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Nat.add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show a + 1 + i + 1 = a + (i + 1) + 1 by ring]

/-- **The verifier rebuilds the honest polynomial.** For a polynomial of degree at most `d`,
the claim that its values at 0 and 1 add up to, and its honest coefficients, the polynomial
that a round of the gate sumcheck sent has its value everywhere. -/
theorem eval_sentPolynomial_honest (p : Polynomial Fp) {d : ℕ} (hd : 1 ≤ d)
    (hp : p.natDegree ≤ d) (x : Fp) :
    (sentPolynomial (p.eval 0 + p.eval 1) ((List.range' 0 d).map (roundCoefficient p))).eval x
      = p.eval x := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hcoeffs : (List.range' 0 (m + 1)).map (roundCoefficient p)
      = p.coeff 0 :: (List.range' 1 m).map fun i => p.coeff (i + 1) := by
    rw [List.range'_succ, List.map_cons]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have : i ≠ 0 := by
      rw [List.mem_range'_1] at hi
      omega
    simp [roundCoefficient, this]
  have hlt : p.natDegree < m + 2 := by omega
  have hsum : ∀ y : Fp, p.eval y = ∑ i ∈ Finset.range (m + 2), p.coeff i * y ^ i := fun y =>
    Polynomial.eval_eq_sum_range' hlt y
  rw [hcoeffs, sentPolynomial, List.headD_cons, List.drop_one, List.tail_cons]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_one]
  rw [show (2 : ℕ) = 1 + 1 from rfl, eval_higherTerms_coeff, hsum x, hsum 0, hsum 1]
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, zero_pow (Nat.succ_ne_zero _), mul_zero,
    Finset.sum_const_zero, zero_add, pow_one, add_zero]
  have hrw : ∀ i : ℕ, 1 + i + 1 = i + 1 + 1 := fun i => by ring
  simp only [hrw, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring


/-- The claim after a round names the pads of the claim before it and of the masked
coefficients only. -/
theorem padsBelow_roundClaim {claim : Affine} {masked : Array Affine} {n : ℕ} (x : Fp)
    (hc : PadsBelow claim n) (hm : ∀ m ∈ masked.toList, PadsBelow m n) :
    PadsBelow (roundClaim claim masked x) n := by
  have hfirst : PadsBelow (masked[0]?.getD (Affine.public 0)) n := by
    cases hget : masked[0]? with
    | none => exact padsBelow_public _ _
    | some m =>
      exact hm m (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hget))
  have hfold : ∀ (l : List Affine), (∀ m ∈ l, PadsBelow m n) → ∀ init : Affine × Fp,
      PadsBelow init.1 n →
      PadsBelow (l.foldl (fun s coefficient => (s.1.addScaled coefficient (s.2 - x), s.2 * x))
        init).1 n := by
    intro l
    induction l with
    | nil => intro _ init h; exact h
    | cons m l ih =>
      intro hl init h
      exact ih (fun m' hm' => hl m' (List.mem_cons_of_mem _ hm')) _
        (h.addScaled (hl m (List.mem_cons_self ..)) _)
  exact hfold _ (fun m hmem => hm m (List.mem_of_mem_drop hmem)) _
    ((hc.scale x).addScaled hfirst _)

/-! ## The prover's rounds -/

/-- **The honest prover of the gate sumcheck**, for the round polynomials `poly` (of the
challenges so far) and the values `values` of the forms at the point. It follows
`Pallas.gateRounds`: each round sends the honest coefficients, masked, and passes the proof of
work; then it sends each form's value, masked, and multiplies the forms of each group with
triples. -/
noncomputable def honestGateRounds (O : blake3.Tables) (r : Relation) (pads : ℕ → Fp)
    (poly : List Fp → Polynomial Fp) (values : List Fp → List Fp) (claim : Affine) :
    Pallas.Step (List Fp × Array Affine) := do
  let mut claim := claim
  let mut point := #[]
  for _ in [0:r.gateRounds] do
    let mut masked := #[]
    for k in [0:r.gateDegree] do
      masked := masked.push (← honestMessage pads (roundCoefficient (poly point.toList) k))
    let coordinate := r.gateCoordinate (← honestGrind O)
    claim := (claim.scale coordinate).addScaled (masked[0]?.getD (Affine.public 0))
      (1 - 2 * coordinate)
    let mut power := coordinate * coordinate
    for coefficient in masked.toList.drop 1 do
      claim := claim.addScaled coefficient (power - coordinate)
      power := power * coordinate
    point := point.push coordinate
  let mut factors := #[]
  let mut terminal := Affine.public 0
  for degree in r.gateDegrees do
    let mut product ← honestMessage pads ((values point.toList).getD factors.size 0)
    factors := factors.push product
    for _ in [1:degree] do
      let factor ← honestMessage pads ((values point.toList).getD factors.size 0)
      product ← honestMul pads product factor
      factors := factors.push factor
    terminal := terminal.addScaled product 1
  Pallas.constrain (terminal.addScaled claim (-1))
  return (point.toList, factors)

/-- The verifier's gate sumcheck follows the prover's. -/
theorem Mirror.gateRounds (O : blake3.Tables) (r : Relation) (pads : ℕ → Fp)
    (poly : List Fp → Polynomial Fp) (values : List Fp → List Fp) (claim : Affine) :
    Mirror O (honestGateRounds O r pads poly values claim) (Pallas.gateRounds r claim) := by
  unfold honestGateRounds Pallas.gateRounds
  refine Mirror.bind (Mirror.forIn_range _ (fun _ b => ?_) _) fun b => ?_
  · try dsimp only
    refine Mirror.bind (Mirror.forIn_range _ (fun _ _ => Mirror.bind (Mirror.message O pads _)
      fun _ => Mirror.pure O _) _) fun masked => ?_
    refine Mirror.bind (Mirror.grind O) fun x => ?_
    exact Mirror.bind (Mirror.forIn _ (fun _ _ => Mirror.pure O _) _) fun _ => Mirror.pure O _
  · try dsimp only
    refine Mirror.bind (Mirror.forIn _ (fun degree s => ?_) _) fun s => ?_
    · refine Mirror.bind (Mirror.message O pads _) fun product => ?_
      refine Mirror.bind (Mirror.forIn_range _ (fun _ c => ?_) _) fun c => Mirror.pure O _
      exact Mirror.bind (Mirror.message O pads _) fun factor =>
        Mirror.bind (Mirror.mul O pads _ _) fun _ => Mirror.pure O _
    · exact Mirror.bind (Mirror.constrain O _) fun _ => Mirror.pure O _

/-- **The rounds of the prover's gate sumcheck.** From a claim that has the value of the
sumcheck's first claim, the rounds stop where an honest prover can be stopped, or leave a point
of the sumcheck's rounds and a claim that has the value of the sumcheck's claim at it. They
read `gateDegree` messages each, and change nothing else. -/
theorem Outcome.gateSumcheckRounds (O : blake3.Tables) (r : Relation) (pads : ℕ → Fp)
    (S : PQZcash.Polynomial.Sumcheck Fp r.gateDegree)
    (claim : Affine) (e : Exchange)
    (hrounds : S.rounds = r.gateRounds) (hsum : S.IsSum) (hclaim : claim.eval pads = S.claim [])
    (hclaimPads : PadsBelow claim e.layout.words)
    (hmessages : e.messages + r.gateDegree * r.gateRounds ≤ e.layout.messages)
    (hwords : e.layout.messages ≤ e.layout.words) :
    Outcome O (ForIn.forIn [0:r.gateRounds] (claim, (#[] : Array Fp)) fun _ b => do
      let mut masked := #[]
      for k in [0:r.gateDegree] do
        masked := masked.push (← honestMessage pads (roundCoefficient (S.poly b.2.toList) k))
      let coordinate := r.gateCoordinate (← honestGrind O)
      let mut claim := (b.1.scale coordinate).addScaled (masked[0]?.getD (Affine.public 0))
        (1 - 2 * coordinate)
      let mut power := coordinate * coordinate
      for coefficient in masked.toList.drop 1 do
        claim := claim.addScaled coefficient (power - coordinate)
        power := power * coordinate
      return ForInStep.yield (claim, b.2.push coordinate)) e fun b s =>
      b.2.size = r.gateRounds ∧ b.1.eval pads = S.claim b.2.toList
        ∧ PadsBelow b.1 e.layout.words ∧ s.layout = e.layout
        ∧ s.messages = e.messages + r.gateDegree * r.gateRounds ∧ s.products = e.products
        ∧ s.checks = e.checks := by
  have hD : 1 ≤ r.gateDegree := le_trans (by norm_num) (two_le_gateDegree r)
  refine Outcome.mono (Outcome.forIn_range r.gateRounds
    (P := fun passed (b : Affine × Array Fp) s =>
      b.2.size = passed.length ∧ b.1.eval pads = S.claim b.2.toList
        ∧ PadsBelow b.1 e.layout.words ∧ s.layout = e.layout
        ∧ s.messages = e.messages + r.gateDegree * passed.length ∧ s.products = e.products
        ∧ s.checks = e.checks) _ ?_ ⟨rfl, hclaim, hclaimPads, rfl, by simp, rfl, rfl⟩) ?_
  rotate_left
  · intro b s h
    simp only [List.length_range'] at h
    exact h
  intro passed x b s ⟨rest, hl⟩ ⟨hsize, hb, hpadsb, hlayout, hmsg, hprod, hchecks⟩
  have hlen : passed.length < r.gateRounds := by
    have := congrArg List.length hl
    simp only [List.length_range', List.length_append, List.length_cons] at this
    omega
  -- the messages of the round
  refine Outcome.bind (mid := fun masked s1 =>
      masked.toList.map (·.eval pads)
          = (List.range' 0 r.gateDegree).map (roundCoefficient (S.poly b.2.toList))
        ∧ (∀ m ∈ masked.toList, PadsBelow m e.layout.words) ∧ s1.layout = e.layout
        ∧ s1.messages = s.messages + r.gateDegree ∧ s1.products = e.products
        ∧ s1.checks = e.checks) ?_ fun masked s1 hmasked => ?_
  · refine Outcome.mono (Outcome.forIn_range r.gateDegree
      (P := fun passed' (masked : Array Affine) s' =>
        masked.toList.map (·.eval pads) = passed'.map (roundCoefficient (S.poly b.2.toList))
          ∧ (∀ m ∈ masked.toList, PadsBelow m e.layout.words) ∧ s'.layout = e.layout
          ∧ s'.messages = s.messages + passed'.length ∧ s'.products = e.products
          ∧ s'.checks = e.checks) _ ?_ ⟨rfl, by simp, hlayout, rfl, hprod, hchecks⟩) ?_
    rotate_left
    · intro masked s1 h
      simp only [List.length_range'] at h
      exact h
    intro passed' k masked s' ⟨rest', hl'⟩ ⟨hm, hmpads, hlayout', hmsg', hprod', hchecks'⟩
    have hlen' : passed'.length < r.gateDegree := by
      have := congrArg List.length hl'
      simp only [List.length_range', List.length_append, List.length_cons] at this
      omega
    have hleft : s'.messages < s'.layout.messages := by
      rw [hmsg', hlayout', hmsg]
      have : r.gateDegree * passed.length + r.gateDegree ≤ r.gateDegree * r.gateRounds := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ hlen
      omega
    refine Outcome.bind (Outcome.message O pads _ s' hleft) fun a s'' ⟨ha, hl'', hm'', hp'', hc''⟩ =>
      Outcome.of_ok (Step.result_pure _ O s'') ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Array.toList_push, List.map_append, hm, List.map_append, ha]
      simp [eval_masked_maskedValue]
    · intro m hmem
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | rfl
      · exact hmpads m hmem
      · rw [ha]
        refine padsBelow_masked _ (lt_of_lt_of_le hleft ?_)
        rw [hlayout']
        exact hwords
    · rw [hl'', hlayout']
    · rw [hm'', hmsg', List.length_append, List.length_singleton, Nat.add_assoc]
    · rw [hp'', hprod']
    · rw [hc'', hchecks']
  -- the proof of work and the claim after the round
  obtain ⟨hmasked, hmpads, hlayout1, hmsg1, hprod1, hchecks1⟩ := hmasked
  refine Outcome.bind (Outcome.grind O s1) fun x s2 ⟨hl2, hm2, hp2, hc2⟩ => ?_
  refine Outcome.bind (mid := fun (c : Affine × Fp) s3 => c.1 = roundClaim b.1 masked (r.gateCoordinate x) ∧ s3 = s2)
    (Outcome.of_ok (result_forIn_pure _ _ _ s2) ⟨rfl, rfl⟩) fun c s3 ⟨hc, hs3⟩ => ?_
  subst hs3
  refine Outcome.of_ok (Step.result_pure _ O s3) ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Array.size_push, hsize, List.length_append, List.length_singleton]
  · have hlt : b.2.toList.length < S.rounds := by
      rw [Array.length_toList, hsize, hrounds]
      exact hlen
    rw [hc, eval_roundClaim, hmasked, hb, ← hsum _ hlt,
      eval_sentPolynomial_honest _ hD (S.natDegree_poly _ hlt), S.eval_poly _ _ hlt,
      Array.toList_push]
  · rw [hc]
    exact padsBelow_roundClaim (r.gateCoordinate x) hpadsb hmpads
  · rw [hl2, hlayout1]
  · rw [hm2, hmsg1, hmsg, List.length_append, List.length_singleton, Nat.mul_succ, Nat.add_assoc]
  · rw [hp2, hprod1]
  · rw [hc2, hchecks1]

/-! ## The terminal products -/

/-- The sum, over groups of consecutive values, of the product of each group's values: the
groups have the sizes `degrees`, and the first starts at `offset`. -/
def groupProducts (values : ℕ → Fp) : ℕ → List ℕ → Fp
  | _, [] => 0
  | offset, d :: degrees =>
    (∏ i ∈ Finset.range d, values (offset + i)) + groupProducts values (offset + d) degrees

/-- One more group adds the product of its values. -/
theorem groupProducts_append_singleton (values : ℕ → Fp) (offset : ℕ) (degrees : List ℕ)
    (d : ℕ) :
    groupProducts values offset (degrees ++ [d])
      = groupProducts values offset degrees
        + ∏ i ∈ Finset.range d, values (offset + degrees.sum + i) := by
  induction degrees generalizing offset with
  | nil => simp [groupProducts]
  | cons d' degrees ih =>
    simp only [List.cons_append, groupProducts, ih, List.sum_cons, Nat.add_assoc]
    ring

/-- **The terminal products of the prover's gate sumcheck**, for the values `values` of the
forms. Each group's first form is sent masked, and each further one is sent and multiplied in
with the next triple. The prover stops where an honest prover can be stopped, or the forms that
it sent have the values, the sum of the groups' products is `groupProducts`, and the forms that
it added are honest. -/
theorem Outcome.gateProducts (O : blake3.Tables) (r : Relation) (pads : ℕ → Fp)
    (values : ℕ → Fp) (e : Exchange)
    (hdegrees : ∀ d ∈ r.gateDegrees, 1 ≤ d)
    (hmessages : e.messages + r.gateDegrees.sum ≤ e.layout.messages)
    (hwords : e.layout.messages ≤ e.layout.words)
    (hproducts : e.products + (r.gateDegrees.map (· - 1)).sum ≤ e.layout.products)
    (htriples : ∀ j < e.layout.products, TripleAt pads (e.layout.productStart j)
      ∧ (e.layout.batched = false → TripleAt pads (e.layout.productStart j + 3)))
    (hbound : ∀ j < e.layout.products,
      e.layout.productStart j + (if e.layout.batched then 3 else 6) ≤ e.layout.words)
    (hgood : Good pads e) :
    Outcome O (ForIn.forIn r.gateDegrees ((#[] : Array Affine), Affine.public 0) fun degree c => do
      let product ← honestMessage pads (values c.1.size)
      let factors := c.1.push product
      let d ← ForIn.forIn [1:degree] (factors, product) fun _ c' => do
        let factor ← honestMessage pads (values c'.1.size)
        let multiplied ← honestMul pads c'.2 factor
        return ForInStep.yield (c'.1.push factor, multiplied)
      return ForInStep.yield (d.1, c.2.addScaled d.2 1)) e fun c s =>
      c.1.toList.map (·.eval pads) = (List.range c.1.size).map values
        ∧ c.1.size = r.gateDegrees.sum
        ∧ c.2.eval pads = groupProducts values 0 r.gateDegrees
        ∧ PadsBelow c.2 e.layout.words ∧ (∀ f ∈ c.1.toList, PadsBelow f e.layout.words)
        ∧ Good pads s ∧ s.layout = e.layout
        ∧ s.messages = e.messages + r.gateDegrees.sum
        ∧ s.products = e.products + (r.gateDegrees.map (· - 1)).sum := by
  refine Outcome.mono (Outcome.forIn
    (P := fun passed (c : Array Affine × Affine) s =>
      c.1.toList.map (·.eval pads) = (List.range c.1.size).map values
        ∧ c.1.size = passed.sum
        ∧ c.2.eval pads = groupProducts values 0 passed
        ∧ PadsBelow c.2 e.layout.words ∧ (∀ f ∈ c.1.toList, PadsBelow f e.layout.words)
        ∧ Good pads s ∧ s.layout = e.layout
        ∧ s.messages = e.messages + passed.sum
        ∧ s.products = e.products + (passed.map (· - 1)).sum) _ _ ?_
    ⟨by simp, rfl, by simp [groupProducts, Affine.eval_public], padsBelow_public _ _,
      by simp, hgood, rfl, by simp, by simp⟩) fun c s h => h
  intro passed d c s ⟨rest, hl⟩ ⟨hfac, hsize, hterm, htpads, hfpads, hgood', hlayout, hmsg, hprod⟩
  have hd : 1 ≤ d := hdegrees d (by rw [hl]; simp)
  have hsum : r.gateDegrees.sum = passed.sum + d + rest.sum := by
    rw [hl, List.sum_append, List.sum_cons, Nat.add_assoc]
  have hsum' : (r.gateDegrees.map (· - 1)).sum
      = (passed.map (· - 1)).sum + (d - 1) + (rest.map (· - 1)).sum := by
    rw [hl, List.map_append, List.sum_append, List.map_cons, List.sum_cons, Nat.add_assoc]
  have hleft : s.messages < s.layout.messages := by rw [hlayout, hmsg]; omega
  refine Outcome.bind (Outcome.message O pads _ s hleft) fun first s1 ⟨hfirst, hl1, hm1, hp1, hc1⟩ => ?_
  -- the other factors of the group, each multiplied in
  refine Outcome.bind (mid := fun (c' : Array Affine × Affine) s' =>
      c'.1.toList.map (·.eval pads) = (List.range c'.1.size).map values
        ∧ c'.1.size = c.1.size + d
        ∧ c'.2.eval pads = ∏ i ∈ Finset.range d, values (c.1.size + i)
        ∧ PadsBelow c'.2 e.layout.words ∧ (∀ f ∈ c'.1.toList, PadsBelow f e.layout.words)
        ∧ Good pads s' ∧ s'.layout = e.layout
        ∧ s'.messages = s.messages + d ∧ s'.products = s.products + (d - 1)) ?_ ?_
  · have hfirstEval : first.eval pads = values c.1.size := by
      rw [hfirst, eval_masked_maskedValue]
    have hfirstPads : PadsBelow first e.layout.words := by
      rw [hfirst]
      refine padsBelow_masked _ (lt_of_lt_of_le hleft ?_)
      rw [hlayout]
      exact hwords
    refine Outcome.mono (Outcome.forIn_rangeFrom 1 d
      (P := fun passed' (c' : Array Affine × Affine) s' =>
        c'.1.toList.map (·.eval pads) = (List.range c'.1.size).map values
          ∧ c'.1.size = c.1.size + 1 + passed'.length
          ∧ c'.2.eval pads = ∏ i ∈ Finset.range (1 + passed'.length), values (c.1.size + i)
          ∧ PadsBelow c'.2 e.layout.words ∧ (∀ f ∈ c'.1.toList, PadsBelow f e.layout.words)
          ∧ Good pads s' ∧ s'.layout = e.layout
          ∧ s'.messages = s.messages + 1 + passed'.length
          ∧ s'.products = s.products + passed'.length) _ ?_ ?_) ?_
    · intro passed' x c' s' ⟨rest', hl'⟩ ⟨hfac', hsize', hprod', hppads', hfpads', hgood'', hlayout',
        hmsg', hprods'⟩
      have hlen' : passed'.length < d - 1 := by
        have := congrArg List.length hl'
        simp only [List.length_range', List.length_append, List.length_cons] at this
        omega
      have hleft' : s'.messages < s'.layout.messages := by rw [hlayout', hmsg', hmsg]; omega
      refine Outcome.bind (Outcome.message O pads _ s' hleft') fun factor s'' ⟨hfactor, hl'', hm'',
        hp'', hc''⟩ => ?_
      have hfactorEval : factor.eval pads = values c'.1.size := by
        rw [hfactor, eval_masked_maskedValue]
      have hfactorPads : PadsBelow factor e.layout.words := by
        rw [hfactor]
        refine padsBelow_masked _ (lt_of_lt_of_le hleft' ?_)
        rw [hlayout']
        exact hwords
      have hj : s''.products < e.layout.products := by rw [hp'', hprods', hprod]; omega
      have hlay'' : s''.layout = e.layout := by rw [hl'', hlayout']
      obtain ⟨htriple, hsacrificed⟩ := htriples _ hj
      refine Outcome.bind (Outcome.mul O pads c'.2 factor s'' (by rw [hlay'']; exact hj)
        (by rw [hlay'']; exact htriple) (by rw [hlay'']; exact hsacrificed)
        (by rw [hlay'']; exact hbound _ hj) (by rw [hlay'']; exact hppads')
        (by rw [hlay'']; exact hfactorPads) (hgood''.of_eq hc'' hl''))
        fun multiplied s3 ⟨hmulEval, hmulPads, hgood3, hl3, hm3, hp3⟩ =>
          Outcome.of_ok (Step.result_pure _ O s3) ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Array.toList_push, List.map_append, hfac', Array.size_push, List.range_succ,
          List.map_append]
        simp [hfactorEval]
      · rw [Array.size_push, hsize', List.length_append, List.length_singleton]
        omega
      · rw [hmulEval, hprod', hfactorEval, List.length_append, List.length_singleton,
          ← Nat.add_assoc, Finset.prod_range_succ, hsize', Nat.add_assoc]
      · rw [hlay''] at hmulPads
        exact hmulPads
      · intro f hf
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hf
        rcases hf with hf | rfl
        · exact hfpads' f hf
        · exact hfactorPads
      · exact hgood3
      · rw [hl3, hlay'']
      · rw [hm3, hm'', hmsg', List.length_append, List.length_singleton]
        omega
      · rw [hp3, hp'', hprods', List.length_append, List.length_singleton, Nat.add_assoc]
    · refine ⟨?_, ?_, ?_, hfirstPads, ?_, hgood'.of_eq hc1 hl1, by rw [hl1, hlayout], ?_, ?_⟩
      · rw [Array.toList_push, List.map_append, hfac, Array.size_push, List.range_succ,
          List.map_append]
        simp [hfirstEval]
      · rw [Array.size_push]
        rfl
      · simp [hfirstEval]
      · intro f hf
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hf
        rcases hf with hf | rfl
        · exact hfpads f hf
        · exact hfirstPads
      · rw [hm1]
        rfl
      · rw [hp1]
        rfl
    · intro c' s' h
      simp only [List.length_range'] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
      refine ⟨h1, by rw [h2]; omega, by rw [h3, show 1 + (d - 1) = d by omega], h4, h5, h6, h7,
        by rw [h8]; omega, h9⟩
  · intro c' s' ⟨hfac', hsize', hprod', hppads', hfpads', hgood'', hlayout', hmsg', hprods'⟩
    refine Outcome.of_ok (Step.result_pure _ O s') ⟨_, rfl, hfac', ?_, ?_, ?_, hfpads', hgood'',
      hlayout', ?_, ?_⟩
    · rw [hsize', hsize, List.sum_append, List.sum_singleton]
    · rw [Affine.eval_addScaled, hterm, hprod', groupProducts_append_singleton, hsize]
      simp
    · exact htpads.addScaled hppads' _
    · rw [hmsg', hmsg, List.sum_append, List.sum_singleton, Nat.add_assoc]
    · rw [hprods', hprod, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Nat.add_assoc]

/-! ## The gate sumcheck -/

/-- **The prover's gate sumcheck.** From a claim that has the value of the first claim of a
sumcheck `S` over the gate's rounds, with values whose groups' products are the sumcheck's last
claim, the prover stops where an honest prover can be stopped, or accepts. Then it leaves a
point, forms whose values at the pads are the values at the point, and forms that are all honest:
the last says that the terminal products add up to the claim. The layout must have the messages
and the products that the relation asks for, and the triples must be right. -/
theorem Outcome.gateRounds (O : blake3.Tables) (r : Relation) (pads : ℕ → Fp)
    (S : PQZcash.Polynomial.Sumcheck Fp r.gateDegree) (values : List Fp → List Fp)
    (claim : Affine) (e : Exchange)
    (hrounds : S.rounds = r.gateRounds) (hsum : S.IsSum) (hclaim : claim.eval pads = S.claim [])
    (hclaimPads : PadsBelow claim e.layout.words)
    (hvalues : ∀ point : List Fp, point.length = r.gateRounds →
      groupProducts (fun k => (values point).getD k 0) 0 r.gateDegrees = S.claim point)
    (hdegrees : ∀ d ∈ r.gateDegrees, 1 ≤ d)
    (hmessages : e.messages + r.gateDegree * r.gateRounds + r.gateDegrees.sum
      ≤ e.layout.messages)
    (hwords : e.layout.messages ≤ e.layout.words)
    (hproducts : e.products + (r.gateDegrees.map (· - 1)).sum ≤ e.layout.products)
    (htriples : ∀ j < e.layout.products, TripleAt pads (e.layout.productStart j)
      ∧ (e.layout.batched = false → TripleAt pads (e.layout.productStart j + 3)))
    (hbound : ∀ j < e.layout.products,
      e.layout.productStart j + (if e.layout.batched then 3 else 6) ≤ e.layout.words)
    (hgood : Good pads e) :
    Outcome O (honestGateRounds O r pads S.poly values claim) e fun ⟨point, factors⟩ e' =>
      point.length = r.gateRounds
        ∧ factors.toList.map (·.eval pads)
          = (List.range factors.size).map (fun k => (values point).getD k 0)
        ∧ factors.size = r.gateDegrees.sum
        ∧ (∀ f ∈ factors.toList, PadsBelow f e.layout.words)
        ∧ Good pads e' ∧ e'.layout = e.layout
        ∧ e'.messages = e.messages + r.gateDegree * r.gateRounds + r.gateDegrees.sum
        ∧ e'.products = e.products + (r.gateDegrees.map (· - 1)).sum := by
  unfold honestGateRounds
  refine Outcome.bind (Outcome.gateSumcheckRounds O r pads S claim e hrounds hsum hclaim hclaimPads
    (by omega) hwords) fun b s ⟨hsize, hb, hbpads, hl, hm, hp, hc⟩ => ?_
  have hgoods : Good pads s := hgood.of_eq hc hl
  refine Outcome.bind (Outcome.gateProducts O r pads (fun k => (values b.2.toList).getD k 0) s hdegrees
    (by rw [hl, hm]; omega) (by rw [hl]; exact hwords) (by rw [hl, hp]; exact hproducts)
    (by rw [hl]; exact htriples) (by rw [hl]; exact hbound) hgoods)
    fun c s2 ⟨hfac, hsize2, hterm, htpads, hfpads, hgood2, hl2, hm2, hp2⟩ => ?_
  have hpoint : b.2.toList.length = r.gateRounds := by rw [Array.length_toList, hsize]
  have hcheck : (c.2.addScaled b.1 (-1)).eval pads = 0 := by
    rw [Affine.eval_addScaled, hterm, hb, hvalues _ hpoint]
    ring
  have hcheckPads : PadsBelow (c.2.addScaled b.1 (-1)) s2.layout.words := by
    rw [hl2, hl]
    exact (by rw [hl] at htpads; exact htpads : PadsBelow c.2 e.layout.words).addScaled hbpads _
  refine Outcome.bind (mid := fun _ s3 => Good pads s3 ∧ s3.layout = s2.layout
      ∧ s3.messages = s2.messages ∧ s3.products = s2.products)
    (Outcome.of_ok (by rw [Pallas.constrain, result_modify])
      ⟨hgood2.push hcheck hcheckPads, rfl, rfl, rfl⟩) fun _ s3 ⟨hgood3, hl3, hm3, hp3⟩ => ?_
  refine Outcome.of_ok (Step.result_pure _ O s3) ⟨hpoint, hfac, hsize2, ?_, hgood3, ?_, ?_, ?_⟩
  · intro f hf
    have := hfpads f hf
    rw [hl] at this
    exact this
  · rw [hl3, hl2, hl]
  · rw [hm3, hm2, hm]
  · rw [hp3, hp2, hp]

/-- **The verifier's gate sumcheck accepts the honest prover's messages**, under the hypotheses of
`Outcome.gateRounds`. Either the honest prover stopped where an honest prover can be stopped
(`Stuck`: no nonce passes a round's proof of work), or it sent bytes on which the verifier's
`Pallas.gateRounds` accepts, with any bytes after them, and leaves a point, forms whose values at
the pads are the values at the point, and forms that are all zero at the pads. -/
theorem gateRounds_complete (O : blake3.Tables) (r : Relation) (pads : ℕ → Fp)
    (S : PQZcash.Polynomial.Sumcheck Fp r.gateDegree) (values : List Fp → List Fp)
    (claim : Affine) (e : Exchange)
    (hrounds : S.rounds = r.gateRounds) (hsum : S.IsSum) (hclaim : claim.eval pads = S.claim [])
    (hclaimPads : PadsBelow claim e.layout.words)
    (hvalues : ∀ point : List Fp, point.length = r.gateRounds →
      groupProducts (fun k => (values point).getD k 0) 0 r.gateDegrees = S.claim point)
    (hdegrees : ∀ d ∈ r.gateDegrees, 1 ≤ d)
    (hmessages : e.messages + r.gateDegree * r.gateRounds + r.gateDegrees.sum
      ≤ e.layout.messages)
    (hwords : e.layout.messages ≤ e.layout.words)
    (hproducts : e.products + (r.gateDegrees.map (· - 1)).sum ≤ e.layout.products)
    (htriples : ∀ j < e.layout.products, TripleAt pads (e.layout.productStart j)
      ∧ (e.layout.batched = false → TripleAt pads (e.layout.productStart j + 3)))
    (hbound : ∀ j < e.layout.products,
      e.layout.productStart j + (if e.layout.batched then 3 else 6) ≤ e.layout.words)
    (hgood : Good pads e) :
    (∃ (point : List Fp) (factors : Array Affine) (e' : Exchange) (sent : List UInt8),
      e'.bytes = e.bytes ++ sent
        ∧ (∀ rest, (Pallas.gateRounds r claim).result O { e with bytes := sent ++ rest }
          = .ok ((point, factors), { e' with bytes := rest }))
        ∧ point.length = r.gateRounds
        ∧ factors.toList.map (·.eval pads)
          = (List.range factors.size).map (fun k => (values point).getD k 0)
        ∧ factors.size = r.gateDegrees.sum
        ∧ (∀ f ∈ factors.toList, PadsBelow f e.layout.words)
        ∧ Good pads e' ∧ e'.layout = e.layout
        ∧ e'.messages = e.messages + r.gateDegree * r.gateRounds + r.gateDegrees.sum
        ∧ e'.products = e.products + (r.gateDegrees.map (· - 1)).sum)
      ∨ ∃ s, (honestGateRounds O r pads S.poly values claim).result O e = .error s
        ∧ Stuck O s := by
  rcases (Outcome.gateRounds O r pads S values claim e hrounds hsum hclaim hclaimPads hvalues
      hdegrees hmessages hwords hproducts htriples hbound hgood).mirror
      (Mirror.gateRounds O r pads S.poly values claim) with
    ⟨⟨point, factors⟩, e', sent, -, hbytes, hrun, hpost⟩ | hstuck
  · exact .inl ⟨point, factors, e', sent, hbytes, hrun, hpost⟩
  · exact .inr hstuck

end PQZcash.Hinoki.Complete
