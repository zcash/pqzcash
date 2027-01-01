module

public import PQZcash.Hinoki.Complete.PallasProver
public import PQZcash.Hinoki.Soundness.Pallas.Products

@[expose] public section

/-!
# Completeness of the check of the products in one batch

A key with four products or more checks the triples of all its products at once, at the end of
the masked Pallas reduction (`Pallas.checkBatchedProducts`): a mix from the transcript weighs the
triples, a sumcheck over the products reduces the claim that the mixed third pads are the mixed
products of the first two to one product of two forms in the pads, and that product has a triple
and a sacrifice of its own.

## What is proved

* `honestCheckBatchedProducts` is the honest prover: each round sends the constant and the
  quadratic coefficient of the honest polynomial of `batchSumcheck`, masked.
* `Mirror.checkBatchedProducts`: the verifier's check follows the prover's.
* `Outcome.checkBatchedProducts`: with the triples right, the prover's check either stops at a
  sacrifice challenge that is zero, or accepts and leaves the forms of the exchange honest.

The soundness of the check is `Composition.triplesAt_or_sampled_of_checkBatchedProducts`
(`Soundness/Composition/Verifier/PallasBatched.lean`). This file uses its forms
(`Pallas.batchClaim`, `Pallas.batchLeft`, `Pallas.batchRight`, in
`Soundness/Pallas/Products.lean`).
-/

namespace PQZcash.Hinoki.Complete

open CompPoly CompPoly.Bytes CompElliptic.Fields.Pasta
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Pallas

local notation "Fp" => PallasBaseField

/-- **The sumcheck of the check of the products in one batch**, for the mix: of the products of
the first pads of the triples and of the second ones, each with its weight of the mix
(`Pallas.productSumcheck`). -/
noncomputable def batchSumcheck (layout : PallasLayout) (pads : ℕ → Fp) (mix : List Fp) :
    PQZcash.Polynomial.Sumcheck Fp 2 :=
  productSumcheck (arity layout.products) (triplePad layout pads 0)
    (fun j => (eqTable mix).getD j 0 * triplePad layout pads 1 j)

/-- The sumcheck of the batch is of a sum. -/
theorem isSum_batchSumcheck (layout : PallasLayout) (pads : ℕ → Fp) (mix : List Fp) :
    (batchSumcheck layout pads mix).IsSum :=
  isSum_productSumcheck _ _ _

/-- **The honest prover of the check of the products in one batch** (`checkBatchedProducts`): it
samples the mix as the verifier does, sends the constant and the quadratic coefficient of each
round's honest polynomial, masked by the round's pads, and then the last product and its
sacrifice. -/
noncomputable def honestCheckBatchedProducts (pads : ℕ → Fp) : Pallas.Step Unit := do
  let layout := (← get).layout
  let rounds := arity layout.products
  let mut mix := #[]
  for _ in [0:rounds] do
    mix := mix.push (← Pallas.challenge)
  let weights := eqTable mix.toList
  let starts := (Array.range layout.products).map layout.productStart
  let mut claim : Affine := {
    announced := 0
    terms := Array.zipWith (fun start weight => { pad := start + 2, weight := weight }) starts
      weights }
  let batchStart := layout.productStart layout.products
  let mut point := #[]
  for round in [0:rounds] do
    let constant ← honestMaskAt
      (maskedValue (((batchSumcheck layout pads mix.toList).poly point.toList).coeff 0) pads
        (batchStart + 2 * round)) (batchStart + 2 * round)
    let quadratic ← honestMaskAt
      (maskedValue (((batchSumcheck layout pads mix.toList).poly point.toList).coeff 2) pads
        (batchStart + 2 * round + 1)) (batchStart + 2 * round + 1)
    let coordinate ← Pallas.challenge
    claim := ((claim.scale coordinate).addScaled constant (1 - 2 * coordinate)).addScaled
      quadratic (coordinate * (coordinate - 1))
    point := point.push coordinate
  let terminalWeights := eqTable point.toList
  let left : Affine := {
    announced := 0
    terms := Array.zipWith (fun start weight => { pad := start, weight := weight }) starts
      terminalWeights }
  let right : Affine := {
    announced := 0
    terms := Array.zipWith
      (fun term mixed => { pad := term.pad + 1, weight := term.weight * mixed }) left.terms
      weights }
  let start := batchStart + 2 * rounds
  let product ← honestMaskedProduct pads left right start
  honestSacrifice pads start
  Pallas.constrain (product.addScaled claim (-1))

/-- The verifier's check of the products in one batch follows the prover's. -/
theorem Mirror.checkBatchedProducts (O : blake3.Tables) (pads : ℕ → Fp) :
    Mirror O (honestCheckBatchedProducts pads) Pallas.checkBatchedProducts := by
  unfold honestCheckBatchedProducts Pallas.checkBatchedProducts
  refine Mirror.get_bind (fun s => ?_) (fun _ _ => rfl)
  dsimp only
  refine Mirror.bind (Mirror.forIn_range _ (fun _ _ => Mirror.bind (Mirror.challenge O)
    fun _ => Mirror.pure O _) _) fun mix => ?_
  refine Mirror.bind (Mirror.forIn_range _ (fun _ _ => ?_) _) fun b => ?_
  · exact Mirror.bind (Mirror.maskAt O _ _) fun _ => Mirror.bind (Mirror.maskAt O _ _) fun _ =>
      Mirror.bind (Mirror.challenge O) fun _ => Mirror.pure O _
  · exact Mirror.bind (Mirror.maskedProduct O pads _ _ _) fun _ =>
      Mirror.bind (Mirror.sacrifice O pads _) fun _ => Mirror.constrain O _

/-- The claim after a round of a sumcheck of degree 2, from the claim that the values at 0 and 1
of a polynomial of degree at most 2 add up to and its constant and quadratic coefficients, is the
polynomial's value at the challenge. The batch of the products and the bit sumcheck use it. -/
theorem eval_quadratic_honest {F : Type*} [CommRing F] (p : Polynomial F) (hp : p.natDegree ≤ 2)
    (x : F) :
    (p.eval 0 + p.eval 1) * x + p.coeff 0 * (1 - 2 * x) + p.coeff 2 * (x * (x - 1))
      = p.eval x := by
  have hsum : ∀ y : F, p.eval y = ∑ i ∈ Finset.range 3, p.coeff i * y ^ i := fun y =>
    Polynomial.eval_eq_sum_range' (by omega) y
  rw [hsum 0, hsum 1, hsum x]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, one_pow,
    zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add, mul_one, mul_zero, add_zero]
  ring

/-- **The prover's check of the products in one batch.** For a layout that checks its products in
a batch, with the triples of all the products, of the last product and of its sacrifice right,
the prover stops at a sacrifice challenge that is zero, or accepts and leaves honest forms: the
last product is the batch's sumcheck's last claim, and the forms of the exchange stay honest. -/
theorem Outcome.checkBatchedProducts (O : blake3.Tables) (pads : ℕ → Fp) (e : Exchange)
    (hbatched : e.layout.batched = true)
    (htriples : ∀ j < e.layout.products, TripleAt pads (e.layout.productStart j))
    (hlast : TripleAt pads (batchSacrificeStart e.layout))
    (hlastSacrificed : TripleAt pads (batchSacrificeStart e.layout + 3))
    (hgood : Good pads e) :
    Outcome O (honestCheckBatchedProducts pads) e fun _ e' =>
      Good pads e' ∧ e'.layout = e.layout ∧ e'.messages = e.messages
        ∧ e'.products = e.products := by
  have hwordsEq : e.layout.words = batchSacrificeStart e.layout + 6 := by
    simp only [PallasLayout.words, hbatched, ↓reduceIte, batchSacrificeStart,
      PallasLayout.productStart]
  have hstart : ∀ j, e.layout.productStart j = e.layout.messages + 3 * j := by
    intro j
    simp only [PallasLayout.productStart, hbatched, ↓reduceIte]
  have hbss : batchSacrificeStart e.layout = e.layout.messages + 3 * e.layout.products + 2 * (arity e.layout.products) := by
    simp only [batchSacrificeStart, hstart]
  have hPA : e.layout.products ≤ 2 ^ (arity e.layout.products) := le_two_pow_arity _
  unfold honestCheckBatchedProducts
  refine Outcome.get_bind ?_
  dsimp only
  -- the mix
  refine Outcome.bind (mid := fun (mix : Array Fp) s =>
      mix.size = (arity e.layout.products) ∧ s.layout = e.layout ∧ s.messages = e.messages ∧ s.products = e.products
        ∧ s.checks = e.checks) ?_ fun mix s1 ⟨hmix, hl1, hm1, hp1, hc1⟩ => ?_
  · refine Outcome.mono (Outcome.forIn_range (arity e.layout.products)
      (P := fun passed (mix : Array Fp) s => mix.size = passed.length ∧ s.layout = e.layout
        ∧ s.messages = e.messages ∧ s.products = e.products ∧ s.checks = e.checks) _ ?_
      ⟨rfl, rfl, rfl, rfl, rfl⟩) ?_
    · intro passed x mix s _ ⟨hsize, hl, hm, hp, hc⟩
      refine Outcome.bind (Outcome.challenge O s) fun c s' ⟨hl', hm', hp', hc'⟩ =>
        Outcome.of_ok (Step.result_pure _ O _) ⟨_, rfl, by simp [hsize], ?_, ?_, ?_, ?_⟩
      · rw [hl', hl]
      · rw [hm', hm]
      · rw [hp', hp]
      · rw [hc', hc]
    · intro mix s h
      simp only [List.length_range'] at h
      exact h
  -- the rounds
  have hS : (batchSumcheck e.layout pads mix.toList).rounds = (arity e.layout.products) := rfl
  have hmixlen : mix.toList.length = (arity e.layout.products) := by rw [Array.length_toList, hmix]
  have hinit : (batchClaim e.layout mix.toList).eval pads
      = (batchSumcheck e.layout pads mix.toList).claim [] := by
    rw [eval_batchClaim _ _ (by rw [hmixlen]; exact hPA), batchSumcheck,
      claim_productSumcheck_nil, hmixlen]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold triplePad
    split
    · rename_i hj
      rw [htriples j hj, Nat.add_zero]
      exact mul_left_comm _ _ _
    · simp
  have hinitPads : PadsBelow (batchClaim e.layout mix.toList) e.layout.words := by
    intro term hterm
    simp only [batchClaim, Array.toList_zipWith] at hterm
    obtain ⟨start, hstartMem, w, -, rfl⟩ := exists_of_mem_zipWith _ _ _ _ hterm
    rw [toList_productStarts, List.mem_map] at hstartMem
    obtain ⟨j, hj, rfl⟩ := hstartMem
    rw [List.mem_range] at hj
    show e.layout.productStart j + 2 < e.layout.words
    rw [hwordsEq, hbss, hstart]
    omega
  refine Outcome.bind (mid := fun (b : Affine × Array Fp) s2 =>
      b.2.size = (arity e.layout.products) ∧ b.1.eval pads = (batchSumcheck e.layout pads mix.toList).claim b.2.toList
        ∧ PadsBelow b.1 e.layout.words ∧ s2.layout = e.layout ∧ s2.messages = e.messages
        ∧ s2.products = e.products ∧ s2.checks = e.checks) ?_ fun b s2 hb => ?_
  · refine Outcome.mono (Outcome.forIn_range (arity e.layout.products)
      (P := fun passed (b : Affine × Array Fp) s => b.2.size = passed.length
        ∧ b.1.eval pads = (batchSumcheck e.layout pads mix.toList).claim b.2.toList
        ∧ PadsBelow b.1 e.layout.words ∧ s.layout = e.layout ∧ s.messages = e.messages
        ∧ s.products = e.products ∧ s.checks = e.checks) _ ?_
      ⟨rfl, hinit, hinitPads, hl1, hm1, hp1, hc1⟩) ?_
    · intro passed round b s ⟨rest, hl⟩ ⟨hsize, hclaim, hpads, hl', hm', hp', hc'⟩
      have hround : round < (arity e.layout.products) := by
        have hmem : round ∈ List.range' 0 (arity e.layout.products) := by rw [hl]; simp
        rw [List.mem_range'_1] at hmem
        omega
      have hlen : b.2.toList.length < (batchSumcheck e.layout pads mix.toList).rounds := by
        have := congrArg List.length hl
        simp only [List.length_range', List.length_append, List.length_cons] at this
        rw [Array.length_toList, hsize, hS]
        omega
      have hmask : ∀ k ≤ 1, e.layout.productStart e.layout.products + 2 * round + k
          < e.layout.words := by
        intro k hk
        rw [hwordsEq, hbss, hstart]
        omega
      refine Outcome.bind (Outcome.maskAt O _ _ s) fun c s3 ⟨hc, hl3, hm3, hp3, hc3⟩ => ?_
      refine Outcome.bind (Outcome.maskAt O _ _ s3) fun q s4 ⟨hq, hl4, hm4, hp4, hc4⟩ => ?_
      refine Outcome.bind (Outcome.challenge O s4) fun x s5 ⟨hl5, hm5, hp5, hc5⟩ => ?_
      refine Outcome.of_ok (Step.result_pure _ O s5) ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Array.size_push, hsize, List.length_append, List.length_singleton]
      · rw [Affine.eval_addScaled, Affine.eval_addScaled, Affine.eval_scale, hc, hq,
          eval_masked_maskedValue, eval_masked_maskedValue, hclaim,
          ← isSum_batchSumcheck e.layout pads mix.toList _ hlen,
          eval_quadratic_honest _ ((batchSumcheck e.layout pads mix.toList).natDegree_poly _ hlen),
          (batchSumcheck e.layout pads mix.toList).eval_poly _ _ hlen, Array.toList_push]
      · rw [hc, hq]
        exact ((hpads.scale _).addScaled (padsBelow_masked _ (hmask 0 (by omega))) _).addScaled
          (padsBelow_masked _ (hmask 1 le_rfl)) _
      · rw [hl5, hl4, hl3, hl']
      · rw [hm5, hm4, hm3, hm']
      · rw [hp5, hp4, hp3, hp']
      · rw [hc5, hc4, hc3, hc']
    · intro b s h
      simp only [List.length_range'] at h
      exact h
  -- the last product, its sacrifice, and the form that ties it to the claim
  obtain ⟨hsize2, hclaim2, hpads2, hl2, hm2, hp2, hc2⟩ := hb
  have hgood2 : Good pads s2 := hgood.of_eq hc2 hl2
  have hpointlen : b.2.toList.length = arity e.layout.products := by
    rw [Array.length_toList, hsize2]
  have hleftPads : PadsBelow (batchLeft e.layout b.2.toList) e.layout.words := by
    intro term hterm
    simp only [batchLeft, Array.toList_zipWith] at hterm
    obtain ⟨start, hstartMem, w, -, rfl⟩ := exists_of_mem_zipWith _ _ _ _ hterm
    rw [toList_productStarts, List.mem_map] at hstartMem
    obtain ⟨j, hj, rfl⟩ := hstartMem
    rw [List.mem_range] at hj
    show e.layout.productStart j < e.layout.words
    rw [hwordsEq, hbss, hstart]
    omega
  have hrightPads : PadsBelow (batchRight e.layout mix.toList b.2.toList) e.layout.words := by
    intro term hterm
    simp only [batchRight, Array.toList_zipWith] at hterm
    obtain ⟨t, htMem, w, -, rfl⟩ := exists_of_mem_zipWith _ _ _ _ hterm
    simp only [batchLeft, Array.toList_zipWith] at htMem
    obtain ⟨start, hstartMem, w', -, rfl⟩ := exists_of_mem_zipWith _ _ _ _ htMem
    rw [toList_productStarts, List.mem_map] at hstartMem
    obtain ⟨j, hj, rfl⟩ := hstartMem
    rw [List.mem_range] at hj
    show e.layout.productStart j + 1 < e.layout.words
    rw [hwordsEq, hbss, hstart]
    omega
  have hw2 : s2.layout.words = batchSacrificeStart e.layout + 6 := by rw [hl2, hwordsEq]
  refine Outcome.bind (Outcome.maskedProduct O pads (batchLeft e.layout b.2.toList)
    (batchRight e.layout mix.toList b.2.toList) (batchSacrificeStart e.layout) s2 hlast
    (by omega) (by rw [hl2]; exact hleftPads) (by rw [hl2]; exact hrightPads) hgood2)
    fun product s3 ⟨hprod, hprodPads, hgood3, hl3, hm3, hp3⟩ => ?_
  refine Outcome.bind (Outcome.sacrifice O pads (batchSacrificeStart e.layout) s3 hlast
    hlastSacrificed (by rw [hl3]; omega) hgood3) fun _ s4 ⟨hgood4, hl4, hm4, hp4⟩ => ?_
  have hfinal : (product.addScaled b.1 (-1)).eval pads = 0 := by
    rw [Affine.eval_addScaled, hprod, hclaim2, batchSumcheck,
      claim_productSumcheck_all _ _ _ hpointlen,
      eval_batchLeft _ _ (by rw [hpointlen]; exact hPA),
      eval_batchRight _ _ (by rw [hmixlen]; exact hPA) (by rw [hpointlen]; exact hPA)]
    ring
  refine Outcome.of_ok (by rw [Pallas.constrain, result_modify])
    ⟨Good.push hgood4 hfinal ?_, ?_, ?_, ?_⟩
  · rw [hl4, hl3]
    exact hprodPads.addScaled (by rw [hl2]; exact hpads2) _
  · show s4.layout = e.layout
    rw [hl4, hl3, hl2]
  · show s4.messages = e.messages
    rw [hm4, hm3, hm2]
  · show s4.products = e.products
    rw [hp4, hp3, hp2]

end PQZcash.Hinoki.Complete
