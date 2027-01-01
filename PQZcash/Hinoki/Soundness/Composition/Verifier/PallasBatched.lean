module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasSacrificed
public import PQZcash.Hinoki.Soundness.Pallas.Reduce

@[expose] public section

/-!
# The check of the products in one batch, as what the exchange sampled

A layout with four products or more checks the triples of all its products in one batch, at
the end of the third stage's exchange (`Pallas.checkBatchedProducts`). This file proves the
check sound, with each challenge as what the exchange sampled after a part of the check.

* `SampledAfter` says that the exchange ran a part, and then sampled a challenge from the
  state that the part left, without a proof of work.
* `batchMix`, `batchRound`, `batchRoundsBefore` and `batchLast` are the parts of the check: the
  first coordinates of its mix, a round of its sumcheck, the first rounds, and its last
  product (`checkBatchedProducts_eq`). `batchRoundPrefix` is the sumcheck before the challenge
  of a round. The transcript records each (`recorded_…`).
* `of_batchMix`: each coordinate of the mix is the challenge that the exchange sampled after
  the coordinates before it. `batchRoundsBefore_sound`: the rounds are sound, with the round
  that went wrong as one that the exchange ran. `of_batchLast`: the challenge of the last
  product's sacrifice is one that the exchange sampled.
* `batchRoundSetAt` is the set of a round, for the mix, the claim before the round, the
  challenges before it and its two masked coefficients. It has at most 2 elements
  (`card_batchRoundSetAt_le`).
* `BatchMixHit`, `BatchRoundHit` and `BatchSacrificeHit` say that a challenge of the check
  that the exchange sampled is in its set, and `triplesAt_or_sampled_of_checkBatchedProducts`
  is the soundness of the check with them.
* `finishPrefix_sound_of_finish` is the soundness of the batch of the forms, from the state
  that the end of the exchange leaves before its last challenge.
* `gate_claim_or_round_of_reduce` is the soundness of `Pallas.reduce` for the gate's tables,
  with the challenges of the gate sumcheck's rounds, of the products' own sacrifices and of the
  check of the products in one batch as what the exchange ran.

## What is proved, and what is not

Proved: the check of the products in one batch and the reduction, with the set of each
challenge as a function of the pads and of what the exchange sampled and read before the
challenge. Nothing here says that such a state is one of the game's log: the ties are in
`PallasGate.lean`, `PallasOwn.lean` and `PallasBatch.lean`.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Polynomial
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Step (asked mem_asked_bind_left mem_asked_bind_right)
open Pallas (Exchange Affine)

variable {O : blake3.Tables}

/-! ## A challenge that the exchange sampled after a part -/

/-- **The exchange ran the part `step` from `e`, and then sampled `x`.** The part returned
`a`, and `x` is the challenge that the state after it gives, without a proof of work. The
queries of the challenge are among `queries`, and the history after it is a start of the
history of `last`. -/
def SampledAfter {α : Type} (step : Pallas.Step α) (O : blake3.Tables) (e last : Exchange)
    (queries : List blake3.Query) (a : α) (x : Fp) : Prop :=
  ∃ mid after : Exchange, step.result O e = .ok (a, mid)
    ∧ Pallas.challenge.result O mid = .ok (x, after)
    ∧ after.transcript.history <+: last.transcript.history
    ∧ ∀ q ∈ asked Pallas.challenge O mid, q ∈ queries

/-- A challenge that the exchange sampled after a part, for a later state and more queries. -/
theorem SampledAfter.mono {α : Type} {step : Pallas.Step α} {e last last' : Exchange}
    {queries queries' : List blake3.Query} {a : α} {x : Fp}
    (h : SampledAfter step O e last queries a x)
    (hlast : last.transcript.history <+: last'.transcript.history)
    (hqueries : ∀ q ∈ queries, q ∈ queries') : SampledAfter step O e last' queries' a x := by
  obtain ⟨mid, after, hran, hchallenge, hafter, hasked⟩ := h
  exact ⟨mid, after, hran, hchallenge, hafter.trans hlast, fun q hq => hqueries q (hasked q hq)⟩

/-! ## The parts of the check -/

/-- **The first `n` coordinates of the mix** of the batch of the products. -/
def batchMix (n : ℕ) : Pallas.Step (Array Fp) :=
  forIn (List.range' 0 n) (#[] : Array Fp) fun _ mix =>
    Pallas.challenge >>= fun coordinate => Pure.pure (ForInStep.yield (mix.push coordinate))

/-- **A round of the batch's sumcheck**, as a turn of the loop of
`Pallas.checkBatchedProducts`, from the claim before it and the challenges of the rounds
before: it reads the round's two masked coefficients, samples the challenge, and leaves the
claim after the round and the challenges with its own. -/
def batchRound (layout : PallasLayout) (round : ℕ) (state : Affine × Array Fp) :
    Pallas.Step (ForInStep (Affine × Array Fp)) :=
  Pallas.maskAt (layout.productStart layout.products + 2 * round) >>= fun constant =>
    Pallas.maskAt (layout.productStart layout.products + 2 * round + 1) >>= fun quadratic =>
      Pallas.challenge >>= fun coordinate =>
        Pure.pure (ForInStep.yield
          (((state.1.scale coordinate).addScaled constant (1 - 2 * coordinate)).addScaled
              quadratic (coordinate * (coordinate - 1)),
            state.2.push coordinate))

/-- **The first `i` rounds of the batch's sumcheck**, from the claim `claim`. The result is
the claim after them and their challenges. -/
def batchRoundsBefore (layout : PallasLayout) (claim : Affine) (i : ℕ) :
    Pallas.Step (Affine × Array Fp) :=
  forIn (List.range' 0 i) (claim, (#[] : Array Fp)) fun round state =>
    batchRound layout round state

/-- **The last product of the batch**, after the rounds: the product of the two forms that
the rounds leave, with a triple and a sacrifice of its own, has to be the claim after the
rounds. -/
def batchLast (layout : PallasLayout) (mix : Array Fp) (state : Affine × Array Fp) :
    Pallas.Step Unit :=
  Pallas.maskedProduct (Pallas.batchLeft layout state.2.toList)
      (Pallas.batchRight layout mix.toList state.2.toList)
      (Pallas.batchSacrificeStart layout) >>= fun product =>
    Pallas.sacrifice (Pallas.batchSacrificeStart layout) >>= fun _ =>
      Pallas.constrain (product.addScaled state.1 (-1))

/-- **The check of the products in one batch is its mix, its rounds and its last product.** -/
theorem checkBatchedProducts_eq :
    Pallas.checkBatchedProducts = get >>= fun e : Exchange =>
      batchMix (arity e.layout.products) >>= fun mix =>
        batchRoundsBefore e.layout (Pallas.batchClaim e.layout mix.toList)
            (arity e.layout.products) >>= fun state =>
          batchLast e.layout mix state := by
  unfold Pallas.checkBatchedProducts batchMix batchRoundsBefore batchRound batchLast
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  rfl

/-- **What the batch's sumcheck has before the challenge of a round**: the claim before the
round, the challenges of the rounds before it, and the round's two masked coefficients. -/
structure BatchRoundData where
  /-- The claim before the round. -/
  claim : Affine
  /-- The challenges of the rounds before. -/
  earlier : Array Fp
  /-- The round's masked constant coefficient. -/
  constant : Affine
  /-- The round's masked quadratic coefficient. -/
  quadratic : Affine

/-- The exchange of the batch's sumcheck before the challenge of round `i`: the rounds
before, and the round's two masked coefficients. It returns the claim before the round with
the challenges before it, and the coefficients. -/
def batchRoundPrefix (layout : PallasLayout) (claim : Affine) (i : ℕ) :
    Pallas.Step BatchRoundData :=
  batchRoundsBefore layout claim i >>= fun state =>
    Pallas.maskAt (layout.productStart layout.products + 2 * i) >>= fun constant =>
      Pallas.maskAt (layout.productStart layout.products + 2 * i + 1) >>= fun quadratic =>
        Pure.pure
          { claim := state.1, earlier := state.2, constant := constant, quadratic := quadratic }

/-- The first coordinates of the mix are recorded. -/
theorem recorded_batchMix (n : ℕ) : pallasFrame.Recorded (batchMix n) := by
  unfold batchMix
  pallas_recorded

/-- A round of the batch's sumcheck is recorded. -/
theorem recorded_batchRound (layout : PallasLayout) (round : ℕ) (state : Affine × Array Fp) :
    pallasFrame.Recorded (batchRound layout round state) := by
  unfold batchRound
  pallas_recorded

/-- The first rounds of the batch's sumcheck are recorded. -/
theorem recorded_batchRoundsBefore (layout : PallasLayout) (claim : Affine) (i : ℕ) :
    pallasFrame.Recorded (batchRoundsBefore layout claim i) :=
  Frame.Recorded.forIn _ (fun round state => recorded_batchRound layout round state) _

/-- The exchange of the batch's sumcheck before the challenge of a round is recorded. -/
theorem recorded_batchRoundPrefix (layout : PallasLayout) (claim : Affine) (i : ℕ) :
    pallasFrame.Recorded (batchRoundPrefix layout claim i) := by
  unfold batchRoundPrefix
  refine (recorded_batchRoundsBefore layout claim i).bind fun _ => ?_
  pallas_recorded

/-- The last product of the batch is recorded. -/
theorem recorded_batchLast (layout : PallasLayout) (mix : Array Fp)
    (state : Affine × Array Fp) : pallasFrame.Recorded (batchLast layout mix state) := by
  unfold batchLast
  pallas_recorded

/-! ## The mix, as what the exchange sampled -/

/-- **What the first coordinates of the mix are.** Sampling them leaves the products, the
layout and the forms, and there are `n`. Each coordinate is the challenge that the exchange
sampled after the coordinates before it. -/
theorem of_batchMix {n : ℕ} {e last : Exchange} {mix : Array Fp}
    (h : (batchMix n).result O e = .ok (mix, last)) :
    Pallas.Reads e last ∧ mix.size = n
      ∧ ∀ i < n, ∃ (before : Array Fp) (x : Fp), before.toList = mix.toList.take i
        ∧ mix.toList[i]? = some x
        ∧ SampledAfter (batchMix i) O e last (asked (batchMix n) O e) before x := by
  have hloop := result_forIn_cut (O := O)
    (P := fun k (b : Array Fp) (s : Exchange) => Pallas.Reads e s ∧ b.size = k
      ∧ ∀ i < k, ∃ (before : Array Fp) (x : Fp), before.toList = b.toList.take i
        ∧ b.toList[i]? = some x
        ∧ SampledAfter (batchMix i) O e s (asked (batchMix n) O e) before x)
    (fun _ mix => Pallas.challenge >>= fun coordinate =>
      Pure.pure (ForInStep.yield (mix.push coordinate))) (List.range' 0 n) ?_ ?_ h
  · rw [List.length_range'] at hloop
    exact hloop
  · intro k hk b s res s' ⟨hreads, hsize, hnamed⟩ hbefore hturn hasks
    rw [List.length_range'] at hk
    have hbefore' : (batchMix k).result O e = .ok (b, s) := by
      rw [List.take_range'_of_length_ge hk.le] at hbefore
      exact hbefore
    obtain ⟨c, t1, hc, hres⟩ := Step.of_result_bind hturn
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hres
    rw [hres.2] at hc
    have hgrows : s.transcript.history <+: s'.transcript.history :=
      (recorded_pallasChallenge.grows O s _ s' hc).2
    refine ⟨_, hres.1.symm, hreads.trans (Pallas.reads_of_challenge hc),
      by rw [Array.size_push, hsize], fun i hi => ?_⟩
    rw [Array.toList_push]
    by_cases hik : i < k
    · obtain ⟨before, x, hlist, hx, hsampled⟩ := hnamed i hik
      have hlength : i < b.toList.length := by rw [Array.length_toList, hsize]; exact hik
      exact ⟨before, x, by rw [List.take_append_of_le_length hlength.le, hlist],
        by rw [List.getElem?_append_left hlength, hx], hsampled.mono hgrows fun _ hq => hq⟩
    · obtain rfl : i = k := by omega
      have hlength : b.toList.length = i := by rw [Array.length_toList, hsize]
      refine ⟨b, c, by rw [List.take_left' hlength], ?_,
        ⟨s, s', hbefore', hc, List.prefix_refl _, fun q hq => hasks q (mem_asked_bind_left hq)⟩⟩
      rw [List.getElem?_append_right hlength.le, hlength, Nat.sub_self]
      rfl
  · exact ⟨.refl e, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩

/-! ## The rounds, as what the exchange ran -/

/-- **What a round of the batch's sumcheck does**: it reads its two masked coefficients,
samples its challenge, and leaves the claim after the round (`Pallas.batchRoundClaim`) and the
challenges with its own. -/
theorem of_batchRound {layout : PallasLayout} {round : ℕ} {state : Affine × Array Fp}
    {e last : Exchange} {res : ForInStep (Affine × Array Fp)}
    (h : (batchRound layout round state).result O e = .ok (res, last)) :
    ∃ (constant quadratic : Affine) (t1 t2 : Exchange) (x : Fp),
      (Pallas.maskAt (layout.productStart layout.products + 2 * round)).result O e
          = .ok (constant, t1)
        ∧ (Pallas.maskAt (layout.productStart layout.products + 2 * round + 1)).result O t1
          = .ok (quadratic, t2)
        ∧ Pallas.challenge.result O t2 = .ok (x, last)
        ∧ res = .yield (Pallas.batchRoundClaim state.1 (constant, quadratic) x,
          state.2.push x) := by
  unfold batchRound at h
  obtain ⟨constant, t1, hconstant, h⟩ := Step.of_result_bind h
  obtain ⟨quadratic, t2, hquadratic, h⟩ := Step.of_result_bind h
  obtain ⟨x, t3, hx, h⟩ := Step.of_result_bind h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [h.2] at hx
  exact ⟨constant, quadratic, t1, t2, x, hconstant, hquadratic, hx, h.1.symm⟩

/-- The first `n` rounds of the batch's sumcheck sample `n` challenges, and leave the
products, the layout and the forms. -/
theorem of_batchRoundsBefore {layout : PallasLayout} {claim : Affine} {n : ℕ}
    {e last : Exchange} {found : Affine × Array Fp}
    (h : (batchRoundsBefore layout claim n).result O e = .ok (found, last)) :
    found.2.size = n ∧ Pallas.Reads e last := by
  unfold batchRoundsBefore at h
  have hloop := Pallas.result_forIn
    (P := fun passed (b : Affine × Array Fp) (s : Exchange) => b.2.size = passed.length
      ∧ Pallas.Reads e s) _ _ ?_ ?_ h
  · rw [List.length_range'] at hloop
    exact hloop
  · intro passed a b s res s' ⟨hsize, hreads⟩ hres
    obtain ⟨constant, quadratic, t1, t2, x, hconstant, hquadratic, hx, rfl⟩ :=
      of_batchRound hres
    exact ⟨_, rfl, by rw [Array.size_push, hsize, List.length_append]; rfl,
      ((hreads.trans (Pallas.reads_of_maskAt hconstant)).trans
        (Pallas.reads_of_maskAt hquadratic)).trans (Pallas.reads_of_challenge hx)⟩
  · exact ⟨rfl, .refl e⟩

/-- **The rounds of the batch's sumcheck are sound, with the round that went wrong as what the
exchange ran.** Fix the pads and the honest side of a sumcheck of a sum, with at least `n`
rounds. If the claim after the first `n` rounds has, at the pads, the true value after their
challenges, then *either* the claim that the rounds took has the true value, *or* for some
round: the challenge that the exchange sampled is a point where the polynomial that the round
sent agrees with the honest one without being it. The polynomial is the one of the claim
before the round and of the round's two masked coefficients, as the exchange had and read
them. -/
theorem batchRoundsBefore_sound (S : Sumcheck Fp 2) (hS : S.IsSum) (pads : ℕ → Fp)
    {layout : PallasLayout} {claim : Affine} {n : ℕ} (hn : n ≤ S.rounds) {e last : Exchange}
    {found : Affine × Array Fp}
    (h : (batchRoundsBefore layout claim n).result O e = .ok (found, last))
    (hfound : found.1.eval pads = S.claim found.2.toList) :
    claim.eval pads = S.claim []
      ∨ ∃ i < n, ∃ (data : BatchRoundData) (x : Fp),
        SampledAfter (batchRoundPrefix layout claim i) O e last
            (asked (batchRoundsBefore layout claim n) O e) data x
          ∧ data.earlier.size = i
          ∧ x ∈ agreeSet
            (quadraticRound (data.claim.eval pads)
              { constant := data.constant.eval pads, quadratic := data.quadratic.eval pads })
            (S.poly data.earlier.toList) := by
  have hloop := result_forIn_cut (O := O)
    (P := fun k (b : Affine × Array Fp) (s : Exchange) => b.2.size = k
      ∧ (b.1.eval pads = S.claim b.2.toList → claim.eval pads = S.claim []
        ∨ ∃ i < k, ∃ (data : BatchRoundData) (x : Fp),
          SampledAfter (batchRoundPrefix layout claim i) O e s
              (asked (batchRoundsBefore layout claim n) O e) data x
            ∧ data.earlier.size = i
            ∧ x ∈ agreeSet
              (quadraticRound (data.claim.eval pads)
                { constant := data.constant.eval pads, quadratic := data.quadratic.eval pads })
              (S.poly data.earlier.toList)))
    (fun round state => batchRound layout round state) (List.range' 0 n) ?_ ?_ h
  · rw [List.length_range'] at hloop
    exact hloop.2 hfound
  · intro k hk b s res s' ⟨hsize, hsound⟩ hbefore hturn hasks
    rw [List.length_range'] at hk
    have hbefore' : (batchRoundsBefore layout claim k).result O e = .ok (b, s) := by
      rw [List.take_range'_of_length_ge hk.le] at hbefore
      exact hbefore
    have hindex : (List.range' 0 n)[k]'(by rw [List.length_range']; exact hk) = k := by
      rw [List.getElem_range']
      omega
    rw [hindex] at hturn hasks
    obtain ⟨constant, quadratic, t1, t2, x, hconstant, hquadratic, hx, rfl⟩ :=
      of_batchRound hturn
    have hgrows : s.transcript.history <+: s'.transcript.history :=
      ((recorded_batchRound layout k b).grows O s _ s' hturn).2
    refine ⟨_, rfl, by rw [Array.size_push, hsize], fun hnext => ?_⟩
    dsimp only at hnext
    rw [Pallas.batchRoundClaim, Pallas.Affine.eval_addScaled, Pallas.Affine.eval_addScaled,
      Pallas.Affine.eval_scale, Array.toList_push] at hnext
    have hpoly : (quadraticRound (b.1.eval pads)
          { constant := constant.eval pads, quadratic := quadratic.eval pads }).eval x
        = S.claim (b.2.toList ++ [x]) := by
      rw [eval_quadraticRound]
      linear_combination hnext
    have hrs : b.2.toList.length < S.rounds := by
      rw [Array.length_toList, hsize]
      omega
    rcases S.round_of_sum hS hrs (quadraticRound_zero_add_one _ _) hpoly with hclaim | hmem
    · rcases hsound hclaim with hfirst | ⟨i, hi, data, x', hran, hdata, hx'⟩
      · exact .inl hfirst
      · exact .inr ⟨i, by omega, data, x', hran.mono hgrows fun _ hq => hq, hdata, hx'⟩
    · refine .inr ⟨k, by omega,
        { claim := b.1, earlier := b.2, constant := constant, quadratic := quadratic }, x,
        ⟨t2, s', ?_, hx,
        List.prefix_refl _, fun q hq => hasks q ?_⟩, hsize, hmem⟩
      · unfold batchRoundPrefix
        rw [Step.result_bind, hbefore']
        dsimp only
        rw [Step.result_bind, hconstant]
        dsimp only
        rw [Step.result_bind, hquadratic]
        rfl
      · unfold batchRound
        exact mem_asked_bind_right hconstant (mem_asked_bind_right hquadratic
          (mem_asked_bind_left hq))
  · exact ⟨rfl, fun hfirst => .inl hfirst⟩

/-! ## The last product -/

open Pallas in
/-- **What the last product of the batch does.** It asks six forms to be zero: the two of the
operands of the product, the three of its sacrifice, and the product less the claim after the
rounds. The challenge of the sacrifice is one that the exchange sampled. -/
theorem of_batchLast {layout : PallasLayout} {mix : Array Fp} {state : Affine × Array Fp}
    {e last : Exchange} {u : Unit}
    (h : (batchLast layout mix state).result O e = .ok (u, last)) :
    ∃ x y tau d e' : Fp,
      SampledBetween O e last (asked (batchLast layout mix state) O e) tau
        ∧ last.checks = (((e.checks.push
            (operandCheck x (batchSacrificeStart layout) (batchLeft layout state.2.toList))).push
            (operandCheck y (batchSacrificeStart layout + 1)
              (batchRight layout mix.toList state.2.toList)))
            ++ (sacrificeChecks tau d e' (batchSacrificeStart layout)).toArray).push
            ((productForm x y (batchSacrificeStart layout)).addScaled state.1 (-1)) := by
  unfold batchLast at h
  obtain ⟨product, s3, hproduct, h⟩ := Step.of_result_bind h
  obtain ⟨_, s4, hsacrifice, h⟩ := Step.of_result_bind h
  have hc := of_constrain h
  obtain ⟨x, y, hformed, hchecks3, -, -⟩ := of_maskedProduct hproduct
  obtain ⟨tau, d, e', after, htau, hchecks4, -, -⟩ := of_sacrifice hsacrifice
  obtain ⟨hx, -, hquery⟩ := pallasChallenge_state O htau
  have hgrows3 := (recorded_pallasMaskedProduct _ _ _).grows O e _ s3 hproduct
  have hgrows4 := (recorded_pallasSacrifice _).grows O s3 _ s4 hsacrifice
  have hgrowsC := (recorded_pallasConstrain _).grows O s4 _ last h
  refine ⟨x, y, tau, d, e', ⟨s3.transcript, hgrows3.1, hgrows3.2,
    hgrows4.2.trans hgrowsC.2, ?_, hx⟩, ?_⟩
  · unfold batchLast
    refine mem_asked_bind_right hproduct (mem_asked_bind_left ?_)
    unfold Pallas.sacrifice
    exact mem_asked_bind_left hquery
  · rw [hc.1, hchecks4, hchecks3, hformed]

/-! ## The check is sound, with its challenges as what the exchange sampled -/

open Pallas in
/-- **The set of a round of the batch's sumcheck**, for the pads, the mix, the claim before
the round, the challenges of the rounds before and the round's two masked coefficients: the
points where the polynomial that the round sent agrees with the round's polynomial of the
triples' pads without being it. -/
noncomputable def batchRoundSetAt (layout : PallasLayout) (pads : ℕ → Fp) (mix : List Fp)
    (claim : Affine) (earlier : List Fp) (constant quadratic : Affine) : Finset Fp :=
  agreeSet (quadraticRound (claim.eval pads)
      { constant := constant.eval pads, quadratic := quadratic.eval pads })
    ((productSumcheck mix.length (triplePad layout pads 0)
      (fun j => (eqTable mix).getD j 0 * triplePad layout pads 1 j)).poly earlier)

/-- **A round's set of the batch's sumcheck has at most 2 elements**, for a round of the
sumcheck. -/
theorem card_batchRoundSetAt_le (layout : PallasLayout) (pads : ℕ → Fp) {mix : List Fp}
    (claim : Affine) {earlier : List Fp} (hearlier : earlier.length < mix.length)
    (constant quadratic : Affine) :
    (batchRoundSetAt layout pads mix claim earlier constant quadratic).card ≤ 2 :=
  Sumcheck.card_agreeSet_poly_le _ hearlier (natDegree_quadraticRound_le _ _)

/-- **A coordinate of the mix of the batch is in its set**, for the check that the exchange
ran from `e` to `last`: the coordinate is the challenge that the exchange sampled after the
coordinates before it, and it is in the set of the stage's lemma (`Pallas.foldSet`) for
them. -/
def BatchMixHit (O : blake3.Tables) (layout : PallasLayout) (e last : Exchange)
    (pads : ℕ → Fp) : Prop :=
  ∃ i < arity layout.products, ∃ (before : Array Fp) (x : Fp),
    SampledAfter (batchMix i) O e last (asked Pallas.checkBatchedProducts O e) before x
      ∧ before.size = i
      ∧ x ∈ Pallas.foldSet (arity layout.products - i - 1)
        (Pallas.tableAt before.toList (Pallas.tripleErrors layout pads))

/-- **The challenge of a round of the batch's sumcheck is in its set**, for the check that
the exchange ran from `e` to `last`: after the mix, the challenge is the one that the exchange
sampled after the rounds before and the round's two masked coefficients, and it is in the
round's set (`batchRoundSetAt`) for them. -/
def BatchRoundHit (O : blake3.Tables) (layout : PallasLayout) (e last : Exchange)
    (pads : ℕ → Fp) : Prop :=
  ∃ (mix : Array Fp) (mixed : Exchange),
    (batchMix (arity layout.products)).result O e = .ok (mix, mixed)
      ∧ mix.size = arity layout.products
      ∧ ∃ i < arity layout.products, ∃ (data : BatchRoundData) (x : Fp),
        SampledAfter (batchRoundPrefix layout (Pallas.batchClaim layout mix.toList) i) O mixed
            last (asked Pallas.checkBatchedProducts O e) data x
          ∧ data.earlier.size = i
          ∧ x ∈ batchRoundSetAt layout pads mix.toList data.claim data.earlier.toList
            data.constant data.quadratic

/-- **The challenge of the sacrifice of the batch's last product is in its set**, for the
check that the exchange ran from `e` to `last`: the challenge is one that the exchange sampled
between them. -/
def BatchSacrificeHit (O : blake3.Tables) (layout : PallasLayout) (e last : Exchange)
    (pads : ℕ → Fp) : Prop :=
  ∃ tau : Fp, SampledBetween O e last (asked Pallas.checkBatchedProducts O e) tau
    ∧ tau ∈ Pallas.sacrificeSet pads (Pallas.batchSacrificeStart layout)

/-- **The forms that the check of the products in one batch adds**: six, after those that the
exchange had. -/
theorem checks_of_checkBatchedProducts {e last : Exchange} {u : Unit}
    (h : Pallas.checkBatchedProducts.result O e = .ok (u, last)) :
    ∃ added : Array Affine, last.checks = e.checks ++ added ∧ added.size = 6 := by
  rw [checkBatchedProducts_eq, Step.result_bind, Step.result_get] at h
  dsimp only at h
  obtain ⟨mix, s1, hmix, h⟩ := Step.of_result_bind h
  obtain ⟨state, s2, hrounds, hlast⟩ := Step.of_result_bind h
  obtain ⟨hreads1, -, -⟩ := of_batchMix hmix
  obtain ⟨-, hreads2⟩ := of_batchRoundsBefore hrounds
  obtain ⟨x, y, tau, d, e', -, hchecks⟩ := of_batchLast hlast
  refine ⟨(#[Pallas.operandCheck x (Pallas.batchSacrificeStart e.layout)
      (Pallas.batchLeft e.layout state.2.toList),
    Pallas.operandCheck y (Pallas.batchSacrificeStart e.layout + 1)
      (Pallas.batchRight e.layout mix.toList state.2.toList)]
      ++ (Pallas.sacrificeChecks tau d e' (Pallas.batchSacrificeStart e.layout)).toArray).push
      ((Pallas.productForm x y (Pallas.batchSacrificeStart e.layout)).addScaled state.1 (-1)),
    ?_, by simp [Pallas.sacrificeChecks]⟩
  rw [hchecks, hreads2.checks, hreads1.checks, ← Array.toList_inj]
  simp

open Pallas in
/-- **The check of the products in one batch is sound, with its challenges as what the
exchange sampled.** When `checkBatchedProducts` does not refuse, fix pads that the forms of the
exchange hold of after it. Then *either* the triples of all the products are right, *or* a
coordinate of the mix, the challenge of a round of the check's sumcheck or the challenge of
the last product's sacrifice is in its set, each what the exchange sampled after the part of
the check before it. -/
theorem triplesAt_or_sampled_of_checkBatchedProducts {e last : Exchange} {u : Unit}
    (h : checkBatchedProducts.result O e = .ok (u, last)) (pads : ℕ → Fp)
    (hholds : last.Holds pads) :
    TriplesAt e.layout pads 0 e.layout.products
      ∨ BatchMixHit O e.layout e last pads
      ∨ BatchRoundHit O e.layout e last pads
      ∨ BatchSacrificeHit O e.layout e last pads := by
  have heq := checkBatchedProducts_eq
  rw [heq, Step.result_bind, Step.result_get] at h
  dsimp only at h
  obtain ⟨mix, s1, hmix, h⟩ := Step.of_result_bind h
  obtain ⟨state, s2, hrounds, hlast⟩ := Step.of_result_bind h
  obtain ⟨-, hmixSize, hmixNamed⟩ := of_batchMix hmix
  obtain ⟨hpointSize, -⟩ := of_batchRoundsBefore hrounds
  obtain ⟨x, y, tau, d, e', hsampled, hchecks⟩ := of_batchLast hlast
  have hasked1 : ∀ q ∈ asked (batchMix (arity e.layout.products)) O e,
      q ∈ asked checkBatchedProducts O e := by
    intro q hq
    rw [heq, asked_get_bind]
    exact mem_asked_bind_left hq
  have hasked2 : ∀ q ∈ asked (batchRoundsBefore e.layout (batchClaim e.layout mix.toList)
      (arity e.layout.products)) O s1, q ∈ asked checkBatchedProducts O e := by
    intro q hq
    rw [heq, asked_get_bind]
    exact mem_asked_bind_right hmix (mem_asked_bind_left hq)
  have hasked3 : ∀ q ∈ asked (batchLast e.layout mix state) O s2,
      q ∈ asked checkBatchedProducts O e := by
    intro q hq
    rw [heq, asked_get_bind]
    exact mem_asked_bind_right hmix (mem_asked_bind_right hrounds hq)
  have hgrows1 := (recorded_batchMix _).grows O e _ s1 hmix
  have hgrows2 := (recorded_batchRoundsBefore _ _ _).grows O s1 _ s2 hrounds
  have hgrows3 := (recorded_batchLast _ _ _).grows O s2 _ last hlast
  have hx : (operandCheck x (batchSacrificeStart e.layout)
      (batchLeft e.layout state.2.toList)).eval pads = 0 := hholds _ (by rw [hchecks]; simp)
  have hy : (operandCheck y (batchSacrificeStart e.layout + 1)
      (batchRight e.layout mix.toList state.2.toList)).eval pads = 0 :=
    hholds _ (by rw [hchecks]; simp)
  have hsacrifice : ∀ check ∈ sacrificeChecks tau d e' (batchSacrificeStart e.layout),
      check.eval pads = 0 := fun check hcheck => hholds _ (by
    rw [hchecks]
    exact Array.mem_push_of_mem _ (Array.mem_append_right _ (List.mem_toArray.mpr hcheck)))
  have hfinal := hholds _ (by rw [hchecks]; exact Array.mem_push_self)
  rcases tripleAt_or_mem_sacrificeSet hsacrifice with htriple | htau
  swap
  · exact .inr (.inr (.inr ⟨tau, hsampled.mono (hgrows2.1.trans hgrows1.1)
      (hgrows1.2.trans hgrows2.2) (List.prefix_refl _) hasked3, htau⟩))
  have hmixLength : mix.toList.length = arity e.layout.products := by
    rw [Array.length_toList, hmixSize]
  have hpointLength : state.2.toList.length = arity e.layout.products := by
    rw [Array.length_toList, hpointSize]
  have hle : e.layout.products ≤ 2 ^ mix.toList.length := by
    rw [hmixLength]
    exact le_two_pow_arity _
  have hle' : e.layout.products ≤ 2 ^ state.2.toList.length := by
    rw [hpointLength]
    exact le_two_pow_arity _
  rw [Affine.eval_addScaled, eval_productForm hx hy htriple, eval_batchLeft _ _ hle',
    eval_batchRight _ _ hle hle',
    ← claim_productSumcheck_all mix.toList.length _ _ (hpointLength.trans hmixLength.symm)]
    at hfinal
  rcases batchRoundsBefore_sound
      (productSumcheck mix.toList.length (triplePad e.layout pads 0)
        (fun j => (eqTable mix.toList).getD j 0 * triplePad e.layout pads 1 j))
      (isSum_productSumcheck _ _ _) pads (le_of_eq hmixLength.symm) hrounds
      (by linear_combination (-1 : Fp) * hfinal) with hsum | ⟨i, hi, data, c, hran, hdata, hc⟩
  swap
  · exact .inr (.inr (.inl ⟨mix, s1, hmix, hmixSize, i, hi, data, c,
      hran.mono hgrows3.2 hasked2, hdata, hc⟩))
  rw [claim_productSumcheck_nil, eval_batchClaim _ _ hle] at hsum
  have hbatch : ∑ i ∈ Finset.range (2 ^ mix.toList.length),
      (eqTable mix.toList).getD i 0 * tripleErrors e.layout pads i = 0 := by
    simp only [tripleErrors, mul_sub, Finset.sum_sub_distrib]
    rw [hsum, sub_eq_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rcases zeroBelow_or_mem_of_batch hbatch with hzero | ⟨i, hi, hmem⟩
  swap
  · have hi' : i < arity e.layout.products := by
      rw [← hmixLength]
      exact hi
    obtain ⟨before, c, hlist, hc, hran⟩ := hmixNamed i hi'
    have hsize : before.size = i := by
      rw [← Array.length_toList, hlist, List.length_take, hmixLength]
      omega
    refine .inr (.inl ⟨i, hi', before, c, hran.mono (hgrows2.2.trans hgrows3.2) hasked1,
      hsize, ?_⟩)
    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hc
    rw [hlist, ← hc, ← hmixLength]
    exact hmem
  left
  intro j _ hj
  have herror := hzero j (lt_of_lt_of_le hj hle)
  simp only [tripleErrors, triplePad, hj, ↓reduceIte] at herror
  exact sub_eq_zero.mp herror

/-! ## The end of the exchange -/

open Pallas in
/-- **The batch of the forms of `finish` is sound, from the state that the end of the exchange
leaves before its last challenge.** When `finish` does not refuse, the end of the exchange
before the last challenge leaves a state from which that challenge is sampled, behind its proof
of work. Every product has been read. With a batch of the products that state is the one after
their check, and without one it is the state that `finish` starts in. -/
theorem finishPrefix_sound_of_finish {value : Affine} {e last : Exchange} {claim : Claim}
    (h : (finish value).result O e = .ok (claim, last)) :
    ∃ (before : Exchange) (final : Fp),
      finishPrefix.result O e = .ok ((), before)
        ∧ grind.result O before = .ok (final, last)
        ∧ e.products = e.layout.products
        ∧ (e.layout.batched = true → checkBatchedProducts.result O e = .ok ((), before))
        ∧ (e.layout.batched = false → before = e)
        ∧ ∀ (pads : ℕ → Fp) (target : Fp), claim.eval pads = target →
          (value.eval pads = target ∧ before.Holds pads)
            ∨ final ∈ batchSet pads target value before.checks.toList := by
  obtain ⟨hmessages, hproducts, checked, final, hbatched, hplain, hgrind, hsound⟩ :=
    of_finish h
  refine ⟨checked, final, ?_, hgrind, hproducts, fun htrue => ?_, hplain, hsound⟩
  · unfold finishPrefix
    rw [Step.result_bind, Step.result_get]
    dsimp only
    have hcounts : ¬(e.messages ≠ e.layout.messages ∨ e.products ≠ e.layout.products) := by
      simp [hmessages, hproducts]
    simp only [hcounts, ↓reduceIte]
    cases hlayout : e.layout.batched with
    | true =>
      obtain ⟨u, hcheck⟩ := hbatched hlayout
      simp only [↓reduceIte]
      exact hcheck
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hplain hlayout]
      rfl
  · obtain ⟨u, hcheck⟩ := hbatched htrue
    exact hcheck

/-! ## The reduction, with its challenges as what the exchange ran -/

open Pallas in
/-- **`reduce` is sound for the gate's tables, with the challenges of the gate sumcheck and of
the checks of the products' triples as what the exchange ran.** Fix tables for the point
selections that fit, the values of the slots, zero past the weights of the batch, and the pads.
If the claim has at the pads the value of the sum of the slots' values with the weights that
`reduce` leaves, then what the batch leaves, less the sum of the slots' values with its
weights, is the sum of the gate's tables over the cube, or a challenge is in its set. The round
of the gate sumcheck in its set is one that the exchange ran (`GateRoundRan`): the claim before
it, the challenges before it and its masked coefficients are what the part of the gate sumcheck
before the round's challenge returned, and the challenge is the one that the state after that
part gives. Without a batch, the challenge of a product's sacrifice is one that the gate sumcheck
sampled (`SampledBetween`). With a batch, a coordinate of the mix, the challenge of a round
and the challenge of the last sacrifice are what the check of the products sampled
(`BatchMixHit`, `BatchRoundHit`, `BatchSacrificeHit`). The end of the exchange is cut before
its last challenge. -/
theorem gate_claim_or_round_of_reduce {O : blake3.Tables} {r : Relation} {batch batch' : Batch}
    {e last : Exchange} {claim : Claim}
    (h : (reduce r batch).result O e = .ok ((claim, batch'), last))
    (hforms : ProductsHaveForms r) :
    ∃ (linear : Affine) (point : List Fp) (factors : Array Affine) (eta final : Fp)
      (before e1 e2 e3 : Exchange),
      batch' = (project r point eta batch factors linear).1
        ∧ point.length = r.gateRounds
        ∧ factors.size = r.gateDegrees.sum
        ∧ message.result O e = .ok (linear, e1)
        ∧ (gateRounds r ((Affine.public (-batch.constant)).addScaled linear (-1))).result O e1
          = .ok ((point, factors), e2)
        ∧ grind.result O e2 = .ok (eta, e3)
        ∧ finishPrefix.result O e3 = .ok ((), before)
        ∧ grind.result O before = .ok (final, last)
        ∧ before.checks.size = e.checks.size
          + (if e.layout.batched then 2 else 5) * (e.layout.products - e.products) + 1
          + (if e.layout.batched then 6 else 0)
        ∧ ∀ (tables : Relation.Selection → SelectionTables) (slots pads : ℕ → Fp),
          (∀ i, batch.words.size ≤ i → slots i = 0) →
          (∀ selection ∈ r.selections.toList,
            (tables selection).Fit selection batch r.gateRounds slots) →
          claim.eval pads = wordsValue batch'.words slots →
            -batch.constant - wordsValue batch.words slots
                = (tablesSumcheck r.gateRounds r.gateDegree
                  (gateTables r batch.equations tables slots)
                  (length_le_gateDegree r batch.equations tables slots)).claim []
              ∨ (∃ i < r.gateRounds, ∃ (state : Affine × Array Fp) (masked : Array Affine)
                  (x : Fp),
                GateRoundRan r ((Affine.public (-batch.constant)).addScaled linear (-1)) O e1 e2
                    (asked (gateRounds r
                      ((Affine.public (-batch.constant)).addScaled linear (-1))) O e1)
                    i state masked x
                  ∧ r.gateCoordinate x ∈ gateRoundSetAt r batch tables slots pads state.1 state.2.toList masked)
              ∨ (e.layout.batched = false ∧ ∃ j, e.products ≤ j ∧ j < e.layout.products
                ∧ ∃ tau : Fp,
                  SampledBetween O e1 e2 (asked (gateRounds r
                    ((Affine.public (-batch.constant)).addScaled linear (-1))) O e1) tau
                  ∧ tau ∈ sacrificeSet pads (e.layout.productStart j))
              ∨ (e.layout.batched = true ∧ (BatchMixHit O e.layout e3 before pads
                ∨ BatchRoundHit O e.layout e3 before pads
                ∨ BatchSacrificeHit O e.layout e3 before pads))
              ∨ eta ∈ projectionSet (linear.eval pads)
                (sentValues factors pads r.gateDegrees.sum) (wordsValue batch.words slots)
                (tableValues r batch.equations tables slots point)
              ∨ final ∈ batchSet pads (wordsValue batch'.words slots)
                (project r point eta batch factors linear).2 before.checks.toList := by
  obtain ⟨linear, point, factors, eta, e1, e2, e3, hmessage, hgate, hgrind, hfinish, hbatch⟩ :=
    of_reduce h
  subst hbatch
  have hr1 := reads_of_message hmessage
  have hr3 := reads_of_grind hgrind
  have hcut := hgate
  rw [gateRounds_eq] at hcut
  obtain ⟨found, middle, hbefore, hterminal⟩ := Step.of_result_bind hcut
  obtain ⟨hfoundSize, hreads⟩ := of_gateRoundsBefore hbefore
  obtain ⟨terminal, groups, between, hpointEq, hflat, hlengths, -, hchecks, hproducts, -,
    hvalue⟩ := of_gateProducts hterminal
  obtain ⟨hlayout2, -, hcount⟩ := size_checks_of_gateRounds hgate
  obtain ⟨checked, final, hending, hfinal, hall, hbatchedCase, hplain, hbatchSound⟩ :=
    finishPrefix_sound_of_finish hfinish
  have hlayout3 : e3.layout = e.layout := by rw [hr3.layout, hlayout2, hr1.layout]
  rw [hlayout3] at hbatchedCase hplain
  obtain ⟨added, hadded, haddedSize⟩ : ∃ added : Array Affine,
      checked.checks = e2.checks ++ added
        ∧ added.size = if e.layout.batched then 6 else 0 := by
    rcases Bool.eq_false_or_eq_true e.layout.batched with hbatched | hbatched
    · obtain ⟨added, hchecked, hsize⟩ := checks_of_checkBatchedProducts (hbatchedCase hbatched)
      exact ⟨added, by rw [hchecked, hr3.checks], by rw [hsize, hbatched]; rfl⟩
    · exact ⟨#[], by rw [hplain hbatched, hr3.checks, Array.append_empty],
        by rw [hbatched]; rfl⟩
  rw [map_gateDegrees r hforms] at hlengths
  have hpoint : point.length = r.gateRounds := by
    rw [hpointEq, Array.length_toList, hfoundSize]
  have hfactors : factors.size = r.gateDegrees.sum := by
    rw [← Array.length_toList, hflat, List.length_flatten, hlengths]
  have hproducts2 : e2.products = e.layout.products := by
    rw [← hr3.products, hall, hr3.layout, hlayout2, hr1.layout]
  have hsacrificed := sacrificed_of_gateRounds hgate
  refine ⟨linear, point, factors, eta, final, checked, e1, e2, e3, rfl, hpoint, hfactors,
    hmessage, hgate, hgrind, hending, hfinal, ?_, ?_⟩
  · rw [hadded, Array.size_append, haddedSize, hcount, hr1.checks, hr1.layout, hr1.products,
      hproducts2]
  · intro tables slots pads hslots hfit hclaim
    rcases hbatchSound pads _ hclaim with ⟨hprojected, hholds⟩ | hmem
    · have hholds2 : e2.Holds pads := fun check hcheck =>
        hholds check (by rw [hadded]; exact Array.mem_append_left _ hcheck)
      have hchecked : TriplesAt e.layout pads e.products e2.products
          ∨ (e.layout.batched = false ∧ ∃ j, e.products ≤ j ∧ j < e.layout.products
            ∧ ∃ tau : Fp,
              SampledBetween O e1 e2 (asked (gateRounds r
                ((Affine.public (-batch.constant)).addScaled linear (-1))) O e1) tau
              ∧ tau ∈ sacrificeSet pads (e.layout.productStart j))
          ∨ (e.layout.batched = true ∧ (BatchMixHit O e.layout e3 checked pads
            ∨ BatchRoundHit O e.layout e3 checked pads
            ∨ BatchSacrificeHit O e.layout e3 checked pads)) := by
        rcases Bool.eq_false_or_eq_true e.layout.batched with hbatched | hbatched
        · have hsound := triplesAt_or_sampled_of_checkBatchedProducts (hbatchedCase hbatched)
            pads hholds
          rw [hlayout3] at hsound
          rcases hsound with htriples | hhit
          · exact .inl (htriples.mono (Nat.zero_le _) (by rw [hproducts2]))
          · exact .inr (.inr ⟨hbatched, hhit⟩)
        · by_cases hown : ∃ j, e.products ≤ j ∧ j < e.layout.products ∧ ∃ tau : Fp,
              SampledBetween O e1 e2 (asked (gateRounds r
                ((Affine.public (-batch.constant)).addScaled linear (-1))) O e1) tau
              ∧ tau ∈ sacrificeSet pads (e.layout.productStart j)
          · exact .inr (.inl ⟨hbatched, hown⟩)
          · refine .inl fun j hfirst hlast => ?_
            rcases hsacrificed.sound (by rw [hr1.layout]; exact hbatched) pads hholds2 j
                (by rw [hr1.products]; exact hfirst) hlast with htriple | ⟨tau, hsampled, hmem⟩
            · rwa [hr1.layout] at htriple
            · rw [hr1.layout] at hmem
              exact absurd ⟨j, hfirst, by rw [← hproducts2]; exact hlast, tau, hsampled, hmem⟩
                hown
      rcases hchecked with htriple | hown | hhit
      · rcases eq_or_mem_of_project r point eta batch factors linear tables pads hslots hpoint
          hforms hfit hprojected with ⟨hlinear, hvalues⟩ | heta
        · have hbetween : between.Holds pads := fun check hcheck =>
            hholds2 check (by rw [hchecks]; exact Array.mem_push_of_mem _ hcheck)
          have hzero := hholds2 _ (by rw [hchecks]; exact Array.mem_push_self)
          have hsum := hvalue pads hbetween (by
            rw [hreads.layout, hreads.products, hr1.layout, hr1.products, ← hproducts]
            exact htriple)
          rw [Affine.eval_addScaled, hsum,
            sum_prod_eq_claim r batch.equations tables slots pads hflat hlengths hpoint hvalues,
            hpointEq] at hzero
          rcases gateRoundsBefore_sound
              (tablesSumcheck r.gateRounds r.gateDegree
                (gateTables r batch.equations tables slots)
                (length_le_gateDegree r batch.equations tables slots))
              (isSum_tablesSumcheck _ _ _ _) pads (le_of_eq rfl) hbefore
              (by linear_combination (-1 : Fp) * hzero) with
            hfirst | ⟨i, hi, state, masked, x, hran, hx⟩
          · refine .inl (Eq.trans ?_ hfirst)
            rw [Affine.eval_addScaled, Affine.eval_public, hlinear]
            ring
          · refine .inr (.inl ⟨i, hi, state, masked, x, hran.mono ?_ fun q hq => ?_, hx⟩)
            · exact ((recorded_gateProducts r found).grows O middle _ e2 hterminal).2
            · rw [gateRounds_eq]
              exact mem_asked_bind_left hq
        · exact .inr (.inr (.inr (.inr (.inl heta))))
      · exact .inr (.inr (.inl hown))
      · exact .inr (.inr (.inr (.inl hhit)))
    · exact .inr (.inr (.inr (.inr (.inr hmem))))

end PQZcash.Hinoki.Composition
