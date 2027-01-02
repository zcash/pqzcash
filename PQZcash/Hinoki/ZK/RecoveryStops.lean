module

public import PQZcash.Hinoki.ZK.RecoveryRomPass
public import PQZcash.Hinoki.ZK.RustDecoderBias

@[expose] public section

/-!
# The stops of the step list at Recovery

One attempt of the designed prover fails when its pin solve fails, when its step list stops in
public, or when the public check fails (`Recovery.doneFailProb_eq_split`). This file bounds the
second term, `Recovery.stepStopProb`. It is about completeness of the retry policy. It proves
no hiding statement.

## Which steps stop

The verifier's rules are `Recovery.rule` (`Replay.lean`). A rule of a step with additive pads
or with XOR pads never stops, and neither does a rule of a step with coins but the point
below: work nonces are not modelled. Trace packing does not stop in the simulator. Without
the layers checked at one point (`Profile.pointTrees`) the only stops are those of a product
with a sacrifice, whose challenge is one coin, and which stops exactly when that challenge is
zero (`Triple.reply`). They are:

* `batchTerminal`, and `productOperands` when the products are not batched: a challenge of
  the Pallas base field. The Rust returns `None` there
  (`proof/reductions/masked_pallas.rs:274-277`), and the prover returns the error
  `"masked Pallas gate and lookup checks failed"` (`proof/prover.rs:68-76`).
* `gkrChildren e` for each layer and `gateChildren`: a challenge of `F128`. The Rust returns
  `None` there (`pcs/gkr/transcript_masks.rs:174-177`).

The profile of Recovery is batched, so its steps `productOperands` do not stop.

These zero challenges are not the zero coins of the opening: a zero fold challenge or
batching scalar of the opening is rejected inside the public check (`zeroBad`) and counted in
`checkFailProb`.

With the layers checked at one point the layers have no sacrifice, and the point `gkrPoint`,
a challenge of `F128`, stops when it is one of the `2 * (rowsLog + 1) + 1` nodes
(`Interpolated.pointRule`). So `f128Stops` counts values of a challenge on which a step
stops, not sacrifices, and `f128Zero` is the largest probability of one value.

## Results

* `Schedule.simLaw_not_tapeContinues_le`: a union bound over the steps of a list.
* `Recovery.stepStopProb_le`: for the replay of Hinoki and any laws of the coins, the step
  list stops with probability at most the number of Pallas sacrifices times the probability
  of a zero Pallas challenge, plus the number of values of an `F128` challenge on which a step
  stops (one for each sacrifice, one for each node of the point when the layers are checked
  at one point) times the largest probability of one value of an `F128` challenge.
* `Recovery.recovery_stopCounts`: Recovery has `1` Pallas sacrifice and `18` of `F128`.
* `RustDecoder.rustDecoder_f128Zero`, `rustDecoder_pallasZero`: for the decoder of the Rust
  every value of a challenge of `F128` has probability `1 / 2 ^ 128` exactly, so `f128Zero` is
  that number, and a Pallas challenge is zero with the probability that an integer below
  `2 ^ 512` reduces to zero.
* `RustDecoder.recovery_stepStop_prob_le`: at Recovery the step list stops with probability
  at most `18 / 2 ^ 128` plus that probability, and
  `RustDecoder.recovery_stepStop_card_prob_le` bounds it by `19 / 2 ^ 128 + 1 / 2 ^ 258` for
  a base field with between `2 ^ 128` and `2 ^ 256` elements.

The bound is a union bound, so it is not exact: the stops after a first stop are counted.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle
open scoped ENNReal

/-! ## The marginals of an independent pair -/

section Marginals

variable {α β : Type*}

/-- The first component of an independent pair has the first law. -/
theorem prodLaw_map_fst (p : PMF α) (q : PMF β) : (prodLaw p q).map Prod.fst = p := by
  rw [prodLaw_map]
  have h : ∀ a : α, (q.map fun _ => a) = PMF.pure a := fun a => PMF.map_const q a
  simp only [h, PMF.bind_pure]

/-- The second component of an independent pair has the second law. -/
theorem prodLaw_map_snd (p : PMF α) (q : PMF β) : (prodLaw p q).map Prod.snd = q := by
  rw [prodLaw_map]
  have h : (q.map fun b => b) = q := PMF.map_id q
  simp only [h, PMF.bind_const]

/-- An event of the first component of an independent pair has its probability under the
first law. -/
theorem prodLaw_toOuterMeasure_fst (p : PMF α) (q : PMF β) (A : Set α) :
    (prodLaw p q).toOuterMeasure (Prod.fst ⁻¹' A) = p.toOuterMeasure A := by
  rw [← PMF.toOuterMeasure_map_apply, prodLaw_map_fst]

/-- An event of the second component of an independent pair has its probability under the
second law. -/
theorem prodLaw_toOuterMeasure_snd (p : PMF α) (q : PMF β) (B : Set β) :
    (prodLaw p q).toOuterMeasure (Prod.snd ⁻¹' B) = q.toOuterMeasure B := by
  rw [← PMF.toOuterMeasure_map_apply, prodLaw_map_snd]

/-- A union bound for an independent pair: an event of the first component or an event of the
second. -/
theorem prodLaw_fst_or_snd_le (p : PMF α) (q : PMF β) (A : Set α) (B : Set β) :
    (prodLaw p q).toOuterMeasure {t | t.1 ∈ A ∨ t.2 ∈ B} ≤
      p.toOuterMeasure A + q.toOuterMeasure B := by
  have hset : {t : α × β | t.1 ∈ A ∨ t.2 ∈ B} = Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B := rfl
  rw [hset, ← prodLaw_toOuterMeasure_fst p q A, ← prodLaw_toOuterMeasure_snd p q B]
  exact MeasureTheory.measure_union_le _ _

end Marginals

/-! ## A union bound over a step list -/

namespace Schedule

section Stops

variable {Φ Γ : Type} {𝔖 : Sorts Φ Γ} [𝔖.Finite] {Q Why : Type}
  (ν : (c : Γ) → PMF (𝔖.Coin c))

/-- A step whose rule never stops has no coins on which it stops. -/
theorem Kind.stop_le_zero {k : Kind Φ Γ} (rule : k.Rule 𝔖 Q Why)
    (h : ∀ q c, k.Continues rule q c) :
    (k.simLaw ν).toOuterMeasure {c | ¬ ∀ q, k.Continues rule q c} ≤ 0 := by
  rw [show {c : k.SimCoin 𝔖 | ¬ ∀ q, k.Continues rule q c} = ∅ from
    Set.eq_empty_of_forall_notMem fun c hc => hc fun q => h q c]
  exact MeasureTheory.measure_empty.le

/-- **A product with a sacrifice stops with at most the probability that its challenge is in
`Z`**, when its rule gives a zero challenge only on coins in `Z`. -/
theorem Kind.stop_triple_le (φ : Φ) (c : Γ)
    (rule : (Kind.triple φ c : Kind Φ Γ).Rule 𝔖 Q Why) (Z : Set (𝔖.Coin c))
    (h : ∀ q m s, rule q m s = 0 → s ∈ Z) :
    ((Kind.triple φ c : Kind Φ Γ).simLaw ν).toOuterMeasure
        {t | ¬ ∀ q, (Kind.triple φ c : Kind Φ Γ).Continues rule q t} ≤
      (ν c).toOuterMeasure Z := by
  rw [← prodLaw_toOuterMeasure_snd
    (prodLaw (uniform (𝔖.El φ × 𝔖.El φ)) (uniform (𝔖.El φ × 𝔖.El φ))) (ν c) Z]
  refine MeasureTheory.OuterMeasure.mono _ fun t ht => ?_
  obtain ⟨q, hq⟩ := not_forall.mp ht
  exact h q _ _ (not_not.mp hq)

variable {L : Type} {kind : L → Kind Φ Γ} {Stmt HC Hd Pins Data : Type} [AddCommGroup Data]
  [Module 𝔖.B Data]

/-- **A union bound over a step list.** If the rule of step `l` stops, from some public state,
with probability at most `b l` over the simulator's coins of the step, then some rule of the
list stops on the simulator's tape with probability at most the sum of `b` over the list. -/
theorem simLaw_not_tapeContinues_le (R : Replay 𝔖 kind Stmt HC Hd Pins Why Data)
    (ν : Laws 𝔖 HC) (b : L → ℝ≥0∞)
    (hb : ∀ l, ((kind l).simLaw ν.coin).toOuterMeasure
      {c | ¬ ∀ q, (kind l).Continues (R.rule l) q c} ≤ b l) :
    ∀ sch : List L,
      (simLaw ν sch).toOuterMeasure {t | ¬ TapeContinues R sch t} ≤ (sch.map b).sum
  | [] => by
    rw [show {t : SimTape 𝔖 kind ([] : List L) | ¬ TapeContinues R [] t} = ∅ from
      Set.eq_empty_of_forall_notMem fun t ht => ht trivial]
    exact (MeasureTheory.measure_empty).le.trans zero_le
  | l :: r => by
    rw [List.map_cons, List.sum_cons]
    refine le_trans ?_ (add_le_add (hb l) (simLaw_not_tapeContinues_le R ν b hb r))
    change (prodLaw ((kind l).simLaw ν.coin) (simLaw ν r)).toOuterMeasure _ ≤ _
    refine le_trans (MeasureTheory.OuterMeasure.mono _ fun t ht => ?_)
      (prodLaw_fst_or_snd_le _ _ _ _)
    by_contra hcon
    exact ht ⟨not_not.mp fun h => hcon (Or.inl h), not_not.mp fun h => hcon (Or.inr h)⟩

end Stops

end Schedule

/-! ## The stops of the Recovery proof -/

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS

section Rules

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Why Q : Type}

/-- The number of sacrifices of step `l` with a challenge of the Pallas base field. -/
def pallasStops (p : Profile) : Label → ℕ
  | .productOperands _ _ => if p.batched then 0 else 1
  | .batchTerminal => 1
  | _ => 0

/-- The number of values of a challenge of `F128` on which step `l` stops: one for a sacrifice,
which stops on a zero challenge, and the number of nodes for the point at which the layers of
the product trees are checked, which stops on a node. -/
def f128Stops (p : Profile) : Label → ℕ
  | .gkrChildren _ => 1
  | .gateChildren => 1
  | .gkrPoint => if p.pointTrees then 2 * (p.rowsLog + 1) + 1 else 0
  | _ => 0

/-- The number of sacrifices of the step list with a challenge of the Pallas base field. -/
def pallasStopCount (p : Profile) : ℕ := ((schedule p).map (pallasStops p)).sum

/-- The number of values of a challenge of `F128` on which a step of the list stops: its
sacrifices with a challenge of `F128`, and the nodes of its point. -/
def f128StopCount (p : Profile) : ℕ := ((schedule p).map (f128Stops p)).sum

variable (ν : (c : CoinCode) → PMF ((sorts Fp Fq2).Coin c))

/-- The probability that a challenge of one element of the Pallas base field is zero. -/
noncomputable def pallasZero : ℝ≥0∞ := (ν (.pallas 1)).toOuterMeasure {s : Fin 1 → Fp | s 0 = 0}

/-- The largest probability of one value of a challenge of one element of `F128`. It bounds
the probability that the challenge is zero, which stops a sacrifice, and the probability that
it is a given node, which stops the point. For a uniform challenge every value has this
probability. -/
noncomputable def f128Zero : ℝ≥0∞ :=
  ⨆ x : F128, (ν (.f128 1)).toOuterMeasure {s : Fin 1 → F128 | s 0 = x}

/-- The bound on the stop of step `l`: the probability of a zero challenge for a product with
a sacrifice, the number of nodes times the largest probability of one value for the point of
the product trees, and `0` for every other step. -/
noncomputable def stopBound (p : Profile) : Label → ℝ≥0∞
  | .productOperands _ _ => if p.batched then 0 else pallasZero ν
  | .batchTerminal => pallasZero ν
  | .gkrChildren _ => f128Zero ν
  | .gateChildren => f128Zero ν
  | .gkrPoint => (if p.pointTrees then 2 * (p.rowsLog + 1) + 1 else 0 : ℕ) * f128Zero ν
  | _ => 0

/-- The step of a product stops with probability `0` when the products are batched, and with
at most the probability of a zero Pallas challenge otherwise. -/
theorem product_stop_le (b : Bool) :
    ((if b then Kind.mask FieldCode.pallas 2 CoinCode.none
        else Kind.triple FieldCode.pallas (CoinCode.pallas 1) :
          Kind FieldCode CoinCode).simLaw ν).toOuterMeasure
        {c | ¬ ∀ q : Q, (if b then Kind.mask FieldCode.pallas 2 CoinCode.none
          else Kind.triple FieldCode.pallas (CoinCode.pallas 1) :
            Kind FieldCode CoinCode).Continues
              (productRule (Fp := Fp) (Fq2 := Fq2) (Why := Why) b Q) q c} ≤
      if b then 0 else pallasZero ν := by
  cases b
  · exact Kind.stop_triple_le ν FieldCode.pallas (CoinCode.pallas 1) _
      {s : Fin 1 → Fp | s 0 = 0} fun _ _ _ hs => hs
  · exact Kind.stop_le_zero ν _ fun _ _ => rfl

/-- **The point of the product trees stops with probability at most the number of nodes times
the largest probability of one value**, and never when the layers are not checked at one point.
It is a union bound over the nodes. -/
theorem point_stop_le (p : Profile) :
    ((kind p .gkrPoint).simLaw ν).toOuterMeasure
        {c | ¬ ∀ q : Q, (kind p .gkrPoint).Continues
          (rule (Fp := Fp) (Fq2 := Fq2) (Why := Why) p Q .gkrPoint) q c} ≤
      stopBound ν p .gkrPoint := by
  change (ν (.f128 1)).toOuterMeasure
      {c : Fin 1 → F128 | ¬ ∀ _ : Q, (if p.pointTrees then
        Interpolated.pointRule (Why := Why) p.treeNodes (c 0) else none) = none} ≤
    (if p.pointTrees then 2 * (p.rowsLog + 1) + 1 else 0 : ℕ) * f128Zero ν
  cases hpt : p.pointTrees
  · rw [show {c : Fin 1 → F128 | ¬ ∀ _ : Q, (if false = true then
        Interpolated.pointRule (Why := Why) p.treeNodes (c 0) else none) = none} = ∅ from
      Set.eq_empty_of_forall_notMem fun c hc => hc fun _ => rfl]
    exact (MeasureTheory.measure_empty (μ := (ν (.f128 1)).toOuterMeasure)).le.trans zero_le
  · have hsub : {c : Fin 1 → F128 | ¬ ∀ _ : Q, (if true = true then
        Interpolated.pointRule (Why := Why) p.treeNodes (c 0) else none) = none} ⊆
        ⋃ j : Fin (2 * (p.rowsLog + 1) + 1), {s : Fin 1 → F128 | s 0 = p.treeNodes j} := by
      intro c hc
      by_contra hno
      refine hc fun _ => ?_
      simp only [↓reduceIte]
      exact (Interpolated.pointRule_eq_none_iff (Why := Why) _ _).mpr fun j hj =>
        hno (Set.mem_iUnion.mpr ⟨j, hj⟩)
    refine (MeasureTheory.measure_mono hsub).trans
      ((MeasureTheory.measure_iUnion_fintype_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun j _ => le_iSup
      (fun x : F128 => (ν (.f128 1)).toOuterMeasure {s : Fin 1 → F128 | s 0 = x})
      (p.treeNodes j)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ↓reduceIte]
    rfl

/-- **Each rule of the Recovery proof stops with probability at most `stopBound`**, from any
public state: a product with a sacrifice stops on a zero challenge, and the point of the product
trees on a node. No other step stops. -/
theorem rule_stop_le (p : Profile) (l : Label) :
    ((kind p l).simLaw ν).toOuterMeasure
        {c | ¬ ∀ q : Q, (kind p l).Continues
          (rule (Fp := Fp) (Fq2 := Fq2) (Why := Why) p Q l) q c} ≤ stopBound ν p l := by
  cases l with
  | slack => exact Kind.stop_le_zero ν _ fun _ _ => trivial
  | headerWork => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | pallasLinear => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | pallasRound _ => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | terminalFactor _ _ => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | productOperands _ _ => exact product_stop_le ν p.batched
  | projection => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | batchMix => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | batchRound _ => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | batchTerminal =>
    exact Kind.stop_triple_le ν FieldCode.pallas (CoinCode.pallas 1) _
      {s : Fin 1 → Fp | s 0 = 0} fun _ _ _ hs => hs
  | pallasFinal => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | columns => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | fp64Round _ => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | context => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | folds => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | pallasQuotient => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | fingerprintQuotients => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | coordinateQuotients => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | gkrRound _ _ => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | gkrChildren _ =>
    exact (Kind.stop_triple_le ν FieldCode.f128 (CoinCode.f128 1) _
      {s : Fin 1 → F128 | s 0 = 0} fun _ _ _ hs => hs).trans
        (le_iSup (fun x : F128 => (ν (.f128 1)).toOuterMeasure {s : Fin 1 → F128 | s 0 = x}) 0)
  | gkrJoin _ => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | gkrFinish => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | gateBatch => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | gateClaim => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | gateRound _ => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | gateChildren =>
    exact (Kind.stop_triple_le ν FieldCode.f128 (CoinCode.f128 1) _
      {s : Fin 1 → F128 | s 0 = 0} fun _ _ _ hs => hs).trans
        (le_iSup (fun x : F128 => (ν (.f128 1)).toOuterMeasure {s : Fin 1 → F128 | s 0 = x}) 0)
  | gateEta => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | gateFinish => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | bindingSeed => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | batchBeta => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | openingRound _ => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | trace => exact Kind.stop_le_zero ν _ fun _ _ => ⟨_, _, rfl, rfl⟩
  | productPair _ _ => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | pallasPoint => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | pallasEvals => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | gkrKids _ => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | gkrPoint => exact point_stop_le ν p
  | gkrEvals => exact Kind.stop_le_zero ν _ fun _ _ => rfl
  | gkrFinishPoint => exact Kind.stop_le_zero ν _ fun _ _ => rfl

omit [Fintype Fp] [Fintype Fq2] in
/-- The bound of a step is its number of Pallas sacrifices times the probability of a zero
Pallas challenge, plus its number of stopping values of an `F128` challenge (`f128Stops`:
sacrifices and nodes of the point) times the largest probability of one value. -/
theorem stopBound_eq (p : Profile) (l : Label) :
    stopBound ν p l = pallasStops p l * pallasZero ν + f128Stops p l * f128Zero ν := by
  cases l <;> simp [stopBound, pallasStops, f128Stops]

omit [Fintype Fp] [Fintype Fq2] in
/-- The bounds of a list of steps add to its number of Pallas sacrifices times the probability
of a zero Pallas challenge, plus its number of stopping values of an `F128` challenge times
the largest probability of one value. -/
theorem sum_stopBound (p : Profile) :
    ∀ steps : List Label, (steps.map (stopBound ν p)).sum =
      ((steps.map (pallasStops p)).sum : ℕ) * pallasZero ν +
        ((steps.map (f128Stops p)).sum : ℕ) * f128Zero ν
  | [] => by simp
  | l :: r => by
    rw [List.map_cons, List.sum_cons, sum_stopBound p r, stopBound_eq, List.map_cons,
      List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_add, add_mul, add_mul]
    exact add_add_add_comm _ _ _ _

end Rules

section Sim

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd Why : Type} {OC : Type*} {p : Profile} {words : ℕ}
  {G : Geometry} {S : Placement G}
  (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd (Fin G.pins → F128) Why (Data p words))
  (ν : Laws (sorts Fp Fq2) HC) (D : LayoutS.DataLayout S (DataIdx p words))
  (F : Frame F128 G Hd OC) (piv : Fin G.pins → S.PadIdx) (ν' : PMF OC)
  (good : Hd → (Fin G.pins → F128) → FinalPub p Fp Fq2 Stmt Hd G OC → Bool)

/-- **The step list of a simulated attempt stops only on a tape on which some rule stops.**
`stepStopProb` is at most the probability, over the simulator's tape of the step list alone,
that some rule stops from some public state. -/
theorem stepStopProb_le_tape (x : Stmt) :
    stepStopProb R ν D F piv ν' good x ≤
      (Schedule.simLaw ν (schedule p)).toOuterMeasure
        {t | ¬ TapeContinues R (schedule p) t} := by
  have hmarg : (attemptSimulator R ν D F piv ν' good).coins.map
      (Prod.fst ∘ Prod.fst ∘ Prod.snd ∘ Prod.snd) = Schedule.simLaw ν (schedule p) := by
    change (prodLaw ν.header (prodLaw (uniform (Fin G.pins → F128))
      (prodLaw (prodLaw (Schedule.simLaw ν (schedule p)) ν') (uniform (S.PadIdx → F128))))).map
        (Prod.fst ∘ Prod.fst ∘ Prod.snd ∘ Prod.snd) = _
    rw [← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, prodLaw_map_snd, prodLaw_map_snd,
      prodLaw_map_fst, prodLaw_map_fst]
  rw [stepStopProb, Simulator.law, PMF.toOuterMeasure_map_apply, ← hmarg,
    PMF.toOuterMeasure_map_apply]
  refine MeasureTheory.OuterMeasure.mono _ fun c hc htc => ?_
  obtain ⟨hc₀, h, ⟨t, oc⟩, z⟩ := c
  obtain ⟨pub, hpub⟩ := simulate_isDone R (schedule p)
    (start (sorts Fp Fq2) (kind p) x (R.header x hc₀) h) t htc
  change prefixStopped (R.header x hc₀,
    (pivotSolve (F.J (R.header x hc₀) ∘ₗ LayoutS.P S) piv).map _) = true at hc
  cases hs : pivotSolve (F.J (R.header x hc₀) ∘ₗ LayoutS.P S) piv with
  | none =>
    rw [hs] at hc
    exact Bool.false_ne_true hc
  | some ci =>
    rw [hs, Option.map_some] at hc
    unfold Interactive.simFinish at hc
    change prefixStopped (R.header x hc₀, some (h,
      ((simulate R (schedule p) (start (sorts Fp Fq2) (kind p) x (R.header x hc₀) h) t).map
        fun pub => (R.header x hc₀, pub, oc)).map _)) = true at hc
    rw [hpub] at hc
    exact Bool.false_ne_true hc

end Sim

section Replay

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd Why : Type} {OC : Type*} {p : Profile} {G : Geometry}
  {S : Placement G} {header : Stmt → HC → Hd}
  (P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)) (ν : Laws (sorts Fp Fq2) HC)
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (F : Frame F128 G Hd OC)
  (piv : Fin G.pins → S.PadIdx) (ν' : PMF OC)
  (good : Hd → (Fin G.pins → F128) → FinalPub p Fp Fq2 Stmt Hd G OC → Bool)

/-- **The step list of one simulated attempt of the Recovery proof stops with probability at
most `pallasStopCount p * pallasZero + f128StopCount p * f128Zero`**: the Pallas sacrifices
times the probability of a zero Pallas challenge, plus the stopping values of an `F128`
challenge times the largest probability of one value. `f128StopCount` counts one value for
each sacrifice with an `F128` challenge and one for each node of the point when the layers are
checked at one point. For the replay of Hinoki, any laws of the coins, any layout, frame,
pivots and check. It is a union bound. This is completeness of the retry policy of the
designed prover. -/
theorem stepStopProb_le (x : Stmt) :
    stepStopProb (replay (Why := Why) P header) ν D F piv ν' good x ≤
      pallasStopCount p * pallasZero ν.coin + f128StopCount p * f128Zero ν.coin := by
  refine (stepStopProb_le_tape (replay (Why := Why) P header) ν D F piv ν' good x).trans ?_
  refine (simLaw_not_tapeContinues_le (replay (Why := Why) P header) ν (stopBound ν.coin p)
    (fun l => rule_stop_le ν.coin p l) (schedule p)).trans_eq ?_
  rw [sum_stopBound]
  rfl

end Replay

/-! ### The counts of Recovery -/

/-- The unused committed bits change no count of sacrifices. -/
theorem stopCounts_slackBits (p : Profile) (s : ℕ) :
    pallasStopCount { p with slackBits := s } = pallasStopCount p ∧
      f128StopCount { p with slackBits := s } = f128StopCount p := by
  have hk : pallasStops { p with slackBits := s } = pallasStops p :=
    funext fun l => by cases l <;> rfl
  have hf : f128Stops { p with slackBits := s } = f128Stops p :=
    funext fun l => by cases l <;> rfl
  exact ⟨congrArg (fun f => ((schedule p).map f).sum) hk,
    congrArg (fun f => ((schedule p).map f).sum) hf⟩

/-- **Recovery has one sacrifice with a Pallas challenge and 18 with a challenge of `F128`**,
for the gate groups `[2, 3, 4, 5, 3]`: the terminal product of the batch, the children of the
17 layers of the GKR, and the children of the gate. -/
theorem recovery_stopCounts (slackBits : ℕ) :
    pallasStopCount (Profile.recovery [2, 3, 4, 5, 3] slackBits) = 1 ∧
      f128StopCount (Profile.recovery [2, 3, 4, 5, 3] slackBits) = 18 := by
  rw [show Profile.recovery [2, 3, 4, 5, 3] slackBits =
      { Profile.recovery [2, 3, 4, 5, 3] 0 with slackBits := slackBits } from rfl,
    (stopCounts_slackBits _ _).1, (stopCounts_slackBits _ _).2]
  decide +kernel

end Recovery

/-! ## The decoder of the Rust -/

namespace RustDecoder

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Recovery BlockField
  Sampling

section Laws

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {header : Stmt → HC → Hd} {G : Geometry}
  (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2) (β : ℕ → F128) (k : ℕ)
  [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁) (hq₁ : G.queries₁ ≤ 2 ^ h₂)
  (p : Profile)

local notation "ℰ" => rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p

/-- The first of one uniform element is uniform. -/
theorem map_uniform_fin_one (X : Type) [Fintype X] [Nonempty X] :
    (uniform (Fin 1 → X)).map (fun s => s 0) = uniform X :=
  map_uniform_equiv (Equiv.funUnique (Fin 1) X)

omit [Fintype Fp] [Fintype Fq2] in
/-- **Every value of a challenge of `F128` of the decoder of the Rust has probability
`1 / 2 ^ 128`**, so `f128Zero`, the largest of them, is that number; in particular the
challenge is zero with that probability. It is exact: 16 bytes of a sample are a uniform
element of `F128`. -/
theorem rustDecoder_f128Zero : f128Zero (ℰ).laws.coin = 1 / 2 ^ 128 := by
  rw [f128Zero, rustDecoder_laws_f128]
  have hone : ∀ x : F128,
      (uniform (Fin 1 → F128)).toOuterMeasure {s : Fin 1 → F128 | s 0 = x} = 1 / 2 ^ 128 := by
    intro x
    have hset : {s : Fin 1 → F128 | s 0 = x} = (fun s : Fin 1 → F128 => s 0) ⁻¹' {x} := rfl
    rw [hset, ← PMF.toOuterMeasure_map_apply, map_uniform_fin_one,
      PMF.toOuterMeasure_apply_singleton, uniform_apply, F128.card, one_div]
    norm_num
  exact (iSup_congr hone).trans iSup_const

omit [Fintype Fq2] in
/-- **A Pallas challenge of the decoder of the Rust is zero with the probability that an
integer below `2 ^ 512` reduces to zero**: the 64 bytes of its two samples, read as a
little-endian integer and reduced, as the Rust samples a Pallas challenge. -/
theorem rustDecoder_pallasZero :
    pallasZero (ℰ).laws.coin = (castLaw (2 ^ 512) Fp).toOuterMeasure {0} := by
  have hset : {s : Fin 1 → Fp | s 0 = 0} = (fun s : Fin 1 → Fp => s 0) ⁻¹' {0} := rfl
  rw [pallasZero, hset, ← PMF.toOuterMeasure_map_apply, rustDecoder_laws_pallas_one]

omit [DecidableEq Fp] in
/-- **An integer below `2 ^ 512` reduces to zero in a field with `q` elements with probability
at most `1 / q` plus the error of the reduction.** Condition: `Fp` has characteristic `q` and
`q` elements. -/
theorem castLaw_zero_le (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) :
    (castLaw (2 ^ 512) Fp).toOuterMeasure {0} ≤ (q : ℝ≥0∞)⁻¹ + sampleError (2 ^ 512) q := by
  have h := (castLaw_error_bound (2 ^ 512) Fp q hK {0}).1
  rw [PMF.toOuterMeasure_apply_singleton (uniform Fp), uniform_apply, hK] at h
  exact h

omit [DecidableEq Fp] in
/-- For a field with between `2 ^ 128` and `2 ^ 256` elements, an integer below `2 ^ 512`
reduces to zero with probability at most `1 / 2 ^ 128 + 1 / 2 ^ 258`. -/
theorem castLaw_zero_le_of_card (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q)
    (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256) :
    (castLaw (2 ^ 512) Fp).toOuterMeasure {0} ≤ 1 / 2 ^ 128 + 1 / 2 ^ 258 := by
  refine (castLaw_zero_le q hK).trans (add_le_add ?_ ?_)
  · rw [one_div]
    refine ENNReal.inv_le_inv.mpr ?_
    exact_mod_cast hlo
  · refine (sampleError_le (2 ^ 512) q).trans ?_
    rw [one_div]
    have h4 : (4 : ℝ≥0∞) * ((2 ^ 512 : ℕ) : ℝ≥0∞) = ((4 * 2 ^ 512 : ℕ) : ℝ≥0∞) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
    rw [h4]
    refine natCast_div_le_inv_two_pow
      (Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))) ?_
    calc q * 2 ^ 258 ≤ 2 ^ 256 * 2 ^ 258 := Nat.mul_le_mul_right _ hhi
      _ = 4 * 2 ^ 512 := by rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add, ← pow_add]

end Laws

section Stops

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd Why : Type} {header : Stmt → HC → Hd} {G : Geometry}
  {S : Placement G} (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2) (β : ℕ → F128)
  (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) {slackBits : ℕ}
  {P : Compiled (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fq2 Stmt Hd
    (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx (Profile.recovery [2, 3, 4, 5, 3] slackBits)
    P.witnessWords)) (piv : Fin G.pins → S.PadIdx)

local notation "ℰ" => rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁
  (Profile.recovery [2, 3, 4, 5, 3] slackBits)

/-- **The step list of one attempt of the designed prover stops with probability at most
`18 / 2 ^ 128` plus the probability of a zero Pallas challenge, at the profile of Recovery.**
For the decoder of the Rust, the gate groups `[2, 3, 4, 5, 3]`, and any geometry, placement,
layout, pivots and header reading. No hypothesis. It is a union bound over the 19 sacrifices.
This is completeness of the retry policy of the designed prover. -/
theorem recovery_stepStop_prob_le (x : Stmt) :
    stepStopProb (replay (Why := Why) P header) (ℰ).laws D (ℰ).frame piv
        (uniform (Fin G.groups → Fin k → Block)) ((ℰ).good (Why := Why) D) x ≤
      (castLaw (2 ^ 512) Fp).toOuterMeasure {0} + 18 / 2 ^ 128 := by
  refine (stepStopProb_le (Why := Why) P (ℰ).laws D (ℰ).frame piv _ _ x).trans_eq ?_
  rw [(recovery_stopCounts slackBits).1, (recovery_stopCounts slackBits).2,
    rustDecoder_f128Zero, rustDecoder_pallasZero, Nat.cast_one, one_mul, mul_one_div]
  rfl

/-- **At the profile of Recovery the step list stops with probability at most
`19 / 2 ^ 128 + 1 / 2 ^ 258`**, for a base field with `q` elements,
`2 ^ 128 ≤ q ≤ 2 ^ 256`. Conditions: `Fp` has characteristic `q` and `q` elements, and the
two bounds on `q`. The Pallas base field satisfies them. This is completeness of the retry
policy of the designed prover. -/
theorem recovery_stepStop_card_prob_le (q : ℕ) [NeZero q] [CharP Fp q]
    (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256) (x : Stmt) :
    stepStopProb (replay (Why := Why) P header) (ℰ).laws D (ℰ).frame piv
        (uniform (Fin G.groups → Fin k → Block)) ((ℰ).good (Why := Why) D) x ≤
      19 / 2 ^ 128 + 1 / 2 ^ 258 := by
  refine (recovery_stepStop_prob_le (Why := Why) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ D piv x).trans
    ?_
  refine (add_le_add (castLaw_zero_le_of_card q hK hlo hhi) le_rfl).trans_eq ?_
  rw [add_right_comm, ENNReal.div_add_div_same]
  norm_num

end Stops

end RustDecoder

end PQZcash.Hinoki.ZK
