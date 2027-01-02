module

public import PQZcash.Hinoki.ZK.RealPass
public import PQZcash.Hinoki.ZK.RecoveryRomRustPass
public import PQZcash.Hinoki.ZK.RustDecoderBias

@[expose] public section

/-!
# One simulated attempt of the Recovery proof keeps something: a lower bound

`Recovery.romFailProb` is the probability that one simulated attempt keeps nothing.
`Recovery.romFailProb_lt_one_of_ones` proves that it is less than `1` and gives no value. This
file proves a value: the attempt keeps something with probability at least the probability
that no rule of the step list stops, times the least probability that the public check passes.
It is about completeness of the retry policy and proves no hiding statement.

The bound is a product, not a union bound. A union bound over the steps is useless when a
challenge of the Pallas base field is zero with probability near `1 / 2`, which the statement
allows: `Fp` is any finite field.

## Results

* `RealPass.tapeContinues_prob_ge`: no rule of a step list stops on the simulator's tape with
  probability at least the product, over the steps, of the probability that the rule of the
  step does not stop.
* `RealPass.sacrifice`, `RealPass.rule_continues_prob_ge`: a rule of `Recovery.rule` stops
  only at a product with a sacrifice, on a zero challenge.
* `RealPass.recovery_tapeContinues_prob_ge`: for the replay of Hinoki, no rule stops with
  probability at least `m ^ n`, where `n` is the number of products with a sacrifice in the
  schedule and `m` is at most the probability that a challenge is not zero.
* `RealPass.attempt_doneView_ne_none`: the simulator of one attempt keeps its view when the
  pin solve succeeds, the step list completes and the check passes.
* `RealPass.romFailProb_add_le_one`: `a * g + romFailProb ≤ 1`, when the pin solve succeeds
  for every header, no rule stops with probability at least `a`, and the check passes with
  probability at least `g` over the coins of the opening, from every public state.
* `RealPass.simAttempt_none_prob`: the function `simAttempt` returns `none` on a fraction
  `romFailProb` of its randomness. `RealPass.map_map_none_prob` carries this to a simulator
  that maps the view of `simAttempt`.
* `RealPass.half_le_castLaw_ne_zero`, `RealPass.rustDecoder_pallas_ne_zero`,
  `RealPass.rustDecoder_f128_ne_zero`: a challenge of `RustDecoder.rustDecoder` is not zero
  with probability at least `1 / 2`, for every finite field `Fp`.

The bound `1 / 2` for a challenge is far from exact for a large field: a challenge of `F128`
is zero with probability `1 / 2 ^ 128`.
-/

namespace PQZcash.Hinoki.ZK

namespace RealPass

open PQZcash.Oracle PQZcash.Fields Schedule Sampling
open MeasureTheory
open scoped ENNReal

/-! ## A challenge that is not zero -/

section Half

variable {α : Type*}

/-- **An event that a symmetry of the law moves its complement into has probability at least
`1 / 2`.** -/
theorem half_le_prob_of_equiv (μ : PMF α) (e : α ≃ α) (hμ : μ.map e = μ) (S : Set α)
    (h : ∀ a, a ∉ S → e a ∈ S) : 1 / 2 ≤ μ.toOuterMeasure S := by
  have h1 : μ.toOuterMeasure Sᶜ ≤ μ.toOuterMeasure S :=
    calc μ.toOuterMeasure Sᶜ ≤ μ.toOuterMeasure (e ⁻¹' S) := measure_mono fun a ha => h a ha
      _ = μ.toOuterMeasure S := by rw [← PMF.toOuterMeasure_map_apply, hμ]
  have h2 : (1 : ℝ≥0∞) ≤ μ.toOuterMeasure S * 2 := by
    rw [mul_two, ← prob_add_compl μ S]
    gcongr
  exact (ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).mpr h2

/-- The neighbour of `x` in its pair `{2 j, 2 j + 1}`, below an even bound. -/
def flipLow (N : ℕ) (hN : N % 2 = 0) (x : Fin N) : Fin N :=
  if h : x.val % 2 = 0 then ⟨x.val + 1, by have := x.isLt; omega⟩
  else ⟨x.val - 1, by have := x.isLt; omega⟩

/-- `flipLow` is an involution. -/
theorem flipLow_involutive (N : ℕ) (hN : N % 2 = 0) : Function.Involutive (flipLow N hN) := by
  intro x
  apply Fin.ext
  unfold flipLow
  by_cases h : x.val % 2 = 0
  · rw [dite_eq_left h, dite_eq_right (by change ¬ (x.val + 1) % 2 = 0; omega)]
    rfl
  · rw [dite_eq_right h, dite_eq_left (by change (x.val - 1) % 2 = 0; omega)]
    change x.val - 1 + 1 = x.val
    omega

/-- **A reduced uniform integer below an even bound is not zero with probability at least
`1 / 2`**, in every field: of two consecutive integers at most one reduces to zero. -/
theorem half_le_castLaw_ne_zero (N : ℕ) [NeZero N] (hN : N % 2 = 0) (K : Type*) [Field K]
    [Fintype K] : 1 / 2 ≤ (castLaw N K).toOuterMeasure {x | x ≠ 0} := by
  rw [castLaw, PMF.toOuterMeasure_map_apply]
  refine half_le_prob_of_equiv _ (flipLow_involutive N hN).toPerm (map_uniform_equiv _) _
    fun x hx => ?_
  have hx0 : (x.val : K) = 0 := not_not.mp hx
  change ((flipLow N hN x).val : K) ≠ 0
  unfold flipLow
  by_cases h : x.val % 2 = 0
  · rw [dite_eq_left h]
    change ((x.val + 1 : ℕ) : K) ≠ 0
    rw [Nat.cast_succ, hx0, zero_add]
    exact one_ne_zero
  · rw [dite_eq_right h]
    change ((x.val - 1 : ℕ) : K) ≠ 0
    intro h0
    have hx1 : x.val = x.val - 1 + 1 := by omega
    rw [hx1, Nat.cast_succ, h0, zero_add] at hx0
    exact one_ne_zero hx0

end Half

/-! ## The steps of a list -/

section Steps

variable {Φ Γ : Type} {𝔖 : Sorts Φ Γ} [𝔖.Finite] {Q Why : Type}
  (ν : (c : Γ) → PMF (𝔖.Coin c))

/-- A step whose rule never stops continues on all coins of the simulator. -/
theorem continues_prob_eq_one {k : Kind Φ Γ} (rule : k.Rule 𝔖 Q Why)
    (h : ∀ q c, k.Continues rule q c) :
    (k.simLaw ν).toOuterMeasure {c | ∀ q, k.Continues rule q c} = 1 := by
  rw [show {c : k.SimCoin 𝔖 | ∀ q, k.Continues rule q c} = Set.univ from
    Set.eq_univ_of_forall fun c q => h q c, prob_univ]

/-- **A product with a sacrifice continues with at least the probability that its challenge
is in `Z`**, when its rule gives a challenge other than zero on the coins in `Z`. -/
theorem triple_continues_prob_ge (φ : Φ) (c : Γ)
    (rule : (Kind.triple φ c : Kind Φ Γ).Rule 𝔖 Q Why) (Z : Set (𝔖.Coin c))
    (h : ∀ q m s, s ∈ Z → rule q m s ≠ 0) :
    (ν c).toOuterMeasure Z ≤ ((Kind.triple φ c : Kind Φ Γ).simLaw ν).toOuterMeasure
      {t | ∀ q, (Kind.triple φ c : Kind Φ Γ).Continues rule q t} :=
  le_prodLaw_prob_of_forall
    (prodLaw (uniform (𝔖.El φ × 𝔖.El φ)) (uniform (𝔖.El φ × 𝔖.El φ))) (ν c) _ fun x =>
      measure_mono fun s hs q => h q x.1 s hs

/-- `continues_prob_eq_one` as a lower bound. -/
theorem one_le_continues_prob {k : Kind Φ Γ} (rule : k.Rule 𝔖 Q Why)
    (h : ∀ q c, k.Continues rule q c) :
    1 ≤ (k.simLaw ν).toOuterMeasure {c | ∀ q, k.Continues rule q c} :=
  (continues_prob_eq_one ν rule h).ge

variable {L : Type} {kind : L → Kind Φ Γ} {Stmt HC Hd Pins Data : Type} [AddCommGroup Data]
  [Module 𝔖.B Data]

/-- **No rule of a step list stops, with at least the product of the probabilities of its
steps.** If the rule of step `l` does not stop, from any public state, with probability at
least `a l` over the simulator's coins of the step, then no rule of the list stops on the
simulator's tape with probability at least the product of `a` over the list. The coins of the
steps are independent. -/
theorem tapeContinues_prob_ge (R : Replay 𝔖 kind Stmt HC Hd Pins Why Data) (ν : Laws 𝔖 HC)
    (a : L → ℝ≥0∞)
    (h : ∀ l, a l ≤ ((kind l).simLaw ν.coin).toOuterMeasure
      {s | ∀ q, (kind l).Continues (R.rule l) q s}) :
    ∀ sch : List L, (sch.map a).prod ≤
      (Schedule.simLaw ν sch).toOuterMeasure {t | TapeContinues R sch t}
  | [] => by
    rw [List.map_nil, List.prod_nil]
    exact (prob_univ _).ge.trans (measure_mono fun _ _ => trivial)
  | l :: r => by
    rw [List.map_cons, List.prod_cons]
    exact mul_le_prodLaw_prob _ _ _ _ (h l) fun s hs =>
      (tapeContinues_prob_ge R ν a h r).trans (measure_mono fun t ht => ⟨hs, ht⟩)

end Steps

/-! ## The rules of the Recovery proof -/

section Rules

open Recovery

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Why Q : Type}

/-- The steps that are a product with a sacrifice: `batchTerminal`, `gkrChildren`,
`gateChildren`, and `productOperands` when the products are not batched. The rule of every
other step never stops (`Recovery.rule`). -/
def sacrifice (p : Profile) : Label → Bool
  | .productOperands _ _ => !p.batched
  | .batchTerminal => true
  | .gkrChildren _ => true
  | .gateChildren => true
  | _ => false

variable (ν : (c : CoinCode) → PMF ((sorts Fp Fq2).Coin c)) {m : ℝ≥0∞}
  (hp : m ≤ (ν (.pallas 1)).toOuterMeasure {s : Fin 1 → Fp | s 0 ≠ 0})
  (hf : m ≤ (ν (.f128 1)).toOuterMeasure {s : Fin 1 → F128 | s 0 ≠ 0})

include hp in
/-- The step of a product continues with probability `1` when the products are batched, and
with at least the probability of a Pallas challenge other than zero otherwise. -/
theorem product_continues_prob_ge (b : Bool) :
    (if !b then m else 1) ≤
      ((if b then Kind.mask FieldCode.pallas 2 CoinCode.none
        else Kind.triple FieldCode.pallas (CoinCode.pallas 1) :
          Kind FieldCode CoinCode).simLaw ν).toOuterMeasure
        {c | ∀ q : Q, (if b then Kind.mask FieldCode.pallas 2 CoinCode.none
          else Kind.triple FieldCode.pallas (CoinCode.pallas 1) :
            Kind FieldCode CoinCode).Continues
              (productRule (Fp := Fp) (Fq2 := Fq2) (Why := Why) b Q) q c} := by
  cases b
  · exact hp.trans (triple_continues_prob_ge ν FieldCode.pallas (CoinCode.pallas 1) _
      {s : Fin 1 → Fp | s 0 ≠ 0} fun _ _ _ hs => hs)
  · exact one_le_continues_prob ν _ fun _ _ => rfl

include hp hf in
/-- **Each rule of the Recovery proof continues with probability at least `m` at a product
with a sacrifice, and `1` at every other step**, from any public state, when a challenge of
each of the two fields is not zero with probability at least `m`. -/
theorem rule_continues_prob_ge (p : Profile) (hpt : p.pointTrees = false) (l : Label) :
    (if sacrifice p l then m else 1) ≤ ((kind p l).simLaw ν).toOuterMeasure
      {c | ∀ q : Q, (kind p l).Continues
        (rule (Fp := Fp) (Fq2 := Fq2) (Why := Why) p Q l) q c} := by
  cases l with
  | slack => exact one_le_continues_prob ν _ fun _ _ => trivial
  | headerWork => exact one_le_continues_prob ν _ fun _ _ => rfl
  | pallasLinear => exact one_le_continues_prob ν _ fun _ _ => rfl
  | pallasRound _ => exact one_le_continues_prob ν _ fun _ _ => rfl
  | terminalFactor _ _ => exact one_le_continues_prob ν _ fun _ _ => rfl
  | productOperands _ _ => exact product_continues_prob_ge ν hp p.batched
  | projection => exact one_le_continues_prob ν _ fun _ _ => rfl
  | batchMix => exact one_le_continues_prob ν _ fun _ _ => rfl
  | batchRound _ => exact one_le_continues_prob ν _ fun _ _ => rfl
  | batchTerminal =>
    exact hp.trans (triple_continues_prob_ge ν FieldCode.pallas (CoinCode.pallas 1) _
      {s : Fin 1 → Fp | s 0 ≠ 0} fun _ _ _ hs => hs)
  | pallasFinal => exact one_le_continues_prob ν _ fun _ _ => rfl
  | columns => exact one_le_continues_prob ν _ fun _ _ => rfl
  | fp64Round _ => exact one_le_continues_prob ν _ fun _ _ => rfl
  | context => exact one_le_continues_prob ν _ fun _ _ => rfl
  | folds => exact one_le_continues_prob ν _ fun _ _ => rfl
  | pallasQuotient => exact one_le_continues_prob ν _ fun _ _ => rfl
  | fingerprintQuotients => exact one_le_continues_prob ν _ fun _ _ => rfl
  | coordinateQuotients => exact one_le_continues_prob ν _ fun _ _ => rfl
  | gkrRound _ _ => exact one_le_continues_prob ν _ fun _ _ => rfl
  | gkrChildren _ =>
    exact hf.trans (triple_continues_prob_ge ν FieldCode.f128 (CoinCode.f128 1) _
      {s : Fin 1 → F128 | s 0 ≠ 0} fun _ _ _ hs => hs)
  | gkrJoin _ => exact one_le_continues_prob ν _ fun _ _ => rfl
  | gkrFinish => exact one_le_continues_prob ν _ fun _ _ => rfl
  | gateBatch => exact one_le_continues_prob ν _ fun _ _ => rfl
  | gateClaim => exact one_le_continues_prob ν _ fun _ _ => rfl
  | gateRound _ => exact one_le_continues_prob ν _ fun _ _ => rfl
  | gateChildren =>
    exact hf.trans (triple_continues_prob_ge ν FieldCode.f128 (CoinCode.f128 1) _
      {s : Fin 1 → F128 | s 0 ≠ 0} fun _ _ _ hs => hs)
  | gateEta => exact one_le_continues_prob ν _ fun _ _ => rfl
  | gateFinish => exact one_le_continues_prob ν _ fun _ _ => rfl
  | bindingSeed => exact one_le_continues_prob ν _ fun _ _ => rfl
  | batchBeta => exact one_le_continues_prob ν _ fun _ _ => rfl
  | openingRound _ => exact one_le_continues_prob ν _ fun _ _ => rfl
  | trace => exact one_le_continues_prob ν _ fun _ _ => ⟨_, _, rfl, rfl⟩
  | productPair _ _ => exact one_le_continues_prob ν _ fun _ _ => rfl
  | pallasPoint => exact one_le_continues_prob ν _ fun _ _ => rfl
  | pallasEvals => exact one_le_continues_prob ν _ fun _ _ => rfl
  | gkrKids _ => exact one_le_continues_prob ν _ fun _ _ => rfl
  | gkrPoint =>
    refine one_le_continues_prob ν _ fun _ _ => ?_
    change (if p.pointTrees then _ else none) = none
    simp only [hpt, Bool.false_eq_true, ↓reduceIte]
  | gkrEvals => exact one_le_continues_prob ν _ fun _ _ => rfl
  | gkrFinishPoint => exact one_le_continues_prob ν _ fun _ _ => rfl

/-- The product of `m` over the products with a sacrifice of a step list is a power of `m`. -/
theorem prod_sacrifice (p : Profile) (m : ℝ≥0∞) : ∀ sch : List Label,
    (sch.map fun l => if sacrifice p l then m else 1).prod = m ^ sch.countP (sacrifice p)
  | [] => by simp
  | l :: r => by
    rw [List.map_cons, List.prod_cons, prod_sacrifice p m r, List.countP_cons]
    cases sacrifice p l
    · simp
    · simp [pow_succ']

end Rules

/-! ## One simulated attempt -/

section Attempt

open Recovery LayoutS Disclosures Interactive CompactS

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {C : Type} [Fintype C] [Inhabited C] {header : Stmt → HC → Hd}
  (E : Decoder p Fp Fq2 Stmt HC Hd header G C) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)

/-- **For the replay of Hinoki, no rule stops with probability at least `m ^ n`**, where `n`
is the number of products with a sacrifice in the schedule and a challenge of each of the two
fields is not zero with probability at least `m`. The layers of the product trees are not
checked at one point (`hpt`): with the point a run also stops when the point is a node, which
this bound does not count. -/
theorem recovery_tapeContinues_prob_ge {m : ℝ≥0∞} (hpt : p.pointTrees = false)
    (hp : m ≤ (E.laws.coin (.pallas 1)).toOuterMeasure {s : Fin 1 → Fp | s 0 ≠ 0})
    (hf : m ≤ (E.laws.coin (.f128 1)).toOuterMeasure {s : Fin 1 → F128 | s 0 ≠ 0}) :
    m ^ (schedule p).countP (sacrifice p) ≤
      (Schedule.simLaw E.laws (schedule p)).toOuterMeasure
        {t | TapeContinues (replay (Why := Why) P header) (schedule p) t} := by
  rw [← prod_sacrifice]
  exact tapeContinues_prob_ge (replay (Why := Why) P header) E.laws _
    (fun l => rule_continues_prob_ge E.laws.coin hp hf p hpt l) (schedule p)

omit [Fintype Fp] [Fintype Fq2] [Fintype C] in
/-- **The simulator of one attempt keeps its view when nothing fails.** On coins for which
the pin solve succeeds, the simulated step list completes with the public state `pub`, and
the check `Decoder.good` passes at `pub`, `doneView` of the simulated view is not `none`. -/
theorem attempt_doneView_ne_none (x : Stmt) (hc : HC) (h : Fin G.pins → F128)
    (t : SimTape (sorts Fp Fq2) (kind p) (schedule p)) (oc : Fin G.groups → C)
    (z : S.PadIdx → F128)
    (hsolve : (pivotSolve (E.frame.J (header x hc) ∘ₗ LayoutS.P S) piv).isSome)
    {pub : Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)}
    (hpub : simulate (replay (Why := Why) P header) (schedule p)
      (start (sorts Fp Fq2) (kind p) x (header x hc) h) t = .done pub)
    (hoc : E.good (Why := Why) D (header x hc) h (header x hc, pub, oc) = true) :
    doneView (attemptSimRun (replay (Why := Why) P header) D E.frame piv
      (E.good (Why := Why) D) x (hc, h, (t, oc), z)) ≠ none := by
  intro hnone
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hsolve
  change doneView (header x hc,
    (pivotSolve (E.frame.J (header x hc) ∘ₗ LayoutS.P S) piv).map _) = none at hnone
  rw [hci, Option.map_some] at hnone
  unfold Interactive.simFinish at hnone
  change doneView (header x hc, some (h,
    ((simulate (replay (Why := Why) P header) (schedule p)
      (start (sorts Fp Fq2) (kind p) x (header x hc) h) t).map
        fun pub => (header x hc, pub, oc)).map _)) = none at hnone
  rw [hpub] at hnone
  change doneView (header x hc, some (h,
    Result.done ⟨(header x hc, pub, oc),
      if E.good (Why := Why) D (header x hc) h (header x hc, pub, oc) = true
      then some _ else none⟩)) = none at hnone
  rw [ite_eq_left hoc] at hnone
  exact Option.some_ne_none _ hnone

/-- **One simulated attempt keeps something with probability at least `a * g`.** Let the pin
solve on the pivots `piv` succeed for every header (`hsolve`). Let no rule of the step list
stop with probability at least `a` over the simulator's tape (`hcont`). For every header,
all pins and every public state of the step list, let the check `Decoder.good` pass with
probability at least `g` over uniform challenges of the opening (`hgood`). Then
`a * g + romFailProb ≤ 1`. -/
theorem romFailProb_add_le_one (x : Stmt) {a g : ℝ≥0∞}
    (hsolve : ∀ hc, (pivotSolve (E.frame.J (header x hc) ∘ₗ LayoutS.P S) piv).isSome)
    (hcont : a ≤ (Schedule.simLaw E.laws (schedule p)).toOuterMeasure
      {t | TapeContinues (replay (Why := Why) P header) (schedule p) t})
    (hgood : ∀ hc h pub, g ≤ (uniform (Fin G.groups → C)).toOuterMeasure
      {oc | E.good (Why := Why) D (header x hc) h (header x hc, pub, oc) = true}) :
    a * g + romFailProb E Why D piv x ≤ 1 := by
  let Good : Set (AttemptCoins p Fp Fq2 HC S (Fin G.groups → C)) :=
    {c | doneView (attemptSimRun (replay (Why := Why) P header) D E.frame piv
      (E.good (Why := Why) D) x c) ≠ none}
  have hlaw : romFailProb E Why D piv x =
      (prodLaw E.laws.header (prodLaw (uniform (Fin G.pins → F128))
        (prodLaw (prodLaw (Schedule.simLaw E.laws (schedule p))
          (uniform (Fin G.groups → C))) (uniform (S.PadIdx → F128))))).toOuterMeasure Goodᶜ := by
    change (PMF.map _ _).toOuterMeasure _ = _
    rw [PMF.toOuterMeasure_map_apply]
    refine congrArg _ (Set.ext fun c => ?_)
    exact not_not.symm
  rw [hlaw, ← prob_add_compl _ Good]
  gcongr
  refine le_prodLaw_prob_of_forall _ _ _ fun hc => le_prodLaw_prob_of_forall _ _ _ fun h =>
    le_prodLaw_prob_of_fst _ _ _
      {tc | TapeContinues (replay (Why := Why) P header) (schedule p) tc.1 ∧
        ∀ pub, simulate (replay (Why := Why) P header) (schedule p)
          (start (sorts Fp Fq2) (kind p) x (header x hc) h) tc.1 = .done pub →
            E.good (Why := Why) D (header x hc) h (header x hc, pub, tc.2) = true} ?_ ?_
  · refine mul_le_prodLaw_prob _ _ _ _ hcont fun t ht => ?_
    obtain ⟨pub, hpub⟩ := simulate_isDone (replay (Why := Why) P header) (schedule p)
      (start (sorts Fp Fq2) (kind p) x (header x hc) h) t ht
    refine (hgood hc h pub).trans (measure_mono fun oc hoc => ⟨ht, fun pub' hpub' => ?_⟩)
    rw [hpub] at hpub'
    rw [← Result.done.inj hpub']
    exact hoc
  · rintro ⟨t, oc⟩ ⟨ht, hto⟩ z
    obtain ⟨pub, hpub⟩ := simulate_isDone (replay (Why := Why) P header) (schedule p)
      (start (sorts Fp Fq2) (kind p) x (header x hc) h) t ht
    exact attempt_doneView_ne_none E Why D piv x hc h t oc z (hsolve hc) hpub (hto pub hpub)

variable (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
  (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)

include M Sat in
/-- **The function `simAttempt` returns `none` on a fraction `romFailProb` of its
randomness.** The model `M` and the relation `Sat` only name the layout in rounds whose
simulated law is the law of `simAttempt`; the statement does not read them. -/
theorem simAttempt_none_prob (x : Stmt) :
    ((uniform (SimRand S E)).map (simAttempt E Why D piv x)).toOuterMeasure {none} =
      romFailProb E Why D piv x := by
  rw [← romLayout_simLaw_eq_simAttempt E D piv M Sat x]
  exact romLayout_simLaw_none E Why D piv M Sat x

end Attempt

/-- Two functions that return `none` on the same inputs give `none` with the same
probability. -/
theorem map_none_prob_congr {R α β : Type*} (μ : PMF R) (f : R → Option α) (g : R → Option β)
    (h : ∀ ρ, g ρ = none ↔ f ρ = none) :
    (μ.map g).toOuterMeasure {none} = (μ.map f).toOuterMeasure {none} := by
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  exact congrArg _ (Set.ext fun ρ => h ρ)

/-- A function composed with two maps of options gives `none` with the same probability. -/
theorem map_map_none_prob {R α β γ : Type*} (μ : PMF R) (sim : R → Option α) (f : α → β)
    (g : β → γ) :
    (μ.map fun ρ => ((sim ρ).map f).map g).toOuterMeasure {none} =
      (μ.map sim).toOuterMeasure {none} :=
  map_none_prob_congr μ sim _ fun ρ => by simp

/-- An event whose complement has probability at most `1 / 2` has probability at least
`1 / 2`. -/
theorem half_le_of_compl_le_half {α : Type*} (μ : PMF α) (S : Set α)
    (h : μ.toOuterMeasure Sᶜ ≤ 1 / 2) : 1 / 2 ≤ μ.toOuterMeasure S := by
  have h1 : (1 / 2 : ℝ≥0∞) + 1 / 2 ≤ μ.toOuterMeasure S + 1 / 2 :=
    calc (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := ENNReal.add_halves 1
      _ = μ.toOuterMeasure S + μ.toOuterMeasure Sᶜ := (prob_add_compl μ S).symm
      _ ≤ μ.toOuterMeasure S + 1 / 2 := by gcongr
  exact (ENNReal.add_le_add_iff_right (by simp)).mp h1

/-! ## The challenges of the decoder of the Rust -/

section Decoder

open Recovery Level LayoutS Disclosures CompactS RustDecoder BlockField

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {header : Stmt → HC → Hd} {G : Geometry}
  (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2) (β : ℕ → F128) (k : ℕ)
  [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁) (hq₁ : G.queries₁ ≤ 2 ^ h₂)
  (p : Profile)

local notation "ℰ" => rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p

omit [Fintype Fp] [Fintype Fq2] in
/-- **A challenge of `F128` of the decoder of the Rust is not zero with probability at least
`1 / 2`.** The exact value is `1 - 1 / 2 ^ 128`. -/
theorem rustDecoder_f128_ne_zero :
    1 / 2 ≤ ((ℰ).laws.coin (.f128 1)).toOuterMeasure {s : Fin 1 → F128 | s 0 ≠ 0} := by
  rw [rustDecoder_laws_f128]
  refine half_le_prob_of_equiv _ (Equiv.addRight (fun _ => (1 : F128)))
    (map_uniform_equiv _) _ fun s hs => ?_
  have hs0 : s 0 = 0 := not_not.mp hs
  change s 0 + 1 ≠ 0
  rw [hs0, zero_add]
  exact one_ne_zero

omit [Fintype Fq2] in
/-- **A Pallas challenge of the decoder of the Rust is not zero with probability at least
`1 / 2`**, for every finite field `Fp`: it is a reduced uniform integer below `2 ^ 512`. -/
theorem rustDecoder_pallas_ne_zero :
    1 / 2 ≤ ((ℰ).laws.coin (.pallas 1)).toOuterMeasure {s : Fin 1 → Fp | s 0 ≠ 0} := by
  have hset : {s : Fin 1 → Fp | s 0 ≠ 0} = (fun s : Fin 1 → Fp => s 0) ⁻¹' {y | y ≠ 0} := rfl
  rw [hset, ← PMF.toOuterMeasure_map_apply, rustDecoder_laws_pallas_one]
  exact half_le_castLaw_ne_zero (2 ^ 512)
    (Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by decide))) Fp

end Decoder

end RealPass

end PQZcash.Hinoki.ZK
