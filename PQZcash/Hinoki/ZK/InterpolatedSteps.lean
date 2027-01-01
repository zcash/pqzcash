module

public import PQZcash.Hinoki.ZK.InterpolatedChecks
public import PQZcash.Hinoki.ZK.StepListKeyOpening

@[expose] public section

/-!
# The step list with products checked at one point of an interpolation

`zakura-core/common` pull request 1474 (read at `3d36b750e`) changes how the masked products of
two reductions are checked. Each layer of the product trees, and each product of terminal
factors of the Pallas gates, had its own sacrificed triple, or on the Pallas side a product
sumcheck from four products. With at least two products of a reduction the pull request checks
them together: after the last product the verifier's point `ρ` is sampled, the prover sends the
two evaluations `A(ρ)` and `B(ρ)` of the interpolations through the factors, and three forms
join the final claim. `Recovery.schedule` has no such steps. This file gives the step list of the
variant for every profile, and proves for it what `Prefix.lean` and `StepListKeyOpening.lean`
prove for a list.

## The new steps

* `gkrKids e`: the two masked children of layer `e` of the product trees. Kind `mask`, two
  values, no coins. It replaces the `triple` step `gkrChildren e`.
* `gkrPoint`: the point of the product trees. Kind `coins`, one scalar. Its rule may stop: the
  Rust stops when the point is one of the `2 * M + 1` nodes (`transcript_masks.rs:371-374`).
* `gkrEvals`: the two evaluations. Kind `mask`, two values, no coins.
* `productPair g j`: the two masked operands of a Pallas product. Kind `mask`, two values, no
  coins. It replaces `productOperands g j`.
* `pallasPoint`, `pallasEvals`: the point and the two evaluations of the Pallas side, after the
  scalar that projects the terminal claim (`masked_pallas.rs:425-472`, `:474-495`).

The steps `batchMix`, `batchRound` and `batchTerminal` of the product sumcheck are not in the
list. The challenge that batches the checks of the product trees has `M + 3` coordinates where
it had `4 * M`, for `M = rowsLog + 1` layers.

## The two evaluations as a `mask` step

The point is a step of coins whose rule may stop without a reason (`Interpolated.pointRule`):
the rule of a `coins` step returns an optional reason for this, as the stop of a product on a
zero challenge has none. No kind of `Schedule.Kind` sends a pad times a scalar of the log, and
none is added. The record
of `gkrEvals` and of `pallasEvals` is the pair of evaluations divided by the weight of the last
node at the point: the clear values are `Interpolated.normal`, and the pad is the last pair of
factors under the identity, as `Kind.mask` has it. Past the point step the weight is a nonzero
scalar that the log determines, so the record and the pair that the Rust sends determine each
other (`sent_evaluations`, `Interpolated.announce_eq_smul_normal`). The committed words are the
draws themselves, which `ProverModel.data` can read.

## The objects

* `Label` is a step of `Recovery.Label` (`base`) or one of the six new steps.
* `Profile.treesAtPoint` and `Profile.pallasAtPoint` say when a reduction has at least two
  products. Otherwise its steps are those of `Recovery.schedule`: one product keeps its
  sacrifice (`transcript_masks.rs:106-108`, `masked_pallas.rs:106-116`).
* `kind p` is the shape of each step, and `schedule p` the list in transcript order.
* `Obligations` and `Obligations.honest` are `Recovery.Obligations` and its theorem for this
  list.
* `pointWords` counts the words that the Rust commits for the products of one reduction.
* `toRecovery`, `kind_toRecovery`, `map_schedule`: the list is `Recovery.scheduleWith` of the
  profile with the flag `pointwise`, in the seven steps that `Recovery.Label` has for it.

## What is proved

* `simulated`: under `Obligations` the prefix of the list is simulated from public data, for
  every profile. Each step has its own draw, by construction of `Schedule`. A stop at a point
  that is a node is an outcome of the rule of a `coins` step, which the simulator runs too.
* `opening_successOnly_checked_hvzk_capstone`: under `Obligations`, `hunit` and `hall`, with
  the compact opening of a `KeyOpening` that holds the committed words, what the retrying
  prover publishes has the law of a simulator that takes no witness. It is
  `StepList.opening_successOnly_checked_hvzk_capstone` at this list.
* `sent_point` and `sent_evaluations`: what a completed point step and a completed evaluations
  step added to the log, for a rule `Interpolated.pointRule` and the clear values
  `Interpolated.normal`: the point is no node, and the record times the weight is the pair of
  evaluations through the factors, the last of which is the draw of the step.
* `Degenerate.obligations`, `Degenerate.query_unit`, `Degenerate.header_possible`: the three
  hypotheses hold together for a model that sends zeros. So the theorems above are not empty.
  The model is not a prover of anything.

## What is not proved

* **No replay and no prover of the variant.** `M` and `R` are parameters. `Obligations` and
  `hunit` are hypotheses, and they are proved for no model of a prover here: `Degenerate` sends
  zeros. For the Recovery list, `StepFacts` gives the obligations from facts about single
  steps, and the designed prover of `RecoveryBase.lean` and the files after it proves those.
  Their counterparts for this list need a replay with the new forms and its claim chain.
  `InterpolatedChecks.lean` has the identities that such a chain would use at the new steps,
  and `InterpolatedAlone.lean` proves the obligations for a prover and a verifier of the new
  steps by themselves, with public products. That is not a prover of this list.
* **Nothing about the hash layer.** No game in the random-oracle model, no bound, no profile
  and no opening of a key is stated for this list. The theorems with the opening are about the
  model: they say nothing about the probability that an attempt fails, or about a view that
  contains a failed attempt.
* **Fidelity.** That this list is the order of the Rust at `3d36b750e`, and that each committed
  word of the products is read as the module docstring of `InterpolatedProducts.lean` says, are
  readings of the source. Nothing here is about a Rust run.
* **The Recovery theorems are not instances of these by a map of labels**, and no theorem
  transports a model or a replay along `base`.
* **Soundness** of the new check.
* **The two payments.** Their binary reduction has a layer of temporary products, so it too is
  checked at a point with the change (`M = 2`). This list has no such layer.
* **The list does not fix the rule of a point or the clear values of the evaluations.** They
  are fields of the replay and of the prover model, which are parameters here. `sent_point` and
  `sent_evaluations` are about a step whose rule is `pointRule` and whose clear values are
  `normal`. Only `InterpolatedAlone.lean` has a model with both.
* What `Prefix.lean` does not prove for the Recovery list is not proved for this list either:
  uniform pads, Fiat–Shamir, and the two aborts of a product with a sacrifice.
-/

namespace PQZcash.Hinoki.ZK

namespace Recovery.Profile

/-- The product trees have at least two layers, so their products are checked at one point
(`batch_triples`, `pcs/gkr/transcript_masks.rs:106-108` at `3d36b750e`). -/
def treesAtPoint (p : Profile) : Bool := decide (2 ≤ p.rowsLog + 1)

/-- The Pallas gates have at least two products of terminal factors, so they are checked at one
point (`batch_products`, `proof/reductions/masked_pallas.rs:106-116` at `3d36b750e`). -/
def pallasAtPoint (p : Profile) : Bool := decide (2 ≤ p.products)

end Recovery.Profile

namespace Interpolated

open PQZcash.Oracle PQZcash.Fields Schedule Recovery

/-! ## What a completed point step and a completed evaluations step added to the log -/

section Sent

variable {Φ Γ : Type} {𝔖 : Sorts Φ Γ} {Q Why : Type}

/-- **Past the point step the point is no node.** If the rule of a `coins` step is
`pointRule` for the nodes `nodes q` and the point `read coin`, a completed step recorded coins
whose point is none of the nodes. -/
theorem sent_point {φ : Φ} {c : Γ} {m : ℕ} (nodes : Q → Fin m → 𝔖.El φ)
    (read : 𝔖.Coin c → 𝔖.El φ) {q : Q} {v : (Kind.coins c : Kind Φ Γ).Clear 𝔖}
    {cn : (Kind.coins c : Kind Φ Γ).Pad 𝔖 × (Kind.coins c : Kind Φ Γ).VCoin 𝔖}
    {e : (Kind.coins c : Kind Φ Γ).Record 𝔖}
    (h : (Kind.coins c : Kind Φ Γ).Sent (Why := Why)
      (fun q coin => pointRule (nodes q) (read coin)) q v cn e) :
    ∀ j, read e ≠ nodes q j := by
  obtain ⟨hnone, rfl⟩ := h
  exact (pointRule_eq_none_iff (Why := Why) (nodes q) (read cn.2)).mp hnone

/-- **The record of the evaluations step, times the weight, is the pair of evaluations.** Let
the clear values of a `mask` step of two elements be `normal` of the factors `a` and `b` of the
`n` products, at nodes `x` and a point `ρ` at which the weight of the last node is not zero.
Then a completed step recorded two elements that, times the weight, are the values at `ρ`
interpolated from the factors and the two draws of the step. -/
theorem sent_evaluations {φ : Φ} {c : Γ} {n : ℕ}
    {rule : (Kind.mask φ 2 c : Kind Φ Γ).Rule 𝔖 Q Why} {q : Q} (x : Fin (n + 1) → 𝔖.El φ)
    (ρ : 𝔖.El φ) (a b : Fin n → 𝔖.El φ) (hw : weight x ρ (Fin.last n) ≠ 0)
    {cn : (Kind.mask φ 2 c : Kind Φ Γ).Pad 𝔖 × (Kind.mask φ 2 c : Kind Φ Γ).VCoin 𝔖}
    {e : (Kind.mask φ 2 c : Kind Φ Γ).Record 𝔖}
    (h : (Kind.mask φ 2 c : Kind Φ Γ).Sent rule q ![normal x ρ a, normal x ρ b] cn e) :
    weight x ρ (Fin.last n) * e.1 0 = valueAt x ρ (Fin.snoc a (cn.1 0) : Fin (n + 1) → 𝔖.El φ) ∧
      weight x ρ (Fin.last n) * e.1 1 =
        valueAt x ρ (Fin.snoc b (cn.1 1) : Fin (n + 1) → 𝔖.El φ) := by
  obtain ⟨-, rfl⟩ := h
  exact ⟨weight_mul_normal_add hw a (cn.1 0), weight_mul_normal_add hw b (cn.1 1)⟩

end Sent

/-! ## Labels, kinds and the list -/

/-- The steps of the prover that checks its products at one point. -/
inductive Label where
  /-- A step of the list with a sacrifice for each product. -/
  | base (l : Recovery.Label)
  /-- The masked operands of the product that joins factor `j` of gate group `g` to the earlier
  ones. -/
  | productPair (g j : ℕ)
  /-- The point at which the Pallas products are checked. -/
  | pallasPoint
  /-- The two evaluations of the factors of the Pallas products at the point. -/
  | pallasEvals
  /-- The masked children of layer `e` of the product trees. -/
  | gkrKids (e : ℕ)
  /-- The point at which the products of the layers are checked. -/
  | gkrPoint
  /-- The two evaluations of the factors of the layers at the point. -/
  | gkrEvals

/-- The shape of each step. A step of `Recovery.Label` keeps its kind, except that the challenge
that batches the checks of the product trees has one coordinate for each layer and three for
the forms at the point, when the layers are checked at one point. The masked children, the
masked operands and the evaluations are `mask` steps of two elements, and a point is one
scalar. -/
def kind (p : Profile) : Label → Kind FieldCode CoinCode
  | .base .gkrFinish =>
      .coins (.f128 (if p.treesAtPoint then p.rowsLog + 1 + 3 else 4 * (p.rowsLog + 1)))
  | .base l => Recovery.kind p l
  | .productPair _ _ => .mask .pallas 2 .none
  | .pallasPoint => .coins (.pallas 1)
  | .pallasEvals => .mask .pallas 2 .none
  | .gkrKids _ => .mask .f128 2 .none
  | .gkrPoint => .coins (.f128 1)
  | .gkrEvals => .mask .f128 2 .none

/-- The steps of one gate group with `d` factors: the first factor, and then each further factor
with the operands of the product that joins it. With `b` the operands are a masked pair, and
otherwise the step of `Recovery.groupSteps`. -/
def groupSteps (b : Bool) (g d : ℕ) : List Label :=
  .base (.terminalFactor g 0) ::
    (List.range (d - 1)).flatMap fun j =>
      [.base (.terminalFactor g (j + 1)),
        if b then .productPair g (j + 1) else .base (.productOperands g (j + 1))]

/-- The steps of the gate groups `ds`, numbered from `g`. -/
def terminalSteps (b : Bool) : ℕ → List ℕ → List Label
  | _, [] => []
  | g, d :: ds => groupSteps b g d ++ terminalSteps b (g + 1) ds

/-- The masked Pallas reduction: as `Recovery.pallasSteps`, with the point and the two
evaluations after the scalar that projects the terminal claim, and no product sumcheck. -/
def pallasSteps (p : Profile) : List Label :=
  [.base .headerWork, .base .pallasLinear] ++
    (List.range p.gateRounds).map (fun t => .base (.pallasRound t)) ++
    terminalSteps p.pallasAtPoint 0 p.groups ++ [.base .projection] ++
    (if p.pallasAtPoint then [.pallasPoint, .pallasEvals] else []) ++ [.base .pallasFinal]

/-- Layer `e` of the product trees: its rounds, its children and the scalar that joins them. -/
def layerSteps (p : Profile) (e : ℕ) : List Label :=
  (List.range (p.columnsLog + 2 + e)).map (fun t => .base (.gkrRound e t)) ++
    [if p.treesAtPoint then .gkrKids e else .base (.gkrChildren e), .base (.gkrJoin e)]

/-- The reduction transcript: folds, quotients, the product trees, and after the last layer the
point and the two evaluations. -/
def reductionSteps (p : Profile) : List Label :=
  [.base .folds, .base .pallasQuotient, .base .fingerprintQuotients,
      .base .coordinateQuotients] ++
    (List.range (p.rowsLog + 1)).flatMap (layerSteps p) ++
    (if p.treesAtPoint then [.gkrPoint, .gkrEvals] else []) ++ [.base .gkrFinish]

/-- The schedule: the steps of `Recovery.schedule p` in their order, with the products of the
Pallas gates and of the product trees checked at one point each. The bridge and the ring-switch
transcript are those of `Recovery.schedule`. -/
def schedule (p : Profile) : List Label :=
  .base .slack ::
    (pallasSteps p ++ (bridgeSteps p).map .base ++ reductionSteps p ++
      (ringSwitchSteps p).map .base)

/-- A step of `Recovery.Label` other than `gkrFinish` has its kind of `Recovery.kind`. -/
theorem kind_base (p : Profile) {l : Recovery.Label} (h : l ≠ Recovery.Label.gkrFinish) :
    kind p (.base l) = Recovery.kind p l := by
  cases l <;> first | rfl | exact absurd rfl h

/-- With one layer the challenge that batches the checks of the product trees is that of
`Recovery.kind`. -/
theorem kind_gkrFinish_of_not (p : Profile) (h : p.treesAtPoint = false) :
    kind p (.base .gkrFinish) = Recovery.kind p .gkrFinish := by
  simp [kind, Recovery.kind, h]

/-! ## The list in the labels of `Recovery.Label`

`Recovery.Label` has the seven steps of the variant, and `Recovery.scheduleWith` is the list that
reads the flag `Profile.pointwise`. The map `toRecovery` sends the list of this file to it, with
the same kinds. -/

/-- The step of `Recovery.Label` for a step of this file. The batch weights of the product trees
are `gkrFinishPoint` when the layers are checked at one point. -/
def toRecovery (p : Profile) : Label → Recovery.Label
  | .base .gkrFinish => if p.treesAtPoint then .gkrFinishPoint else .gkrFinish
  | .base l => l
  | .productPair g j => .productPair g j
  | .pallasPoint => .pallasPoint
  | .pallasEvals => .pallasEvals
  | .gkrKids e => .gkrKids e
  | .gkrPoint => .gkrPoint
  | .gkrEvals => .gkrEvals

/-- A step has the kind of its step of `Recovery.Label`. -/
theorem kind_toRecovery (p : Profile) (l : Label) :
    Recovery.kind p (toRecovery p l) = kind p l := by
  cases l with
  | base l =>
    cases l
    case gkrFinish =>
      unfold toRecovery kind
      cases p.treesAtPoint <;> rfl
    all_goals rfl
  | _ => rfl

/-- The steps of the gate groups, in the labels of `Recovery.Label`. -/
theorem map_terminalSteps (p : Profile) (b : Bool) : ∀ (g : ℕ) (ds : List ℕ),
    (terminalSteps b g ds).map (toRecovery p) =
      if b then Recovery.terminalStepsPoint g ds else Recovery.terminalSteps g ds
  | _, [] => by cases b <;> rfl
  | g, d :: ds => by
    have ih := map_terminalSteps p b (g + 1) ds
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at ih ⊢
      rw [terminalSteps, List.map_append, ih, Recovery.terminalSteps]
      congr 1
      simp [groupSteps, Recovery.groupSteps, toRecovery, List.map_flatMap]
    · simp only [↓reduceIte] at ih ⊢
      rw [terminalSteps, List.map_append, ih, Recovery.terminalStepsPoint]
      congr 1
      simp [groupSteps, Recovery.groupStepsPoint, toRecovery, List.map_flatMap]

/-- **The list of this file is the flagged list of `Recovery.Label`.** Under `toRecovery`, the
schedule of the variant is `Recovery.scheduleWith` of the profile with the flag set. -/
theorem map_schedule (p : Profile) :
    (schedule p).map (toRecovery p) = Recovery.scheduleWith { p with pointwise := true } := by
  have hP : ({ p with pointwise := true } : Profile).pointPallas = p.pallasAtPoint :=
    Bool.true_and _
  have hT : ({ p with pointwise := true } : Profile).pointTrees = p.treesAtPoint :=
    Bool.true_and _
  have hpal : (pallasSteps p).map (toRecovery p) =
      if p.pallasAtPoint then Recovery.pallasStepsPoint p else Recovery.pallasSteps p := by
    have ht := map_terminalSteps p p.pallasAtPoint 0 p.groups
    unfold pallasSteps
    cases hb : p.pallasAtPoint
    · rw [hb] at ht
      have hbat : p.batched = false := by
        have h2 : ¬ 2 ≤ p.products := of_decide_eq_false hb
        exact decide_eq_false fun h4 => h2 (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢
      simp only [List.map_append, ht, Recovery.pallasSteps, hbat]
      simp [toRecovery]
    · rw [hb] at ht
      simp only [↓reduceIte] at ht ⊢
      simp only [List.map_append, ht, Recovery.pallasStepsPoint]
      simp [toRecovery]
  have hbase : ∀ l : Recovery.Label, l ≠ .gkrFinish → toRecovery p (.base l) = l := by
    intro l hl
    cases l <;> first | rfl | exact absurd rfl hl
  have hmapbase : ∀ ls : List Recovery.Label, .gkrFinish ∉ ls →
      (ls.map Label.base).map (toRecovery p) = ls := by
    intro ls hls
    rw [List.map_map]
    conv_rhs => rw [← List.map_id ls]
    exact List.map_congr_left fun l hl => hbase l fun h => hls (h ▸ hl)
  have hlayer : ∀ e, (layerSteps p e).map (toRecovery p) =
      if p.treesAtPoint then Recovery.layerStepsPoint p e else Recovery.layerSteps p e := by
    intro e
    unfold layerSteps
    cases hb : p.treesAtPoint
    · simp only [Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_map,
        Recovery.layerSteps]
      rfl
    · simp only [↓reduceIte, List.map_append, List.map_map, Recovery.layerStepsPoint]
      rfl
  have hred : (reductionSteps p).map (toRecovery p) =
      if p.treesAtPoint then Recovery.reductionStepsPoint p else Recovery.reductionSteps p := by
    unfold reductionSteps
    rw [List.map_append, List.map_append, List.map_append, List.map_flatMap,
      funext hlayer]
    cases hb : p.treesAtPoint
    · simp only [Bool.false_eq_true, ↓reduceIte, Recovery.reductionSteps]
      simp [toRecovery, hb]
    · simp only [↓reduceIte, Recovery.reductionStepsPoint]
      simp [toRecovery, hb]
  rw [schedule, Recovery.scheduleWith, hP, hT, List.map_cons, List.map_append, List.map_append,
    List.map_append, hpal, hred, hmapbase _ (by simp [bridgeSteps]),
    hmapbase _ (by simp [ringSwitchSteps])]
  cases p.pallasAtPoint <;> cases p.treesAtPoint <;> rfl

/-! ## Counts -/

/-- The words that the Rust commits for the products of `M` layers or of `M` Pallas products
checked at one point: `M + 1` left factors, `M + 1` right factors and `2 * M + 1` product values
(`words`, `transcript_masks.rs:110-117` and `masked_pallas.rs:157-163` at `3d36b750e`). This is
a count read from the source. The model's draws of a step are those of its kind. -/
def pointWords (M : ℕ) : ℕ := 4 * M + 3

/-- A sacrifice for each of `M` products commits `6 * M` words, so from two products the check
at one point commits fewer words, and `2 * M - 3` fewer. -/
theorem pointWords_add (M : ℕ) (h : 2 ≤ M) : pointWords M + (2 * M - 3) = 6 * M := by
  unfold pointWords
  omega

/-- The product trees of a key with `rowsLog = 16` have 17 layers: 71 words for 102, and a
batch challenge of 20 coordinates for 68. With `rowsLog = 14` they are 63 for 90, and 18 for
60. Twelve Pallas products commit 51 words; the product sumcheck of four rounds committed 50
(`3 * M + 2 * rounds + 6`). -/
example : pointWords 17 = 71 ∧ 6 * 17 = 102 ∧ 17 + 3 = 20 ∧ pointWords 15 = 63 ∧
    6 * 15 = 90 ∧ 15 + 3 = 18 ∧ pointWords 12 = 51 ∧ 3 * 12 + 2 * 4 + 6 = 50 := by decide

/-! ## The obligations and the simulation -/

section Capstone

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Pins Why Data : Type} [AddCommGroup Data] [Module F128 Data]

/-- The deterministic obligations of an honest prover that checks its products at one point,
for a model `M` and a replay `R` on the schedule of the profile `p`. The fields are those of
`Recovery.Obligations` on this list. Each is about the states that the real run can reach from a
satisfying witness (`Schedule.Reach`).

* `defined`: no check of the prover fails, at the new steps too.
* `columns_fit`, `folds_fit`, the three `quotient` fields: the clear integers fit their widths.
* `trace_zero`: every clear word of trace packing has trace zero.
* `claim`: the committed data satisfy the final claim of the public replay. With the new steps
  this holds that the three forms at each point vanish on the committed words.

It is a hypothesis. In this library only the model `Degenerate`, which sends zeros, satisfies
it. -/
structure Obligations {p : Profile}
    (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins Data)
    (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why Data)
    (ν : Laws (sorts Fp Fq2) HC) (Satisfies : Stmt → Wit → Prop) : Prop where
  /-- The clear values of each step are defined. -/
  defined : ∀ {l r q t}, Reach M R ν Satisfies (schedule p) (l :: r) q t →
    (M.clear l q t).isSome
  /-- Each clear column sum is below `2 ^ columnBits`. -/
  columns_fit : ∀ {r q t} {v : Fin p.columns → ℕ},
    Reach M R ν Satisfies (schedule p) (.base .columns :: r) q t →
      M.clear (.base .columns) q t = some v → ∀ i, v i < 2 ^ p.columnBits
  /-- Each clear column fold is below `2 ^ foldBits`. -/
  folds_fit : ∀ {r q t} {v : Fin p.folds → ℕ},
    Reach M R ν Satisfies (schedule p) (.base .folds :: r) q t →
      M.clear (.base .folds) q t = some v → ∀ i, v i < 2 ^ p.foldBits
  /-- The quotient of the lifted Pallas equation is below `2 ^ quotientBits`. -/
  pallas_quotient_fits : ∀ {r q t} {v : Fin 1 → ℕ},
    Reach M R ν Satisfies (schedule p) (.base .pallasQuotient :: r) q t →
      M.clear (.base .pallasQuotient) q t = some v → ∀ i, v i < 2 ^ p.quotientBits
  /-- The three quotients of the fingerprints are below `2 ^ quotientBits`. -/
  fingerprint_quotients_fit : ∀ {r q t} {v : Fin 3 → ℕ},
    Reach M R ν Satisfies (schedule p) (.base .fingerprintQuotients :: r) q t →
      M.clear (.base .fingerprintQuotients) q t = some v → ∀ i, v i < 2 ^ p.quotientBits
  /-- The two quotients of the coordinates are below `2 ^ quotientBits`. -/
  coordinate_quotients_fit : ∀ {r q t} {v : Fin 2 → ℕ},
    Reach M R ν Satisfies (schedule p) (.base .coordinateQuotients :: r) q t →
      M.clear (.base .coordinateQuotients) q t = some v → ∀ i, v i < 2 ^ p.quotientBits
  /-- Each clear word of trace packing has trace zero. -/
  trace_zero : ∀ {r q t} {z : Fin p.lanes → F128},
    Reach M R ν Satisfies (schedule p) (.base .trace :: r) q t →
      M.clear (.base .trace) q t = some z → ∀ i, Trace.tr 128 (z i) = 0
  /-- At the end the committed data satisfy the final claim. -/
  claim : ∀ {q t}, Reach M R ν Satisfies (schedule p) [] q t →
    R.query q (M.data q.reg.stmt t.wit t.pads) = R.target q

variable {p : Profile} {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins Data}
  {R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why Data} {ν : Laws (sorts Fp Fq2) HC}
  {Satisfies : Stmt → Wit → Prop}

/-- The obligations give `Schedule.Honest` for the list. The new steps ask only that their
clear values are defined: their kinds are `mask` and `coins`. -/
theorem Obligations.honest (O : Obligations M R ν Satisfies) :
    Honest M R ν Satisfies (schedule p) where
  ready := fun {l _ q t} h => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (O.defined h)
    refine ⟨v, hv, ?_⟩
    cases l with
    | base l =>
      cases l with
      | columns => exact O.columns_fit h hv
      | folds => exact O.folds_fit h hv
      | pallasQuotient => exact O.pallas_quotient_fits h hv
      | fingerprintQuotients => exact O.fingerprint_quotients_fit h hv
      | coordinateQuotients => exact O.coordinate_quotients_fit h hv
      | trace => exact O.trace_zero h hv
      | productOperands g j =>
        refine Kind.admissible_of_plain ?_ v
        change (if p.batched then Kind.mask FieldCode.pallas 2 CoinCode.none
          else Kind.triple FieldCode.pallas (CoinCode.pallas 1)).Plain
        split <;> trivial
      | _ => exact trivial
    | _ => exact trivial
  claim := O.claim

/-- **The prefix with products checked at one point is simulated.** For every profile and every
model and replay on the list that satisfy `Obligations`, the prefix game has a simulator that
reads no witness and no prover model, when every header is possible. It is `Schedule.simulated`
at this list: each step has its own draw, as every step of a schedule has, and the draw of an
evaluations step is the last pair of factors. A run that stops at a point step stops by the
rule of the replay, which the simulator runs on the same coins.

It does not say that a model satisfies `Obligations`, or that the list is the Rust's. -/
theorem simulated (O : Obligations M R ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, R.header x hc = hd) :
    (game M R (schedule p)).Simulated (tapes ν (schedule p)) Satisfies :=
  Schedule.simulated O.honest hall

end Capstone

/-! ## With the compact opening -/

section Opening

open LayoutS Disclosures Interactive CompactS

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Why : Type} {OC : Type*} {p : Profile}
  (O : KeyOpening) {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin O.G.pins → F128) (ι → F128)}
  {R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd (Fin O.G.pins → F128) Why (ι → F128)}
  {ν : Laws (sorts Fp Fq2) HC} {Satisfies : Stmt → Wit → Prop}

/-- **Hiding given the check, with products checked at one point, on an opening.** Take the
step list of the variant and an opening `O` whose words hold the `n` committed words after its
region (`hfit`). For every satisfying witness, what the retrying prover publishes has the law of
`StepList.retrySimulator`, which takes no witness. It is
`StepList.opening_successOnly_checked_hvzk_capstone` at this list, so the variant enters through
the list, through `n` and through `Ob`, and the opening layer is not changed.

Named assumptions: `Ob`, the obligations of the honest prover, which include the final claim;
`hunit`, the query is `1` on the unit vector of the word `u`; `hall`; `hfit`. `Ob` and `hunit`
are proved for no model of a prover of the variant. The other limits are in the module
docstring. -/
theorem opening_successOnly_checked_hvzk_capstone
    {Part : StepList.FinalPub (sorts Fp Fq2) (kind p) Stmt Hd O.G OC → Type*} {n : ℕ}
    (e : ι ≃ Fin n) (hfit : n + O.region ≤ O.words) (F : Frame F128 O.G Hd OC)
    (piv : Fin O.G.pins → O.S.PadIdx) (u : ι) (ν' : PMF OC) (Ob : Obligations M R ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, R.header x hc = hd)
    (hunit : ∀ x hd h pub,
      (publicGame R (schedule p)).SimReachable (tapes ν (schedule p)) x hd h pub →
        R.query pub (Pi.single u 1) = 1)
    (part : ∀ (_ : Hd) (_ : Fin O.G.pins → F128)
      (pub : StepList.FinalPub (sorts Fp Fq2) (kind p) Stmt Hd O.G OC),
        (Fin O.G.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (StepList.publishedLaw (schedule p) M R (tapes ν (schedule p))
        (O.dataOf e hfit) F piv u ν' (checkOf (O.dataOf e hfit) F R.query) part c)
      (StepList.retrySimulator (schedule p) R ν (O.dataOf e hfit) F piv u ν'
        (checkOf (O.dataOf e hfit) F R.query) c) :=
  StepList.opening_successOnly_checked_hvzk_capstone (𝔖 := sorts Fp Fq2)
    (kind := kind p) O e hfit F piv u ν' Ob.honest hall hunit part c

end Opening

/-! ## The hypotheses hold together

The theorems above assume `Obligations`, `hunit` and `hall`. This section gives one model and
one replay, for every profile, at which the three hold with a statement that every witness
satisfies. It shows that the hypotheses do not contradict each other, and no more. The model is
degenerate: the statement, the witness and the header are `Unit`, no rule stops, every clear
value and the committed vector are zero, and the query reads one word against the target zero.
It is not a model of Hinoki's prover and says nothing about one. -/

namespace Degenerate

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]

/-- A rule that never stops, for each kind: no challenge is refused, and a product is never
stopped for a public reason other than a zero challenge. -/
def rule {Q Why : Type} : (k : Kind FieldCode CoinCode) → k.Rule (sorts Fp Fq2) Q Why
  | .coins _ => fun _ _ => none
  | .free _ _ => ()
  | .mask _ _ _ => fun _ _ _ => none
  | .xor _ _ _ => fun _ _ _ => none
  | .triple _ _ => fun _ x _ => x.1
  | .trace _ _ _ => (fun _ z _ => .done z, fun _ _ _ b _ => .done b)

/-- The zero coins of each code. -/
def coin : (c : CoinCode) → (sorts Fp Fq2).Coin c
  | .none => ()
  | .pallas _ => fun _ => 0
  | .pallasGate _ => fun _ => 0
  | .fq2 _ => fun _ => 0
  | .f128 _ => fun _ => 0
  | .bytes _ => fun _ => 0
  | .primes => fun _ => 0

variable (p : Profile) {ι : Type} (u : ι) {Pins : Type}

/-- The degenerate replay on the list: rules that never stop, the query that reads the
committed word `u`, and the target zero. -/
def replay : Replay (sorts Fp Fq2) (kind p) Unit Unit Unit Pins Unit (ι → F128) where
  header _ _ := ()
  rule _ := rule _
  query _ := LinearMap.proj u
  target _ := 0

/-- The degenerate prover model on the list: every clear value is zero and the committed vector
is zero. -/
def model : ProverModel (sorts Fp Fq2) (kind p) Unit Unit Unit Pins (ι → F128) where
  clear _ _ _ := some (Kind.zero _ _)
  data _ _ _ := 0

/-- Laws of the public coins that put all mass on the zero coins. -/
noncomputable def laws : Laws (sorts Fp Fq2) Unit where
  header := PMF.pure ()
  coin c := PMF.pure (coin c)

/-- The degenerate replay and laws satisfy `hall`: the only header is possible. -/
theorem header_possible (x : Unit) (hd : Unit) :
    ∃ hc ∈ (laws (Fp := Fp) (Fq2 := Fq2)).header.support,
      (replay (Fp := Fp) (Fq2 := Fq2) (ι := ι) (Pins := Pins) p u).header x hc = hd :=
  ⟨(), by simp [laws], rfl⟩

variable [Fintype Fp] [Fintype Fq2]

/-- **The obligations are satisfiable.** The degenerate model and replay satisfy `Obligations`
on the list, for the statement that every witness satisfies. Zero integers fit every width,
zero words have trace zero, and the claim is `0 = 0`. It says nothing about a prover that sends
anything else. -/
theorem obligations :
    Obligations (model (Fp := Fp) (Fq2 := Fq2) (ι := ι) (Pins := Pins) p)
      (replay p u) laws (fun _ _ => True) where
  defined _ := rfl
  columns_fit _ h i := by
    cases h
    simp [Kind.zero, kind, Recovery.kind]
  folds_fit _ h i := by
    cases h
    simp [Kind.zero, kind, Recovery.kind]
  pallas_quotient_fits _ h i := by
    cases h
    simp [Kind.zero, kind, Recovery.kind]
  fingerprint_quotients_fit _ h i := by
    cases h
    simp [Kind.zero, kind, Recovery.kind]
  coordinate_quotients_fit _ h i := by
    cases h
    simp [Kind.zero, kind, Recovery.kind]
  trace_zero _ h i := by
    cases h
    simp [Kind.zero, kind, Recovery.kind]
  claim _ := by simp [replay, model]

/-- The degenerate replay satisfies `hunit` at the word `u`: its query reads that word. -/
theorem query_unit [DecidableEq ι] (x : Unit) (hd : Unit) (h : Pins)
    (pub : Pub (sorts Fp Fq2) (kind p) Unit Unit Pins)
    (_ : (publicGame (replay (Fp := Fp) (Fq2 := Fq2) (Pins := Pins) p u)
      (schedule p)).SimReachable (tapes laws (schedule p)) x hd h pub) :
    (replay (Fp := Fp) (Fq2 := Fq2) (Pins := Pins) p u).query pub (Pi.single u 1) = 1 := by
  simp [replay]

end Degenerate

end Interpolated

end PQZcash.Hinoki.ZK
