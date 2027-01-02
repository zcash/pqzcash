module

public import PQZcash.Hinoki.ZK.KeyOpeningWide
public import PQZcash.Hinoki.ZK.StepListKeyOpening

@[expose] public section

/-!
# The step list with layers of temporary products

The two payment keys of `zakura-core/common` at `a71b2fe4` prove a binary circuit that has
temporary products: bits that are products of affine forms and are not committed
(`circuit/binary_circuit/mod.rs:456-465`). After the sumcheck of the ordinary binary gates the
prover runs one more masked product sumcheck for each level of temporary products, the deepest
first (`project_layers` and `reduce_layer`, `proof/reductions/binary_sumcheck.rs:149-337`).
`Recovery.schedule` has no such steps. This file adds them for any number of layers.

## The steps of one layer

A layer with `r` rounds sends, in this order (`reduce_layer`, `binary_sumcheck.rs:298-337`; the
masks are in `pcs/gkr/transcript_masks.rs:143-215`):

* `layerClaim`: the weighted sum of the temporary products of the level, plus one mask word.
  Kind `mask`, one value, no coins.
* `layerRound`, `r` times: two coefficients, each plus one mask word, and then a scalar. Kind
  `mask`, two values, one scalar.
* `layerChildren`: the two terminals, each plus one mask word, a challenge, and two differences.
  Kind `triple`.
* `layerRho`: the scalar that joins the two terminals to the claim. Kind `coins`, one scalar.

These are the kinds of `gateClaim`, `gateRound`, `gateChildren` and `gateEta`. After the last
layer one challenge batches four checks for the ordinary gates and four for each layer
(`finish`, `transcript_masks.rs:217-235`), so the coins of `gateFinish` have `4 * (k + 1)`
coordinates with `k` layers.

## The objects

* `Label` is a step of `Recovery.Label` (`base`) or a step of a layer.
* `kind p rounds` is the shape of each step. `rounds` lists the rounds of the layers in transcript
  order, so its length is the number of layers. Only the kind of `gateFinish` depends on it
  (`kind_base`).
* `schedule p rounds` is `Recovery.schedule p` with the steps of the layers between `gateEta` and
  `gateFinish`. `gateSteps` and `closingSteps` are the two parts of `Recovery.ringSwitchSteps`
  on either side of the layers.
* `Obligations` and `Obligations.honest` are `Recovery.Obligations` and its theorem for this list.
* `layerWords` and `extraWords` count the mask words that the Rust commits for the layers.

**Three ways to number the layers.** Here a layer has its place `d` in the transcript, from
zero, and the first layer sent is the deepest level. `rounds` is in the same order. The Rust
numbers a level by its dependency depth, from 1 for the shallowest, so with `k` layers the layer
at place `d` has depth `k - d`. `Checks.projectAll` (`TemporaryTable.lean`) takes the levels
from the shallowest, the reverse of `rounds`.

## What is proved

* With no layer the list and the kinds are those of Recovery, under the injection `base`:
  `schedule_nil`, `kind_base_nil`.
* `simulated`: under `Obligations` the prefix with any number of layers is simulated from public
  data. Each step has its own draw, by construction of `Schedule`.
* `opening_successOnly_checked_hvzk_capstone`: under `Obligations`, `hunit` and `hall`, with the
  compact opening of a `KeyOpening` that holds the committed words, what the retrying prover
  publishes has the law of a simulator that takes no witness. It is
  `StepList.opening_successOnly_checked_hvzk_capstone` (`StepListKeyOpening.lean`) at this list.
* `payment2_opening_successOnly_checked_hvzk_capstone` and its sibling for the payment of 5
  notes: the same, under the same three hypotheses, at the measured openings of the two
  payments, with their measured committed words and one layer of 22 rounds. The profile, the
  model and the replay stay parameters.
* `Degenerate.obligations`, `Degenerate.query_unit`, `Degenerate.header_possible`: the three
  hypotheses hold together for a model that sends zeros. So the theorems above are not empty.
  The model is not a prover of anything.

## What is not proved

* **No replay and no prover with layers.** `M` and `R` are parameters. `Obligations` and `hunit`
  are hypotheses, and they are proved for no model of a prover here: `Degenerate` sends zeros.
  For the Recovery list, `StepFacts` gives the obligations and `query_blindSq_of_simReachable`
  gives `hunit`. Their counterparts for a list with layers need a replay with layers and its
  claim chain. `TemporaryTable.lean` has the identity of clear values that such a chain would
  use.
* **The Recovery theorems are not instances of these by a map of labels.** `Recovery.Label` has
  no layer steps, so this file has its own labels. No theorem transports a model or a replay
  along `base`. The Recovery endpoints are proved from the same `StepList` theorems
  (`PruneCompact.lean`, `KeyOpeningHiding.lean`).
* **Fidelity.** That this list is the order of the Rust, and that each mask word of a layer is
  read by one message, are readings of the source. Nothing here is about a Rust run.
* **A profile of a payment key.** The payments have 16 lanes at level 1 and no profile, game or
  bound in the random-oracle model in this library. `rounds = [22]` is a measured literal: the
  layer of both payments. It is used in the example of the counts and in the two payment
  theorems.
* What `Prefix.lean` does not prove for the Recovery list is not proved for this list either:
  uniform pads, Fiat–Shamir, and the two aborts of a product.
* The theorems with the opening are about the model. They say nothing about the hash layer, the
  probability that an attempt fails, or a view that contains a failed attempt.
-/

namespace PQZcash.Hinoki.ZK.Temporary

open PQZcash.Oracle PQZcash.Fields Schedule Recovery

/-! ## Labels, kinds and the list -/

/-- The steps of the prover with layers of temporary products. A layer is numbered by its place
`d` in the transcript, from zero: the first layer sent is the deepest level. The module docstring
maps this to the depth of the Rust. -/
inductive Label where
  /-- A step of the list without layers. -/
  | base (l : Recovery.Label)
  /-- The initial claim of layer `d`: the weighted sum of its temporary products. -/
  | layerClaim (d : ℕ)
  /-- Round `t` of the sumcheck of layer `d`. -/
  | layerRound (d t : ℕ)
  /-- The terminals of layer `d` with their sacrificed product. -/
  | layerChildren (d : ℕ)
  /-- The scalar that joins the terminals of layer `d` to the claim. -/
  | layerRho (d : ℕ)

/-- The shape of each step. A step of `Recovery.Label` keeps its kind, except that the challenge
that batches the checks of the binary gates has four coordinates for the ordinary gates and four
for each layer. The steps of a layer have the kinds of the ordinary gate sumcheck. -/
def kind (p : Profile) (rounds : List ℕ) : Label → Kind FieldCode CoinCode
  | .base .gateFinish => .coins (.f128 (4 * (rounds.length + 1)))
  | .base l => Recovery.kind p l
  | .layerClaim _ => .mask .f128 1 .none
  | .layerRound _ _ => .mask .f128 2 (.f128 1)
  | .layerChildren _ => .triple .f128 (.f128 1)
  | .layerRho _ => .coins (.f128 1)

/-- The steps of layer `d` with `r` rounds: its claim, its rounds, its terminals and the scalar
that joins them. -/
def layerSteps (d r : ℕ) : List Label :=
  .layerClaim d :: ((List.range r).map (.layerRound d) ++ [.layerChildren d, .layerRho d])

/-- The steps of the layers with the rounds `rounds`, numbered from `d`. -/
def layersSteps : ℕ → List ℕ → List Label
  | _, [] => []
  | d, r :: rs => layerSteps d r ++ layersSteps (d + 1) rs

/-- The steps of the ordinary binary gates, up to the scalar that projects their claim: the first
part of `Recovery.ringSwitchSteps`. -/
def gateSteps (p : Profile) : List Recovery.Label :=
  (if 0 < p.gateLog then [.gateBatch] else []) ++ [.gateClaim] ++
    (List.range p.productLog).map .gateRound ++ [.gateChildren, .gateEta]

/-- The steps from the challenge that batches the checks of the binary gates to trace packing:
the second part of `Recovery.ringSwitchSteps`. -/
def closingSteps (p : Profile) : List Recovery.Label :=
  [.gateFinish, .bindingSeed, .batchBeta] ++ (List.range p.logBits).map .openingRound ++ [.trace]

/-- The ring-switch transcript without layers is the gates and then the closing steps. -/
theorem ringSwitchSteps_eq (p : Profile) :
    Recovery.ringSwitchSteps p = gateSteps p ++ closingSteps p := by
  simp [Recovery.ringSwitchSteps, gateSteps, closingSteps]

/-- The ring-switch transcript with layers: the binary gates, the layers, the challenge that
batches the checks, the opening sumcheck and trace packing. -/
def ringSwitchSteps (p : Profile) (rounds : List ℕ) : List Label :=
  (gateSteps p).map .base ++ layersSteps 0 rounds ++ (closingSteps p).map .base

/-- The schedule with layers: the steps of `Recovery.schedule p` in their order, with the steps
of the layers after `gateEta` and before `gateFinish`. -/
def schedule (p : Profile) (rounds : List ℕ) : List Label :=
  (Recovery.Label.slack :: (pallasSteps p ++ bridgeSteps p ++ reductionSteps p)).map .base ++
    ringSwitchSteps p rounds

/-- With no layer a step of `Recovery.Label` has its kind of `Recovery.kind`. -/
theorem kind_base_nil (p : Profile) (l : Recovery.Label) :
    kind p [] (.base l) = Recovery.kind p l := by
  cases l <;> rfl

/-- A step of `Recovery.Label` other than `gateFinish` has its kind of `Recovery.kind`, with any
layers. -/
theorem kind_base (p : Profile) (rounds : List ℕ) {l : Recovery.Label}
    (h : l ≠ Recovery.Label.gateFinish) : kind p rounds (.base l) = Recovery.kind p l := by
  cases l <;> first | rfl | exact absurd rfl h

/-- **With no layer the list is the Recovery list.** The schedule with no layer is
`Recovery.schedule p` under the injection `base`. -/
theorem schedule_nil (p : Profile) : schedule p [] = (Recovery.schedule p).map .base := by
  simp [schedule, ringSwitchSteps, layersSteps, Recovery.schedule, ringSwitchSteps_eq]

/-! ## Counts -/

/-- A layer with `r` rounds has `r + 3` steps. -/
theorem layerSteps_length (d r : ℕ) : (layerSteps d r).length = r + 3 := by
  simp [layerSteps]

/-- The layers have `r + 3` steps for each number of rounds `r`. -/
theorem layersSteps_length : ∀ (d : ℕ) (rounds : List ℕ),
    (layersSteps d rounds).length = (rounds.map (· + 3)).sum
  | _, [] => rfl
  | d, r :: rs => by
    simp [layersSteps, layerSteps_length, layersSteps_length (d + 1) rs]

/-- The schedule with layers has the steps of the Recovery list and the steps of the layers. -/
theorem schedule_length (p : Profile) (rounds : List ℕ) :
    (schedule p rounds).length = (Recovery.schedule p).length + (rounds.map (· + 3)).sum := by
  simp only [schedule, ringSwitchSteps, Recovery.schedule, ringSwitchSteps_eq,
    List.length_append, List.length_map, List.length_cons, layersSteps_length]
  omega

/-- The mask words that the Rust commits for a layer with `r` rounds: one for the claim, two for
each round and six for the two triples of the sacrificed product (`extend_circuit`,
`pcs/gkr/transcript_masks.rs:42-45`, and `words`, `:38-40`). This is a count read from the source.
The model's draws of a step are those of its kind. -/
def layerWords (r : ℕ) : ℕ := 1 + 2 * r + 6

/-- The mask words that the Rust commits for all layers. -/
def extraWords (rounds : List ℕ) : ℕ := (rounds.map layerWords).sum

/-- The layer of both payment keys has 22 rounds (measured, 3,477,824 and 3,809,600 temporary
products), so it has 25 steps, commits 51 mask words, and the batch challenge has 8
coordinates. -/
example : (layerSteps 0 22).length = 25 ∧ extraWords [22] = 51 ∧ 4 * ([22].length + 1) = 8 :=
  ⟨layerSteps_length 0 22, rfl, rfl⟩

/-! ## The obligations and the simulation -/

section Capstone

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Pins Why Data : Type} [AddCommGroup Data] [Module F128 Data]

/-- The deterministic obligations of an honest prover with layers, for a model `M` and a replay
`R` on the schedule of the profile `p` with the layers `rounds`. The fields are those of
`Recovery.Obligations` on this list. Each is about the states that the real run can reach from a
satisfying witness (`Schedule.Reach`).

* `defined`: no check of the prover fails, at the steps of the layers too.
* `columns_fit`, `folds_fit`, the three `quotient` fields: the clear integers fit their widths.
* `trace_zero`: every clear word of trace packing has trace zero.
* `claim`: the committed data satisfy the final claim of the public replay. With layers this
  holds the correctness of the projection through each layer.

It is a hypothesis. In this library only the model `Degenerate`, which sends zeros, satisfies
it. -/
structure Obligations {p : Profile} {rounds : List ℕ}
    (M : ProverModel (sorts Fp Fq2) (kind p rounds) Stmt Wit Hd Pins Data)
    (R : Replay (sorts Fp Fq2) (kind p rounds) Stmt HC Hd Pins Why Data)
    (ν : Laws (sorts Fp Fq2) HC) (Satisfies : Stmt → Wit → Prop) : Prop where
  /-- The clear values of each step are defined. -/
  defined : ∀ {l r q t}, Reach M R ν Satisfies (schedule p rounds) (l :: r) q t →
    (M.clear l q t).isSome
  /-- Each clear column sum is below `2 ^ columnBits`. -/
  columns_fit : ∀ {r q t} {v : Fin p.columns → ℕ},
    Reach M R ν Satisfies (schedule p rounds) (.base .columns :: r) q t →
      M.clear (.base .columns) q t = some v → ∀ i, v i < 2 ^ p.columnBits
  /-- Each clear column fold is below `2 ^ foldBits`. -/
  folds_fit : ∀ {r q t} {v : Fin p.folds → ℕ},
    Reach M R ν Satisfies (schedule p rounds) (.base .folds :: r) q t →
      M.clear (.base .folds) q t = some v → ∀ i, v i < 2 ^ p.foldBits
  /-- The quotient of the lifted Pallas equation is below `2 ^ quotientBits`. -/
  pallas_quotient_fits : ∀ {r q t} {v : Fin 1 → ℕ},
    Reach M R ν Satisfies (schedule p rounds) (.base .pallasQuotient :: r) q t →
      M.clear (.base .pallasQuotient) q t = some v → ∀ i, v i < 2 ^ p.quotientBits
  /-- The three quotients of the fingerprints are below `2 ^ quotientBits`. -/
  fingerprint_quotients_fit : ∀ {r q t} {v : Fin 3 → ℕ},
    Reach M R ν Satisfies (schedule p rounds) (.base .fingerprintQuotients :: r) q t →
      M.clear (.base .fingerprintQuotients) q t = some v → ∀ i, v i < 2 ^ p.quotientBits
  /-- The two quotients of the coordinates are below `2 ^ quotientBits`. -/
  coordinate_quotients_fit : ∀ {r q t} {v : Fin 2 → ℕ},
    Reach M R ν Satisfies (schedule p rounds) (.base .coordinateQuotients :: r) q t →
      M.clear (.base .coordinateQuotients) q t = some v → ∀ i, v i < 2 ^ p.quotientBits
  /-- Each clear word of trace packing has trace zero. -/
  trace_zero : ∀ {r q t} {z : Fin p.lanes → F128},
    Reach M R ν Satisfies (schedule p rounds) (.base .trace :: r) q t →
      M.clear (.base .trace) q t = some z → ∀ i, Trace.tr 128 (z i) = 0
  /-- At the end the committed data satisfy the final claim. -/
  claim : ∀ {q t}, Reach M R ν Satisfies (schedule p rounds) [] q t →
    R.query q (M.data q.reg.stmt t.wit t.pads) = R.target q

variable {p : Profile} {rounds : List ℕ}
  {M : ProverModel (sorts Fp Fq2) (kind p rounds) Stmt Wit Hd Pins Data}
  {R : Replay (sorts Fp Fq2) (kind p rounds) Stmt HC Hd Pins Why Data}
  {ν : Laws (sorts Fp Fq2) HC} {Satisfies : Stmt → Wit → Prop}

/-- The obligations give `Schedule.Honest` for the list with layers. The steps of a layer ask
only that their clear values are defined: their kinds are `mask`, `triple` and `coins`. -/
theorem Obligations.honest (O : Obligations M R ν Satisfies) :
    Honest M R ν Satisfies (schedule p rounds) where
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

/-- **The prefix with layers of temporary products is simulated.** For every profile, every
number of layers and rounds, and every model and replay on the list that satisfy `Obligations`,
the prefix game has a simulator that reads no witness and no prover model, when every header is
possible. It is `Schedule.simulated` at this list: each step of a layer has its own draw, as
every step of a schedule has.

It does not say that a model satisfies `Obligations`, or that the list is the Rust's. -/
theorem simulated (O : Obligations M R ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, R.header x hc = hd) :
    (game M R (schedule p rounds)).Simulated (tapes ν (schedule p rounds)) Satisfies :=
  Schedule.simulated O.honest hall

end Capstone

/-! ## With the compact opening -/

section Opening

open LayoutS Disclosures Interactive CompactS

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Why : Type} {OC : Type*} {p : Profile} {rounds : List ℕ}
  (O : KeyOpening) {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : ProverModel (sorts Fp Fq2) (kind p rounds) Stmt Wit Hd (Fin O.G.pins → F128) (ι → F128)}
  {R : Replay (sorts Fp Fq2) (kind p rounds) Stmt HC Hd (Fin O.G.pins → F128) Why (ι → F128)}
  {ν : Laws (sorts Fp Fq2) HC} {Satisfies : Stmt → Wit → Prop}

/-- **Hiding given the check, with layers of temporary products, on an opening.** Take the step
list with the layers `rounds` and an opening `O` whose words hold the `n` committed words after
its region (`hfit`). For every satisfying witness, what the retrying prover publishes has the
law of `StepList.retrySimulator`, which takes no witness. It is
`StepList.opening_successOnly_checked_hvzk_capstone` at this list, so the layers enter through
the list, through `n` and through `Ob`, and the opening layer is not changed.

Named assumptions: `Ob`, the obligations of the honest prover, which include the final claim;
`hunit`, the query is `1` on the unit vector of the word `u`; `hall`; `hfit`. `Ob` and `hunit`
are proved for no model of a prover with layers. The other limits are in the module docstring. -/
theorem opening_successOnly_checked_hvzk_capstone
    {Part : StepList.FinalPub (sorts Fp Fq2) (kind p rounds) Stmt Hd O.G OC → Type*} {n : ℕ}
    (e : ι ≃ Fin n) (hfit : n + O.region ≤ O.words) (F : Frame F128 O.G Hd OC)
    (piv : Fin O.G.pins → O.S.PadIdx) (u : ι) (ν' : PMF OC) (Ob : Obligations M R ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, R.header x hc = hd)
    (hunit : ∀ x hd h pub,
      (publicGame R (schedule p rounds)).SimReachable (tapes ν (schedule p rounds)) x hd h pub →
        R.query pub (Pi.single u 1) = 1)
    (part : ∀ (_ : Hd) (_ : Fin O.G.pins → F128)
      (pub : StepList.FinalPub (sorts Fp Fq2) (kind p rounds) Stmt Hd O.G OC),
        (Fin O.G.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (StepList.publishedLaw (schedule p rounds) M R (tapes ν (schedule p rounds))
        (O.dataOf e hfit) F piv u ν' (checkOf (O.dataOf e hfit) F R.query) part c)
      (StepList.retrySimulator (schedule p rounds) R ν (O.dataOf e hfit) F piv u ν'
        (checkOf (O.dataOf e hfit) F R.query) c) :=
  StepList.opening_successOnly_checked_hvzk_capstone (𝔖 := sorts Fp Fq2)
    (kind := kind p rounds) O e hfit F piv u ν' Ob.honest hall hunit part c

end Opening

/-! ## At the openings of the two payments -/

section Payments

open LayoutS Disclosures Interactive CompactS

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Why : Type} {OC : Type*} {p : Profile} {ι : Type}
  [Fintype ι] [DecidableEq ι] {ν : Laws (sorts Fp Fq2) HC} {Satisfies : Stmt → Wit → Prop}

/-- The measured 60,579 committed words of the payment of 2 notes and the region fit the words
of its opening. The number is measured by a key probe of common `a71b2fe4`. It includes the 51
mask words of the layer of temporary products. -/
theorem payment2_fit : 60579 + KeyOpening.payment2.region ≤ KeyOpening.payment2.words := by
  rw [KeyOpening.payment2_words.1, KeyOpening.payment2_words.2]
  omega

/-- The measured 97,561 committed words of the payment of 5 notes and the region fit the words
of its opening. The number is measured by a key probe of common `a71b2fe4`. It includes the 51
mask words of the layer of temporary products. -/
theorem payment5_fit : 97561 + KeyOpening.payment5.region ≤ KeyOpening.payment5.words := by
  rw [KeyOpening.payment5_words.1, KeyOpening.payment5_words.2]
  omega

/-- **Hiding given the check at the opening of the payment of 2 notes, with its layer of
temporary products.** `opening_successOnly_checked_hvzk_capstone` at `KeyOpening.payment2`,
with 60,579 committed words and one layer of 22 rounds. These numbers and the geometry are
measured and copied. The profile `p`, the model `M` and the replay `R` are parameters.

It is not a statement about a payment proof: `Ob` and `hunit` are proved for no model of a
prover. It has
no room condition, the Rust does not run this check, and coverage without a check is open at
this placement, which has block-pad blocks. -/
theorem payment2_opening_successOnly_checked_hvzk_capstone
    {M : ProverModel (sorts Fp Fq2) (kind p [22]) Stmt Wit Hd
      (Fin KeyOpening.payment2.G.pins → F128) (ι → F128)}
    {R : Replay (sorts Fp Fq2) (kind p [22]) Stmt HC Hd
      (Fin KeyOpening.payment2.G.pins → F128) Why (ι → F128)}
    {Part : StepList.FinalPub (sorts Fp Fq2) (kind p [22]) Stmt Hd KeyOpening.payment2.G OC →
      Type*}
    (e : ι ≃ Fin 60579) (F : Frame F128 KeyOpening.payment2.G Hd OC)
    (piv : Fin KeyOpening.payment2.G.pins → KeyOpening.payment2.S.PadIdx) (u : ι) (ν' : PMF OC)
    (Ob : Obligations M R ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, R.header x hc = hd)
    (hunit : ∀ x hd h pub,
      (publicGame R (schedule p [22])).SimReachable (tapes ν (schedule p [22])) x hd h pub →
        R.query pub (Pi.single u 1) = 1)
    (part : ∀ (_ : Hd) (_ : Fin KeyOpening.payment2.G.pins → F128)
      (pub : StepList.FinalPub (sorts Fp Fq2) (kind p [22]) Stmt Hd KeyOpening.payment2.G OC),
        (Fin KeyOpening.payment2.G.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (StepList.publishedLaw (schedule p [22]) M R (tapes ν (schedule p [22]))
        (KeyOpening.payment2.dataOf e payment2_fit) F piv u ν'
        (checkOf (KeyOpening.payment2.dataOf e payment2_fit) F R.query) part c)
      (StepList.retrySimulator (schedule p [22]) R ν
        (KeyOpening.payment2.dataOf e payment2_fit) F piv u ν'
        (checkOf (KeyOpening.payment2.dataOf e payment2_fit) F R.query) c) :=
  opening_successOnly_checked_hvzk_capstone KeyOpening.payment2 e payment2_fit F piv u ν' Ob
    hall hunit part c

/-- **Hiding given the check at the opening of the payment of 5 notes, with its layer of
temporary products.** `opening_successOnly_checked_hvzk_capstone` at the opening
`KeyOpening.payment5`, with 97,561 committed words and one layer of 22 rounds. The limits are
those of `payment2_opening_successOnly_checked_hvzk_capstone`. -/
theorem payment5_opening_successOnly_checked_hvzk_capstone
    {M : ProverModel (sorts Fp Fq2) (kind p [22]) Stmt Wit Hd
      (Fin KeyOpening.payment5.G.pins → F128) (ι → F128)}
    {R : Replay (sorts Fp Fq2) (kind p [22]) Stmt HC Hd
      (Fin KeyOpening.payment5.G.pins → F128) Why (ι → F128)}
    {Part : StepList.FinalPub (sorts Fp Fq2) (kind p [22]) Stmt Hd KeyOpening.payment5.G OC →
      Type*}
    (e : ι ≃ Fin 97561) (F : Frame F128 KeyOpening.payment5.G Hd OC)
    (piv : Fin KeyOpening.payment5.G.pins → KeyOpening.payment5.S.PadIdx) (u : ι) (ν' : PMF OC)
    (Ob : Obligations M R ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, R.header x hc = hd)
    (hunit : ∀ x hd h pub,
      (publicGame R (schedule p [22])).SimReachable (tapes ν (schedule p [22])) x hd h pub →
        R.query pub (Pi.single u 1) = 1)
    (part : ∀ (_ : Hd) (_ : Fin KeyOpening.payment5.G.pins → F128)
      (pub : StepList.FinalPub (sorts Fp Fq2) (kind p [22]) Stmt Hd KeyOpening.payment5.G OC),
        (Fin KeyOpening.payment5.G.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (StepList.publishedLaw (schedule p [22]) M R (tapes ν (schedule p [22]))
        (KeyOpening.payment5.dataOf e payment5_fit) F piv u ν'
        (checkOf (KeyOpening.payment5.dataOf e payment5_fit) F R.query) part c)
      (StepList.retrySimulator (schedule p [22]) R ν
        (KeyOpening.payment5.dataOf e payment5_fit) F piv u ν'
        (checkOf (KeyOpening.payment5.dataOf e payment5_fit) F R.query) c) :=
  opening_successOnly_checked_hvzk_capstone KeyOpening.payment5 e payment5_fit F piv u ν' Ob
    hall hunit part c

end Payments

/-! ## The hypotheses hold together

The theorems above assume `Obligations`, `hunit` and `hall`. This section gives one model and
one replay, for every profile and all layers, at which the three hold with a statement that
every witness satisfies. It shows that the hypotheses do not contradict each other, and no more.
The model is degenerate: the statement, the witness and the header are `Unit`, no rule stops,
every clear value and the committed vector are zero, and the query reads one word against the
target zero. It is not a model of Hinoki's prover and says nothing about one. -/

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

variable (p : Profile) (rounds : List ℕ) {ι : Type} (u : ι) {Pins : Type}

/-- The degenerate replay on the list with layers: rules that never stop, the query that reads
the committed word `u`, and the target zero. -/
def replay : Replay (sorts Fp Fq2) (kind p rounds) Unit Unit Unit Pins Unit (ι → F128) where
  header _ _ := ()
  rule _ := rule _
  query _ := LinearMap.proj u
  target _ := 0

/-- The degenerate prover model on the list with layers: every clear value is zero and the
committed vector is zero. -/
def model : ProverModel (sorts Fp Fq2) (kind p rounds) Unit Unit Unit Pins (ι → F128) where
  clear _ _ _ := some (Kind.zero _ _)
  data _ _ _ := 0

/-- Laws of the public coins that put all mass on the zero coins. -/
noncomputable def laws : Laws (sorts Fp Fq2) Unit where
  header := PMF.pure ()
  coin c := PMF.pure (coin c)

/-- The degenerate replay and laws satisfy `hall`: the only header is possible. -/
theorem header_possible (x : Unit) (hd : Unit) :
    ∃ hc ∈ (laws (Fp := Fp) (Fq2 := Fq2)).header.support,
      (replay (Fp := Fp) (Fq2 := Fq2) (ι := ι) (Pins := Pins) p rounds u).header x hc = hd :=
  ⟨(), by simp [laws], rfl⟩

variable [Fintype Fp] [Fintype Fq2]

/-- **The obligations are satisfiable.** The degenerate model and replay satisfy `Obligations`
on the list with any layers, for the statement that every witness satisfies. Zero integers fit
every width, zero words have trace zero, and the claim is `0 = 0`. It says nothing about a
prover that sends anything else. -/
theorem obligations :
    Obligations (model (Fp := Fp) (Fq2 := Fq2) (ι := ι) (Pins := Pins) p rounds)
      (replay p rounds u) laws (fun _ _ => True) where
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
    (pub : Pub (sorts Fp Fq2) (kind p rounds) Unit Unit Pins)
    (_ : (publicGame (replay (Fp := Fp) (Fq2 := Fq2) (Pins := Pins) p rounds u)
      (schedule p rounds)).SimReachable (tapes laws (schedule p rounds)) x hd h pub) :
    (replay (Fp := Fp) (Fq2 := Fq2) (Pins := Pins) p rounds u).query pub (Pi.single u 1) = 1 := by
  simp [replay]

/-- The theorem at the opening of the payment of 2 notes applies to the degenerate model, with
every hypothesis discharged. The conclusion is about a prover that sends zeros. -/
example [Fintype ι] [DecidableEq ι] {OC : Type} (e : ι ≃ Fin 60579)
    (F : CompactS.Frame F128 LayoutS.KeyOpening.payment2.G Unit OC)
    (piv : Fin LayoutS.KeyOpening.payment2.G.pins → LayoutS.KeyOpening.payment2.S.PadIdx)
    (ν' : PMF OC) (c : ℕ) :
    PerfectHVZK (fun _ _ => True)
      (StepList.publishedLaw (schedule p [22]) (model (Fp := Fp) (Fq2 := Fq2) p [22])
        (replay (Fp := Fp) (Fq2 := Fq2) p [22] u) (tapes laws (schedule p [22]))
        (LayoutS.KeyOpening.payment2.dataOf e payment2_fit) F piv u ν'
        (CompactS.checkOf (LayoutS.KeyOpening.payment2.dataOf e payment2_fit) F
          (replay (Fp := Fp) (Fq2 := Fq2) p [22] u).query) (fun _ _ _ _ => ()) c)
      (StepList.retrySimulator (schedule p [22]) (replay (Fp := Fp) (Fq2 := Fq2) p [22] u) laws
        (LayoutS.KeyOpening.payment2.dataOf e payment2_fit) F piv u ν'
        (CompactS.checkOf (LayoutS.KeyOpening.payment2.dataOf e payment2_fit) F
          (replay (Fp := Fp) (Fq2 := Fq2) p [22] u).query) c) :=
  payment2_opening_successOnly_checked_hvzk_capstone e F piv u ν' (obligations p [22] u)
    (header_possible p [22] u) (query_unit p [22] u) (fun _ _ _ _ => ()) c

end Degenerate

end PQZcash.Hinoki.ZK.Temporary
