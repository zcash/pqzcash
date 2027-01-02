module

public import CompElliptic.Fields.Pasta
public import PQZcash.Fields.Fp64
public import PQZcash.Hinoki.ZK.Schedule

@[expose] public section

/-!
# The step list of Hinoki's Recovery prover as a schedule

`Schedule.lean` proves perfect honest-verifier zero knowledge, with an ideal opening, for any list
of masked steps. This file gives the list for Hinoki: every message of the stock prover from the
commitment header up to the opening of the commitment, in transcript order. The source is
`zakura-core/common` at `aebabca86393697f22f0ab8c85cef682828bb7cf`, and `notes/schedule.md` gives
the Rust location, the counts and the pads of each row.

## The objects

* `Label` names each step. `Profile` holds the counts on which the list depends, and
  `Profile.recovery` the counts of the pinned Recovery key.
* `kind p l` is the shape of step `l`: which field, how many values, which pad, which coins.
* `schedule p` is the list of labels in transcript order.
* `sorts Fp Fq2` gives the types: any fields for the Pallas base field and for the quadratic
  extension of the 64-bit field, and `F128` for the binary field. The theorems are for finite
  `Fp` and `Fq2` and do not use which fields they are.

## What is proved

`Schedule.simulated` gives for every profile, every `ProverModel` and every `Replay` on this list
that satisfy `Obligations` a simulator of the prefix that reads no witness and no `ProverModel`.
Every message of the list has its own pad by construction of `Schedule`. That this list is the
Rust's order rests on `notes/schedule.md`.

## What is not proved

* **Fidelity.** No `ProverModel` or `Replay` of the Rust prover is defined here. That a model
  computes what the Rust computes, and that the list below is the Rust's order, rest on
  `notes/schedule.md`.
* **The obligations.** `Obligations` is a hypothesis. Its fields are the deterministic facts of
  the protocol, and `notes/schedule.md` lists their Rust locations.
* **Prover-side failures.** `Obligations.defined` includes that three checks of the Rust prover
  that read the secret never fail for a valid witness: its terminal check after the 64-bit
  sumcheck (`sumcheck.rs:257-259`), the congruence and quotient checks of the bridge
  (`pcs/bitz/mod.rs:286-289`, `prime_fingerprints.rs:206-223`), and the width check of a masked
  integer (`pcs/mod.rs:521-523`). None is proved here, where the prover is a parameter. For the
  model of the designed Recovery prover, later files prove some of them under their stated
  hypotheses: the widths (`Shape.columns_lt`, `Shape.folds_lt` and their siblings in
  `RecoveryBase.lean`) from `Rows.Shape`, which `Pallas.shape` gives from integers of the key
  that `*_keyNumbers` (`KeyProfiles.lean`) checks at the five profiles; and the Pallas
  congruence before row 15 (`Pallas.incoming`, `PallasBridge.lean`). `Forest.tableFacts`
  (`RootRows.lean`) still assumes the congruences of rows 15 to 17 (`Rows.Incoming`). None of
  this is about the Rust prover. If a check could fail, the abort would depend on the witness.
* **Three counts of Recovery.** The split of the terminal factors into groups, the number of
  unused committed bits, and the column width 58 are not computed from the key. See
  `Profile.recovery`.
* **The opening.** The compact witness masking and the commitment are replaced by the ideal
  service of `Ideal.lean`. Nothing about them is assumed.
* **Uniform pads.** A model's pads are uniform on their types. The Rust derives each Pallas pad
  from 64 uniform bytes reduced modulo the field size, which is close to uniform and not equal to
  it. The other pads are uniform.
* **Fiat–Shamir.** The game is interactive. Work nonces are public functions of the transcript and
  appear only inside a rule of the `Replay`.
* **Two aborts of a product.** In the product trees and the binary gates the Rust stops before the
  challenge of a sacrifice when its work nonce exceeds 65,535. A `Replay` can express this only as
  a zero challenge, and the view then does not say which of the two happened.
-/

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Oracle PQZcash.Fields Schedule

/-! ## Fields and coins -/

/-- The three fields of the prover's messages: the Pallas base field, the quadratic extension of
the 64-bit field, and the binary field with `2 ^ 128` elements. -/
inductive FieldCode where
  | pallas
  | fq2
  | f128

/-- The types of the verifier's coins. `none` is for a step without a challenge. `primes` is the
three 64-bit moduli of the bridge fingerprints. -/
inductive CoinCode where
  /-- No coins. -/
  | none
  /-- `n` challenges in the Pallas base field. -/
  | pallas (n : ℕ)
  /-- `n` round challenges of the Pallas gate sumcheck, in the Pallas base field. The coins are
  those of `pallas n`. The code is its own so that a decoder may read these challenges from a
  number of samples that is not that of the other Pallas challenges. -/
  | pallasGate (n : ℕ)
  /-- `n` challenges in the quadratic extension. -/
  | fq2 (n : ℕ)
  /-- `n` challenges in the binary field. -/
  | f128 (n : ℕ)
  /-- `n` sampled bytes. -/
  | bytes (n : ℕ)
  /-- Three 64-bit moduli. -/
  | primes

/-- The types of Hinoki's schedule, for any fields `Fp` and `Fq2` with decidable equality. The
binary field is `F128`, and trace packing uses its 128-term trace. It is computable when the field
operations are. -/
abbrev sorts (Fp Fq2 : Type) [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2] :
    Sorts FieldCode CoinCode where
  El
    | .pallas => Fp
    | .fq2 => Fq2
    | .f128 => F128
  B := F128
  Coin
    | .none => Unit
    | .pallas n => Fin n → Fp
    | .pallasGate n => Fin n → Fp
    | .fq2 n => Fin n → Fq2
    | .f128 n => Fin n → F128
    | .bytes n => Fin n → BitVec 8
    | .primes => Fin 3 → BitVec 64
  N := 128
  elField
    | .pallas => inferInstanceAs (Field Fp)
    | .fq2 => inferInstanceAs (Field Fq2)
    | .f128 => inferInstanceAs (Field F128)
  elDecEq
    | .pallas => inferInstanceAs (DecidableEq Fp)
    | .fq2 => inferInstanceAs (DecidableEq Fq2)
    | .f128 => inferInstanceAs (DecidableEq F128)

/-- For finite `Fp` and `Fq2` the fields of `sorts` are finite, and `F128` has `2 ^ 128`
elements. Only laws and theorems use this instance. -/
noncomputable instance sortsFinite (Fp Fq2 : Type) [Field Fp] [Fintype Fp] [DecidableEq Fp]
    [Field Fq2] [Fintype Fq2] [DecidableEq Fq2] : (sorts Fp Fq2).Finite where
  elFintype
    | .pallas => inferInstanceAs (Fintype Fp)
    | .fq2 => inferInstanceAs (Fintype Fq2)
    | .f128 => inferInstanceAs (Fintype F128)
  bFintype := inferInstanceAs (Fintype F128)
  bCharP := inferInstanceAs (CharP F128 2)
  card_B := F128.card

/-! ## The profile -/

/-- The counts that fix the shape of the schedule. Each is a function of the relation and of
the commitment key in the Rust. `notes/schedule.md` gives the expression for each. -/
structure Profile where
  /-- Coordinates of the challenge that batches the Pallas equations. -/
  eqLog : ℕ
  /-- Coefficients sent in one round of the Pallas gate sumcheck. -/
  degree : ℕ
  /-- Rounds of the Pallas gate sumcheck. -/
  gateRounds : ℕ
  /-- The number of terminal factors of each gate group, in order. A lookup selection counts as a
  group of three. A group of `d` factors has `d - 1` products. -/
  groups : List ℕ
  /-- Rounds of the sumcheck that batches the products, when there are at least four. -/
  batchRounds : ℕ
  /-- Column sums of the bridge. -/
  columns : ℕ
  /-- The width of a column sum in bits. -/
  columnBits : ℕ
  /-- Rounds of the 64-bit sumcheck, and of the opening sumcheck. -/
  logBits : ℕ
  /-- Integer column folds. -/
  folds : ℕ
  /-- The width of a column fold in bits. -/
  foldBits : ℕ
  /-- The width of a quotient in bits. -/
  quotientBits : ℕ
  /-- The logarithm of the number of columns of the bit matrix. -/
  columnsLog : ℕ
  /-- The logarithm of the number of rows. The product trees have `rowsLog + 1` layers. -/
  rowsLog : ℕ
  /-- Coordinates of the challenge that batches the binary gates. Zero if there is one gate. -/
  gateLog : ℕ
  /-- Rounds of the binary gate sumcheck. -/
  productLog : ℕ
  /-- Words of trace packing. -/
  lanes : ℕ
  /-- Committed random bits that no message reads: unused bits of pad slots and alignment gaps. -/
  slackBits : ℕ
  /-- The products of a reduction are checked together at one point of an interpolation, when
  the reduction has at least two (`zakura-core/common` pull request 1474, read at `3d36b750e`).
  The default is the protocol with a sacrifice for each product, or a product sumcheck. -/
  pointwise : Bool := false

namespace Profile

/-- The number of products of terminal factors. -/
def products (p : Profile) : ℕ := (p.groups.map (· - 1)).sum

/-- The products are checked by one batched sumcheck when there are at least four. Otherwise each
has its own sacrifice. This is the test of `masked_pallas.rs::Exchange::mul`. -/
def batched (p : Profile) : Bool := decide (4 ≤ p.products)

/-- The layers of the product trees are checked at one point: the profile asks for it, there
are at least two layers (`batch_triples`, `pcs/gkr/transcript_masks.rs:106-108`), and the
`2 * (rowsLog + 1) + 1` nodes `0, 1, …` are distinct elements of the binary field. The last
condition holds for every key: the Rust asks for a distinct domain when it prepares the words
(`transcript_masks.rs:207`). -/
def pointTrees (p : Profile) : Bool :=
  p.pointwise && decide (2 ≤ p.rowsLog + 1) && decide (2 * (p.rowsLog + 1) < 2 ^ 128)

/-- Without the flag the layers have a sacrifice each. -/
theorem pointTrees_of_not_pointwise {p : Profile} (h : p.pointwise = false) :
    p.pointTrees = false := by
  simp [pointTrees, h]

/-- The products of terminal factors are checked at one point: the profile asks for it and
there are at least two (`batch_products`, `proof/reductions/masked_pallas.rs:106-116`). -/
def pointPallas (p : Profile) : Bool := p.pointwise && decide (2 ≤ p.products)

/-- The counts of the pinned Recovery key, read off the honest fixture as `notes/schedule.md`
describes. Three entries are not determined. The split of the 17 terminal factors into 5 groups
and the number of unused committed bits are arguments. The column width `columnBits = 58` is
inferred from the largest masked column sum of the fixture, and is not computed from the key. -/
def recovery (groups : List ℕ) (slackBits : ℕ) : Profile where
  eqLog := 15
  degree := 5
  gateRounds := 15
  groups := groups
  batchRounds := 4
  columns := 25
  columnBits := 58
  logBits := 22
  folds := 88
  foldBits := 80
  quotientBits := 24
  columnsLog := 6
  rowsLog := 16
  gateLog := 21
  productLog := 20
  lanes := 128
  slackBits := slackBits

end Profile

/-! ## Labels, kinds and the list -/

/-- The steps of the prover, one constructor for each row of `notes/schedule.md`. An index
counts rounds, layers, or groups with their factors. -/
inductive Label where
  /-- Committed bits that no message reads. -/
  | slack
  /-- The header's work nonce and the challenge that batches the Pallas equations. -/
  | headerWork
  /-- The linear message of the masked Pallas reduction. -/
  | pallasLinear
  /-- Round `t` of the Pallas gate sumcheck. -/
  | pallasRound (t : ℕ)
  /-- Factor `j` of gate group `g`. -/
  | terminalFactor (g j : ℕ)
  /-- The masked operands of the product that joins factor `j` of group `g` to the earlier ones.
  With fewer than four products the step also holds the sacrifice of that product. -/
  | productOperands (g j : ℕ)
  /-- The scalar that projects the terminal claim. -/
  | projection
  /-- The coordinates that batch the products. -/
  | batchMix
  /-- Round `t` of the sumcheck that batches the products. -/
  | batchRound (t : ℕ)
  /-- The sacrificed product at the end of that sumcheck. -/
  | batchTerminal
  /-- The scalar that batches the checks of the Pallas reduction. -/
  | pallasFinal
  /-- The masked column sums of the bridge, and the weights that batch them. -/
  | columns
  /-- Round `t` of the 64-bit sumcheck. -/
  | fp64Round (t : ℕ)
  /-- The context bytes sampled for the later transcripts. -/
  | context
  /-- The masked integer column folds. -/
  | folds
  /-- The masked quotient of the lifted Pallas equation, and the three moduli. -/
  | pallasQuotient
  /-- The three masked quotients of the fingerprints. -/
  | fingerprintQuotients
  /-- The two masked quotients of the coordinates, and the root point of the product trees. -/
  | coordinateQuotients
  /-- Round `t` of layer `e` of the product trees. -/
  | gkrRound (e t : ℕ)
  /-- The children of layer `e` with their sacrificed product. -/
  | gkrChildren (e : ℕ)
  /-- The scalar that joins the children of layer `e`. -/
  | gkrJoin (e : ℕ)
  /-- The weights that batch the checks of the product trees. -/
  | gkrFinish
  /-- The coordinates that batch the binary gates. -/
  | gateBatch
  /-- The initial claim of the binary gate sumcheck. -/
  | gateClaim
  /-- Round `t` of the binary gate sumcheck. -/
  | gateRound (t : ℕ)
  /-- The terminals of the binary gate sumcheck with their sacrificed product. -/
  | gateChildren
  /-- The scalar that projects the binary gate claim. -/
  | gateEta
  /-- The weights that batch the checks of the binary gates. -/
  | gateFinish
  /-- The seed of the cell bindings. -/
  | bindingSeed
  /-- The scalar that joins the two opening targets. -/
  | batchBeta
  /-- Round `t` of the opening sumcheck. -/
  | openingRound (t : ℕ)
  /-- Trace packing. -/
  | trace
  /-- The masked operands of a product of terminal factors that is checked at the point. -/
  | productPair (g j : ℕ)
  /-- The point at which the products of terminal factors are checked. -/
  | pallasPoint
  /-- The two evaluations of the factors of those products at the point. -/
  | pallasEvals
  /-- The masked children of layer `e`, when the layers are checked at the point. -/
  | gkrKids (e : ℕ)
  /-- The point at which the products of the layers are checked. -/
  | gkrPoint
  /-- The two evaluations of the factors of the layers at the point. -/
  | gkrEvals
  /-- The weights that batch the checks of the product trees, when the layers are checked at
  the point: one for each layer and three for the forms at the point. -/
  | gkrFinishPoint

/-- The shape of each step. A sumcheck round sends its coefficients with additive pads. A
bounded integer has an XOR pad. A challenge `τ` of a sacrifice is one field element. The round
challenge of the Pallas gate has the code `pallasGate`, and every other Pallas challenge the
code `pallas`. -/
def kind (p : Profile) : Label → Kind FieldCode CoinCode
  | .slack => .free 1 fun _ => p.slackBits
  | .headerWork => .coins (.pallas p.eqLog)
  | .pallasLinear => .mask .pallas 1 .none
  | .pallasRound _ => .mask .pallas p.degree (.pallasGate 1)
  | .terminalFactor _ _ => .mask .pallas 1 .none
  | .productOperands _ _ =>
      if p.batched then .mask .pallas 2 .none else .triple .pallas (.pallas 1)
  | .projection => .coins (.pallas 1)
  | .batchMix => .coins (.pallas p.batchRounds)
  | .batchRound _ => .mask .pallas 2 (.pallas 1)
  | .batchTerminal => .triple .pallas (.pallas 1)
  | .pallasFinal => .coins (.pallas 1)
  | .columns => .xor p.columns (fun _ => p.columnBits) (.fq2 p.columns)
  | .fp64Round _ => .mask .fq2 2 (.fq2 1)
  | .context => .coins (.bytes 32)
  | .folds => .xor p.folds (fun _ => p.foldBits) .none
  | .pallasQuotient => .xor 1 (fun _ => p.quotientBits) .primes
  | .fingerprintQuotients => .xor 3 (fun _ => p.quotientBits) .none
  | .coordinateQuotients => .xor 2 (fun _ => p.quotientBits) (.f128 (p.columnsLog + 2))
  | .gkrRound _ _ => .mask .f128 2 (.f128 1)
  | .gkrChildren _ => .triple .f128 (.f128 1)
  | .gkrJoin _ => .coins (.f128 1)
  | .gkrFinish => .coins (.f128 (4 * (p.rowsLog + 1)))
  | .gateBatch => .coins (.f128 p.gateLog)
  | .gateClaim => .mask .f128 1 .none
  | .gateRound _ => .mask .f128 2 (.f128 1)
  | .gateChildren => .triple .f128 (.f128 1)
  | .gateEta => .coins (.f128 1)
  | .gateFinish => .coins (.f128 4)
  | .bindingSeed => .coins (.bytes 32)
  | .batchBeta => .coins (.f128 1)
  | .openingRound _ => .mask .f128 2 (.f128 1)
  | .trace => .trace p.lanes (.f128 p.lanes) (.f128 1)
  | .productPair _ _ => .mask .pallas 2 .none
  | .pallasPoint => .coins (.pallas 1)
  | .pallasEvals => .mask .pallas 2 .none
  | .gkrKids _ => .mask .f128 2 .none
  | .gkrPoint => .coins (.f128 1)
  | .gkrEvals => .mask .f128 2 .none
  | .gkrFinishPoint => .coins (.f128 (p.rowsLog + 1 + 3))

/-- The steps of one gate group with `d` factors: the first factor, and then each further factor
with the operands of the product that joins it. -/
def groupSteps (g d : ℕ) : List Label :=
  .terminalFactor g 0 ::
    (List.range (d - 1)).flatMap fun j => [.terminalFactor g (j + 1), .productOperands g (j + 1)]

/-- The steps of the gate groups `ds`, numbered from `g`. -/
def terminalSteps : ℕ → List ℕ → List Label
  | _, [] => []
  | g, d :: ds => groupSteps g d ++ terminalSteps (g + 1) ds

/-- The masked Pallas reduction in the circuit transcript, from the header's nonce to the scalar
that batches the checks. -/
def pallasSteps (p : Profile) : List Label :=
  [.headerWork, .pallasLinear] ++ (List.range p.gateRounds).map .pallasRound ++
    terminalSteps 0 p.groups ++ [.projection] ++
    (if p.batched then
      [.batchMix] ++ (List.range p.batchRounds).map .batchRound ++ [.batchTerminal]
    else []) ++ [.pallasFinal]

/-- The steps of one gate group when the products are checked at the point: as `groupSteps`,
with a masked pair for the operands of each product. -/
def groupStepsPoint (g d : ℕ) : List Label :=
  .terminalFactor g 0 ::
    (List.range (d - 1)).flatMap fun j => [.terminalFactor g (j + 1), .productPair g (j + 1)]

/-- The steps of the gate groups `ds`, numbered from `g`, when the products are checked at the
point. -/
def terminalStepsPoint : ℕ → List ℕ → List Label
  | _, [] => []
  | g, d :: ds => groupStepsPoint g d ++ terminalStepsPoint (g + 1) ds

/-- The masked Pallas reduction when the products are checked at the point: after the scalar
that projects the terminal claim come the point and the two evaluations, and there is no
product sumcheck. -/
def pallasStepsPoint (p : Profile) : List Label :=
  [.headerWork, .pallasLinear] ++ (List.range p.gateRounds).map .pallasRound ++
    terminalStepsPoint 0 p.groups ++ [.projection, .pallasPoint, .pallasEvals, .pallasFinal]

/-- The bridge and the 64-bit sumcheck, to the end of the circuit transcript. -/
def bridgeSteps (p : Profile) : List Label :=
  [.columns] ++ (List.range p.logBits).map .fp64Round ++ [.context]

/-- Layer `e` of the product trees: its rounds, its children and the scalar that joins them.
When the layers are checked at the point (`Profile.pointTrees`), the children are a masked pair
with no sacrifice. -/
def layerSteps (p : Profile) (e : ℕ) : List Label :=
  (List.range (p.columnsLog + 2 + e)).map (.gkrRound e) ++
    [if p.pointTrees then .gkrKids e else .gkrChildren e, .gkrJoin e]

/-- The steps that close the product trees: the weights that batch the checks, and before them
the point and the two evaluations when the layers are checked at the point. -/
def treeClose (p : Profile) : List Label :=
  if p.pointTrees then [.gkrPoint, .gkrEvals, .gkrFinishPoint] else [.gkrFinish]

/-- The reduction transcript: folds, quotients, and the product trees. -/
def reductionSteps (p : Profile) : List Label :=
  [.folds, .pallasQuotient, .fingerprintQuotients, .coordinateQuotients] ++
    (List.range (p.rowsLog + 1)).flatMap (layerSteps p) ++ treeClose p

/-- The ring-switch transcript: the binary gates, the opening sumcheck and trace packing. -/
def ringSwitchSteps (p : Profile) : List Label :=
  (if 0 < p.gateLog then [.gateBatch] else []) ++ [.gateClaim] ++
    (List.range p.productLog).map .gateRound ++
    [.gateChildren, .gateEta, .gateFinish, .bindingSeed, .batchBeta] ++
    (List.range p.logBits).map .openingRound ++ [.trace]

/-- The schedule: every step from the commitment header to trace packing, in transcript order.
The unused committed bits come first, since the prover draws them with the commitment.

The list reads the flag `Profile.pointwise` in the product trees only (`Profile.pointTrees`).
With the flag it is the step list of `zakura-core/common` pull request 1474 for a key with one
product of terminal factors. For a key with several it is a hybrid that is no protocol of the
Rust: the pull request also checks those products at one point (`scheduleWith`). -/
def schedule (p : Profile) : List Label :=
  .slack :: (pallasSteps p ++ bridgeSteps p ++ reductionSteps p ++ ringSwitchSteps p)

/-- The whole variant: the steps of `schedule p`, with the products of the Pallas gates also
checked at one point when the profile asks for it and there are at least two
(`Profile.pointPallas`). `schedule p` reads the flag in the product trees only. The two lists
are the same when `pointPallas` is false, which it is for a key with one product of terminal
factors. No prover or replay of this file or of the files after it is for `scheduleWith`. -/
def scheduleWith (p : Profile) : List Label :=
  .slack ::
    ((if p.pointPallas then pallasStepsPoint p else pallasSteps p) ++ bridgeSteps p ++
      reductionSteps p ++ ringSwitchSteps p)

/-- When the Pallas products are not checked at the point, the whole variant is `schedule p`. -/
theorem scheduleWith_of_not_pointPallas {p : Profile} (h : p.pointPallas = false) :
    scheduleWith p = schedule p := by
  simp [scheduleWith, schedule, h]

/-- Without the flag the whole variant is `schedule p`. -/
theorem scheduleWith_of_not_pointwise {p : Profile} (h : p.pointwise = false) :
    scheduleWith p = schedule p :=
  scheduleWith_of_not_pointPallas (by simp [Profile.pointPallas, h])

/-! ## The obligations and the capstone -/

section Capstone

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Pins Why Data : Type} [AddCommGroup Data] [Module F128 Data]

/-- The deterministic obligations of Hinoki's honest prover, for a model `M` and a replay `R`
on the schedule of the profile `p`. Each field is about the states that the real run can reach
from a satisfying witness (`Schedule.Reach`). `notes/schedule.md` gives the Rust computation behind
each.

* `defined`: no check of the prover fails. This holds the completeness of the congruences, the
  prover's own terminal check after the 64-bit sumcheck, and the count checks.
* `columns_fit`, `folds_fit`, the three `quotient` fields: the clear integers fit their widths.
* `trace_zero`: every clear word of trace packing has trace zero.
* `claim`: the committed data satisfy the final claim of the public replay. -/
structure Obligations {p : Profile}
    (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins Data)
    (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why Data) (ν : Laws (sorts Fp Fq2) HC)
    (Satisfies : Stmt → Wit → Prop) : Prop where
  /-- The clear values of each step are defined. -/
  defined : ∀ {l r q t}, Reach M R ν Satisfies (schedule p) (l :: r) q t → (M.clear l q t).isSome
  /-- Each clear column sum is below `2 ^ columnBits`. -/
  columns_fit : ∀ {r q t} {v : Fin p.columns → ℕ},
    Reach M R ν Satisfies (schedule p) (.columns :: r) q t → M.clear .columns q t = some v →
      ∀ i, v i < 2 ^ p.columnBits
  /-- Each clear column fold is below `2 ^ foldBits`. -/
  folds_fit : ∀ {r q t} {v : Fin p.folds → ℕ},
    Reach M R ν Satisfies (schedule p) (.folds :: r) q t → M.clear .folds q t = some v →
      ∀ i, v i < 2 ^ p.foldBits
  /-- The quotient of the lifted Pallas equation is below `2 ^ quotientBits`. -/
  pallas_quotient_fits : ∀ {r q t} {v : Fin 1 → ℕ},
    Reach M R ν Satisfies (schedule p) (.pallasQuotient :: r) q t →
      M.clear .pallasQuotient q t = some v → ∀ i, v i < 2 ^ p.quotientBits
  /-- The three quotients of the fingerprints are below `2 ^ quotientBits`. -/
  fingerprint_quotients_fit : ∀ {r q t} {v : Fin 3 → ℕ},
    Reach M R ν Satisfies (schedule p) (.fingerprintQuotients :: r) q t →
      M.clear .fingerprintQuotients q t = some v → ∀ i, v i < 2 ^ p.quotientBits
  /-- The two quotients of the coordinates are below `2 ^ quotientBits`. -/
  coordinate_quotients_fit : ∀ {r q t} {v : Fin 2 → ℕ},
    Reach M R ν Satisfies (schedule p) (.coordinateQuotients :: r) q t →
      M.clear .coordinateQuotients q t = some v → ∀ i, v i < 2 ^ p.quotientBits
  /-- Each clear word of trace packing has trace zero. -/
  trace_zero : ∀ {r q t} {z : Fin p.lanes → F128},
    Reach M R ν Satisfies (schedule p) (.trace :: r) q t → M.clear .trace q t = some z →
      ∀ i, Trace.tr 128 (z i) = 0
  /-- At the end the committed data satisfy the final claim. -/
  claim : ∀ {q t}, Reach M R ν Satisfies (schedule p) [] q t →
    R.query q (M.data q.reg.stmt t.wit t.pads) = R.target q

variable {p : Profile} {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins Data}
  {R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why Data} {ν : Laws (sorts Fp Fq2) HC}
  {Satisfies : Stmt → Wit → Prop}

/-- Hinoki's obligations give `Schedule.Honest`. Only the XOR steps and trace packing ask more than
that the clear values are defined. -/
theorem Obligations.honest (O : Obligations M R ν Satisfies) :
    Honest M R ν Satisfies (schedule p) where
  ready := fun {l _ q t} h => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (O.defined h)
    refine ⟨v, hv, ?_⟩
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
  claim := O.claim

end Capstone

end PQZcash.Hinoki.ZK.Recovery
