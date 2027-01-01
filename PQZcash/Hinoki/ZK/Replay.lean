module

public import PQZcash.Fields.Binary128Nat
public import PQZcash.Hinoki.ZK.Checks
public import PQZcash.Hinoki.ZK.InterpolatedChecks
public import PQZcash.Hinoki.ZK.Prefix

@[expose] public section

/-!
# The public replay of Hinoki's Recovery verifier

`Prefix.lean` proves the masking argument for any `Schedule.Replay` on Hinoki's schedule. This
file defines one: `replay`, the verifier's rules and the packed claim `(ℓ, t)` that the Rust
verifier hands to the opening of the commitment. The source is `zakura-core/common` at
`aebabca8`, crate `crates/hinoki/src`.

## The objects

* `VState` is the verifier's state in the reduction and the ring-switch transcripts: its running
  claim as a `Checks.Affine` form in the mask words, the recorded checks, and the claim of the
  opening sumcheck. `advance` updates it by one record of the log, and `vfold` runs it over a log.
* `incoming` is the claim that trace packing receives, and `replay` returns the weights and the
  target of `pcs/ring_switch/trace_packing.rs`, `reduce`, for it.
* `Data` is the logical committed vector: witness words, mask words, trace seeds, the blind and
  its square, in the order of the Rust.

## What is followed formula by formula

The product trees (`gkrRoundStep`, `childrenStep`, `joinStep`, `gkrFinishStep`), the binary gate
reduction (`gateClaimStep`, `gateRoundStep`, `gateEtaStep`, `gateFinishStep`), the scalar that
joins the two targets (`batchStep`), the opening rounds (`openingStep`), the mask weights and the
lane weights (`incomingOf`), and trace packing (`Trace.reduceWeights`, `Trace.reduceTarget`). Every
batching scalar is the one of the Rust.

## What is a parameter

`Compiled` holds the public data that this file does not compute. Each is a function of the
statement, the header and the log, or a constant of the key.

* `witnessWords`, `packingLog`: the number of witness words and the logarithm of the lanes.
* `coord`, `basis`, `dual`, `rho`: the bit coordinates of a word, the basis words, the trace-dual
  basis and a basis word of trace one (`trace_packing.rs:16-69`, `:86`).
* `root`: the root claim of the product trees (`pcs/bitz/mod.rs:587-596`).
* `leafConst`, `gateConst`: the public constants that the projection of the leaves and of the
  binary gates adds to a target (`pcs/bitz/mod.rs:660-715`, `binary_sumcheck.rs:812-866`).
* `weightAt`: the weight of the opened bit at the final point (`ring_switch/mod.rs:396-410`).

## What is not modelled

* **Rows 1 to 17 of `notes/schedule.md`.** The masked Pallas reduction, the bridge and the
  quotients enter only through `root`, `leafConst` and `weightAt`. Their affine forms are not
  replayed.
* **Work nonces and count checks.** A rule never aborts. The Rust verifier rejects on a failed
  work check, on a masked integer out of range, and when a counter differs from the layout
  (`transcript_masks.rs:203-207`, `ring_switch/mod.rs:31-33`).
* **Offsets inside `Data`.** `Data` is indexed by region and position, not by bit offset.

## What the claim needs, and what it does not

The packed claim `ℓ D = t` needs trace packing alone, identity 8 of `notes/schedule.md` section
(c): `Trace.reduce_packed_capstone` holds for any incoming claim. Identities 1 to 7 are what make
the incoming claim true, and that is what gives every clear word of trace packing trace zero. So
an error in a step function below cannot make `Obligations.claim` false. It would make
`IncomingHolds` of `Claim.lean` false for the honest prover.

## Readings of the Rust that no theorem pins

* **The coordinates of the point in a layer** (`gkrRoundStep`): from the last to the first, with
  the join scalar appended (`pcs/gkr/mod.rs:880-893`, `:999-1001`, `:1023`, `:1065-1071`).
* **The place of `gateConst`** (`batchStep`): added to the binary target when the two targets are
  joined, since the cell bindings are sampled after the checks of the gates are batched.
* **The layout of the mask words** (`vstep`, `Profile.gkrRoundWords`): for example, triples of
  layer `e` at `gkrRoundWords + 6 * e`. `inv_step` of `ClaimChain.lean` proves, for every profile,
  that the indices of `vstep` are the positions in `Claim.maskWordsOf`. That `maskWordsOf` is the
  layout of the Rust is the reading.
* **The layers checked at one point** (`Profile.pointTrees`, the steps `gkrKids`, `gkrPoint`,
  `gkrEvals`, `gkrFinishPoint`): a reading of `zakura-core/common` pull request 1474 at
  `3d36b750e`. The words are the left factors at `aStart`, the right factors at `bStart` and
  the values of the product at the nodes at `cStart`; the nodes are `0, 1, …` as elements of
  the binary field; the point is rejected at a node; the three forms at the point are
  `Interpolated.evalChecks`. No trace of the Rust is compared with it.
-/

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Fields Schedule Checks

/-! ## The layout of the mask words -/

namespace Profile

/-- The mask words of the rounds of the product trees: two for each round of each layer
(`transcript_masks.rs:18-32`, `pcs/bitz/mod.rs:142-145`). -/
def gkrRoundWords (p : Profile) : ℕ :=
  2 * ((List.range (p.rowsLog + 1)).map fun e => p.columnsLog + 2 + e).sum

/-- The mask words of the products of the layers: six for the triples of each layer
(`transcript_masks.rs:34-36`). When the layers are checked at one point they are the
`rowsLog + 2` left factors, as many right factors, and the `2 * (rowsLog + 1) + 1` values of
the product (`words`, `transcript_masks.rs:110-117` of `zakura-core/common` pull request 1474
at `3d36b750e`). -/
def treeWords (p : Profile) : ℕ :=
  if p.pointTrees then 4 * (p.rowsLog + 1) + 3 else 6 * (p.rowsLog + 1)

/-- The mask words of the product trees: the round words, then the words of the products. -/
def gkrWords (p : Profile) : ℕ :=
  p.gkrRoundWords + p.treeWords

/-- The nodes of the products of the layers: the elements `0, 1, …, 2 * (rowsLog + 1)` of the
binary field, as `F::from_bits` gives them (`transcript_masks.rs:213-216` at `3d36b750e`). -/
def treeNodes (p : Profile) : Fin (2 * (p.rowsLog + 1) + 1) → F128 :=
  fun j => F128.ofNat j

/-- The nodes are distinct when the layers are checked at the point. -/
theorem treeNodes_injective {p : Profile} (h : p.pointTrees = true) :
    Function.Injective p.treeNodes := by
  have hlt : 2 * (p.rowsLog + 1) < 2 ^ 128 := by
    simp only [pointTrees, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  intro i j hij
  have := congrArg F128.toNat hij
  rw [treeNodes, treeNodes, F128.toNat_ofNat_of_lt (by omega),
    F128.toNat_ofNat_of_lt (by omega)] at this
  exact Fin.ext this

/-- The first word of the left factors of the layers. -/
def aStart (p : Profile) : ℕ := p.gkrRoundWords

/-- The first word of the right factors of the layers. -/
def bStart (p : Profile) : ℕ := p.gkrRoundWords + (p.rowsLog + 2)

/-- The first word of the values of the product of the layers. -/
def cStart (p : Profile) : ℕ := p.gkrRoundWords + 2 * (p.rowsLog + 2)

/-- The mask words of the binary gate reduction: the initial claim, two for each round, and one
pair of triples (`transcript_masks.rs:48-53`). -/
def gateWords (p : Profile) : ℕ :=
  1 + 2 * p.productLog + 6

/-- The mask words before those of the opening rounds (`pcs/mod.rs:230-232`). -/
def affineWords (p : Profile) : ℕ :=
  p.gkrWords + p.gateWords

/-- The mask words that the packed claim weighs as sumcheck masks: all words before the trace
seeds (`pcs/mod.rs:198-200`). -/
def maskWords (p : Profile) : ℕ :=
  p.affineWords + 2 * p.logBits

end Profile

section Replay

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt HC Hd Pins Why : Type}

/-- A record of the log of Hinoki's schedule, with its label. -/
abbrev Event (p : Profile) (Fp Fq2 : Type) [Field Fp] [DecidableEq Fp] [Field Fq2]
    [DecidableEq Fq2] : Type :=
  Ev (sorts Fp Fq2) (kind p)

/-- **The public data that the replay takes as given.** See the module docstring for the Rust
location of each field. A field with a log among its arguments reads the records before the step
that uses it. No property of a field is assumed here. -/
structure Compiled (p : Profile) (Fp Fq2 Stmt Hd Pins : Type) [Field Fp] [DecidableEq Fp]
    [Field Fq2] [DecidableEq Fq2] where
  /-- The number of packed witness words, `end_word` of the Rust. -/
  witnessWords : ℕ
  /-- The logarithm of the number of lanes, `PACKING_LOG`. -/
  packingLog : ℕ
  /-- Bit `i` of a word, as `0` or `1` in the field. -/
  coord : F128 → Fin p.lanes → F128
  /-- The basis word of each bit. -/
  basis : Fin p.lanes → F128
  /-- The trace-dual basis. -/
  dual : Fin p.lanes → F128
  /-- A basis word of trace one. -/
  rho : F128
  /-- The root claim of the product trees, from the log and the root point. -/
  root : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → List F128 → F128
  /-- The constant that the projection of the leaves adds to the arithmetic target. -/
  leafConst : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → F128
  /-- The constant that the projection of the binary gates and the cell bindings adds to the
  binary target. -/
  gateConst : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → F128
  /-- The weight of the opened bit at the point of the opening sumcheck. -/
  weightAt : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → List F128 → F128

/-- **The verifier's state** in the reduction and the ring-switch transcripts. The Rust keeps
`claim`, `nextWord` and `checks` in `transcript_masks::State` and in local variables of
`gkr::reduce_forest` and `binary_sumcheck::masked_circuit`. -/
structure VState (E : Type) where
  /-- The records read so far. -/
  seen : List E
  /-- The running claim of the current masked reduction. -/
  claim : Affine F128
  /-- The first message of the binary gate reduction, to which the terminals are added. -/
  linear : Affine F128
  /-- The point of the product trees: lane coordinates, then the coordinate that joins the two
  blocks of lanes, then row coordinates. -/
  point : List F128
  /-- The index of the next round word. -/
  nextWord : ℕ
  /-- The recorded checks. Each must vanish on the committed words. -/
  checks : List (Affine F128)
  /-- The two children of the current layer. -/
  kids : Affine F128 × Affine F128
  /-- The target and the mask weights of the arithmetic claim. -/
  arith : F128 × List F128
  /-- The target and the mask weights of the binary claim, before its public constant. -/
  binary : F128 × List F128
  /-- The claim of the opening sumcheck. -/
  target : F128
  /-- The mask weights that the opening sumcheck inherits. -/
  weights : List F128
  /-- The point of the opening sumcheck. -/
  openPoint : List F128

/-- The state before the first record. -/
def VState.init (E : Type) : VState E :=
  ⟨[], .const 0, .const 0, [], 0, [], (.const 0, .const 0), (0, []), (0, []), 0, [], []⟩

/-! ### The steps of the product trees and of the binary gates -/

variable {p : Profile} {E : Type}

/-- The root point arrives: the claim is the public root (`pcs/bitz/mod.rs:587-596`, `:641`). -/
def rootStep (root : F128) (s : VState E) (point : List F128) : VState E :=
  { s with claim := .const root, point := point, nextWord := 0, checks := [] }

/-- Round `t` of a layer of the product trees. The rounds of a layer take the coordinates of the
point from the last to the first, and each challenge replaces its coordinate
(`pcs/gkr/mod.rs:880-893`, `:1001`, `:1069-1076`). The two messages take the next two round
words (`transcript_masks.rs:133-141`). -/
def gkrRoundStep (s : VState E) (t : ℕ) (m : Fin 2 → F128) (x : F128) : VState E :=
  { s with
    claim := gkrRoundAffine (s.point.getD (s.point.length - 1 - t) 0) x s.claim
      (.read (m 0) s.nextWord) (.read (m 1) (s.nextWord + 1))
    point := s.point.set (s.point.length - 1 - t) x
    nextWord := s.nextWord + 2 }

/-- The children of a layer with their sacrificed product, for triples at word `start`
(`pcs/gkr/mod.rs:1029-1036`, `transcript_masks.rs:143-195`). -/
def childrenStep (s : VState E) (start : ℕ) (m : F128 × F128) (τ : F128) (de : F128 × F128) :
    VState E :=
  { s with
    kids := (.read m.1 start, .read m.2 (start + 1))
    checks := s.checks ++
      productChecks start (.read m.1 start) (.read m.2 (start + 1)) s.claim τ de.1 de.2 }

/-- The masked children of a layer whose product is checked at the point, for factors at the
words `a` and `b` and their product at `c`: the check of the product is recorded, with no
sacrifice (`children` and `product`, `transcript_masks.rs:300-355` at `3d36b750e`). -/
def kidsStep (s : VState E) (a b c : ℕ) (m : Fin 2 → F128) : VState E :=
  { s with
    kids := (.read (m 0) a, .read (m 1) b)
    checks := s.checks ++
      [Interpolated.productCheck a b c (.read (m 0) a) (.read (m 1) b) s.claim] }

/-- The two evaluations at the point `ρ`: the three forms at the point are recorded
(`finish`, `transcript_masks.rs:357-409` at `3d36b750e`). The record `m` is the pair of
evaluations divided by the weight of the last node, so the evaluations are `m` times the
weight. -/
def evalsStep {n : ℕ} (s : VState E) (a b c : ℕ) (y : Fin (2 * n + 1) → F128)
    (ρ : F128) (m : Fin 2 → F128) : VState E :=
  { s with
    checks := s.checks ++
      Interpolated.evalChecks a b c y ρ
        (Interpolated.weight (Interpolated.low y) ρ (Fin.last n) * m 0)
        (Interpolated.weight (Interpolated.low y) ρ (Fin.last n) * m 1) }

/-- The scalar `z` joins the two children into the claim of the next layer, and becomes a
coordinate of the point (`pcs/gkr/mod.rs:1037-1041`, `:1023`). -/
def joinStep (s : VState E) (z : F128) : VState E :=
  { s with
    claim := joinAffine z s.kids.1 s.kids.2
    point := s.point ++ [z] }

/-- The end of the product trees: the checks are batched into the claim, and the projection of
the leaves adds its constant (`transcript_masks.rs:197-217`, `pcs/bitz/mod.rs:641-679`). The Rust
returns the weights of the words of the product trees and pads them with zeros later
(`pcs/mod.rs:451-454`). Here they are padded at once. -/
def gkrFinishStep (words : ℕ) (leafConst : F128) (s : VState E) (batch : List F128) : VState E :=
  { s with
    arith := ((finishAffine s.claim s.checks batch).announced + leafConst,
      (finishAffine s.claim s.checks batch).dense words) }

/-- The initial claim of the binary gate reduction. Its pad is the first gate word, at index
`first` (`binary_sumcheck.rs:82-83`). The Rust numbers the gate words from zero and shifts the
weights by the words of the product trees afterwards (`pcs/mod.rs:327-329`). Here the indices are
shifted at once. -/
def gateClaimStep (first : ℕ) (s : VState E) (m : F128) : VState E :=
  { s with
    linear := .read m first
    claim := .read m first
    nextWord := first + 1
    checks := [] }

/-- A round of the binary gate sumcheck (`binary_sumcheck.rs:88-95`). -/
def gateRoundStep (s : VState E) (m : Fin 2 → F128) (x : F128) : VState E :=
  { s with
    claim := gateRoundAffine x s.claim (.read (m 0) s.nextWord) (.read (m 1) (s.nextWord + 1))
    nextWord := s.nextWord + 2 }

/-- The scalar `η` adds the two terminals to the initial claim (`binary_sumcheck.rs:116-118`). -/
def gateEtaStep (s : VState E) (η : F128) : VState E :=
  { s with linear := (s.linear.addScaled s.kids.1 η).addScaled s.kids.2 (η * η) }

/-- The end of the binary gate reduction: the checks are batched into the projected claim
(`binary_sumcheck.rs:119`, `transcript_masks.rs:197-217`). -/
def gateFinishStep (words : ℕ) (s : VState E) (batch : List F128) : VState E :=
  { s with
    binary := ((finishAffine s.linear s.checks batch).announced,
      (finishAffine s.linear s.checks batch).dense words) }

/-- The scalar `β` joins the arithmetic and the binary claim (`pcs/mod.rs:439-457`). The binary
target gets its public constant here, because the cell bindings are sampled after the checks of
the gates (`binary_sumcheck.rs:812-866`). -/
def batchStep (gateConst : F128) (s : VState E) (β : F128) : VState E :=
  { s with
    target := s.arith.1 + β * (s.binary.1 + gateConst)
    weights := List.zipWith (fun a b => a + β * b) s.arith.2 s.binary.2 }

/-- A round of the opening sumcheck (`ring_switch/mod.rs:412-424`). -/
def openingStep (s : VState E) (m : Fin 2 → F128) (x : F128) : VState E :=
  { s with
    target := Mask.binaryUpdate x s.target (m 0) (m 1)
    openPoint := s.openPoint ++ [x] }

/-! ### Reading a record

A record holds the verifier's raw coins. The two functions below derive the challenges from them
as `rule` does, and are the only places that depend on the shape of the record of a sacrificed
product and of trace packing. -/

/-- The masked operands, the challenge and the differences of a sacrificed product in the binary
field, from its record. The challenge is the one recorded coin. -/
def tripleParts
    (rec : (Kind.triple FieldCode.f128 (CoinCode.f128 1)).Record (sorts Fp Fq2)) :
    (F128 × F128) × F128 × (F128 × F128) :=
  (rec.1, rec.2.2.2 0, rec.2.2.1)

/-- The transcript of trace packing, from its record. The batch weights are the first recorded
coins and the scalar is the second. -/
def traceParts (n : ℕ)
    (rec : (Kind.trace n (CoinCode.f128 n) (CoinCode.f128 1) : Kind FieldCode CoinCode).Record
      (sorts Fp Fq2)) :
    Trace.Transcript (Fin n) F128 :=
  ⟨rec.1.values, rec.2.1, rec.1.blinded, rec.2.2 0⟩

/-! ### The replay of a log -/

/-- The point of a record of the point of the product trees. -/
def pointOf : Event p Fp Fq2 → Option F128
  | ⟨.gkrPoint, rec⟩ => some (rec 0)
  | _ => none

/-- The point of the product trees in a log: the last one recorded, or zero. -/
def treePoint (evs : List (Event p Fp Fq2)) : F128 :=
  ((evs.filterMap pointOf).getLast?).getD 0

/-- **One record of the log.** A record of the product trees, the binary gates, the batch or the
opening rounds updates the state as its step says. Any other record leaves it unchanged. -/
def vstep (P : Compiled p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)
    (s : VState (Event p Fp Fq2)) : Event p Fp Fq2 → VState (Event p Fp Fq2)
  | ⟨.coordinateQuotients, rec⟩ =>
      rootStep (P.root ctx s.seen (List.ofFn rec.2)) s (List.ofFn rec.2)
  | ⟨.gkrRound _ t, rec⟩ => gkrRoundStep s t rec.1 (rec.2 0)
  | ⟨.gkrChildren e, rec⟩ =>
      childrenStep s (p.gkrRoundWords + 6 * e) (tripleParts rec).1 (tripleParts rec).2.1
        (tripleParts rec).2.2
  | ⟨.gkrJoin _, rec⟩ => joinStep s (rec 0)
  | ⟨.gkrFinish, rec⟩ => gkrFinishStep p.affineWords (P.leafConst ctx s.seen) s (List.ofFn rec)
  | ⟨.gateClaim, rec⟩ => gateClaimStep p.gkrWords s (rec.1 0)
  | ⟨.gateRound _, rec⟩ => gateRoundStep s rec.1 (rec.2 0)
  | ⟨.gateChildren, rec⟩ =>
      childrenStep s (p.gkrWords + 1 + 2 * p.productLog) (tripleParts rec).1
        (tripleParts rec).2.1 (tripleParts rec).2.2
  | ⟨.gateEta, rec⟩ => gateEtaStep s (rec 0)
  | ⟨.gateFinish, rec⟩ => gateFinishStep p.affineWords s (List.ofFn rec)
  | ⟨.batchBeta, rec⟩ => batchStep (P.gateConst ctx s.seen) s (rec 0)
  | ⟨.openingRound _, rec⟩ => openingStep s rec.1 (rec.2 0)
  | ⟨.gkrKids e, rec⟩ => kidsStep s (p.aStart + e) (p.bStart + e) (p.cStart + e) rec.1
  | ⟨.gkrEvals, rec⟩ =>
      evalsStep s p.aStart p.bStart p.cStart p.treeNodes (treePoint s.seen) rec.1
  | ⟨.gkrFinishPoint, rec⟩ =>
      gkrFinishStep p.affineWords (P.leafConst ctx s.seen) s (List.ofFn rec)
  | _ => s

/-- One record: update the state and remember the record. -/
def advance (P : Compiled p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)
    (s : VState (Event p Fp Fq2)) (ev : Event p Fp Fq2) : VState (Event p Fp Fq2) :=
  { vstep P ctx s ev with seen := s.seen ++ [ev] }

/-- The verifier's state after the records `evs`. -/
def vfold (P : Compiled p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)
    (evs : List (Event p Fp Fq2)) : VState (Event p Fp Fq2) :=
  evs.foldl (advance P ctx) (VState.init _)

/-! ### The claim that trace packing receives -/

/-- **The claim before trace packing** (`trace_packing.rs:73-78`): a target, a weight for each
witness word, a weight for each lane, and a weight for each mask word. It says that the target is
the mask words with their weights plus the witness bits with the weights
`wordWeight j * lane k`. -/
structure Incoming (p : Profile) (words : ℕ) where
  /-- The target. -/
  target : F128
  /-- The weight of each witness word. -/
  wordWeight : Fin words → F128
  /-- The weight of each lane. -/
  lane : Fin p.lanes → F128
  /-- The weight of each mask word. -/
  maskWeight : Fin p.maskWords → F128

/-- The claim that `ring_switch::reduce_masked` passes to trace packing
(`ring_switch/mod.rs:41-63`). The point splits into the lane coordinates and the word
coordinates. The lane weights carry the weight of the opened bit. The inherited mask weights are
multiplied by the product of all coordinates, and the weights of the round pads follow them. -/
def incomingOf (P : Compiled p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)
    (s : VState (Event p Fp Fq2)) : Incoming p P.witnessWords where
  target := s.target
  wordWeight j := (eqTable (s.openPoint.drop P.packingLog)).getD j 0
  lane k := (eqTable (s.openPoint.take P.packingLog)).getD k 0 *
    P.weightAt ctx s.seen s.openPoint
  maskWeight k :=
    (s.weights.map (· * (Mask.maskWeights s.openPoint).2) ++ openingWeights s.openPoint).getD k 0

/-- The claim before trace packing, from the log before it. -/
def incoming (P : Compiled p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)
    (evs : List (Event p Fp Fq2)) : Incoming p P.witnessWords :=
  incomingOf P ctx (vfold P ctx evs)

/-- The transcript of trace packing, if the record is that step. -/
def asTrace : Event p Fp Fq2 → Option (Trace.Transcript (Fin p.lanes) F128)
  | ⟨.trace, rec⟩ => some (traceParts _ rec)
  | _ => none

/-- The last record of a log as the transcript of trace packing, with the claim that the log
before it gives. `none` if the log does not end with trace packing. -/
def final (P : Compiled p Fp Fq2 Stmt Hd Pins) (q : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins) :
    Option (Incoming p P.witnessWords × Trace.Transcript (Fin p.lanes) F128) :=
  (q.events.getLast?.bind asTrace).map fun tr => (incoming P q.reg q.events.dropLast, tr)

/-! ### The packed claim -/

/-- **The logical committed vector**: the witness words, the mask words of the product trees, the
binary gates and the opening rounds, the trace seeds, and then the blind and its square
(`pcs/mod.rs:198-200`, `:234-243`, `:256-270`). -/
abbrev Data (p : Profile) (words : ℕ) : Type :=
  Fin words ⊕ Fin p.maskWords ⊕ Fin p.lanes ⊕ Fin 2 → F128

/-- The linear form with the weights `w`. -/
def dotMap {ι : Type} [Fintype ι] (w : ι → F128) : (ι → F128) →ₗ[F128] F128 where
  toFun D := ∑ j, w j * D j
  map_add' D D' := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c D := by simp [Finset.mul_sum, mul_left_comm]

/-- The linear form is the sum of the entries with their weights. -/
theorem dotMap_apply {ι : Type} [Fintype ι] (w D : ι → F128) : dotMap w D = ∑ j, w j * D j :=
  rfl

/-- The weights of the packed claim for the incoming claim `c` and the transcript `tr` of trace
packing (`trace_packing.rs:137-158`): on the witness words, on the mask words, on the seeds, and
then `η` on the blind and `1` on its square. -/
def packedWeights (P : Compiled p Fp Fq2 Stmt Hd Pins) (c : Incoming p P.witnessWords)
    (tr : Trace.Transcript (Fin p.lanes) F128) :
    Fin P.witnessWords ⊕ Fin p.maskWords ⊕ Fin p.lanes ⊕ Fin 2 → F128 :=
  Trace.reduceWeights P.coord P.basis P.dual c.lane c.wordWeight c.maskWeight tr

/-- The rule of the operands of a Pallas product. In the batched branch `b` the step sends two
masked operands. Otherwise it is a sacrifice, and its challenge is the one coin. -/
def productRule (b : Bool) (Q : Type) :
    (if b then Kind.mask FieldCode.pallas 2 CoinCode.none
      else Kind.triple FieldCode.pallas (CoinCode.pallas 1) : Kind FieldCode CoinCode).Rule
        (sorts Fp Fq2) Q Why :=
  match b with
  | true => fun _ _ _ => none
  | false => fun _ _ coin => coin 0

/-- The verifier's rule of each step. A challenge is the verifier's coins: work nonces are not
modelled, so a rule never aborts. The challenge of a sacrifice is its one coin, and trace packing
checks the traces inside its stage. -/
def rule (p : Profile) (Q : Type) : (l : Label) → (kind p l).Rule (sorts Fp Fq2) Q Why
  | .slack => ()
  | .headerWork => fun _ _ => none
  | .pallasLinear => fun _ _ _ => none
  | .pallasRound _ => fun _ _ _ => none
  | .terminalFactor _ _ => fun _ _ _ => none
  | .productOperands _ _ => productRule p.batched Q
  | .projection => fun _ _ => none
  | .batchMix => fun _ _ => none
  | .batchRound _ => fun _ _ _ => none
  | .batchTerminal => fun _ _ coin => coin 0
  | .pallasFinal => fun _ _ => none
  | .columns => fun _ _ _ => none
  | .fp64Round _ => fun _ _ _ => none
  | .context => fun _ _ => none
  | .folds => fun _ _ _ => none
  | .pallasQuotient => fun _ _ _ => none
  | .fingerprintQuotients => fun _ _ _ => none
  | .coordinateQuotients => fun _ _ _ => none
  | .gkrRound _ _ => fun _ _ _ => none
  | .gkrChildren _ => fun _ _ coin => coin 0
  | .gkrJoin _ => fun _ _ => none
  | .gkrFinish => fun _ _ => none
  | .gateBatch => fun _ _ => none
  | .gateClaim => fun _ _ _ => none
  | .gateRound _ => fun _ _ _ => none
  | .gateChildren => fun _ _ coin => coin 0
  | .gateEta => fun _ _ => none
  | .gateFinish => fun _ _ => none
  | .bindingSeed => fun _ _ => none
  | .batchBeta => fun _ _ => none
  | .openingRound _ => fun _ _ _ => none
  | .trace => (fun _ _ δ => .done δ, fun _ _ _ _ η => .done (η 0))
  | .productPair _ _ => fun _ _ _ => none
  | .pallasPoint => fun _ _ => none
  | .pallasEvals => fun _ _ _ => none
  | .gkrKids _ => fun _ _ _ => none
  | .gkrPoint => fun _ coin =>
      if p.pointTrees then Interpolated.pointRule p.treeNodes (coin 0) else none
  | .gkrEvals => fun _ _ _ => none
  | .gkrFinishPoint => fun _ _ => none

/-- **The public replay of Hinoki's verifier.** The rules are `rule`. The final claim is the pair
that `trace_packing::reduce` returns for the claim `incoming` of the log before trace packing and
the transcript of trace packing. On a log that does not end with trace packing the claim is
`0 = 0`. Every field reads public data. `header` is the map from the header coins to the header,
which this file does not model. -/
def replay (P : Compiled p Fp Fq2 Stmt Hd Pins) (header : Stmt → HC → Hd) :
    Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why (Data p P.witnessWords) where
  header := header
  rule := rule p _
  query q :=
    match final P q with
    | some x => dotMap (packedWeights P x.1 x.2)
    | none => 0
  target q :=
    match final P q with
    | some x => Trace.reduceTarget P.coord P.rho x.1.target x.2
    | none => 0

end Replay

end PQZcash.Hinoki.ZK.Recovery
