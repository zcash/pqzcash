# The compiled relation as data, and the circuit records

**Status (2027-01-02): Lean definitions and theorems in the build, runs of the compiled
checker on two key captures, three run captures and altered copies of them, and a plan.
Each statement below is marked LIBRARY (in the build and pinned in `TrustBoundary.lean`),
MEASURED (a run of `hinoki-check`, not a theorem), READ (a comparison of definitions or of
the Rust source by reading, not a theorem), OPEN (a proposition stated in Lean and not
proved) or PLANNED (a statement written here, not in Lean). The circuit records are still
proved for no Hinoki circuit. Not reviewed.**

The zero-knowledge bounds assume a circuit record, `KeySwitchKeyCircuitFacts` or
`JoinSplit2CircuitFacts` ([ReleaseInstances](../ReleaseInstances.lean)): ten hypotheses on the
limbs, the batched Pallas gate and the binary circuit of the key. Before this work the compiled
relation existed in the specification only as sections that cursor parsers evaluate while they
read, so no statement could name a slot, an equation or a gate. This note describes the record
that now names them, what is proved from it, and what is left.

## 0. Where the ten hypotheses stand

| Hypothesis | Key switch authorization (KS) | JoinSplit 2×2 (JS2) |
| --- | --- | --- |
| `D` (trace-dual basis) | LIBRARY, `RustBasis.dualBasis` | same |
| `hslot hpos hwidth hlen hlimb` | LIBRARY from `Relation.WF` | same |
| `hshape hread` | LIBRARY from `Relation.WF` | same |
| `hcirc` | LIBRARY from `BinaryHolds` (`circuit_holds`) | LIBRARY from `BinaryHolds` (`joinSplit2_hcirc_of_binaryHolds`) |
| `hrel` | LIBRARY from `PallasHolds` (`gateSum_gateOf`) | LIBRARY from `PallasHoldsExtra` (`gateSum_gateExtra`, §6), for the gate `gateExtra`, which the JS2 `_of_satisfies` bounds use (§6) |
| `Relation.WF` for the key | MEASURED on one capture | MEASURED on one capture |
| the equations for satisfying witnesses | `PallasHolds`, LIBRARY from `Spec.Satisfies` (`pallasHolds_of_satisfies`, §6) | `PallasHoldsExtra` (with the bit products and the selection), LIBRARY from `Spec.Satisfies` (`pallasHoldsExtra_of_parse`, §6) |
| `BinaryHolds` for satisfying witnesses | LIBRARY from `Spec.Satisfies` (`binaryHolds_of_satisfies`, §6) | same |
| the record is the relation of the key | OPEN (§7): stated (`RelationOfKey`), compared with the key check by reading, MEASURED on bundles | same |

At KS the record is reduced to three hypotheses about the compiled relation: the equation
`Spec.checkRelation .ks s e = .ok R`, the test `R.plain`, and `RelationModel.Holds` on the
bits of every satisfying witness. The first two are proved for the sections of no key. The
third is now derived from the first, the second and `Spec.Satisfies`
(`holds_of_satisfies`, §6): the equations from the field check of the specification, the
gates and the bindings from its binary check. At
JS2 `hcirc` follows from `BinaryHolds` in the same way, and `BinaryHolds` from
`Spec.Satisfies` by the same theorem as at KS. The JS2 equations with the bit products and
the selection also follow from `Spec.Satisfies` (`pallasHoldsExtra_of_parse`, §6), for every
record and with no hypothesis on the optional section, and `hrel` follows from them for the
gate `gateExtra`, which has the rows of the bit products and of the selection
(`gateSum_gateExtra`, §6). So the record `JoinSplit2RelationFacts`, whose fields are `hcirc`
and `hrel`, holds for that gate when `HoldsExtra` holds on every satisfying witness
(`joinSplit2RelationFacts_of_holdsExtra`), and `HoldsExtra` follows from `Spec.Satisfies`
(`holdsExtra_of_satisfies`). The two JS2 bounds of
[ComposedSatisfiesJs2](../../TraceRefinement/Internal/ComposedSatisfiesJs2.lean) are stated
from these (§6, "The JS2 bounds from `Spec.Satisfies`"): on the circuit side they assume
only `Spec.checkRelation .js2 s e = .ok R` and `Spec.Satisfies`. Their model prover computes
with the tables of `gateExtra`; that the prover of the specification has the same tables is
open (`ExtraTablesFromSpec`; proved for a record with no optional rows, so for the record
of the pinned key switch key, which the checker finds plain, §9), and that the Rust prover
builds the tables of the specification is by reading.

**What the two sets of bounds do not reach.** Nothing in this note is about the five other
profiles (JS5, OrchardRecovery, SaplingRecovery, the Orchard key switch and key switch
validity): their circuit records are hypotheses, proved for no circuit, and no relation
record is read for them ([the guide](../PLAN.md), "Circuit facts"). And `Matches`, a
hypothesis of every bound here, is not merely unproved: as the transcript of the model
stands it is false for a byte prover that follows the Rust (by reading both sources, not a
theorem; the differences are listed in [message-before-search](message-before-search.md)
and [layout-replay](layout-replay.md)).

**The hypothesis every theorem here shares.** Each `_of_relation`, `_of_holds` and
`_of_satisfies` theorem (§4, §5, §6) assumes `Spec.checkRelation c s e = .ok R`. Read it with
two limits in mind.

* (a) It is an executable check by a trusted reader, not a theorem. `hinoki-check relation`
  evaluates it, compiled, on one key bundle per circuit (§2).
  `scripts/check_hinoki_traces.py` calls it on the key bundle of each circuit, so CI runs it
  when the recorder job runs; the runs reported in §2 were made by hand. The kernel proves
  the equation for no key.
* (b) It is not tied to `Preprocesses` or to the key digest. No theorem says that the record
  `R` is the relation whose digest is pinned, or the one that `measure` reads. That is W10
  (§7). It is stated as the open proposition `Spec.RelationOfKey`, over `Preprocesses` and
  not over `measure` alone as first planned, and it is not proved. Of what `Satisfies`
  reads, the field, optional, placement, derived and gate sections are related to the record
  in one direction (§6): what the specification accepts satisfies what the record stores.

The proofs of §4 and §5 use only the second half of the hypothesis, the test `R.WF`
(`checkRelation_eq_ok`). The reader `parse` is in the statements to name where `R` comes
from. So a wrong `parse` cannot make a theorem false; it can only make false the reading that
`R` is the relation of the key. The same holds for `wf`, `dimensions`, `runs` and `plain`: a
wrong test would break the proofs or the claim that a capture passes, not the theorems. The
theorems of §6 also use the first half, `parse s e = .ok R`: the field half and the binary
half of `Holds` are theorems about what `parse` stores.

## 1. The record and its reader

[Spec/Keygen/Relation.lean](../../Spec/Keygen/Relation.lean), LIBRARY.

`Relation` holds, as arrays:

* the field side: grid bits, rows, advice cells, instance columns; the slots (`bit`, `width`);
  the coefficient table; the equations (constant and linear part); the products (equation,
  factors, coefficient); the public cells; the bit products and the selections of the optional
  section;
* the binary side: the region bounds of the grid; the grid bit of each logical wire; the input
  wires; the derived wires as forms; the gates (output wire, affine part, optional product) with
  their `index` in the order of the gate weights and the `slot` of their product in the order of
  the product tables; the word additions; the cell bindings.

`parse : Sections → Expansion → Except String Relation` follows the readers of
`PallasRelation`, `PallasTables`, `BinaryBindings`, `BinaryRelation` and
`BinarySumcheck.alignment` field by field. It evaluates nothing and consumes each section to
its end. It does not compare the expansion with the digests inside the sections; `measure`
does.

`Relation.wf p d : Bool` tests a record against a profile `p` and dimensions `d`:

* `fieldOk p`: the grid bits and the rows are those of `p`; each slot has at most 255 bits
  inside the grid, and inside the arithmetic columns if it has a bit (a slot of width zero is
  not placed in the columns, §7); each coefficient is canonical; each index of an equation,
  product (degree 2 to 5), public cell, bit product and selection is in range;
* `binaryOk`: the regions are in order and end at the grid bits; each wire is a bit of the
  grid; each derived wire names earlier derived wires only; each gate has an index below the
  number of gates, an output wire, forms over existing wires, and a product slot below the
  number of products; the indices are pairwise distinct, and so are the slots; each binding and
  each addition is in range;
* `dimensions == d`: the seven numbers that `measure` returns, computed from the record.

`Relation.WF p d R` is the proposition `R.wf p d = true`. It is decidable and parametric, so a
theorem takes it as a hypothesis and no theorem evaluates megabytes of sections in the kernel.
`toy_wf` proves it for a hand-made relation at a toy profile, by unfolding the test with
`simp`, and `toy_holds` proves `Holds` (§5) for the same relation on bits that are not all
zero. So the test and `Holds` are jointly satisfiable, at the toy profile. That is all the
two lemmas show. `WF` at the profile of KS or JS2 excludes the toy relation (the grid has
357,139 or 3,792,238 bits there). No record in the library passes `WF` at a real profile, and
none satisfies `parse s e = .ok R` for any sections. At the real profiles the only evidence
is the two recorded runs of `hinoki-check relation` (§2).

`checkRelation c s e` runs `parse` and the test at `profile c` and `expectedDimensions c`;
`checkRelation_eq_ok` unfolds it:

```lean
theorem checkRelation_eq_ok :
    checkRelation c s e = .ok R ↔ parse s e = .ok R ∧ R.WF (profile c) (expectedDimensions c)
```

**Trusted.** `parse`, `Relation.wf`, `Relation.dimensions`, `Relation.runs`, `Relation.plain`
and `checkRelation` are executable specification, read by the checker. Nothing proves that
`parse` returns what `measure` and `Preprocesses` read, or what the Rust compiles. For
`Satisfies` there is the one-directional statement of §6, and no more.

**Statement-level definitions.** The headline statements of §5 are written in `limbs`,
`circuit`, `gate` / `gateOf` (with `eqWeight`), `PallasHolds`, `BinaryHolds` and `Holds`. They
are not executable trust, but a reader has to inspect them: if `limbs`, `circuit` or `gate`
is not what the Rust computes, the bound is about another model, and `Matches` is what then
fails; if `Holds` is too strong, the `_of_holds` theorems say nothing. They were written by
reading `PallasRelation`, `PallasTables`, `BinaryRelation` and `BinaryBindings`. No theorem
compares `limbs`, `circuit` or `gate` with those readers. `PallasHolds`, `BinaryHolds` and
`Holds` are derived from what the readers of `Satisfies` accept (§6). The rest of §3 to §5
is proof-side: lemmas and theorems that the kernel checks and that no statement is phrased
in.

## 2. The two key captures

MEASURED. `hinoki-check relation --key DIR` runs `checkRelation` compiled on a key bundle. The
table is from key bundles of the pinned recorder: the Orchard example `hinoki-trace keygen` at
adapter `808eeca874878f5a15bbb1251e87ca630f46d8e0` on common `2b8f971e`, case `synthetic-01`,
tape 1, checked with this branch on 2027-01-01.

| | KS | JS2 |
| --- | --- | --- |
| slots; limbs | 8,852; 20,533 | 82,191; 190,527 |
| equations; products; public cells | 1,220; 2,008; 8 | 21,832; 37,522; 8 |
| bit products; selections | 0; 0 | 9,253; 1 |
| wires; derived wires | 163,357; 187,031 | 1,578,798; 1,928,574 |
| gates; gate products | 132,733; 92,947 | 1,459,810; 1,322,120 |
| bindings; additions | 560; 432 | 2,370; 1,400 |
| groups; rounds | `[2]`; 11 | `[2, 3, 4, 5, 3]`; 15 |
| result | accepted, `plain` | accepted, not `plain` |

The dimensions equal `expectedDimensions` at both. The runs take about 16 s and 48 s. A run is
an evaluation on one capture. It is not a theorem, and it does not show that the capture has
the pinned key digest; `hinoki-check key` checks that separately, and accepted both bundles.

## 3. The model objects as functions of the record

LIBRARY, in [RelationModel](../RelationModel.lean), [RelationGate](../RelationGate.lean),
[RelationBinary](../RelationBinary.lean) and [RelationFacts](../RelationFacts.lean).

| Parameter of the bounds | Definition | Depends on |
| --- | --- | --- |
| `slots` | `R.slots.size` | the record |
| `limbs` | `limbs R`: 20-bit limbs of each slot, the last with the rest | the record |
| `circuit` | `circuit K R`: gate `g` and product `i` are those with `index = g`, `slot = i`; derived wires are substituted | the record |
| `gate` | `gate R pub e = gateOf R pub (eqWeight e)` | the record, the public cells `pub`, the equation point |
| `gateWeight` | stays a parameter | the gate point |
| `data` | stays a parameter | the witness |
| `bindWeight` | stays a parameter | the binding seed in the log |

`RelationModel.gateWeight` (`eqAt point g`) and `RelationModel.gridBits` (the bits of a packed
grid) are the intended values of `gateWeight` and `data`. No bound of §5 uses them: each is
stated for all `gateWeight` and all `data`. `gridBits` is used by the evaluator theorems of §6
(`evalField_iff`, `evalBinary_iff`, `eval_iff`) and, through `gridData`, it is the `data` of
the `_of_satisfies` bounds of §6: there `ksSatisfies` (with `Spec.Satisfies`), `gridData`
(with `gridBits`) and `ksPublic` (with `Relation.publicCells`) are statement-level
definitions, which a reader has to inspect. `gateWeight` is used by no theorem.

Three facts about these parameters, read from the Rust and the model:

* The model circuit does not depend on the context (statement, header, pins). Only the binding
  weights and the constant of the Pallas gate do, the latter through the public cells.
* The binary reduction does not read the word additions. The Rust enforces each one with
  Pallas equations on slot views (`bind_word_additions`, `circuit/relation/mod.rs`), so they
  are already among the equations of the record.
* `bindWeight` cannot be a function of the record. The Rust expands the weights from a seed of
  the transcript with a stream that the model does not query; the model takes them as a
  function of the log ([Blake2s](../Blake2s.lean), module docstring). No bound depends on what
  they are.

`gateOf` follows the layout of `PallasRun.readGates`: one group for each run of products of one
degree, one row for each product, and the coefficient of the product times the weight of its
equation on the last factor. It leaves out the bit products and the selections, so it is the
gate of the key only when `R.plain`; `gateOfExtra` (§6) has them, and is `gateOf` for a
plain record. The model bounds hold for any gate that satisfies `hrel`;
the layout matters for `Matches`, the hypothesis that a byte prover publishes what the model
prover does.

## 4. The dimension facts

LIBRARY. For `R.WF p d`:

| Hypothesis | Theorem | Numeral from |
| --- | --- | --- |
| `hslot` | `limbs_slot` | |
| `hpos` | `limbs_pos` | widths at most 255 |
| `hwidth` | `limbs_width` | |
| `hlimb` | `limbs_address` | `p.columns * 2 ^ p.rowLog` |
| `hlen` | `limbs_length` | `2 ^ d.columnBits` |
| `hshape` | `circuit_wellFormed` | `d.productLog` |
| `hread` | `circuit_below` | `p.fieldBits` |

`keySwitchKeyCircuitFacts_of_relation` and `joinSplit2CircuitFacts_of_relation` fill the
records at the basis of the Rust from `R.WF (profile c) (expectedDimensions c)` and the two
facts that remain, named `KeySwitchKeyRelationFacts` and `JoinSplit2RelationFacts`:

```lean
structure KeySwitchKeyRelationFacts (Satisfies : Stmt → Wit → Prop)
    (data : Stmt → Wit → ℕ → Bool) (R : Relation) (gate : Ctx … → (Fin 11 → Fp) → Gate Fp) where
  hcirc : ∀ x w, Satisfies x w → (circuit F128 R).Holds (2 ^ 20) (bitsOf (data x w))
  hrel : ∀ cx w, Satisfies cx.stmt w → ∀ e,
    gateSum [2] 11 ((gate cx e).table R.slots.size fun s => slotVal 20 (data cx.stmt w) (limbs R) s)
      = -(gate cx e).constant - (gate cx e).linear R.slots.size fun s => slotVal 20 … s
```

## 5. The two facts from one statement about the record

LIBRARY.

* `PallasHolds R pub v`: each equation of `R` has value zero on the slot values `v` and the
  public cells `pub` (`equationVal`: constant, linear part, products, minus public cells).
* `BinaryHolds R b`: each gate holds on the Boolean bits `b` (output wire = affine part,
  exclusive or the conjunction of the two operands), and each binding holds.
* `Holds R pub b`: both, with `v s = slotVal 20 b (limbs R) s`. By `slotVal_limbs` this is
  the integer of the `width` bits of slot `s` from `bit`, lowest bit first (`bitsVal`), which
  is what `FieldRelation.readSlots` reads before it reduces modulo the field; `holds_iff`
  states `Holds` in that form, without the limbs.

`Holds` does not constrain everything that the specification checks. It leaves out the bit
products and the selections (empty at KS by `R.plain`), the word additions (§3), the binary
input wires `R.inputs`, which `Binary.metadata` compares with the supplied inputs, and the
canonicity and instance-shape checks of `readShape` and the recorded slot values. It does not
read the header and the region bounds of `R`, nor `stop`, `index` and `slot` of the gates:
`wf` tests those, and `circuit` reads `index` and `slot`. The model circuit reads none of
the omitted parts either. `toy_holds` proves `Holds` for the hand-made relation at
`x = y = z = 1` and all three wires set.

```lean
theorem gateSum_gateOf (hplain : R.plain = true) (hwf : R.WF p d)
    (hv : PallasHolds R pub v) (w : ℕ → K) :
    gateSum d.groups d.rounds ((gateOf R pub w).table R.slots.size v) =
      -(gateOf R pub w).constant - (gateOf R pub w).linear R.slots.size v

theorem circuit_holds [CharP K 2] (hwf : R.WF p d) (hN : p.fieldBits < N)
    (hb : BinaryHolds R b) : (circuit K R).Holds N (bitsOf b)

theorem keySwitchKeyRelationFacts_of_holds (pub : Stmt → ℕ → Fp) (hplain : R.plain = true)
    (hwf : R.WF (profile .ks) (expectedDimensions .ks))
    (h : ∀ x w, Satisfies x w → Holds R (pub x) (data x w)) :
    KeySwitchKeyRelationFacts Satisfies data R fun cx e => gate R (pub cx.stmt) e
```

`gateSum_gateOf` is the sum of the equations with the weights `w`; it uses nothing about the
weights. `circuit_holds` uses the numbering tested by `binaryOk`: without distinct indices and
slots the sum over the products of a gate would not be its one product. Both also show that
the definitions of `gateOf` and `circuit` can satisfy `hrel` and `hcirc`.
`joinSplit2_hcirc_of_binaryHolds` is `circuit_holds` at the JS2 profile and `2 ^ 22` entries.

The publication bounds restated
([ComposedRelation](../../TraceRefinement/Internal/ComposedRelation.lean)):

* `keySwitchKey_publication_finite_security_of_relation`,
  `keySwitchKey_publication_exact_lanePads_finite_security_of_relation`,
  `joinSplit2_rust_publication_finite_security_of_relation`: the bounds of the `_of_facts`
  theorems, with `hR : Spec.checkRelation c s e = .ok R` and the two facts in place of the
  circuit record.
* `keySwitchKey_publication_finite_security_of_holds`,
  `keySwitchKey_publication_exact_lanePads_finite_security_of_holds`: the same at KS with
  `hR`, `R.plain = true` and `Holds` on every satisfying pair in place of the two facts. The
  second bound is `2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152`.

The other hypotheses are unchanged: `Satisfies x w`, the observer's query budgets and
`Matches`, which is proved for no byte prover, and which is false for a byte prover that
follows the Rust as the transcript of the model stands (§0).

## 6. `Holds` for the witnesses of the specification (W8, W9)

### The evaluator

LIBRARY, in [RelationEval](../../Spec/Keygen/RelationEval.lean) (the executable) and
[ZK/RelationEval](../RelationEval.lean) (the theorems). `Relation.eval R pub grid` evaluates a
record on a packed grid and public cells `pub : ℕ → ℕ`. `evalField` sums, for each equation,
the constant, the linear part and the products as integers, and compares the sum with the sum
of the public cells modulo the Pallas base field. `evalBinary` computes the derived wires in
order and compares every gate and every binding. `gridBits grid` is the bit function of a
packed grid, bit `a % 8` of byte `a / 8`.

```lean
theorem evalField_iff : R.evalField pub grid = true ↔
    PallasHolds R (fun c => (pub c : Fp)) (fun s => (integer of the bits of slot s : Fp))
theorem evalBinary_iff : R.evalBinary grid = true ↔ BinaryHolds R (gridBits grid)
theorem eval_iff : R.eval pub grid = true ↔ Holds R (fun c => (pub c : Fp)) (gridBits grid)
```

The three hold for every record, with no hypothesis, so the evaluator is not trusted for what
`Holds` means: a run that returns `true` is an evaluation of `Holds` itself. For a record that
is not `plain`, `evalField` and `PallasHolds` both leave out the bit products and the
selections, so at JS2 only the binary half says something about the key.

`Relation.publicCells R shape x` is the function from the address of a public cell to its
value in the instance `x`. It calls `FieldRelation.readShape shape x R.columns R.rows`, the
call that `FieldRelation.readFields` makes, and reads cell `c` at row `(c - R.advice) % R.rows`
of column `(c - R.advice) / R.rows`, zero past the declared prefix of the column
(`publicCells_of_readShape`). If `readShape` rejects the instance it is zero everywhere;
`FieldRelation.check` rejects such an instance. On a rejected instance `Holds` with these
public cells would be the relation of the all-zero instance, so a statement with `publicCells`
has to come with `readShape = .ok cols`, or with `Spec.Satisfies` on the same shape and `x`.

### The runs on captures

MEASURED. `hinoki-check holds --key DIR --run DIR` checks that the bundle is the pinned key
and that the run names its digest (§7), reads the record of the key (`checkRelation`), runs
the satisfaction check of the specification on the run (`checkField`, `expansionOffset`,
`Binary.evaluate`, the three parts of `Spec.Satisfies`), and runs `evalBinary` on the grid of
the run, and the equations with `publicCells` of the instance: `evalField` when the record
is `plain`, and `evalFieldExtra`, with the bit products and the selections, when it is not
(below). It accepts when all of them accept. The table is from one `prove` capture per
circuit of the recorder of §2, case `synthetic-01`, tape 1, on 2027-01-01. The key check and
the JS2 equations were added after the first runs; the JS2 equations and the times are from
runs with them.

| | KS | JS2 |
| --- | --- | --- |
| the specification accepts the run | yes | yes |
| gates and bindings (`evalBinary`) | 132,733 and 560 hold | 1,459,810 and 2,370 hold |
| equations, with 8 public cells | 1,220 hold (`evalField`) | 21,832 hold, with 9,253 bit products and 1 selection of 487 rows (`evalFieldExtra`) |
| time, with the checker built by leap and the key check | 26 s (on the `bundle` capture below) | 198 s, of which the key check is about 85 s |

Two KS runs with one grid bit flipped were rejected by both: bit 5, in slot 0, by the
specification and by `evalField`; bit 357,000, in the binary region, by the specification and
by `evalBinary`. All the runs above were made by hand, on `prove` captures.
`scripts/check_hinoki_traces.py` has a call of the mode on the pinned run of each circuit (a
`bundle` capture), which it skips with `--fresh`; no run of the script is reported here. The
mode now compares the run's key digest with the key and the key with the pin (§7), unless it
is called with `--unpinned`.

The KS run was repeated on a `bundle` capture of the same case and tape (the kind of capture
the script passes to the mode), with the key bundle of §2: the specification accepts, 132,733
gates and 560 bindings hold, 1,220 equations hold. Its grid is byte-identical to the grid of
the `prove` capture (`cmp` of the two `run/grid` files, 44,648 bytes each), so the two
captures are one input for the evaluator.

So on these runs `Holds` (KS) and `BinaryHolds` (JS2) are true of the record that `parse`
returns, up to the correctness of the compiled evaluation. That the record holds on every
grid the specification accepts is now a theorem (below): for the equations of every record,
with its bit products and selections (`PallasHolds` for a record without them, as KS on the
capture; `PallasHoldsExtra` for every record), and for the gates and bindings of every
record. The runs remain what they were, evaluations on these inputs; they are the only thing
here that touches the sections of a real key.

### The implication: both halves are LIBRARY

What was left of `hrel` and `hcirc` was one implication, from the executable satisfaction of
the specification to the statement about the record. Both halves are proved
([RelationSatisfies](../RelationSatisfies.lean),
[RelationSatisfiesField](../RelationSatisfiesField.lean),
[RelationSatisfiesGates](../RelationSatisfiesGates.lean),
[RelationSatisfiesGrid](../RelationSatisfiesGrid.lean),
[RelationSatisfiesBinary](../RelationSatisfiesBinary.lean), [ReadPair](../ReadPair.lean)).

```lean
-- LIBRARY, no hypothesis about the binary half, no test of the record:
theorem evalField_of_checkField (hR : parse s e = .ok R) (hplain : R.plain = true)
    (h : checkField s.fields s.optional shape x grid values = .ok ()) :
    (∃ cols, readShape shape x R.columns R.rows = .ok cols) ∧
      R.evalField (R.publicCells shape x) grid = true
theorem pallasHolds_of_satisfies (hR : parse s e = .ok R) (hplain : R.plain = true)
    (h : Spec.Satisfies c s e x inputs grid values) :
    PallasHolds R (fun a => (R.publicCells (profile c).shapeBytes x a : Fp))
      (fun i => (integer of the bits of slot i : Fp))

-- The binary half. LIBRARY, no test of the record, any profile, offset and inputs:
theorem evalBinary_of_evaluate (hR : parse s e = .ok R)
    (h : Binary.evaluate p s e grid inputs offset = .ok ()) : R.evalBinary grid = true
def BinaryFromSpec c s e R : Prop :=
  ∀ inputs grid offset, expansionOffset c s e = .ok offset →
    Binary.evaluate (profile c) s e grid inputs offset = .ok () → R.evalBinary grid = true
theorem binaryFromSpec_of_parse (hR : parse s e = .ok R) : BinaryFromSpec c s e R
theorem binaryHolds_of_satisfies (hR : parse s e = .ok R)
    (h : Spec.Satisfies c s e x inputs grid values) : BinaryHolds R (gridBits grid)

-- Both. LIBRARY:
theorem holds_of_satisfies (hR : parse s e = .ok R) (hplain : R.plain = true)
    (h : Spec.Satisfies c s e x inputs grid values) :
    Holds R (fun a => (R.publicCells (profile c).shapeBytes x a : Fp)) (gridBits grid)
```

`hplain` is needed: the specification checks the equations with the bit products and the
selections, `Holds` leaves them out, and `Relation.WF` does not imply `plain`, so without it
`holds_of_satisfies` is false in general. `binaryHolds_of_satisfies` has no condition on the
optional section and is the statement for JS2. `readShape_of_satisfies` states the first
conjunct of `evalField_of_checkField` for a satisfied instance, so `publicCells` is not the
zero function of a rejected shape there.

**W8, equations: done for a `plain` record.** `FieldRelation.readFields` accumulates the value
of each equation while it reads; `Relation.readFields` stores the terms. The proof runs both
from one cursor. `ReadPair.lean` has the rules: when a reader returns (`bind_ok` and the rules
of the primitives), that a reader returns one value from one cursor (`det`), and `forIn_pair`,
which carries a relation between the states of two loops through their iterations.
`readFields_pair` applies it to the five loops of the section: the slot values of the
specification are the slot words of the stored slots, reduced modulo the field; the
coefficient tables are equal; and each equation value, plus the public cells of the equation,
is congruent modulo the field to the constant plus the linear part plus the products of the
stored equation. Three further facts close it: `slotWord_eq`, that the bytes of a slot,
shifted and masked as `readSlots` does, are the integer of its grid bits; `readShape_le`,
that a public cell is at most the modulus, so that adding `modulus - cell` subtracts it;
and `readExtra_plain`, that a record with no bit product and no selection comes from an
optional section that changes no equation value (the specification rejects an empty block).
The proof does not use `Relation.WF`.

**W9, gates and bindings: done for every record.** `binaryFromSpec_of_parse` proves the
proposition `BinaryFromSpec` for the record that `parse s e` returns, for all grids and
binary inputs. It needs no test of the record and no `plain`. The proof is the same kind of
simulation as for the equations, in three parts.

* *The addresses* (`read_readPlacement`, `RelationSatisfiesGrid.lean`). The specification
  never computes an address: `SeparatedBindings.read` walks the address blocks, takes the
  next bit of the word-addition region or of the binary-only region of the packed grid for
  each wire in packed order, reorders the resulting bytes by the segments, and checks the
  bindings on them. `Relation.readPlacement` stores, for each logical wire, the position of
  its bit. Run from one cursor, the two end at the same cursor, byte `i` of the logical grid
  of the specification is the packed grid bit at `address[i]`, and every stored binding was
  checked. Three facts carry it: the two loops over the blocks keep the same two counters;
  the segments that the section reader accepts are consecutive and cover the wires
  (`segments_contig`); and the specification marks each entry it takes and rejects a marked
  one, so an unmarked entry is still the packed one (`SrcInv`).
* *The digests of the address blocks* (`size_chunked`). Between the segments and the blocks
  the specification compares the bytes at the cursor with `chunked blocks` and skips their
  length; the storing reader skips `33 * ⌈blocks.size / 65536⌉ + 9` bytes. The two lengths
  are proved equal. That needs the byte length of the personalization `"HinokiKC"`
  (`chunk_personal_size`).
* *The forms, the derived wires and the gates* (`form_readForm`, `derivations_readDerived`,
  `readGates_run`, `gates_run`, `RelationSatisfiesGates.lean`). On the logical grid above,
  the byte that `Binary.form` computes is `Relation.formBit` of the stored form. The two gate
  loops have different shapes (the storing one follows the alignment blocks to give each gate
  its index), so each is compared with a sequence of runs of one gate reader.

What it does not say: the word additions, the metadata of the binary section and the binary
inputs are checked by the specification and are in neither `evalBinary` nor `BinaryHolds`; no
converse is proved; and only the specification compares the digests of the address blocks, so
the statement is about any blocks on which both readers succeed.

`hinoki-check holds` still evaluates both sides on a capture, on a run that the field check
accepts. On the two accepted runs above (KS and JS2) both accept; those were the two inputs
that tested the implication before it was proved. The run with bit 357,000 flipped is
rejected by the specification, so it is a trivial case of the implication and tests only the
converse, which is not proved.

The publication bounds restated with `Spec.Satisfies`
([ComposedSatisfies](../../TraceRefinement/Internal/ComposedSatisfies.lean)), LIBRARY:
`keySwitchKey_publication_finite_security_of_satisfies` and
`keySwitchKey_publication_exact_lanePads_finite_security_of_satisfies` are the `_of_holds`
bounds with `Satisfies x w := Spec.Satisfies .ks s e (inst x) (inputs w) (grid w) (values w)`
(`ksSatisfies`), `data := gridBits (grid w)` (`gridData`) and `pub` the public cells of
`inst x` (`ksPublic`). Their hypotheses are `hR : Spec.checkRelation .ks s e = .ok R`,
`hplain`, `Spec.Satisfies` for the pair, the observer's query budgets and `Matches`. No
hypothesis about the equations, the gates or the bindings is left.

Three things separate these bounds from a statement about the pinned key:

1. `hR` is about sections `s` and an expansion `e` that are parameters. No theorem says that
   they are the sections of the pinned key: `Spec.checkRelation` is not tied to
   `Spec.Preprocesses` or to the key digest (§7, W10). The checker evaluates `checkRelation`
   on a key bundle, outside the kernel.
2. The maps `inst`, `inputs`, `grid`, `values` from a statement and a witness to bytes are
   parameters. Nothing ties them to the instance bytes and the packed grid that the Rust
   prover builds.
3. `Matches`: that the byte prover is the modelled attempt. Proved for no byte prover. It is
   not merely unproved: as the transcript of the model stands it is false for a byte prover
   that follows the Rust (by reading both sources, not a theorem; the differences are listed
   in [message-before-search](message-before-search.md) and
   [layout-replay](layout-replay.md)). The transcript of the model has to change before it
   can be proved.

### The optional section (JS2): the equations and the gate sum are LIBRARY

The record of the JS2 key has 9,253 bit products and one selection of 487 rows. What they
constrain was read from `FieldRelation.readExtra`, `readSelection` and `indicators`:

* a bit product `(eq, out, left, right)` adds `left * right - out` to equation `eq`. On the
  capture the first one is in equation 9,180 and says that slot 60,951 is the product of
  slots 60,942 and 60,941;
* a selection has a table of `64 * 2 * 16` field elements: the two coordinates of 1,024
  points. A row has an equation pair and three sides of 8, 8 and 16 entries, each a slot or
  absent. The reader applies inclusion and exclusion to the entries of each side and adds to
  the two equations the sum over the table of the products of the three results, first
  coordinate to the first equation.

What the entries of a side are is a property of the compiled relation, not of the reader,
which takes any slots. The Rust compiler (`split_lookup.rs`, `subset_products`) makes entry
`m` of a side the subset monomial of its three (or four) index bits, the product of the bits
in the mask `m`, built as a chain of bit products, and entry 0 the constant one (or an enable
flag). When the entries have these values and the bits are 0 or 1, inclusion and exclusion
gives the indicator of each exact assignment, and the row adds the two coordinates of the
table entry that the ten bits select. On the capture, entry 3 of the first side of row 0 is
slot 60,951, the output of the bit product above, and entries 1 and 2 are its operands.
Neither `PallasHoldsExtra` nor any Lean test says that the entries have these values; see
"What the gate needs" below for what was measured.

The same was read in the Rust at `2b8f971e4` (a reading, READ, not a test). Two of the places
are compiled for tests only: `crates/hinoki/src/circuit/relation/checking.rs:33-37` adds
`values[left] * values[right] - values[output]` to the equation of each bit product, and
`crates/hinoki/src/circuit/relation/split_lookup.rs:95-125` (`SplitSelection::evaluate`)
forms the indicator of a mask as the signed sum of the subset monomials of its supersets,
multiplies the low and the middle indicators, and on the high side applies the same
transform to the table instead of the witness (`monomial_coefficients`), which is the
transpose and gives the same sum. The places that the prover and the verifier run, under
`crates/hinoki/src/proof/`: `mod.rs:283-287` (the output of a bit product, with a minus sign,
in the linear part), `reductions/pallas_gate_sumcheck/mod.rs:353-356` (the row of a run of
bit products: the right operand, and the weighted sum of the left operands) and `:641` (the
same two factors in the terminal claim), `reductions/pallas_gate_sumcheck/lookup_selection.rs`
`:93-127` (the three tables of a selection, from entry 0 and the single-bit entries of a
side) and `:241-288` (the terminal claim of a selection, a linear form in every entry of the
three sides, with the weight `equations[eq] + equations[eq + 1]` and a coordinate mix, hence
the even `eq`). `proof/keygen.rs:453-468` writes the two blocks of the section in the layout
that `FieldRelation.readExtra` reads.

[RelationEval](../../Spec/Keygen/RelationEval.lean) has the evaluator `evalFieldExtra` and
[RelationExtra](../RelationExtra.lean) the statement `PallasHoldsExtra`, both written from
those readers. For a record without an optional section they are `evalField` and
`PallasHolds` (`evalFieldExtra_of_plain`, `pallasHoldsExtra_iff_of_plain`), so nothing about
KS changes. Two theorems now relate them, for every record:

* `evalFieldExtra_iff` ([RelationExtraEval](../RelationExtraEval.lean)): the evaluator
  returns `true` exactly when `PallasHoldsExtra` holds in the Pallas base field. Its main
  step is `indicators_cast`: the two loops of `FieldRelation.indicators`, on entries below
  the modulus, compute the inclusion and exclusion of `indicator`.
* `evalFieldExtra_of_checkField` ([RelationSatisfiesExtra](../RelationSatisfiesExtra.lean)):
  if `parse s e = .ok R` and `checkField` accepts an instance, a grid and slot values on the
  sections, the evaluator accepts the grid. Its main step is `readExtra_pair`
  ([RelationSatisfiesOptional](../RelationSatisfiesOptional.lean)), which runs
  `FieldRelation.readExtra` and `Relation.readOptional` from one cursor, as
  `readFields_pair` does for the field section. `selection_loop` shows that the loops of
  `readSelection`, which skip a zero weight, return the sums that the evaluator computes
  without skipping.

Together: `pallasHoldsExtra_of_parse`, which gives `PallasHoldsExtra R` on the public cells
and the slot integers of every witness with `Spec.Satisfies c s e x inputs grid values`, from
`Spec.parse s e = .ok R` alone. The two propositions `FieldExtraFromSpec` and `ExtraDecides`
are theorems (`fieldExtraFromSpec_of_parse`, `extraDecides`). As for the field section the
implication goes one way: a bit product or a selection row that `parse` dropped would not be
caught.

`PallasHoldsExtra` is the equations and nothing else. It is weaker than what the Rust
compiles in one respect: it has no clause that an operand of a bit product or an entry of a
selection row is 0 or 1 (the compiler refuses an operand whose slot does not have width 1,
`split_lookup.rs:303-311`). For an arbitrary record it also ignores a bit product or a row
whose equation is out of range, and reads a row with an odd equation index like one with an
even index; the specification and `fieldOk` reject those.

The runs below are a test of the compiled evaluator, which the theorems are about only
through its definition. On the JS2 capture and on four altered inputs, the first equation
that the specification reports and the first that the evaluator finds false were compared.

| Input | Specification | Evaluator |
| --- | --- | --- |
| the captured run | accepts | 21,832 equations hold |
| the output slot of bit product 0 flipped, in the grid and in the recorded slot values | rejects at equation 9,180 | first false equation 9,180 |
| index bit 0 of selection row 0 flipped, with every bit product output recomputed | rejects at equation 722 | first false equation 722 |
| the first coordinate of every table entry plus one (key bundle altered, `--unpinned`) | rejects at equation 18,434 | first false equation 18,434 |
| the second coordinate of every table entry plus one (same) | rejects at equation 18,435 | first false equation 18,435 |

The second row shows that the equation of a bit product is evaluated: without it the
evaluator would not fail at 9,180. The last two show that a selection row reaches its pair
of equations, first coordinate to the first (18,434 and 18,435 are the pair of row 0). The
third row does not test the selection: the index bit is also in an earlier equation, which
fails first. Among these five inputs the choice of the table entry by the index bits is
tested only by the accepted run, where 487 rows select entries and all 974 equations hold.
Five inputs are not a proof.

An independent audit of this step (a second reader, with a Python evaluator written from the
Rust, not from the Lean) added the following. These are the auditor's runs, with a checker
built by `lake` at revision `8e7a7bf3`; they were not repeated here.

* By reading, the sign and the placement of a bit product, the 3/3/4 split of the index
  bits, the inclusion and exclusion, the equation pair and the reduction modulo the field
  agree between `PallasHoldsExtra`, the specification and the Rust.
* On the JS2 capture the Python evaluator finds 974 nonzero equations without the optional
  section and none with it; for all 487 rows the sum over the table equals the table entry
  that the index bits select (382 distinct entries).
* Three more altered key bundles isolate the choice of the table entry. One selected entry
  altered in its second coordinate: the script predicted the first failure at equation
  19,405, and the specification and the evaluator both report 19,405. One selected entry
  altered in its first coordinate: predicted 18,868, both report 18,868. One entry that no
  row selects altered: predicted acceptance, both accept.

**The gate of the optional section** ([RelationGateExtra](../RelationGateExtra.lean),
[RelationGateRows](../../Spec/Keygen/RelationGateRows.lean)). `gateOf` has one row per
product. For the optional section the field sumcheck has more rows. Consecutive bit products
with the same right operand are merged into one row of the first (degree 2) group, with
factors the right operand and the weighted sum of the left operands, and the outputs go to
the linear part. Each selection is one more group of degree 3, with 64 rows per selection
row. At JS2 the dimensions of the record are groups of degrees `[2, 3, 4, 5, 3]` and 15
rounds: the last group is the selection, with `64 * 487 = 31,168` rows, and it is what sets
the 15 rounds.

The Rust and the specification each have two descriptions of these rows, and the two agree
only on some slot values.

* *The terminal claim* is a linear form in the slots for each factor. In the Rust, `reduce`
  (`reductions/masked_pallas.rs`) and `project_factors` put the weights of the factors into
  `batch.words`, which the verifier opens: `Job::Bits` (`pallas_gate_sumcheck/mod.rs:641`)
  is linear in the right slot and in each left slot, and `project`
  (`lookup_selection.rs:241-288`) applies `monomial_coefficients` to the equality table, so
  it weights all 8 entries of the low side, all 8 of the middle side and all 16 of the high
  side. In the specification these are `projectExtra` and `projectSide`
  (`Spec/Prover/PallasSumcheck.lean`). A `Gate` of the model is such a family of linear
  forms, so this is what the gate of the optional section is.
* *The tables of the prover* are built from fewer slots. In the specification,
  `PallasRun.readExtra` sums the left operands of a run with their weights, and for each
  side of a selection row `subsetBits` reads entry 0 and the single-bit entries, which
  select one index; both reject a value above 1. In the Rust, `weighted_bit_sum` takes the
  left operand only as zero or nonzero, and `Prover::new` takes entry 0 and the single-bit
  entries; neither rejects anything.

`Relation.gateGroups` lists the rows as data and `gateOfExtra` gives their linear forms.
What is proved:

* `gateShape_eq`: the degrees and the numbers of rows of `gateGroups` are
  `Relation.groupRows`, which `Relation.dimensions` and the test `wf` compare with the
  dimensions of the profile.
* `gateSum_gateOfExtra`: for a record with `WF` and `Relation.bitRowsOk`, and slot values
  and public cells with `PallasHoldsExtra`, the gate sum of `gateOfExtra R pub w mix` over
  the groups and rounds of the dimensions is minus its constant and its linear part, for all
  weights `w` and every `mix` with `PairWeights w mix`.
* `pairWeights_eqWeight`, `gateSum_gateExtra`: the same for `gateExtra R pub e`, the gate
  with the equality weights `eqWeight e` and `mix = e 0`.
* `gateOfExtra_of_plain`: for a record without an optional section, `gateOfExtra` is
  `gateOf`, so nothing about KS changes.
* `holdsExtra_of_satisfies`, `joinSplit2RelationFacts_of_holdsExtra`
  ([RelationFactsExtra](../RelationFactsExtra.lean)): `HoldsExtra` (`PallasHoldsExtra` and
  `BinaryHolds`) follows from `Spec.Satisfies` for the record of the sections, and with `WF`
  at the JS2 profile it gives both fields of `JoinSplit2RelationFacts` for the gate
  `fun cx e => gateExtra R (pub cx.stmt) e`.

**What the gate sum needs, and where each comes from.**

1. *Ranges and an even pair index.* The equations and the slots of the bit products and of
   the selection rows exist, and the first equation of a selection row has an even index.
   From `Relation.fieldOk`, a part of `WF` (`extraFacts`).
2. *The coordinate mix.* The coefficient of the third factor of a selection row is
   `(w[eq] + w[eq + 1]) * (x + mix * (y - x))`, for the two coordinates `x`, `y` of a table
   entry. It equals `w[eq] * x + w[eq + 1] * y`, which is what the two equations need, only
   when `(w[eq] + w[eq + 1]) * mix = w[eq + 1]`. That is the property `PairWeights`. It holds
   when `w` is the equality table of a point and `mix` is its first coordinate
   (`pairWeights_eqWeight`), and not for arbitrary weights: `gateSum_gateOf` for KS is stated
   for every `w`, and the same form is FALSE here. Take `w[eq] = 1`, `w[eq + 1] = 0` and
   `mix = 1`: the coefficient is then `y`, where the two equations need `x`. So the lemma
   carries the hypothesis, and the gate that the record
   consumes is `gateExtra`, at the weights `eqWeight e` that the KS gate `RelationModel.gate`
   uses and at `mix = e 0`. In the Rust the weights are the equality table of the equation
   batching point and `coordinate_mix` is its first coordinate (`Hinoki::batch`,
   `crates/hinoki/src/proof/mod.rs:273` at `2b8f971e4`); the
   specification passes `point.getD 0 0` (`Spec/Prover/PallasSumcheck.lean`). `hrel`
   quantifies over every point `e`, and `eqWeight e` puts coordinate `k` on bit `k` of the
   index, as `PallasRun.equality` does.
3. *A first group of degree 2.* `Relation.groupRows` adds the merged rows to the first group
   whatever its degree, and drops them when there is no product; the Rust inserts a group of
   degree 2 instead. The gate sum needs the first run of products to have degree 2 when
   there are bit products: the test `Relation.bitRowsOk`, a hypothesis of
   `gateSum_gateOfExtra`. When the groups of the dimensions start with 2, as
   `[2, 3, 4, 5, 3]` at JS2, it follows from `WF` (`bitRowsOk_of_groups`), so the JS2
   statements do not assume it.
4. *Groups, rows and rounds.* From `R.dimensions = d`, a part of `WF`, with `gateShape_eq`.
   The order of the rows inside a group is the order of `gateGroups`; the gate sum does not
   depend on it, and that the Rust uses this order is by reading.

The gate sum does NOT need a Boolean slot, a subset monomial or a unit entry: it is an
identity of algebra in all the entries, over any commutative ring
(`gateSum_gateOfExtra` has no such hypothesis). It goes one way: no converse is stated, so
nothing proves that the gate sum at every point gives the equations back.

**Open: the tables of the prover of the specification.** That the tables which the prover
of the specification builds are `Gate.table` of `gateOfExtra` is NOT PROVED for a record
with bit products or selections, which is the case here. (For a record with neither it is
proved, `extraTablesFromSpec_of_plain`, §9.) It is stated as
the proposition `ExtraTablesFromSpec c s e R`
([RelationGateTables](../RelationGateTables.lean)), which no bound uses. It is about the
readers of the specification (`PallasRun`), not about the Rust prover: that the Rust prover
builds the tables of the specification (`weighted_bit_sum`, `lookup_selection::Prover::new`)
is by reading the Rust, and no proposition states it. Its premises are inside it: `R` is
the record that `Spec.checkRelation c s e` returns, so it is read by `parse` and passes `WF`
(the theorem `table_gateOfExtra_rowValue` needs `WF`, and the test below runs only after
`checkRelation` has accepted), and the four tests `bitRowsOk`, `extraBits`, `subsetsOk` and
`unitOk` return `true` on it; without them it is false for some records. Its conclusion is
about every entry of every table of the batch that `PallasRun.readGates` and then
`PallasRun.readExtra` return, so it covers the rows of the products, the rows of the
optional section, and the order of the rows (the order matters for `Matches`, not for the
gate sum). The zero-knowledge bound of the model does not need it: the prover of the model
computes its round polynomials from `Gate.table`. A comparison of the model prover with the
bytes of the Rust prover (`Matches`) does. On a witness, three conditions make the two
descriptions agree, as read:

1. *Boolean slots.* Every slot that a bit product or a selection side names is 0 or 1.
2. *Subset monomials.* Every entry of a side at a mask with more than one bit is the product
   of the entries of its index bits. Width 1 alone does not give this: the entries
   `[1, 1, 1, 0, 0, 0, 0, 0]` of a three-bit side are Boolean, the prover's table selects
   index 3, and inclusion and exclusion gives `[-1, 1, 1, 0, 0, 0, 0, 0]`.
3. *Entry 0.* Entry 0 of each side is one.

They are sufficient as read, and not all necessary: on the low and the middle side the
prover puts the value of entry 0 into its table, so entry 0 equal to one is strictly needed
on the high side only. Each has an executable test of the record
([RelationGateRows](../../Spec/Keygen/RelationGateRows.lean)), run by `hinoki-check
relation`:

* `Relation.extraBits`: every slot that the optional section names has width 1. With it
  every such slot is 0 or 1 on every grid (`extraBits_le_one`, a theorem).
* `Relation.subsetsOk`: every entry at a mask with more than one bit is the output of a bit
  product of the entry at the mask without its lowest bit and the entry at that bit, and
  that bit product is the only term of its equation. With `PallasHoldsExtra` this should
  make the entry the product of its index bits; no theorem says so yet.
* `Relation.unitOk`: entry 0 of every side is a slot that an equation with nothing else in
  it fixes to one. No theorem yet either.

MEASURED by `hinoki-check relation` on the pinned JS2 key capture (leap-built checker, exit
0): the groups of the gate are `[(2, 22334), (3, 14571), (4, 2892), (5, 1134), (3, 31168)]`
(degree, rows), with 15 rounds and degree 5, equal to `groupRows` and to the dimensions of
the profile; 37,522 rows of products, 3,409 rows of bit products and 31,168 rows of
selections (`22,334 = 18,925 + 3,409` and `18,925 + 14,571 + 2,892 + 1,134 = 37,522`);
`bitRowsOk`, `extraBits`, `subsetsOk` and `unitOk` all `true`. On the pinned KS key the
four tests are `true` with nothing to test. On three altered copies of the JS2 key bundle
(`--unpinned`), each test that should fail returns `false` and the others stay `true`: the
left operand of bit product 0 replaced by its right operand gives `subsetsOk = false`;
entry 0 of the low side of selection row 0 replaced by entry 1 gives `unitOk = false`; the
output of bit product 0 replaced by slot 0, of width 255, gives `extraBits = false` and
`subsetsOk = false`. These runs are not a proof. An audit script that is not in the
repository measured the three conditions on the capture another way (all
`487 * 19 = 9,253` entries at a mask with more than one bit are outputs of a bit product of
the right two entries, each alone in its equation; entry 0 is always slot 60,940, which
equation 9,179 fixes to one); that was an informal check and is not part of the evidence.

**The conclusion of the open proposition, evaluated on a run.**
`Relation.rowValue` ([RelationGateEval](../../Spec/Keygen/RelationGateEval.lean)) computes a
factor of a row of `gateGroups` on slot values, as an integer, with the linear forms.
LIBRARY: its cast to a ring in which the modulus is zero is the factor `rowVal` of the model
(`rowValue_cast`), and for a record with `WF` and `bitRowsOk` it is the entry of
`Gate.table` of `gateOfExtra` on the slot integers of a grid
(`table_gateOfExtra_rowValue`). `Relation.tableDiff` compares it, modulo the field, with
every entry of the tables that `PallasRun.readGates` and `PallasRun.readExtra` build on the
same grid: the number of groups, the degree and the number of rows of each group, and each
factor. The loop of `tableDiff` has no theorem. `hinoki-check tables` runs it on a run of a
capture at two choices of weights that the checker fixes: the equality weights of a fixed
point with its first coordinate as the mix (the form of `gateExtra`), and weights and a mix
of no such form. The weights are not those of the transcript of the run.

MEASURED by `hinoki-check tables` (leap-built checker):

| Key bundle | Field check of the specification | Tests of the record | Tables | Exit |
| --- | --- | --- | --- | --- |
| JS2, pinned | accepts | all four `true` | 199,123 factors agree, at both choices | 0 |
| KS, pinned | accepts | all four `true` | 4,016 factors agree, at both choices | 0 |
| JS2 altered (`--unpinned`): entry 3 of the low side of every selection row replaced by entry 1 | rejects (equation 18,450) | `subsetsOk = false` | differ at group 4, row 512, factor 0 | 1 |
| JS2 altered: output of bit product 0 replaced by slot 0, of width 255 | rejects (equation 9,180) | `extraBits = false`, `subsetsOk = false` | none: `readExtra` rejects a slot above 1 | 1 |
| JS2 altered: left operand of bit product 0 replaced by its right operand | accepts | `subsetsOk = false` | 199,123 factors agree | 0 |
| JS2 altered: entry 0 of the low side of selection row 0 replaced by entry 1 | accepts | `unitOk = false` | 199,123 factors agree | 0 |

`199,123 = 2 * 22,334 + 3 * 14,571 + 4 * 2,892 + 5 * 1,134 + 3 * 31,168`. What the rows say:

* On the two pinned runs the tables of the prover of the specification are the tables of
  the gate. This is the conclusion of `ExtraTablesFromSpec` on one grid per key and two
  choices of weights. It is not a proof of it. (For the record of the pinned key switch
  key, which the checker finds plain, the conclusion is now a theorem for every grid on
  which the two readers return and all weights, §9; for the join-split record it is not.)
* The first altered key is one where `subsetsOk` fails and the two sets of tables differ:
  an entry at a mask of two bits is no longer the product of its bits, the linear forms read
  it, and the prover's tables do not. The field check rejects that run, so it is not a
  counterexample to the proposition without its premises; it shows that the comparison
  sees a difference of this kind.
* The last two altered keys fail a test of the record and the tables still agree on this
  run: on this grid the replaced slot has the value of the one it replaces. The tests are
  about every grid; the comparison is about one.
* What the comparison cannot see. It is between the tables of the prover of the
  specification and the tables of the gate of the model; the tables of the Rust prover are
  not an input. And both sides read the selection table from the same bytes, so the
  comparison tests how the rows are built from the slots, not the contents of the table.
  The auditor of this checkpoint altered one entry of the selection table of the JS2 key
  (MEASURED by the auditor with the lake-built checker, not rerun here): the field check
  rejects the run (equation 19,405), all four record tests are true, and the 199,123
  factors still agree. Only the field check constrains the contents of the table.

`circuit_holds`, the binary side, needs no change: `hcirc` at JS2 follows from
`BinaryHolds` (`joinSplit2_hcirc_of_binaryHolds`), which follows from `Spec.Satisfies`
(`binaryHolds_of_satisfies`).

### The JS2 bounds from `Spec.Satisfies`

[ComposedSatisfiesJs2](../../TraceRefinement/Internal/ComposedSatisfiesJs2.lean), LIBRARY:

* `joinSplit2_rust_publication_finite_security_of_satisfies`: the bound
  `101 / 10 ^ 6 + 1 / 2 ^ 149 + 1 / 2 ^ 149` of
  `joinSplit2_rust_publication_finite_security_of_relation`;
* `joinSplit2_rust_publication_exact_finite_security_of_satisfies`: the same bound against
  the exact check (`joinSplit2_rust_publication_exact_finite_security_of_facts`).

Both are stated with `Satisfies x w := Spec.Satisfies .js2 s e (inst x) (inputs w) (grid w)
(values w)` (`js2Satisfies`), `data := gridBits (grid w)` (`gridData`), and the gate
`fun cx e => gateExtra R (js2Public R inst cx.stmt) e`, where `js2Public` is the public
cells of `inst x`. The record `JoinSplit2RelationFacts` is derived in
`js2RelationFacts_of_checkRelation`. JS2 has no bound of the `exact_lanePads` kind that KS
has; the variant conditional on `ExactCoverageRare` is not restated.

**The full list of hypotheses** of each of the two:

1. `hR : Spec.checkRelation .js2 s e = .ok R`;
2. `hw : Spec.Satisfies .js2 s e (inst x) (inputs w) (grid w) (values w)`;
3. the query budgets of the observer: `pre.QueryBound q₁`, `(post o aux).QueryBound q₃`,
   `q₁ j ≤ 2 ^ 64`, `q₃ j ≤ 2 ^ 64`;
4. `Matches` for the byte prover against the attempt (of the exact check in the second).

There is no `hplain`, no hypothesis on the bit products and the selection, and no hypothesis
about the equations, the gates or the bindings. The parameters that stay free are
`gateWeight`, `bindWeight`, the paths, the serializers, the header functions, `slackBits`,
`fq2`, `g`, and the maps `inst`, `inputs`, `grid`, `values`.

**The gate is the gate the model prover computes with.** In the `_of_relation` and
`_of_facts` theorems the gate is a free parameter with the hypothesis `hrel`. It is passed
to the attempt, and the model reads it in three places
([PallasBridge](../PallasBridge.lean), [PallasRows](../PallasRows.lean)): the clear messages
of the model prover are `clearOf (gate cx)`, whose linear message is `Gate.linear`, whose
round messages are the round polynomials of the tables `Gate.table` bound at the point so
far, and whose terminal factors are the tables at the point; the public replay `gfold`
takes `Gate.constant` for the first claim and the coefficients for the final weights
`GState.words`; and the point `e` is the record of the header row of the log. So with
`gateExtra` the model prover of the two bounds is a prover with the linear-form tables,
which use every entry of a side of a selection row. The Rust prover builds these tables from
fewer slots. That they are the same tables is the open proposition above; in the bounds it
is part of `Matches`.

**What separates the two bounds from a statement about the pinned key and the Rust
prover.** The three items of the KS bounds:

1. `hR` is about sections `s` and an expansion `e` that are parameters (§7, W10).
2. The maps `inst`, `inputs`, `grid`, `values` are parameters.
3. `Matches`, proved for no byte prover, and false for one that follows the Rust as the
   transcript of the model stands (item 3 of the KS list above).

And at JS2 also:

4. *The order of the rows of the gate* (`Relation.gateGroups`: the products of the first
   run, one row for each run of bit products, the other runs, then 64 rows for each
   selection row) is by reading the specification and the Rust. The gate sum does not depend
   on it; `Matches` does. `tableDiff` compares the tables in this order with those of the
   prover of the specification, on a run.
5. *The tables for the bit products and the selection.* Two steps, neither proved. That
   the tables of the prover of the specification are those of `gateExtra`:
   `ExtraTablesFromSpec`, open; its conclusion was evaluated on one run per key
   (`hinoki-check tables`). That the Rust prover builds the tables of the specification:
   by reading; the test does not look at the tables of the Rust prover.
6. *The counts and the constants* are those of the transcript of the model at the JS2
   profile: 716 samples in its step list, 15 rounds of the gate, the groups
   `[2, 3, 4, 5, 3]`. They are not the counts of the transcript of the Rust prover at the
   pinned key, which `hinoki-check layout` measures on a capture.

What `parse` leaves unconstrained (drops and weakenings, the `index` of each gate and the
`slot` of each product) applies to the JS2 bounds as to the KS bounds; it is the next
paragraph.

**Trusted now, at KS and JS2:** `Spec.Satisfies` as the meaning of a satisfying witness. `parse` is
trusted less than before, in one direction: every grid that the specification accepts
satisfies the equations, the gates and the bindings that `parse` stores, at the addresses it
stores (`evalField_of_checkField`, `evalBinary_of_evaluate`), and the bit products and the
selection rows that it stores (`evalFieldExtra_of_checkField`). A reading by `parse` that
stores something the specification does not enforce would make this unprovable. One that
drops or weakens something would not be caught: the theorems are implications, and for
example a binding stored one bit too narrow still holds on every accepted grid.

`parse` is still trusted for everything these theorems do not constrain:

* that nothing was dropped or weakened (above);
* the `index` of each gate and the `slot` of each product, which `readGates` computes from
  the alignment blocks. The proof discards both (`gateCore`), and `readGates_run` holds
  whatever the blocks are. But `RelationModel.circuit`, which is in the headline statement,
  is numbered by them. A wrong reading of the alignment that still passes `wf` would leave
  the bounds true of a circuit in another order, and no theorem here would show it;
* `stop` of each gate, the header and the region bounds of the record;
* the word additions and the binary inputs.

Evidence against drops, none of it a theorem. The number of gates is proved equal to the
count of the expansion (`readGates_run`); the number of bindings is tied by no theorem. The
gate and product counts of the record agree with counts measured from the Rust: 132,733 gates
and 92,947 products at KS ([key-profiles](key-profiles.md), the `gateLog` and `productLog`
rows), 1,459,810 and 1,322,120 at JS2 ([key-profiles-tz](key-profiles-tz.md)). The auditor
of this checkpoint also walked the sections of the captures with a separate script that
ignores the stored counts, and found the same numbers and 560 bindings at KS, 2,370 at JS2.
No tracked independent source exists for the number of bindings.

That the grid and the instance which the Rust prover builds satisfy `Spec.Satisfies` is
checked on captures only (`hinoki-check bundle`, `hinoki-check holds`); no theorem states it.

## 7. The record and the key check (W10): compared and tested, not proved

### What ties `checkRelation c s e = .ok R` to the key today

The composed theorems have `hR : Spec.checkRelation c s e = .ok R` for sections `s` and an
expansion `e` that are parameters. They do not mention `Preprocesses`, a key image or the pin
of the profile. The chain from the pinned digest to the record `R` has five links.

| Link | What it says | Status |
| --- | --- | --- |
| 1. pin → sections | `DerivesKeyImage c s k`: `Admissible (profile c) s` (a header test), `k = derive (profile c) s` and `k.digest = (profile c).pin`. `derive` hashes `s.fields`, `s.binary`, `s.placement` and `s.optional` (`relationDigest`). So sections with this property are fixed by the pin up to a collision of the key hash | executable check (`checkImage`, part of `checkKey`); the collision bound is not a theorem |
| 2. sections → expansion | `measure c s e = .ok (expectedDimensions c)`. On its way `measure` compares the expansion with digests inside the sections: the address blocks with the placement (`SeparatedBindings.read`), the derived wires, the input slots, the gates, the counts and the additions with the binary section (`Binary.metadata`, and `checkBlocks` at JS2) | executable check (`checkDimensions`, part of `checkKey`) |
| 1 and 2 together | `checkKey t = .ok () ↔ Preprocesses t.circuit t.sections t.expansion t.key` | THEOREM (`Internal.key_iff`) |
| 3. `Preprocesses` → `checkRelation` returns a record | `Spec.RelationOfKey c`: `Preprocesses c s e k → ∃ R, checkRelation c s e = .ok R` | OPEN. Stated in Lean ([RelationKey](../../Spec/Keygen/RelationKey.lean)), compared test by test by reading and tested on bundles (below). As first planned, from `measure` alone, it is false; and `fieldOk` was weakened for it (below) |
| 4. the record → what the specification enforces | what `Satisfies` accepts satisfies what `parse` stores of the equations, the bit products, the selections, the gates, the addresses and the bindings | THEOREM, one direction (§6): `evalField_of_checkField` and `evalFieldExtra_of_checkField` for the equations, the second with the bit products and the selections, and `evalBinary_of_evaluate` for the gates, the addresses and the bindings |
| 5. the record → the numbering of the model | the `index` of each gate and the `slot` of each product, which `readGates` computes from the alignment blocks of `s.binary`, are the positions that the prover of the specification gives the gate and the product in the binary sumcheck | MISSING, and not part of link 3: `measure` returns only dimensions. It is a statement about `parse` and the readers of the prover (`Spec.Prover.BinarySumcheck`), or about `Matches` |

What the checker does with these links. `hinoki-check key` and `bundle` run `checkKey`, so
they establish links 1 and 2 for the files they read. `hinoki-check relation`, `holds` and
`tables` run `checkKey` first and reject a bundle that is not the pinned key; the flag
`--unpinned` skips that, and the output then says so. So an accepted
`hinoki-check relation --key DIR` means: `Preprocesses` holds for the sections and the
expansion in `DIR` (by `key_iff`, up to the correctness of the compiled checker), and
`checkRelation` returned a record for the same sections and expansion. It is still two
executable facts about one bundle, with no theorem between them.

### `parse` and `wf` against the key check, test by test (READ)

The first plan stated link 3 as `measure c s e = .ok d → ∃ R, parse s e = .ok R ∧ R.WF
(profile c) d` (`parse_of_measure`). To see whether that is true, every place where `parse`
can fail and every conjunct of `Relation.wf` was compared with what `measure` and
`Admissible` enforce. The comparison is by reading the definitions: it is not a theorem, and
a row marked "implied" is a claim that a proof would have to make good. Three rows are not
implied as first stated. For those the tables say what the Rust does, in the last cell of
the row (`crates/hinoki` at `2b8f971e4`, by reading; the Rust has no reader of a key from
its sections, so no altered key can be given to it, and nothing was run).

`parse`, in the order of its steps:

| Test of `parse` | Enforced in the key check by | Implied? |
| --- | --- | --- |
| P1. field section: eight header numbers, the first label | `PallasRun.readGates` reads the same numbers and label from the same cursor | yes |
| P2. `available (nSlots * 8)`, a bit and a width for each slot | `FieldRelation.readSlots`: the same `available` and reads | yes |
| P3. the second label, the count and the canonical coefficients (`field`) | the same steps of `readGates` | yes |
| P4. `available (8 * nEqs)` | not tested as such; `readGates` reads a constant index and a count, 8 bytes, for each of the `nEqs` equations | yes; needs a count of the bytes a run has read |
| P5. each equation: a constant index and a list of terms (`readTerms`) | `checked coeff`, `FieldRelation.linear`: the same layout, and the indices bounded | yes |
| P6. `available (12 * nProducts)`; each product: equation, degree, `available (4 * degree + 4)`, the factors, a coefficient index | `readGates` reads the same without the two `available`; each product has at least 12 bytes and each factor at least 4 | yes; byte count |
| P7. `available (12 * nPublic)`; each public cell 8 + 4 bytes | the same reads | yes; byte count |
| P8. the field section is consumed | `exact "fields"`, same cursor | yes |
| P9. bit products: label, count, `available (count * 20)`, 8 + 4 + 4 + 4 bytes each | `PallasRun.readExtra`: the same | yes |
| P10. selections: label, count, `available (count * (8 + 65536))` | not tested; each selection reads 8 bytes and 2,048 field elements | yes; byte count |
| P11. each selection: `available (65536 + nRows * 40)`, 2,048 canonical elements, each row an equation and three sides (`readSide`: tag 0, or tag 1 and a slot) | the same `available`, 64 × (16 + 16) `field`, `subsetBits` with the same tags | yes |
| P12. the optional section is consumed | `exact "optional"` | yes |
| P13. placement: label, four numbers, `SeparatedBindings.segments n` | `SeparatedBindings.read`: the same calls | yes |
| P14. `blocks.size == 16 * count` | `read`, "invalid address block count" | yes |
| P15. the digests of the address blocks are skipped by a length formula | `read` compares and skips `chunked blocks`; the lengths are equal (`size_chunked`, LIBRARY) | yes |
| P16. each block: no mask bit beyond its length, its two bases continue | `SeparatedBindings.unpack`: the same three tests | yes |
| P17. a segment destination is inside the packed wires | `segments` bounds every destination below `n` in both branches, and the packed wires have `n` entries | yes; two lemmas not in Lean |
| P18. bindings: count, `available (33 * count)`, start, width, tag, then a cell or a canonical constant | `read`: the same | yes |
| P19. the placement section is consumed | `exact "placement"` | yes |
| P20. `e.counts.size == 48` | the first test of `measure` | yes |
| P21. `n == address.size`, with `n` the first count | `Binary.metadata`: `n == grid.size` for the `n` of the binary section, and `e.counts == numbers [n, …]`; the grid is what `read` returned, one byte a wire | yes; needs the size of what `read` returns and `readLE` of `numbers` |
| P22. `e.slots.size == 4 * ni` | `measure`: `ni * 4 == e.slots.size` | yes |
| P23. alignment at KS: the binary section starts with the flat label | `metadata` at offset 0: `label "bitz-binary-circuit-v8"` | yes |
| P24. alignment at JS2: the interleaved label, a count `n > 0`, `48 * n` bytes | `BlockExpansion.check`: the label, `readN 8`, `available (48 * nb)`. It does NOT test `nb > 0`: with no block it asks for empty `e.gates` and `e.derived`, and `measure` then returns `gateLog = 0` | at the expected dimensions yes (`gateLog = 21` forces a gate). NOT for arbitrary dimensions `d`. The Rust never writes this label with a count of 0: `align` returns before a layout is set when no run of blocks formed, a run has at least 8 blocks, and the label and the count (the number of blocks) are written only when a layout is set (`circuit/binary_circuit/projection/aligned.rs:138`, `:144-146`, `:184`, `:197-199`). So here too the Rust and the key check do not differ on a key the Rust makes |
| P25. derived wires: `available nd`, `nd` forms (`readForm`) | `Binary.derivations`, `Binary.form`: the same layout, and the wires bounded | yes |
| P26. gates: `available (7 * ng)`; each gate an output, a varint, a form, a tag, and two forms after tag 1 | `Binary.gates`: the same | yes |
| P27. alignment origins at KS (one identity block) | hold for the identity block | yes |
| P28. alignment origins at JS2: for each block `a.gate == gate`, `a.product == prod`, `gate ≤ stop ≤ ng` | `BlockExpansion.check`: `a.gate == pos.gates`, `a.product == pos.products`, where `pos` counts the gate and product records that `expand` verified byte for byte in `e.gates`, and `pos.gateByte == gates.size` | yes; needs that the records `expand` verifies are the records `Binary.gates` reads (4 bytes, a canonical LEB128 number against `varint`, a form, a tag), so the two counts agree |
| P29. `a.lane < a.width` (JS2) | `checkAlignment`: every block is counted (`seen == lanes.size`), and a counted block is lane 0 of width 1 or one of the lanes `0 … w - 1` of a group of width `w` | yes; needs a counting argument over its loops |
| P30. at the end `gate == ng` and `prod == np` | `Binary.gates` reads `ng` gates and tests `seen == products` | yes |
| P31. the derived and the gate streams are consumed | `exact "derived"`, `exact "gates"` | yes |
| P32. additions until the end of the section: five numbers, `available len`, tags below 4 | `Binary.additions`: exactly `na` of them to the end, the same layout. Each has at least 40 bytes, so the loop bound `size / 40 + 1` of `readAdditions` suffices | yes |

`Relation.wf`, conjunct by conjunct:

| Test of `wf` | Enforced in the key check by | Implied? | The Rust |
| --- | --- | --- | --- |
| F1. `bits == p.fieldBits` | the first test of `measure` | yes | |
| F2. `rows == 2 ^ p.rowLog` | NOT by `measure`, which reads `rows` and tests only `0 < rows` (`readGates`). `Admissible` has it | by `Preprocesses` yes, by `measure` alone NO (bundle `rows-plus-1` below) | The header number is the row count of the Halo 2 circuit (`relation.rows`, `circuit/relation/mod.rs:1315`, written at `proof/keygen.rs:482`); the opening row log is a separate parameter (`keygen.rs:46-49`, `122-125`). The Rust does not ask that they agree. Both pinned profiles have them equal, and `Admissible` and `fieldOk` ask for that alike, so nothing to report |
| F3a. each slot: `width ≤ 255`, `bit + width ≤ bits` | `FieldRelation.readSlots` | yes | |
| F3b. each slot of positive width: `bit + width ≤ columns * 2 ^ rowLog` | `Intervals.placement`: `cover 0 ranges` returns `live ≥ bit + width`, and `(live + rows - 1) / rows == p.columns` | yes; needs that `Array.qsort` returns a permutation of its input, for which core, Batteries and Mathlib have no lemma at this toolchain | |
| F3c. REMOVED FROM `fieldOk`: the same for a slot of width zero, `bit ≤ columns * 2 ^ rowLog` | NOT enforced: `cover` skips empty ranges, and `readSlots` asks `bit ≤ bits` only | was NO (bundle `empty-slot-at-grid-end` below) | The Rust does not care where an empty slot is: `place_slots` leaves it where it was (`circuit/relation/separated_binary.rs:661-663`), and reading or writing it touches no bit (`Slot::words`, `circuit/relation/mod.rs:458-464`). So sections with such a slot pass `Admissible` and `measure`, and were rejected by `wf`. No key with such a slot is known: by reading, none that the Rust compiles passes the key check. See "The test of empty slots, weakened" below |
| F4. canonical coefficients | `field` (in `parse` itself) | yes | |
| F5. equations: constant and term indices in range | `checked`, `linear` | yes | |
| F6. products: `eq < nEq`, degree 2 to 5, indices in range | `readGates`, "unsupported product index or degree", `checked`, `linear` | yes | |
| F7. public cells: `eq < nEq`, `advice ≤ cell < advice + columns * rows` | `readGates`, "public contribution out of range" | yes | |
| F8. bit products: `eq < nEq`, three slots in range | `PallasRun.readExtra`: `checked weights` with `nEq` weights, `checked bat.slots` | yes | |
| F9. selections: 2,048 canonical entries; each row an even `eq` with `eq + 1 < nEq`, sides of 8, 8 and 16 entries, slots in range | `field`; "selection equation pair"; `subsetBits` | yes | |
| B1. `projection ≤ wordBase ≤ arithmetic ≤ endBit` | `unpack`, "overlapping binary placement regions" | yes | |
| B2. `endBit == bits` | the last test of `Intervals.placement` | yes | |
| B3. every address below `bits` | the two overflow tests of `unpack` | yes | |
| B4. every input a wire | `metadata`: `slot < n` | yes | |
| B5. derived forms name existing wires and earlier derived wires | `Binary.form` with the limit `i` | yes | |
| B6. gates: output a wire, `stop ≤ derived.size`, forms in range | `Binary.gates`, "gate range", `form` at `stop` | yes | |
| B7. `index < gates.size` and the indices distinct; `slot < np` and the slots distinct | KS: the index is the position and the slot the count of products so far. JS2: `checkAlignment` (groups placed one after another from 0, every lane of a group present, one shape in a group) | KS yes. JS2 yes; needs the counting argument of P29 and that the gate and product counts of a block depend on its shape only | |
| B8. bindings: width 1 to 255, `start + width ≤ n`, the cell empty or inside `[projection, wordBase)`, the constant canonical | `read`: the same tests, made whether or not values are evaluated | yes | |
| B9. additions: width 32 or 64, output range, `before ≤ gates.size`, length a positive multiple of the width, wires in range | `Binary.additions`, "layout" and "input" | yes | |
| D1 to D4. `eqLog`, `gateLog`, `productLog`, `columnBits` | `ceilLg` of the same header number, of `ng`, of `np` (with `seen == products`), and the limb count over the same slot widths | yes | |
| D5. `groups`, `rounds`, `degree` from `Relation.groupRows` | the groups of the batch of `readGates` and `readExtra` | yes; needs that `groupRows` lists the degrees and the row counts of that batch, which is not in Lean (`gateShape_eq` relates `groupRows` to `gateGroups`, not to the batch) | |

And one test that is not in `checkRelation` but is a hypothesis of the KS bounds:

| Test | Enforced in the key check by | Implied? | The Rust |
| --- | --- | --- | --- |
| `R.plain` at KS: no bit product and no selection | NOT enforced. The measured groups `[2]` exclude a selection with a row, but a run of bit products adds rows to the first group, and 11 rounds hold up to 2,048 rows against the 2,008 of the key | NO (bundle `one-bit-product` below). It follows from `s.optional.size = 0` (`plain_of_optional_empty`, LIBRARY) | The Rust writes the two optional parts when the relation has them (`proof/keygen.rs:453`, `463`) and asks nothing of them per profile. A key switch key with a bit product is another key, accepted alike by the Rust, by `measure` and by `checkRelation`; only its digest differs. Nothing to report |

So, as read:

* With `measure` alone the statement is false (F2): `rows` is tested by `Admissible`. The
  hypothesis has to be `Preprocesses`, which is what the key check gives anyway.
* With arbitrary dimensions `d` the statement is false at JS2 (P24). At the expected
  dimensions it is not.
* One test that `wf` had was implied by nothing in the key check (F3c). It was removed from
  `wf`; with it there, the statement needed a side condition on the sections.
* No row says "the Rust rejects and the key check accepts": nothing here is a gap in the key
  specification of the base PR.

### The test of empty slots, weakened

`Relation.fieldOk` asked of every slot that it ends inside the arithmetic columns,
`bit + width ≤ columns * 2 ^ rowLog`. It now asks that of the slots of positive width only.
This is a change of a definition after it was pushed, and of one statement:

* the body of `Spec.Relation.fieldOk`: the clause is `width == 0 || bit + width ≤ columns *
  2 ^ rowLog`. The other two clauses on a slot, `width ≤ 255` and `bit + width ≤ bits`, are
  as before. `Relation.wf`, `Relation.WF` and `checkRelation` call `fieldOk`, so they accept
  more records than before;
* the statement of `RelationModel.slot_bounds`: the column bound is under `0 < s.width`.

No other statement changed as a term (compared mechanically for every declaration of the
library, before and after). Every theorem with `WF` or `checkRelation … = .ok R` among its
hypotheses now holds of more records.

Why it is sound for the model. The bound was used in one place, `limbs_address`, for the
limbs of a slot (through `slot_bounds`), and a slot of width zero has no limb (`mem_limbs`:
limb `k` exists when `20 * k < width`). Its value is zero wherever it starts. No evaluator
and no gate reads the position of a slot apart from its bits.

Why it was changed. With the old clause, sections that pass `Admissible` and `measure` were
rejected by `checkRelation`, so `RelationOfKey` needed a side condition on the sections;
with the new clause it can be proved, if at all, without one. That is the reason. It is not
that a key was rejected: no key with such a slot is known (next paragraph), and neither
pinned key has a slot of width zero at all (MEASURED: 8,852 slots at KS and 82,191 at JS2,
none empty), so the two captures are accepted as before. The clause enforced nothing that
the system enforces: the Rust does not constrain the position of such a slot, and the key
check does not either (F3c above).

Can a key that the Rust compiles have an empty slot beyond the arithmetic columns? By
reading, not one that passes the key check. The compiler makes an empty slot in two places.
On the field side (`Compiler::read` of a public cell of declared width 0, and `assign` with
no bits, `circuit/relation/mod.rs:2105-2110`, `2627-2630`) the slot is put at the current
end of the field bits, which is at most the start of the binary slots; `place_slots` does
not move it, and after the move that number is at most the end of the arithmetic columns
(`separated_binary.rs:586-596`: the field bits come first). And for a binding of width 0
(`mod.rs:1894-1898`) the slot is a view into the binary slots, which can lie beyond the
columns; but the key check rejects a binding of width 0 (`SeparatedBindings.read`, "invalid
interval for binding").

Before the change the statement below carried a side condition, a test
`emptySlotsInColumns` of the field section, and the bundles with an empty slot beyond the
columns (two at each circuit) were rejected by `checkRelation` at the expected dimensions.
They are accepted now (runs below), and the test is gone.

What the record test lost. A slot that is emptied and moved to the end of the grid was
rejected by the old clause and is accepted now (six bundles below), while the key check
rejects it: the cover of the columns then has a gap. `wf` never tested the cover (F3b); the
old clause caught these bundles by the position of the empty slot only. So `checkRelation`
alone is further from the key check than it was, in the direction that the statement does
not concern.

### The statement, in Lean and open

```lean
def RelationOfKey (c : Circuit) : Prop :=
  ∀ (s : Sections) (e : Expansion) (k : KeyImage),
    Preprocesses c s e k → ∃ R, checkRelation c s e = .ok R
```

([RelationKey](../../Spec/Keygen/RelationKey.lean); OPEN, used by nothing.) With it the
hypothesis `hR` of the bounds of §5 and §6 would follow from `Preprocesses c s e k`, which
names the pinned digest and which the checker establishes for a capture. At KS the bounds
also assume `R.plain`, which would follow from a test of the sections,
`s.optional.size = 0` (`plain_of_optional_empty`, [RelationKey](../RelationKey.lean),
LIBRARY; `checkRelation_plain_of_key` in the same file puts the two together, with
`RelationOfKey .ks` as a hypothesis, so it establishes nothing while that is open). The
bounds themselves are not restated in that form: their hypothesis would be an open
proposition. So the relation reader asks, as read, nothing beyond the key check, and the KS
bounds ask one thing more, the empty optional section (a property of the pinned key).

The digest half of `Preprocesses` cannot be used by a proof of `RelationOfKey`: nothing is
proved about a hash value. A proof has `Admissible` and `measure` to work with, and it has
to work for all sections that pass them. That is why a test of `wf` that fails on some
altered sections matters even though those sections do not have the pinned digest: the
statement is not false of them (they do not satisfy `Preprocesses`), but no proof of it
could exist that does not invert the hash.

### The statement tested on bundles (MEASURED)

`hinoki-check tie --key DIR` evaluates on one bundle, separately: the digest part of the key
check, `Admissible`, `measure` against the expected dimensions and `checkRelation`. It
returns 1 when the two hypotheses that a proof can use hold and `checkRelation` rejects,
which would be a counterexample to the statement with `Admissible` and `measure` in place
of `Preprocesses` (a stronger statement than `RelationOfKey`). Runs of the leap-built
checker, by hand; the script of the recorder does not call this mode.

| Bundles | `Admissible` | `measure` | `checkRelation` |
| --- | --- | --- | --- |
| KS pinned | true | the expected dimensions | accepts; optional section of 0 bytes, plain |
| JS2 pinned | true | the expected dimensions | accepts; 9,253 bit products, 1 selection |
| `rows-plus-1` (KS, JS2) | false | the expected dimensions | rejects (field side) |
| `empty-slot-at-grid-end`, `empty-slot-after-columns` (KS, JS2) | true | the expected dimensions | accepts (rejected before `fieldOk` was weakened) |
| `empty-slot-at-columns-end`, `empty-slot-at-zero` (KS, JS2) | true | the expected dimensions | accepts |
| `one-bit-product` (KS) | true | the expected dimensions | accepts; 1 bit product, not plain |
| `empty-selection-list` (KS) | true | the expected dimensions | accepts; optional section of 40 bytes, plain |
| `advice-plus-1` (KS, JS2) | true | rejects | rejects |
| `slot-I-width-zero-moved` for the first two slots and the last (KS, JS2) | true | rejects (placement classes: a gap in the cover, or a boundary) | accepts (rejected before `fieldOk` was weakened) |
| bounds, value in range: 9 at KS, 12 at JS2 | true | the expected dimensions | accepts |
| bounds, value out of range: 9 at KS, 13 at JS2 | true | rejects | rejects |
| alignment blocks (JS2): 8 of 9 | true | rejects | rejects |
| alignment blocks (JS2): `block-0-productBase` plus one | true | rejects | accepts (block 0 has no product, so `parse` does not use the number) |
| one byte changed, KS: 136 bundles | true | 15 the expected dimensions, 121 rejects | the 15 accepted; of the 121, 38 accepted and 83 rejected |
| one byte changed, JS2: 21 bundles | true | 4 the expected dimensions, 17 rejects | the 4 accepted; of the 17, 8 accepted and 9 rejected |

In all, 2 pinned bundles and 229 altered ones (165 from KS, 64 from JS2), all run again
after `fieldOk` was weakened. In none of them do the header test and the expected dimensions
hold while `checkRelation` rejects (the mode returned 0 on each). `checkRelation` rejected
sections with the expected dimensions in one kind only, `rows-plus-1` (F2), where the header
test fails. Ten verdicts differ from the runs before the change (compared bundle by bundle;
no verdict of the header test or of `measure` differs), all of `checkRelation` and all from
rejected to accepted: the four bundles with an empty slot beyond the columns, where
`measure` returns the expected dimensions, and the six `slot-I-width-zero-moved`, where
`measure` rejects. That `measure` rejects and `checkRelation` accepts (53 bundles, 47 before
the change) is the missing converse: `parse` does not compare the digests of the expansion
with the binary section, it skips numbers it has no use for, and `wf` does not test that the
slots cover the columns (F3b), which is what a slot emptied and moved breaks.

What these runs are and are not. The one-byte changes are a weak test: most of them break a
digest or a count, and `measure` rejects before the tests in question are reached. The
bounds and the block changes aim at tests of `wf` one at a time, one instance each. No run
exercises P24 (no alignment block), which needs other dimensions, or D5. The runs support
the table; they do not prove a row of it.

The altered bundles are under the scratchpad and are not tracked. Each is the pinned bundle
with one file of `compile/` changed, as follows; every offset is a byte offset in that file.

* `rows-plus-1`: the number at byte 8 of `fields` (the rows) plus one.
* `advice-plus-1`: the number at byte 16 of `fields` plus one.
* `empty-slot-…`: the number at byte 24 of `fields` (the slot count) plus one, and eight
  bytes inserted after the last slot, at byte `99 + 8 * nSlots` (99 is 64 bytes of header
  and the 35 bytes of the first label): a bit as a 4-byte number, then the width 0. The bit
  is the number of grid bits (`at-grid-end`), the end of the arithmetic columns plus one
  (`after-columns`), that end (`at-columns-end`), or 0 (`at-zero`). The end of the columns
  is `16 * 2 ^ 14` at KS and `37 * 2 ^ 16` at JS2.
* `slot-I-width-zero-moved`: the eight bytes of slot `I`, at `99 + 8 * I`, replaced by the
  number of grid bits and the width 0.
* `one-bit-product` (KS): the empty `optional` replaced by the 30 bytes of the label
  `batched Pallas bit products v1`, the count 1 in 8 bytes, and 20 zero bytes (equation 0,
  output, left and right slot 0).
* `empty-selection-list` (KS): `optional` replaced by the label
  `shared Pallas point selection v2` and the count 0 in 8 bytes.
* `FILE-byte-N-to-V`: byte `N` of `compile/FILE` set to `V`. The offsets were drawn by
  Python's `random.Random` with seed 1 (KS) and 2 (JS2); half of them flip the low bit of
  the byte and half set a random value, and for `fields` one in three is drawn inside the
  header and the slot table.
* Bounds (`…-last` and `…-first` are the last and the first value in range, `…-past` and
  `…-before` the first value out of it; one number of the section replaced in place). In
  `fields`: the constant index, the slot and the coefficient index of the first term of
  equation 0; the equation and the coefficient index of product 0; the equation (8 bytes)
  and the cell of public cell 0, against the advice count and the advice count plus
  `columns * rows`. In `optional` (JS2): the equation and the output slot of bit product 0;
  the equation of row 0 of selection 0, at the last even value in range, that plus 2, and an
  odd value. In `placement`: the start of binding 0, at the wire count less its width and
  one more, with the copy of that start in the last `32 * count` bytes of `binary` changed
  to the same value.
* `block-I-FIELD-to-V` (JS2): one of the six 8-byte numbers of alignment block `I` of
  `binary` (gate, product, gateBase, productBase, width, lane, at byte `41 + 48 * I`) set to
  `V`: the two bases of block 0 plus one, its width 2, the gate and the product origin of
  block 1 plus one, the lane of the first block of a group of 64 set to 1 and to 64, its
  width 65, and the gate base of the last block less one.

### What a proof of `RelationOfKey` needs

It is more than one checkpoint. The theorems of §6 relate two readers that both returned;
here one reader has to be shown to return because the other did, for each of the seven
sections, and then each conjunct of `wf` has to be read off the run of the evaluating
reader. The readers that `measure` runs are also not those of §6 (`PallasRun.readGates` and
`readExtra` in place of `FieldRelation.readFields` and `readExtra`, and the binary readers
with values not evaluated). The pieces, with what exists:

| Piece | Rows above | Exists | To do |
| --- | --- | --- | --- |
| a cursor never passes the end; bytes read by a loop | P4, P6, P7, P10 | `available_ok`, `readN_room` | a byte-count invariant for `linear`, a product, a selection |
| field section: `readGates` returns ⇒ `Relation.readFields` returns, with the bounds F3a, F5 to F7 | P1 to P8 | `linear_readTerms` (both returned) | progress for five loops |
| optional section: `readExtra` returns ⇒ `readOptional` returns, with F8, F9 | P9 to P12 | `readSide_pair` (both returned) | progress for two loops |
| placement: `read` returns ⇒ `readPlacement` returns, with B1, B3, B8 | P13 to P19 | `size_chunked`, `segments_contig` | destinations inside the wires (P17); progress for three loops |
| `Intervals.placement` ⇒ B2 and F3b | F3b, B2 | none | `cover` bounds every range; `Array.qsort` permutes |
| counts and inputs | P20 to P22, B4 | `parse_binary` (unfolds `parse`) | `readLE` of `numbers`; size of the output of `read` |
| derived wires, gates at KS, additions | P25 to P27, P30 to P32, B5, B6, B9, B7 at KS | `form_readForm`, `readGates_run`, `gates_run` (both returned) | progress for three loops; the identity numbering |
| gates at JS2: the block expansion | P24, P28, P29, B7 | none | `expand` against `Binary.gates`; the counting argument of `checkAlignment`. The largest piece |
| dimensions | D1 to D5 | `gateShape_eq` | `groupRows` against the batch of `readGates` and `readExtra` |

A key switch statement alone (`RelationOfKey .ks`) needs every piece but the block
expansion.

### The proof was started, and is parked

A proof of `RelationOfKey` was started and set aside. Its declarations are on a branch that
is not in this pull request, so nothing below is in this tree; the "Exists" column above
lists only what is. The reason for stopping: a proof would replace one executable check of
the pinned bundle (`checkRelation`) by another (`Preprocesses`), and neither is evaluated in
the kernel (next subsection), which is little for the size of what is left. For whoever
takes it up, what the part done showed:

* **The pattern.** "The reader of the key check returned, so the storing reader returns" is
  a simulation of one loop by another, with an invariant and a count of the bytes read: the
  cursor of the first reader has moved by a known number of bytes, so the `available` tests
  of the second pass. Two rules for `forIn` (indexed by the count and by the index) and a
  lift to a whole section were enough for every section done.
* **Done** (about 1,200 lines in four files): `measure` opened into its steps; the field
  section (`PallasRun.readGates` returns, so `Relation.readFields` returns, with the index
  bounds that the reads of the prover check); the derived wires; the gate sections for the
  identity numbering; and at key switch the alignment section (both labels, no block) and
  the gates, with the number of a gate equal to its position. So the field section, the
  derived wires and, at key switch, the alignment, the gates and their numbering reduce to
  reads that the key check makes.
* **Left at key switch**, in the order it would be taken: the numbers are distinct and the
  count of products (small); the counts and the inputs (`readLE` of `numbers`); the
  placement (`SeparatedBindings.read` returns, so `readPlacement` returns; destinations
  inside the wires); the optional section (`readExtra`, `readOptional`); the additions (a
  loop with an early exit, which needs a third rule for `forIn`); `Intervals.placement` and
  the column bounds (membership through `Array.qsort`); the dimensions (the count of limbs
  is a fold, the groups are row D5; the largest piece at key switch). Estimated 2,000 to
  2,500 lines, 7 to 10 working sessions of the size of one checkpoint of this note.
* **Left at JS2 beyond that**: the block expansion (`expand` against `Binary.gates`, with
  the counting argument of `checkAlignment`) and the groups of the dimensions with the rows
  of the optional section. Estimated 1,500 to 2,500 more lines, 6 to 10 sessions.

The two estimates are extrapolated from the part done; the part left was read, not written.

### What would then remain between the bounds and the pinned key

Suppose `RelationOfKey` were proved and the two sets of `_of_satisfies` bounds were restated
with `Preprocesses c s e k` and, at KS, `s.optional.size = 0` in place of `hR` and
`hplain`, the record obtained from them. On the
circuit side these would still stand between such a bound and "the pinned key":

* **The hypotheses are executable checks, not kernel facts.** `Preprocesses` contains the
  equation `k.digest = (profile c).pin` for a BLAKE2 digest of megabytes of sections, and
  `measure … = .ok (expectedDimensions c)`. `key_iff` proves that the compiled function
  `checkKey` returns `.ok ()` exactly when `Preprocesses` holds. Nothing evaluates `checkKey`
  in the kernel, so for the pinned bundle `Preprocesses` rests on a run of the compiled
  checker. The test of the optional section at KS is of the same kind. That the sections
  with the pinned digest are unique is up to a collision of the key hash, for which there is
  no bound here.
* **The numbering.** The `index` of each gate and the `slot` of each product (link 5), by
  which `circuit F128 R` of the bounds is numbered, and the order of the rows of the gate
  (`Relation.gateGroups`). `RelationOfKey` says that a record exists and passes `wf`, which
  asks that the numbers are distinct and in range, not that they are the prover's. Only a
  statement about the tables of the prover would constrain them: `ExtraTablesFromSpec` for
  the rows of the field sumcheck (proved for a record with no bit product and no selection,
  §9, and open for a record with such rows, §6), and nothing yet for the binary sumcheck.
* **Nothing dropped or weakened.** The converse of link 4 (§6, "Trusted now").
* **The maps.** `inst`, `inputs`, `grid` and `values`, from a statement and a witness to the
  bytes that `Spec.Satisfies` reads, are parameters. That the Rust prover builds these bytes
  is checked on captures only.
* **`Matches`**, which is false for a prover that follows the Rust as the transcript of the
  model stands (§0).

### The five profiles without a capture

JS5, OrchardRecovery, SaplingRecovery, the Orchard key switch and key switch validity have
circuit records in the bounds of the model and nothing in this note. `Spec.Circuit` has the
two cases `js2` and `ks` (`Spec/Keygen/Preprocess.lean`, a file of the base PR, not changed
here), and the recorder writes bundles for those two only.

What is already stated for any circuit or any record:

* `Spec.parse`, `Relation.wf`, `Relation.dimensions` and the readers: no circuit in them.
  `Spec.checkRelation c` takes the profile and the expected dimensions from `c`.
* The model objects of a record (§3: `limbs`, `circuit`, `gateOf`, `gateOfExtra`) and the
  dimension facts from `WF` (§4), for any profile `p` and dimensions `d`.
* The gate sums: `gateSum_gateOf` and `gateSum_gateOfExtra` (with `bitRowsOk` and
  `PairWeights`), `circuit_holds`, and `gateShape_eq`.
* From the specification: `holds_of_satisfies`, `binaryHolds_of_satisfies`,
  `pallasHoldsExtra_of_parse` and `holdsExtra_of_satisfies` take `Spec.Satisfies c s e` for
  any `c : Spec.Circuit`, and `plain_of_optional_empty` any sections.
* The propositions `ExtraTablesFromSpec c s e R` (proved for a record with no bit product
  and no selection, open otherwise) and `RelationOfKey c` (open).

What a further circuit would need, as a list:

1. In the base PR: a case of `Spec.Circuit` with its `profile` (the numbers, the instance
   shape, the pinned digest), its case of `expansionOffset` (whether its binary section is
   flat or in blocks) and of `expectedDimensions`.
2. From the Rust: a key bundle and a run from the recorder for that circuit, and the pinned
   digest of its key.
3. Runs: `hinoki-check key`, `relation`, `holds`, `tables` and `tie` on them.
4. In the model: the geometry of the profile and its circuit record
   (`…CircuitFacts`, [ReleaseInstances](../ReleaseInstances.lean)); then its
   `…RelationFacts` record and the theorem `…CircuitFacts_of_relation`, which compares
   `expectedDimensions` with the numbers of the geometry (for JS2 and KS these are
   `joinSplit2CircuitFacts_of_relation` and `keySwitchKeyCircuitFacts_of_relation`; their
   proofs are the same steps at other numbers).
5. The composed bound of the profile, then its `_of_relation` and `_of_satisfies` forms as
   in `ComposedRelation.lean`, `ComposedSatisfies.lean` and `ComposedSatisfiesJs2.lean`,
   with `gateExtra` if its relation has an optional section and `gate` with `hplain` if not.

Nothing in 4 and 5 is specific to join-split or key switch beyond the numbers, but none of it
is written for the five profiles, and 1 to 3 do not exist for them.

## 8. What stays a hypothesis today

* `Spec.checkRelation c s e = .ok R`, for the sections of each key. Evaluated by the compiled
  checker on one key bundle per circuit; proved in the kernel for none, and tied to the key
  digest by no theorem (§0). The proposition that would tie it, `Spec.RelationOfKey`, is open
  (§7).
* `R.plain = true` at KS: true of the capture by the same run. It follows from
  `s.optional.size = 0` (`plain_of_optional_empty`), and the key check implies neither (§7).
* `Holds` is no longer one of them at KS: with `hR` and `R.plain` it follows from
  `Spec.Satisfies` (`holds_of_satisfies`, §6). In the `_of_holds` bounds it is still the
  hypothesis `hholds`, for an abstract `Satisfies`, proved for the relation of no key
  (`toy_holds` is about a hand-made relation and one choice of bits); the `_of_satisfies`
  bounds are the ones without it. At JS2, `hcirc` and `hrel` follow from `HoldsExtra` for the
  gate `gateExtra` (`joinSplit2RelationFacts_of_holdsExtra`), and `HoldsExtra` from
  `Spec.Satisfies` (`holdsExtra_of_satisfies`), with `hR` as the only hypothesis on the
  record. The two JS2 `_of_satisfies` bounds (§6) are stated from them; in the JS2
  `_of_relation` and `_of_facts` bounds the record `JoinSplit2RelationFacts` is still a
  hypothesis, for an abstract `Satisfies` and an abstract gate.
* The hypotheses of the JS2 `_of_satisfies` bounds: `Spec.checkRelation .js2 s e = .ok R`,
  `Spec.Satisfies` for the pair, the query budgets and `Matches` (§6 has the list and the six
  things that separate them from a statement about the pinned key and the Rust prover).
* `Matches` itself: proved for no byte prover, and false for one that follows the Rust as
  the transcript of the model stands (§0). §9 says what it can be proved for, and sizes the
  content of the messages at KS.
* At JS2, inside `Matches`: that the tables for the bit products and the selection are
  those of `gateExtra`, with which the model prover of the JS2 bounds computes. For the
  tables of the prover of the specification this is `ExtraTablesFromSpec`, open (§6;
  `hinoki-check tables` finds no difference between these tables and those of the gate on
  the pinned run). That the Rust prover builds the tables of the specification is by
  reading, and the test says nothing of it. And that the Rust prover lists the rows in the
  order of `Relation.gateGroups` is by reading.
* The five other profiles (JS5, OrchardRecovery, SaplingRecovery, the Orchard key switch
  and key switch validity): nothing. Their circuit records stay hypotheses, and no relation
  record is read for them.
* At JS2: the counts of the bounds are those of the transcript of the model, not of the
  transcript of the Rust prover at the pinned key.
* That `data` is the grid of the prover and `pub` its public cells: in the `_of_satisfies`
  bounds they are the bits of `grid w` and the public cells of `inst x`, but `inst`, `inputs`,
  `grid` and `values` are parameters, and `Matches` is where a byte prover meets them.
* `bindWeight`, and everything listed under "What is not proved" in the
  [model and theorem guide](../PLAN.md).

## 9. The byte prover: what is proved of its content, and the plan

`Matches` is proved for no byte prover. This section says what is proved of the values of
the messages (three messages of the Pallas gate sumcheck at a plain record), and gives the
plan for a byte prover written in this library. The plan is a design: nothing of it is
built. The transcript of the model in the order of the Rust is the subject of
[another note](layout-replay.md) and of
[ComposedFirstUpper](../../TraceRefinement/Internal/ComposedFirstUpper.lean). Sizes are
guesses in lines of Lean unless a file is named.

### Why the prover is written here (READ)

`Matches` is about a function `prover : Ω → Digest → Blake2sComp (Option ByteArray)`: for
every coin of the model and every oracle table on which the model attempt succeeds, the
function run on that table returns the encoding of the proof of the model.

The specification has no function from a statement, a grid and coins to proof bytes. It has
a checker of one recorded run (`checkCapture`, the relation `HonestSuccess`). Each stage
recomputes the honest value and compares it with a frame of the recorded event stream:
`PallasRun.send` reads a frame and fails on a difference, and `PallasRun.challenge` READS
the challenge from a frame. That the challenges in the frames are hashes of what was
absorbed is a separate pass (`TranscriptReplay.replay`) with the concrete BLAKE2s; nothing
in the specification is parametric in an oracle table. So `Matches` cannot be stated for
"the prover of the specification".

The decision taken is that the byte prover is written in this library: an oracle
computation that makes the transcript queries of the Rust and computes each message with
the arithmetic and the serialization of the specification. The specification is not
changed. `capture_bytes` with `Aligned` does not give `Matches`: it is one byte equality at
one table and one coin.

### The Pallas gate sumcheck at a plain record (LIBRARY)

For the record `R` of `Spec.checkRelation`, with no bit product and no selection, and the
batch that `PallasRun.readGates` and then `PallasRun.readExtra` return on the sections:

| What | Model | Specification | Theorem |
| --- | --- | --- | --- |
| tables | `Gate.table` of `gateOf` | the groups of the batch | `table_readGates_of_plain` ([RelationTablesPlain](../RelationTablesPlain.lean)) |
| equation weights | `eqWeight` | `PallasRun.equality`, cut at the number of equations | `equality_cast`, `weights_eqWeight` ([PallasSpecWeights](../PallasSpecWeights.lean)); `weights_of_point` |
| linear message | `Gate.linear` | `Batch.lin` | `lin_readGates_of_plain` |
| constant (in no message) | `Gate.constant` | `Batch.constant` | `constant_readGates_of_plain` |
| a fold | `bindLow`, `bindAll` | `PallasRun.fold`, iterated | `fold_cast`, `entry_foldAll` ([PallasSpecRounds](../PallasSpecRounds.lean)) |
| the coefficients of a round | `sentRound` | `PallasRun.coeffs` | `coeffs_sentRound` ([PallasSpecCoeffs](../PallasSpecCoeffs.lean)) |
| the factors at the end | `tableAt` | row 0 after the folds | `entry_foldAll_zero` |
| the three clear messages that depend on the gate | `Recovery.clearOf` | the linear part of the batch, and `coeffs` and row 0 of the groups folded by `foldAll`, our copy of the loop of `PallasRun.rounds` | `clearOf_readGates_of_plain` ([RelationMessagesPlain](../RelationMessagesPlain.lean)) |

`clearOf_readGates_of_plain` is the statement to read: on the same grid, weights and
challenges, the clear value of the model prover for the gate `RelationModel.gate R pub` at
the linear message, at every round and at a factor is the cast to the Pallas base field of
`Batch.lin`, of `PallasRun.coeffs` of the folded groups, and of the entry of row 0 of the
folded groups. These are three of the messages of the stage: the operands of the product
and the two messages of the sacrifice are functions of the pad words and are not in it.
Its hypotheses: `R.plain`; the two readers return; the profile of the model has the groups
and the rounds of the circuit; the state of the model has the equation point of the
weights and the point of the challenges so far. `weights_of_point`
proves the hypothesis on the weights for the weights that `pallasProjection` derives.

The two derivations of the weights were compared and agree. The model takes `eqWeight e`
at every index; the specification takes `(equality point).extract 0 nEq`, which is zero
past the number of equations. The gate reads the weights below that number only
(`table_gateOf_congr`, `linear_gateOf_congr`, `constant_gateOf_congr`), and both put
coordinate `k` of the point on bit `k` of the index. No message was found to differ.

The generic statements need `GroupOk`: rows of the length of the degree and entries below
the modulus. Without it they are false: `fold` keeps as many entries of a pair of rows as
the first has, and `PallasRun.minus` is the subtraction of the field only for a subtrahend
at most the modulus. `groups_of_plain` proves it for the batch of a plain record.

What this does not say:

* **Nothing about the program `PallasRun.rounds`.** The specification has `fold` and
  `coeffs` as functions; the groups after the challenges so far, and the row that is sent
  at the end, exist only as the loop variable of `rounds`. `PallasSpec.foldAll` and
  `PallasSpec.entry` are copies written here, and that `rounds` compares the frames with
  these values is by reading. A lemma about `rounds` was not attempted past its statement:
  the unfolded program is some 150 lines with duplicated continuations.
* Nothing about the masks, the product operands, the sacrifice and the batch rounds (they
  are functions of the pad words), about the challenges as bytes, or about frames.
* Nothing for a record with bit products or selections: `ExtraTablesFromSpec` is open for
  the join-split record (§6).
* The checker finds the record of the pinned key switch key plain (MEASURED:
  `hinoki-check relation`); that is a run, not a theorem.
* The slot values are the integers of the slots on the grid (`slotInts`). That they are the
  slot values of the model prover of a bound (`slotVal 20 (data x w) (limbs R)`) is not
  shown here.
* Two numbers are hypotheses and tied to nothing. `weights_of_point` asks that the record
  has at most `nEq` equations; no lemma says that the number at which `pallasProjection`
  cuts the weights, which it reads from the header of the section, is the number of
  equations of the record. And the degree `p.degree` of the profile of the model is free
  in the statement; no lemma says that it is the degree of the profile of the
  specification. The two degrees are 2 at the key switch, by reading.

### The plan

**Type.** The byte prover is a function `Ω → Digest → Blake2sComp (Option ByteArray)`, the
type that `MatchesPublication`
([Publication](../../TraceRefinement/Internal/Publication.lean)) takes. Every hash call is a
query to the oracle; no BLAKE2s is inside. `Ω` is the coin type of the attempt it is compared
with (`SeededAttempt.Ω`): by the definition of the key game
([KeyPlainRom](../KeyPlainRom.lean), `keyPlainRealGameAtChk`) a pair of the prover tape of
the schedule (`(tapes ℰ.laws (schedule p)).prover`, a typed pad for each step) and the lane
pads (`S.PadIdx → F128`), with default values in the other components; the `Digest` is the
salt seed.

**Shape: a program with a transcript of its own.** The byte prover is a program in the order
of the Rust, written as the specification's stages are, with three kinds of ingredient:

* transcript states, and the operations of the Rust on them, which ask the oracle where
  the Rust calls BLAKE2s. They exist, in [Blake2sTranscript](../Blake2sTranscript.lean)
  (`Transcript.new`, `absorb`, `sample`, the tests `checkWork` and `checkCircuitWork`),
  written from `transcript/mod.rs`; the two searches with a cap and the digest as an
  operation are next to them ([TranscriptScript](../TranscriptScript.lean):
  `Transcript.grind`, `Transcript.circuitGrind`, `Transcript.digest`), and the two loops
  of rejection are to be added ([the contract note](byte-prover-contract.md) has the
  table);
* the arithmetic of the specification for every value, called as it is;
* the coins from `Ω`.

It does not mention the layout, a schedule, a step or the chain machine of the model. It
follows the Rust in the message before a search, a round challenge of the Pallas gate from
16 bytes, the first opening as the rows and the siblings, and in each of the five
differences that stay: the absorbs that are not messages, rejection for a sample of Fp64,
the context sample, the digest handed to the ring switch, the loop of prime sampling. A
reader is to see the production prover in it by inspection, and the theorem is to relate it
to the model.

An earlier form of this plan let the byte prover take its transcript from the chain of the
layout of the model at concrete framers. That is withdrawn: it would make the transcript
half of the correspondence true by construction, and the object would be the model prover
with the arithmetic of the specification, of which nothing says that it is the production
prover.

**How the specification writes its transcript (READ).**
`Spec.TranscriptReplay.State` is a BLAKE2s state: the chaining value, the number of bytes
compressed, the pending block. `State.update` and `State.digest` call `Blake2s.compress`;
the hash is not a parameter, and the state does not go through a function of the whole
message. `replay` drives it by the frames of a recorded run: an absorb feeds the tag, the
length in 8 bytes and the payload; a sample feeds the tag and the length, compares the
recorded bytes with `expand` of the digest, and feeds the bytes. The work is checked by
`OpeningWork.checkNonce` on a state of the same kind. None of it can run against an oracle
table, and the framing is not a function on its own: `replay` feeds recorded bytes. So the
oracle version is on this side, and it is `Transcript`: its state is the context and the
list of entries, because the oracle of the model answers for a whole message in a context,
not for a compression. What is taken from the specification is constants (tags, sizes,
domain labels, the label of the work hash, `OpeningWork.prime64`, `upperLimbChallenge`).

That `Transcript` at the table of BLAKE2s is the transcript of the Rust is tested, not
proved. The table is `blake2sTable : blake2s.Tables` ([Blake2sTable](../Blake2sTable.lean)),
from `blake2sCall` and the hash functions of `Spec/Hash.lean`. The executable
`hinoki-transcript` (built with `lake build hinoki-transcript`, not by CI) replays the five
chains of a capture through `Script.runAt` at that table and compares every sample, every
search (the first nonce up to the recorded one) and the digest that the ring switch absorbs
with the recording ([Check/Transcript](../../TraceRefinement/Check/Transcript.lean)). On the
captures of both keys at common `2e9acf38a` nothing differs (KS: 1,923 events, 842 samples,
338 searches; JS2: 2,201 events, 852 samples, 399 searches); this is a test on two runs. A
proof would be that the incremental `State` after a list of frames has the digest of
`Spec.domainHash` on their concatenation (400 to 600 lines, with `compress` never
unfolded); it is not planned before the test is judged.

**`Matches` as a theorem with two halves.**

1. *The queries.* On every table the byte prover and the model attempt ask the transcript
   oracle at the same points. The statement is in
   [the contract note](byte-prover-contract.md): a neutral object, a script of absorbs,
   samples, digests and searches that gives the next item from the answers so far, and
   three statements that meet at it. (P): the transcript of the byte prover is the run of
   the script of the Rust. (G): on a successful script of the model, what a chain of the
   layout hashes is the run of the script read off the layout, and the blocks of the game
   are its answers. (E): at the concrete framers, headers and serializers the two scripts
   agree. (G) is a statement about the chain machine, proved once for each kind of step
   (a `coin` step is `Transcript.sample`; a search is the search) and composed along the
   schedule; then each stage only lists its strings. It is where the work on the five
   differences meets this one.
2. *The values.* The values of the model are the casts of the values of the specification
   (the table above has three messages of the first stage), the serializer of the model at
   such a value gives the bytes of the specification, and the wire encoding. This is (E)
   and the last step.

Whether this form is the cheapest honest one is not known before one stage is done in it.
The Pallas stage is the test: it needs none of the five differences, and its (G) is about
`coin` steps of 16 and of 64 bytes and searches of the circuit format. No reason was found
why a transcript program of its own is impossible or pointless. It is longer; see the
sizes.

**Reuse.** One row per stage. "Pure" are functions of the specification that take no event
stream and can be called as they are; "checker only" are programs over recorded frames,
whose prover side has to be written here from the pure pieces. Only the Pallas stage and
the transcript were read in full; the other rows are from the lists of definitions of the
files and are GUESSES as to what is usable.

| Stage | Pure, reusable | Checker only | To write here |
| --- | --- | --- | --- |
| transcript | the constants: `absorbTag`, `sampleTag`, `lengthBytes`, `fieldBytes`, the domain labels, `dktPolicyLabel`, `OpeningWork.workDomain` | `State`, `replay`, `startDomain`, `readBinding`, `checkOpeningPrefix`, `checkOpening` (BLAKE2s inside, or a walk over frames); they are the reference for the order and the sizes of each chain | nothing for the state and the three operations that exist; the digest and the two searches as operations; `blake2sTable` and its test (both exist now, `hinoki-transcript`) |
| proofs of work | `OpeningWork.prime64`, `primeCount`; the site lists `bitzSites`, `ringSites`, `beepSites` as the reference for the places and the bits | `validNonce`, `checkNonce`, `checkSites`, `checkPrimeFrames`, `Schedule` | the searches at their places in each stage, the loop of the primes |
| pads from coins | `arithmeticPads`, `binaryPads`, `roundPads`, `dataWords`, `masked` (`WitnessPacking`); all take a seed and expand it by a hash | `Packs` | the map from the typed coins of the model to the data words; the product pads are derived from two others, as in `arithmeticPads` |
| first commitment | `HonestCommitment.fft`, `twiddles`, the packing | `checkCommitments`; `leaf`, `tree`, `root` call BLAKE2s | leaves and nodes as oracle queries (the model has `firstTree`); `fft` against `rustCode` |
| Pallas gate sumcheck | `equality`, `readGates`, `readExtra`, `coeffs`, `fold`, `minus`, `mul`, `upperLimbChallenge` | `rounds`, `masked`, `send`, `grind`, `challenge`, `sacrifice`, `bridge`; `projectGates`, `projectExtra` are readers | the stage as a program in the order of `rounds`, with an absorb for `send`, a sample for `challenge` and the search for `grind` |
| reduction to limbs, Fp64 rounds | `Fp64.plus`, `minus`, `times`, `scale`, `dense` | `LimbBridge.reduce`, `check` | the loop of the reduction, with the rejection loop of a sample |
| folds and quotients | `BitZ.eqTable`, `pallasTerms`, `fpTerms`, `quotient`, `powers`, `image` | `factorsAndRows`, `check` | the stage |
| product trees | `ProductForest.rounds`, `reduce`, `lane`, `eqTable` | `readPlans`, `verify`, `maskProjection` | the stage |
| binary gate sumcheck | `BinarySumcheck.equality`, `operands`, `coefficients`, `fold`, `product`; `BinaryProject.gates`, `scatter`, `place` | `BinarySumcheck.rounds`, `binaryProjection` | the stage; `gateWeight` and `bindWeight` of the model as functions of the record |
| ring switch | `tensorSlices`, `roundMaskWeights`, `earlyRounds`, `earlyCoefficients`, `traceContributions`, `dot` | `checkRound`, `checkRingSwitch`, `readTerminal` | the stage, with the digest of the reduction at its head and the context sample at its end |
| second commitment, folds, rows | `HonestRows.foldLow`, `interleaved`, `polynomial`, `batch`, `evalFactors`, `foldedQuery` | `checkLevelFolds`, `checkQueryRows`, `check` | the stage; the salted leaves as queries |
| wire | `Public.encode` through `encodeObservation` | `decodeWire`, `Public.normalize` | the grouping |

No file of the specification is edited. Where a definition cannot be called (a BLAKE2s
state inside, a program over frames), a function is written here and proved equal to the
specification where that is cheap, as `foldAll` and the named loops of `coeffs` are.

**Target theorem.** At the key switch authorization, in the order of the Rust and at its
entries of the first opening: the hypothesis `hmatch` of
`keySwitchKey_rustOpening_publication_exact_lanePads_finite_security_of_satisfies`
([ComposedFirstUpper](../../TraceRefinement/Internal/ComposedFirstUpper.lean)), for the byte
prover, so that the publication statement has no matching hypothesis. That statement is for
the games that exist today, and five differences from the transcript of the Rust stay in
them; the theorem to aim at is the same statement for the games in which they are removed,
which are the other half of this work and do not exist.

Between the two routes, `Matches` is the one to take. `SeededAttempt.Matches` is
`MatchesPublication` of the attempt, and it applies to the games in the order of the Rust:
`keySwitchKeyFirstUpperAttempt` is read off the game by unification, and
`keySwitchKeyFirstUpperAttempt_agrees` turns `Matches` into the `Agrees` premise of the
release bound. `Matches` is a statement about two deterministic programs on one table and
one coin, with no law in it. Proving `Agrees` directly (`agrees_of_shared_draw`,
`agrees_of_tables`) reduces to the same pointwise statement and then needs the coupling
again, which `agrees_of_publications` already does. The one reason to leave `Matches` would
be a wire format that is not `encodeObservation` of a grouping of the model's proof; none
is known (the capture checker decodes the wire of the Rust into that shape,
`observed_publication`). "For every table" is the right quantifier: equal bytes on every
successful script, and nothing about BLAKE2s.

**The implementation boundary.** Three things stay outside every theorem, and are to be
listed with the theorem ([STATUS](../../TraceRefinement/STATUS.md), and a comment in
`TrustBoundary.lean`):

1. *The hash.* The theorem is for an oracle. That BLAKE2s, with the domains and the
   transcript construction of the Rust, may stand for it is an assumption.
2. *The randomness.* The coins are the typed coins of the model, uniform. The Rust draws
   bytes from a generator and derives the pads: a seed, an expansion by a hash, then 64
   bytes reduced modulo the field for a Pallas word, rejection for a pair of Fp64, 16 bytes
   for a binary word; a product pad is the product of two others. That this gives the laws
   of the model is an assumption: for 64 bytes modulo the field it is false as an equality
   (a distance below `2⁻²⁵⁶` a word, for which no bound has a term), and in every case it
   needs the expanded stream to be uniform. The order and the number of draws when a sample
   is redrawn belong here.
3. *The execution.* That the Rust prover computes the byte prover is by reading. The
   strongest evidence available without a change to the specification or to the recorder
   is an executable beside `hinoki-transcript` that runs the byte prover at the concrete
   BLAKE2s on the coins of a capture and compares the result with the captured events and
   proof bytes.
   The captures have what this needs (READ, in `HonestRun` and `WitnessPacking`): a
   capture records the tape of the capture driver (8 bytes), from which the specification
   derives every seed (`seedAt`), the pads (`dataWords`, `arithmeticPads`, `binaryPads`),
   the fixed mask (`masked`) and the salt seed, and it records the events, the wire and
   the result. So the comparison can cover every byte of the proof, on the pinned
   captures. What it cannot cover: the output of the production generator, which nothing
   compares (the driver derives the seeds as `hash ("hinoki-trace/v1" ++ tape ++ i)`; the
   production prover does not); and a table other than BLAKE2s. Nothing in a recorder
   would add to this, short of recording runs of the production generator.
   (GUESS: that the byte prover evaluates at `blake2sTable` in acceptable time at KS. A
   query of the model hashes the whole history of its chain, so the cost is quadratic in
   the length of a chain; the first stage measures it. If it is too slow the executable
   needs a runner that keeps a BLAKE2s state for each chain, and a test that it answers as the
   table does. MEASURED for the replay of the recorded transcripts at the table, which is
   not the byte prover: 0.7 s at KS and 3.1 s at JS2 for the five chains (1.6 s and 8.9 s
   for the whole program, at most 103 MB and 243 MB resident), most of it in the searches
   from the nonce 0; the history that each query hashes again is about 10 MB over a run.)

*The caps* are a difference of their own and not part of the three: the byte prover takes
a cap for each search and each loop of rejection as an argument, every theorem is for
every cap, and the production prover has none. [The contract note](byte-prover-contract.md)
has the lines of the Rust, what is by reading (the byte prover is the production prover on
a run that reaches no cap), and what is proved of the probability of reaching one: a
bound for the searches of one stage of the model on a uniform tape, and nothing for the
two loops.

**The free parameters of the key switch statement**, and the value the byte prover forces
for each. `gate` is fixed by the statement; the others are free today. Where the source is
a name of the specification that was not read in full, the row is a GUESS.

| Parameter | Forced value |
| --- | --- |
| `gate` | `RelationModel.gate R pub`, already fixed; `pub` the public cells of the instance (`cellNat` of the columns of `readShape`, `constant_readGates_of_plain`) |
| `gateWeight` | the weights of the binary gate sumcheck, from `BinarySumcheck.equality` and `BinaryProject.gates` (GUESS) |
| `bindWeight` | the weights of the cell bindings, from `BinaryProject.place` (GUESS) |
| `ser`, `serO` | the payloads of the frames: 32 bytes little-endian for a Pallas word, 8 and 8 for a pair of Fp64, 16 for a binary word |
| `stmt`, `head`, `hdr`, `hdrO₁`, `hdrO₂` | the strings that `exchange` of the Rust absorbs at the start of a transcript (the context, the root, the binding, the shape, the policy, the labels), and for the ring switch the digest of the reduction transcript after them. The digest needs a step of the games whose block is that digest ([the contract note](byte-prover-contract.md)); the type of `hdr` can stay |
| `f₁`, `f₂`, `f₃` | the framers that give, at each step, the strings of the Rust: the labels, the lengths, and the values that the verifier computes. Their type reads the message of the round and the coins; a stage in which an absorbed value depends on an earlier message needs a framer that reads the messages so far (not the Pallas stage) |
| the entries of the first opening | `rustOpeningEntries` |
| `paths₁`, `paths₂` | the siblings of the two multiproofs in the order of the wire |
| `fq2` | `Fq2::from_bytes` of the Rust on the 16 sampled bytes: two words of 8 bytes, each below the modulus, and no value otherwise. It is a partial function, and the Rust samples again where it has no value. The games keep the total type `Block → Fp64.Fq2` and need a step with a redraw whose test is "both words below the modulus"; the forced value is any total function that is the Rust's where the test holds ([the contract note](byte-prover-contract.md)) |
| `g` | the generator of the powers in `BitZ.powers` (GUESS) |
| the grouping `grp` | the seven length-delimited parts of the wire (`decodeWire`) |
| the coins | the data words of `dataWords` and the mask of `masked`, as functions of typed pads |

**Order and sizes.** Key switch first: its record is plain by the checker, one product of
degree 2, 11 rounds, not batched. All sizes are GUESSES.

1. The Pallas stage in the new form (2,800 to 3,700 lines; it was 500 to 700 when the
   transcript came from the layout):
   * the script, its run and the lemmas of the operations (300), the two searches (150):
     DONE, [TranscriptScript](../TranscriptScript.lean);
   * the stage as a program in the order of `PallasRun.rounds` (200): the linear message,
     the rounds, the factors, the operands and the sacrifice, `eta` and the last challenge.
     Of its values, three messages are proved equal to the model's (the table above); the
     operands and the sacrifice are not;
   * (P) for the stage (300 to 400);
   * (G) for `coin` steps and searches of the circuit format on a segment of one chain
     (guessed at 800 to 1,200 as the least known part; THREE CASES exist,
     [TranscriptScriptChain](../TranscriptScriptChain.lean), with the script in
     [TranscriptScript](../TranscriptScript.lean): a sample of at most 32 bytes, a sample
     of 64 bytes read as two blocks, a search of the circuit format, and a search with a
     sample as the run of a script, the shape of a round of the Pallas gate sumcheck. For
     the circuit chain at the key switch the hypotheses are DERIVED from a run of the model
     attempt and the cases composed,
     [TranscriptScriptSegment](../TranscriptScriptSegment.lean) and
     [ComposedFirstUpperScript](../../TraceRefinement/Internal/ComposedFirstUpperScript.lean):
     on every table on which the attempt runs its three stages, the script of a first part
     of the chain has the steps that the blocks give the chain; the first 53 sites are the
     stage. The four files have 2,109 lines. (G) is not done: a search of the format of
     `grind` (the only other kind of step at the key switch), the other four chains of the
     first stage, and the second and third stage, which end at a stop rule before their
     schedule does);
   * (E) for the stage (700 to 900): the masks as sums with the pads, the operands and
     the sacrifice, the serializer, the round challenge from 16 bytes against the decoder
     of the model;
   * an executable beside `hinoki-transcript` (300): from the events of the pinned key
     switch capture before the stage, the stage is run at BLAKE2s on the pads of the capture
     and every frame of the stage is compared. `blake2sTable` and the replay of the recorded
     transcripts at it exist (`hinoki-transcript`).
   This stage fixes how a stage is written and how its part of `Matches` is stated;
   nothing after it should start before that shape is agreed.
2. The pads from the coins (400): the map to the data words, and the product pads.
3. The first commitment (1,500 to 2,000): the packing, `fft` against `rustCode`, the tree.
4. The reduction to limbs and the Fp64 rounds (600), the folds and quotients (1,500), the
   product trees (2,000).
5. The binary gate sumcheck (2,500), after `gateWeight` and `bindWeight` are functions of
   the record.
6. The ring switch (2,000), the second commitment, the folds and the rows (1,500).
7. The framers, headers and serializers of the Rust (1,000 to 2,000, and it depends on the
   games of the other half), the grouping and the wire (500).
8. (G) in full: the remaining kinds of step, the headers, the gates of the five chains and
   the three stages of the layout (1,500 to 2,000 beyond the first stage, and it depends
   on the steps that the other half adds).
9. (P) for the stages after the first (about 250 each, 2,000 in all).

About 20,000 to 22,500 lines, against about 15,000 in the earlier form. The difference,
5,000 to 7,000 lines, is the script, (P) for every stage and (G); 500 more if the
transcript at BLAKE2s is proved and not tested. What is reusable for JS2 later: the
generic files (`PallasSpecRounds`, `PallasSpecCoeffs`, `PallasSpecWeights`) as they are,
the script and (G), every stage after the Pallas stage (they do not depend on the optional
section), and the Pallas stage once `ExtraTablesFromSpec` is proved for a record with bit
products and selections (`subsetsOk`, `unitOk` with `PallasHoldsExtra`, §6) and the
batched products are added.
