# The compiled relation as data, and the circuit records

**Status (2027-01-01): Lean definitions and theorems in the build, two runs of the compiled
checker, and a plan. Each statement below is marked LIBRARY (in the build and pinned in
`TrustBoundary.lean`), MEASURED (a run of `hinoki-check`, not a theorem) or PLANNED (a statement
written here, not in Lean). The circuit records are still proved for no Hinoki circuit. Not
reviewed.**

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
| `hcirc` | LIBRARY from `BinaryHolds` (`circuit_holds`) | same theorem applies |
| `hrel` | LIBRARY from `PallasHolds` (`gateSum_gateOf`) | hypothesis; gate not defined |
| `Relation.WF` for the key | MEASURED on one capture | MEASURED on one capture |
| `Holds` for satisfying witnesses | PLANNED (§6) | PLANNED (§6) |
| the record is the relation of the key | PLANNED (§7) | PLANNED (§7) |

At KS the record has shrunk to one hypothesis about the relation and the witness,
`RelationModel.Holds`, plus the equation `Spec.checkRelation .ks s e = .ok R` and the test
`R.plain`. Neither is proved for the sections of a key.

**The hypothesis every theorem here shares.** Each `_of_relation` and `_of_holds` theorem
(§4, §5) assumes `Spec.checkRelation c s e = .ok R`. Read it with two limits in mind.

* (a) It is an executable check by a trusted reader, not a theorem. `hinoki-check relation`
  evaluates it, compiled, on one key bundle per circuit (§2).
  `scripts/check_hinoki_traces.py` calls it on the key bundle of each circuit, so CI runs it
  when the recorder job runs; the runs reported in §2 were made by hand. The kernel proves
  the equation for no key.
* (b) It is not tied to `Preprocesses` or to the key digest. No theorem says that the record
  `R` is the relation whose digest is pinned, or the one that `measure` and `Satisfies` read.
  That is W10 (§7), and it is not done.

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
  inside the arithmetic columns; each coefficient is canonical; each index of an equation,
  product (degree 2 to 5), public cell, bit product and selection is in range;
* `binaryOk`: the regions are in order and end at the grid bits; each wire is a bit of the
  grid; each derived wire names earlier derived wires only; each gate has an index below the
  number of gates, an output wire, forms over existing wires, and a product slot below the
  number of products; the indices are pairwise distinct, and so are the slots; each binding and
  each addition is in range;
* `dimensions == d`: the seven numbers that `measure` returns, computed from the record.

`Relation.WF p d R` is the proposition `R.wf p d = true`. It is decidable and parametric, so a
theorem takes it as a hypothesis and no theorem evaluates megabytes of sections in the kernel.
`toy_wf` proves it for a hand-made relation by `decide +kernel`, so the hypothesis is not
vacuous. `checkRelation c s e` runs `parse` and the test at `profile c` and
`expectedDimensions c`; `checkRelation_eq_ok` unfolds it:

```lean
theorem checkRelation_eq_ok :
    checkRelation c s e = .ok R ↔ parse s e = .ok R ∧ R.WF (profile c) (expectedDimensions c)
```

**Trusted.** `parse`, `Relation.wf`, `Relation.dimensions`, `Relation.runs`, `Relation.plain`
and `checkRelation` are executable specification, read by the checker. Nothing proves that
`parse` returns what `measure`, `Preprocesses` and `Satisfies` read, or what the Rust compiles.
Everything in §3 to §5 is proof-side: it is checked by the kernel and adds nothing to the trust
base beyond the statements themselves.

## 2. The two key captures

MEASURED. `hinoki-check relation --key DIR` runs `checkRelation` compiled on a key bundle. The
table is from key bundles of the pinned recorder: the Orchard example `hinoki-trace keygen` at
adapter `808eeca874878f5a15bbb1251e87ca630f46d8e0` on common `2b8f971e`, case `synthetic-01`,
tape 1, checked with this branch on 2027-01-01. The same runs at the earlier pin (adapter
`bd7955017` on common `a71b2fe4`) gave the same numbers; the compiled sections and key files
of the two pairs of bundles are byte-identical.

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
| `gateWeight` | `gateWeight point g = eqAt point g` | the gate point |
| `data` | `gridBits grid`: the bits of the packed grid | the witness |
| `bindWeight` | stays a parameter | the binding seed in the log |

Three findings correct the scoping note that preceded this work.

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
gate of the key only when `R.plain`. The model bounds hold for any gate that satisfies `hrel`;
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
`Matches`, which is proved for no byte prover.

## 6. PLANNED: `Holds` for the witnesses of the specification (W8, W9)

What is left of `hrel` and `hcirc` is one implication, from the executable satisfaction of the
specification to the statement about the record:

```lean
theorem holds_of_satisfies (hR : parse s e = .ok R)
    (hwf : R.WF (profile c) (expectedDimensions c))
    (h : Spec.Satisfies c s e x inputs grid values) :
    RelationModel.Holds R (publicCells R (profile c).shapeBytes x) (gridBits grid)
```

`publicCells R shape x cell` is the canonical cell that `FieldRelation.readShape` returns at
address `cell - R.advice`, zero past the declared prefix of its column. It is not yet defined.
The theorem splits in two. The slot values need no further work: `holds_iff` (LIBRARY) states
`Holds` on the integers of the slot bits.

* **W8, equations.** `FieldRelation.check fields optional shape x grid values = .ok ()` with
  `parse` returning `R` gives `PallasHolds R (publicCells …) (slot integers)` for a `plain`
  relation. Both sides fold over the same sections, so this is a simulation between two cursor
  programs: `readFields` accumulates the value of each equation, `Relation.readFields` stores
  its terms. The loop invariants of `RustBasisSpec` (`forIn_eq_of_step`, `foldl_range'_inv`)
  are the pattern.
* **W9, gates and bindings.** `Binary.evaluate … = .ok ()` gives `BinaryHolds R (gridBits
  grid)`: the gate loop of `Binary.gates` compares `grid[output]` with the value that
  `GateHolds` states, and `SeparatedBindings.read` compares the wires of each binding. This
  also needs that the binary grid of `binaryGrid` at wire `i` is bit `address[i]` of the packed
  grid, which is how `Relation.readPlacement` computes `address`.

For JS2 two more pieces are needed before W8: `equationVal` with the bit products and the
selections (`readExtra`, `readSelection`), and `gateOf` with the rows that
`PallasRun.readExtra` adds to the first group and the group of degree 3 for each selection.
`circuit_holds` needs no change.

**Trusted after W8 and W9:** `Spec.Satisfies` as the meaning of a satisfying witness, and
`parse` only as far as `hR` relates it to the sections, since `holds_of_satisfies` would prove
that what `parse` returns is what the evaluators enforce. A wrong `parse` would then make
`holds_of_satisfies` false, not silently accepted.

## 7. PLANNED: the record is the relation of the key (W10)

```lean
theorem parse_of_measure (h : measure c s e = .ok d) :
    ∃ R, parse s e = .ok R ∧ R.WF (profile c) d

theorem checkRelation_of_preprocesses (h : Preprocesses c s e k) :
    ∃ R, checkRelation c s e = .ok R
```

`measure` runs the evaluating readers on a zero grid and returns the dimensions; the first
statement says that whenever it succeeds, `parse` succeeds on the same sections and its record
passes the test with the same dimensions. The second follows with `checkRelation_eq_ok`. With
it the hypothesis `hR` of the bounds of §5 is replaced by `Preprocesses c s e k`, which pins
the key digest (`DerivesKeyImage`) and which the checker establishes for a capture. The record
is then a function of sections with the pinned digest, up to a collision of the key hash.

`parse_of_measure` is the largest piece: `wf` tests more than `measure` (distinct indices, the
order of the regions, ranges of bindings and additions), so each test has to be derived from a
check that some reader of `measure` makes, or else moved to a separate executable check whose
result stays a hypothesis. The expansion `e` is authenticated by `measure` against the digests
in `s.binary` and `s.placement`; `parse` relies on that and does not repeat it.

**Trusted after W10:** the executable specification of preprocessing and satisfaction
(`Preprocesses`, `Satisfies`), the pinned digest, and the correspondence of the Rust compiler
and prover with them, which the trace checker tests on captures and no theorem states. `parse`
and `wf` would no longer be trusted: they would be derived objects.

## 8. What stays a hypothesis today

* `Spec.checkRelation c s e = .ok R`, for the sections of each key. Evaluated by the compiled
  checker on one key bundle per circuit; proved in the kernel for none, and tied to the key
  digest by no theorem (§0).
* `R.plain = true` at KS: true of the capture by the same run.
* `RelationModel.Holds R (pub x) (data x w)` for every satisfying pair: proved for no relation.
  At JS2, `hrel` itself.
* That `data` is the grid of the prover and `pub` its public cells: `data` and `pub` are
  parameters of the bounds, and `Matches` is where a byte prover meets them.
* `bindWeight`, and everything listed under "What is not proved" in the
  [model and theorem guide](../PLAN.md).
