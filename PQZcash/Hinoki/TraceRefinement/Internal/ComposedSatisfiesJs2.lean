module
public import PQZcash.Hinoki.TraceRefinement.Internal.ComposedSatisfies
public import PQZcash.Hinoki.TraceRefinement.Internal.ComposedCheck
public import PQZcash.Hinoki.ZK.RelationFactsExtra

@[expose] public section

/-!
# One join-split publication, from the satisfaction predicate of the specification

`ComposedRelation.lean` states the one-publication bound at JS2 for a relation record `R`
with the record `JoinSplit2RelationFacts` as a hypothesis, for an abstract predicate
`Satisfies`, abstract bits `data` and an abstract gate. `ComposedSatisfies.lean` instantiates
the key switch statements at the predicate of the specification. This file does the same at
JS2, whose record has bit products and a selection:

* `Satisfies` is `Spec.Satisfies .js2 s e` on the bytes of the statement and of the witness
  (`js2Satisfies`);
* `data` is the bits of the packed grid of the witness (`gridData`);
* the public cells are those that `FieldRelation.readShape` reads from the instance
  (`js2Public`);
* the gate is `RelationModel.gateExtra R (js2Public R inst cx.stmt) e`: the equations of `R`
  with the rows of its bit products and of its selection, at the weights `eqWeight e` of the
  equation point `e` and the coordinate mix `e 0`.

`JoinSplit2RelationFacts` is then derived (`js2RelationFacts_of_checkRelation`, from
`joinSplit2RelationFacts_of_holdsExtra` and `holdsExtra_of_satisfies`): `hcirc` from the
binary check of the specification, `hrel` from its field check and the test of the record.
There is no hypothesis `hplain`, and no hypothesis on the optional section.

## Results

* `joinSplit2_rust_publication_finite_security_of_satisfies`: the bound of
  `joinSplit2_rust_publication_finite_security_of_relation`.
* `joinSplit2_rust_publication_exact_finite_security_of_satisfies`: the bound of
  `joinSplit2_rust_publication_exact_finite_security_of_facts`, against the exact check.

## The gate is the gate the model prover computes with

In the `_of_relation` and `_of_facts` theorems the gate is a free parameter with the
hypothesis `hrel`. It is not a label: the attempt `joinSplit2RustAttempt` takes it as an
argument, and everything the model computes on the Pallas side is computed from it, through
`Gate.table`, `Gate.constant`, `Gate.linear` and the coefficients `Gate.coef`.

* The model prover is `Rows.model` of `Pallas.bridge` (`PallasBridge.lean`). Its clear
  messages of rows 2 to 4 are `clearOf (gate cx)`: the linear message is `Gate.linear`, a
  round message is the round polynomial of the tables `Gate.table` bound at the point so
  far, and a terminal factor is a table at the point.
* The public replay `gfold` (`PallasRows.lean`) takes the constant of the gate for the first
  claim and its coefficients for the weights `GState.words` of the final claim, which the
  column sums and the Pallas congruence read. The simulator runs the same replay.
* The point `e` at which the gate is taken is the record of the header row in the log.

So instantiating the gate with `gateExtra` makes the model prover of these theorems a prover
whose tables are the linear forms of `gateExtra`: for a side of a selection row, inclusion
and exclusion on every entry of the side. The prover of the specification
(`PallasRun.readGates`, `PallasRun.readExtra`) builds the tables of these rows from fewer
slots (entry 0 and the single-bit entries of a side; the left operands of a run of bit
products only as zero or not), and so, by reading, does the Rust prover. Two things are
therefore not proved, and both are part of what `Matches` asks of a byte prover:

* that the tables of the prover of the specification are those of `gateExtra`. This is the
  open proposition `RelationModel.ExtraTablesFromSpec`. `hinoki-check tables` compares these
  two sets of tables on a capture (`RelationGateTables.lean`); that is an evaluation on one
  run, not a proof. It tests how the rows are built from the slots, not the contents of the
  selection table, which both sides read from the same bytes;
* that the Rust prover builds the tables of the prover of the specification. This is by
  reading the Rust; no proposition states it and the table test does not look at the
  tables of the Rust prover.

## Hypotheses that remain

`hR : Spec.checkRelation .js2 s e = .ok R` (proved for the sections of no key; the checker
evaluates it on a capture outside the kernel), `Spec.Satisfies` for the pair, the observer's
query budgets, and `Matches` (proved for no byte prover, and false for one that follows the
Rust as the transcript of the model stands; see the list below). These are statements about
the model; they say nothing about the Rust prover.

## What separates this from a statement about the pinned key and the Rust prover

* `hR` is about sections `s` and an expansion `e` that are parameters. Nothing here says that
  they are the sections of the pinned key: `Spec.checkRelation` is not tied to
  `Spec.Preprocesses` or to the digest of the key.
* `inst`, `inputs`, `grid` and `values` are parameters. Nothing here relates the statement
  type `Stmt` and the witness type `Wit` to the bytes the Rust prover is given, or the packed
  grid to the one the Rust prover builds.
* `Matches`: that the byte prover is the modelled attempt. It is proved for no byte prover,
  and it is not merely unproved: as the transcript of the model stands it is false for a
  byte prover that follows the Rust (by reading both sources, not a theorem; the
  differences are listed in `ZK/notes/message-before-search.md` and
  `ZK/notes/layout-replay.md`). The transcript of the model has to change before it can be
  proved.
* `Spec.parse` is related to `Spec.Satisfies` in one direction only: what the specification
  accepts satisfies what the record stores. A bit product, a selection row, a gate or a
  binding that `parse` dropped or weakened is not caught. The `index` of each gate and the
  `slot` of each product, by which the circuit `circuit F128 R` of the statement is
  numbered, are by reading (`ZK/notes/relation-ast.md` §6, "Trusted now, at KS and JS2").
* The order of the rows of the gate (`Relation.gateGroups`: the products of the first run,
  then one row for each run of bit products, then the other runs, then 64 rows for each
  selection row) is by reading the specification and the Rust, not by a theorem. The gate
  sum does not depend on the order; `Matches` does.
* The tables for the bit products and the selection: that the prover of the specification
  has the tables of `gateExtra` is open, and that the Rust prover builds the tables of the
  specification is by reading, as above.
* The counts and the constants of the bound are those of the transcript of the model at the
  JS2 profile (716 samples in its step list, 15 rounds of the gate, the groups
  `[2, 3, 4, 5, 3]`). They are not the counts of the transcript of the Rust prover at the
  pinned key, which `hinoki-check layout` measures on a capture.
-/

namespace PQZcash.Hinoki.TraceRefinement.Internal.Fixed
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Hinoki.ZK
open PQZcash.Hinoki.ZK.Release
open PQZcash.Hinoki.ZK.Recovery PQZcash.Fields PQZcash.Hinoki.ZK.Schedule
  PQZcash.Hinoki.ZK.LayoutS PQZcash.Hinoki.ZK.Disclosures PQZcash.Hinoki.ZK.Interactive
  PQZcash.Hinoki.ZK.CompactS PQZcash.Hinoki.ZK.Checks PQZcash.Hinoki.ZK.RustDecoder
  PQZcash.Hinoki.ZK.Recovery.FinalInstance CompElliptic.Fields.Pasta
  PQZcash.Hinoki.ZK.GoodProb PQZcash.Hinoki.ZK.NovelCoins PQZcash.Hinoki.ZK.RelationModel
open scoped ENNReal

section SatisfiesJs2

variable {Stmt Wit : Type}

/-- The satisfaction predicate of the specification at JS2, on a statement with instance
bytes `inst x` and a witness with binary inputs `inputs w`, packed grid `grid w` and recorded
slot values `values w`. -/
def js2Satisfies (s : Spec.Sections) (e : Spec.Expansion) (inst : Stmt → ByteArray)
    (inputs grid values : Wit → ByteArray) (x : Stmt) (w : Wit) : Prop :=
  Spec.Satisfies .js2 s e (inst x) (inputs w) (grid w) (values w)

/-- The public cells of the instance of a statement at JS2, as elements of the field:
`Relation.publicCells` at the shape of the profile. On an instance whose shape
`FieldRelation.readShape` rejects it is zero everywhere; a satisfied instance is not rejected
(`RelationModel.readShape_of_satisfies`). -/
def js2Public (R : Spec.Relation) (inst : Stmt → ByteArray) (x : Stmt) (a : ℕ) :
    PallasBaseField :=
  ((R.publicCells (Spec.profile .js2).shapeBytes (inst x) a : ℕ) : PallasBaseField)

/-- **The two facts of the JS2 record for the record of the sections, from the checks of the
specification**: `hcirc` from its binary check and `hrel` from its field check, for the gate
`gateExtra` at the public cells of the instance. The only hypothesis is `hR`, which is proved
for the sections of no key. The implication goes one way: nothing says that bits on which
the record holds are the grid of a pair that the specification accepts. -/
theorem js2RelationFacts_of_checkRelation {s : Spec.Sections} {e : Spec.Expansion}
    {R : Spec.Relation} (hR : Spec.checkRelation .js2 s e = .ok R) (inst : Stmt → ByteArray)
    (inputs grid values : Wit → ByteArray) :
    JoinSplit2RelationFacts (Hd := Unit) (js2Satisfies s e inst inputs grid values)
      (gridData grid) R (fun cx e => RelationModel.gateExtra R (js2Public R inst cx.stmt) e) :=
  joinSplit2RelationFacts_of_holdsExtra (js2Public R inst) (Spec.checkRelation_eq_ok.mp hR).2
    fun _ _ h => holdsExtra_of_satisfies (Spec.checkRelation_eq_ok.mp hR).1 h

variable (slackBits : ℕ) (fq2 : Block → Fp64.Fq2) (g : F128ˣ)

/-- **One JS2 publication by a byte prover at the Rust's Pallas pad order, from the
satisfaction predicate of the specification.** It is
`joinSplit2_rust_publication_finite_security_of_relation` with `Spec.Satisfies .js2 s e` on
the bytes of the pair for `Satisfies`, the bits of the packed grid for `data`, and the gate
`RelationModel.gateExtra` at the public cells of the instance. The two facts of the record
are derived from the checks of the specification (`js2RelationFacts_of_checkRelation`).

The hypotheses are: `hR`, that `Spec.checkRelation` returned `R` for the sections; `hw`, that
the pair satisfies the specification; the observer's query budgets; and `Matches`. There is
no hypothesis on the bit products and the selection of `R`.

The gate is a free parameter of `joinSplit2_rust_publication_finite_security_of_relation`,
and the model prover computes with it: its linear message, its round messages and its
terminal factors are `Gate.linear` and the tables `Gate.table` of the gate. So here the
model prover is the prover with the tables of `gateExtra`, linear forms in every entry of a
side of a selection row. The prover of the specification builds these tables from fewer
slots. That it has the same tables is not proved (`RelationModel.ExtraTablesFromSpec`, an
open proposition about the readers of the specification), and that the Rust prover builds
the tables of the specification is by reading; both are part of `Matches`.

`hR` is proved for the sections of no key, and `Matches` for no byte prover; for a byte
prover that follows the Rust, `Matches` is false as the transcript of the model stands (by
reading, module text). The record is related to the specification in one direction only,
and the numbering of its gates and products is by reading (module text). The sections are
parameters: nothing says they are those of the pinned key. The counts are those of the
transcript of the model, not of the Rust prover. This is a statement about the model; it
says nothing about the Rust prover. -/
theorem joinSplit2_rust_publication_finite_security_of_satisfies
    (inst : Stmt → ByteArray) (inputs grid values : Wit → ByteArray)
    (gateWeight : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) →
      List F128 → ℕ → F128)
    (bindWeight : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) →
      List (Event (Profile.joinSplit2 slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
    (ser serO : RoundMsg (Fin Geometry.joinSplit2.pins → F128)
      (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
    (stmt head : List (List UInt8))
    (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
    (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
    (frame : List UInt8 → List (List UInt8))
    {s : Spec.Sections} {e : Spec.Expansion} {R : Spec.Relation}
    (hR : Spec.checkRelation .js2 s e = .ok R)
    {x : Stmt} {w : Wit} (hw : js2Satisfies s e inst inputs grid values x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (joinSplit2RustAttempt slackBits (unitReading Stmt Geometry.joinSplit2) fq2 Unit
      RustBasis.coord RustBasis.basis RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size
      (fun _ => limbs R) (fun cx e => RelationModel.gateExtra R (js2Public R inst cx.stmt) e)
      (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
      (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame)
      (js2Satisfies s e inst inputs grid values) x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (joinSplit2RustAttempt slackBits (unitReading Stmt Geometry.joinSplit2) fq2 Unit
      RustBasis.coord RustBasis.basis RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size
      (fun _ => limbs R) (fun cx e => RelationModel.gateExtra R (js2Public R inst cx.stmt) e)
      (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
      (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame)
      (js2Satisfies s e inst inputs grid values) x w).Matches prover grp) :
    EventClose
      ((joinSplit2RustAttempt slackBits (unitReading Stmt Geometry.joinSplit2) fq2 Unit
        RustBasis.coord RustBasis.basis RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size
        (fun _ => limbs R) (fun cx e => RelationModel.gateExtra R (js2Public R inst cx.stmt) e)
        (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
        (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame)
        (js2Satisfies s e inst inputs grid values) x w).bytesLaw pre prover post)
      (joinSplit2OrderSimGame slackBits (joinSplit2RustOrder slackBits)
        (unitReading Stmt Geometry.joinSplit2) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gateExtra R (js2Public R inst cx.stmt) e)
        (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
        (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) x
        1 pre (encodedPost grp post))
      (101 / 10 ^ 6 + 1 / 2 ^ 149 + 1 / 2 ^ 149) :=
  joinSplit2_rust_publication_finite_security_of_relation slackBits fq2 g (gridData grid) _
    gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
    (Satisfies := js2Satisfies s e inst inputs grid values) hR
    (js2RelationFacts_of_checkRelation hR inst inputs grid values) hw hpre hpost hQ₁ hQ₃ grp
    prover hmatch

/-- **One JS2 publication by a byte prover at the Rust's Pallas pad order against the exact
check, from the satisfaction predicate of the specification.** It is
`joinSplit2_rust_publication_exact_finite_security_of_facts` at the basis of the Rust, at the
slots, limbs and binary circuit of the record `R`, and with the same three instances as
`joinSplit2_rust_publication_finite_security_of_satisfies`. The hypotheses are the same:
`hR`, `hw`, the observer's query budgets and `Matches`, here for the attempt of the exact
check.

The reference game publishes on every run on which the game of the pruned test publishes and
possibly on more, so `Matches` asks for byte agreement on more oracle tables. The exact check
is a classical decision, so the simulator is a law, not a program. The model prover computes
with the tables of `gateExtra`; that the prover of the specification has these tables is
not proved, and that the Rust prover builds the tables of the specification is by reading,
as in `joinSplit2_rust_publication_finite_security_of_satisfies`.

`hR` is proved for the sections of no key, and `Matches` for no byte prover; for a byte
prover that follows the Rust, `Matches` is false as the transcript of the model stands (by
reading, module text). This is a statement about the model; it says nothing about the Rust
prover. -/
theorem joinSplit2_rust_publication_exact_finite_security_of_satisfies
    (inst : Stmt → ByteArray) (inputs grid values : Wit → ByteArray)
    (gateWeight : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) →
      List F128 → ℕ → F128)
    (bindWeight : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) →
      List (Event (Profile.joinSplit2 slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
    (ser serO : RoundMsg (Fin Geometry.joinSplit2.pins → F128)
      (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
    (stmt head : List (List UInt8))
    (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
    (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
    (frame : List UInt8 → List (List UInt8))
    {s : Spec.Sections} {e : Spec.Expansion} {R : Spec.Relation}
    (hR : Spec.checkRelation .js2 s e = .ok R)
    {x : Stmt} {w : Wit} (hw : js2Satisfies s e inst inputs grid values x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (joinSplit2RustAttemptChk (chk := PublicCheck.exact joinSplit2S) slackBits
      (unitReading Stmt Geometry.joinSplit2) fq2 Unit RustBasis.coord RustBasis.basis
      RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gateExtra R (js2Public R inst cx.stmt) e)
      (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
      (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame)
      (js2Satisfies s e inst inputs grid values) x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (joinSplit2RustAttemptChk (chk := PublicCheck.exact joinSplit2S) slackBits
      (unitReading Stmt Geometry.joinSplit2) fq2 Unit RustBasis.coord RustBasis.basis
      RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gateExtra R (js2Public R inst cx.stmt) e)
      (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
      (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame)
      (js2Satisfies s e inst inputs grid values) x w).Matches prover grp) :
    EventClose
      ((joinSplit2RustAttemptChk (chk := PublicCheck.exact joinSplit2S) slackBits
        (unitReading Stmt Geometry.joinSplit2) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gateExtra R (js2Public R inst cx.stmt) e)
        (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
        (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame)
        (js2Satisfies s e inst inputs grid values) x w).bytesLaw pre prover post)
      (joinSplit2OrderSimGameChk (chk := PublicCheck.exact joinSplit2S) slackBits
        (joinSplit2RustOrder slackBits) (unitReading Stmt Geometry.joinSplit2) fq2 Unit
        RustBasis.coord RustBasis.basis RustBasis.dual RustBasis.rho g (gridData grid)
        R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gateExtra R (js2Public R inst cx.stmt) e)
        (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
        (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) x
        1 pre (encodedPost grp post))
      (101 / 10 ^ 6 + 1 / 2 ^ 149 + 1 / 2 ^ 149) :=
  joinSplit2_rust_publication_exact_finite_security_of_facts slackBits fq2 _ _ _ _ g
    (gridData grid) _ _ _ _ gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂
    frame (Satisfies := js2Satisfies s e inst inputs grid values)
    (joinSplit2CircuitFacts_of_relation (Spec.checkRelation_eq_ok.mp hR).2
      (js2RelationFacts_of_checkRelation hR inst inputs grid values)) hw hpre hpost hQ₁ hQ₃ grp
    prover hmatch

end SatisfiesJs2

end PQZcash.Hinoki.TraceRefinement.Internal.Fixed
