module
public import PQZcash.Hinoki.TraceRefinement.Internal.ComposedRelation
public import PQZcash.Hinoki.ZK.RelationSatisfies

@[expose] public section

/-!
# One key switch authorization publication, from the satisfaction predicate of the specification

`ComposedRelation.lean` states the one-publication bounds for a relation record `R` with the
hypothesis `hholds`: `RelationModel.Holds R` on the bits of every satisfying pair, for an
abstract predicate `Satisfies`, abstract bits `data` and abstract public cells `pub`. This file
instantiates the three at key switch authorization:

* `Satisfies` is `Spec.Satisfies .ks s e` on the bytes of the statement and of the witness
  (`ksSatisfies`);
* `data` is the bits of the packed grid of the witness (`gridData`);
* `pub` is the public cells that `FieldRelation.readShape` reads from the instance
  (`ksPublic`).

`hholds` is then derived (`RelationModel.holds_of_satisfies`): the field half from the field
check of the specification, the binary half from its binary check
(`RelationModel.binaryFromSpec_of_parse`). Neither half is a hypothesis.

## Hypotheses that remain

`hR : Spec.checkRelation .ks s e = .ok R` (proved for the sections of no key; the checker
evaluates it on a capture outside the kernel), `hplain` (an evaluation on the same record),
`Spec.Satisfies` for the pair, the observer's query budgets, and `Matches` (proved for no
byte prover, and false for one that follows the Rust as the transcript of the model stands;
see the list below). These are statements about the model; they say nothing about the Rust
prover.

## What separates this from a statement about the pinned key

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

The bounds for join-split are in `ComposedSatisfiesJs2.lean`. They are stated with the gate
`RelationModel.gateExtra`, which has the rows of the bit products and of the selection that
`Holds` leaves out.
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

section Satisfies

variable {Stmt Wit : Type}

/-- The satisfaction predicate of the specification at key switch authorization, on a statement
with instance bytes `inst x` and a witness with binary inputs `inputs w`, packed grid `grid w`
and recorded slot values `values w`. -/
def ksSatisfies (s : Spec.Sections) (e : Spec.Expansion) (inst : Stmt → ByteArray)
    (inputs grid values : Wit → ByteArray) (x : Stmt) (w : Wit) : Prop :=
  Spec.Satisfies .ks s e (inst x) (inputs w) (grid w) (values w)

/-- The bits of the packed grid of a witness; the statement is not read. -/
def gridData (grid : Wit → ByteArray) (_ : Stmt) (w : Wit) : ℕ → Bool := gridBits (grid w)

/-- The public cells of the instance of a statement at key switch authorization, as elements
of the field: `Relation.publicCells` at the shape of the profile. On an instance whose shape
`FieldRelation.readShape` rejects it is zero everywhere; a satisfied instance is not rejected
(`RelationModel.readShape_of_satisfies`). -/
def ksPublic (R : Spec.Relation) (inst : Stmt → ByteArray) (x : Stmt) (a : ℕ) :
    PallasBaseField :=
  ((R.publicCells (Spec.profile .ks).shapeBytes (inst x) a : ℕ) : PallasBaseField)

variable (slackBits : ℕ) (fq2 : Block → Fp64.Fq2) (g : F128ˣ)

/-- **One key switch authorization publication by a byte prover, from the satisfaction
predicate of the specification.** It is `keySwitchKey_publication_finite_security_of_holds`
with `Spec.Satisfies .ks s e` on the bytes of the pair for `Satisfies`, the bits of the packed
grid for `data`, and the public cells of the instance for `pub`. `Holds` is derived by
`RelationModel.holds_of_satisfies`, both halves from the checks of the specification.

The hypotheses are: `hR`, that `Spec.checkRelation` returned `R` for the sections; `hplain`,
that `R` has no bit product and no selection; `hw`, that the pair satisfies the
specification; the observer's query budgets; and `Matches`.

`hR` is proved for the sections of no key, and `Matches` for no byte prover; for a byte
prover that follows the Rust, `Matches` is false as the transcript of the model stands (by
reading, module text). The sections are parameters: nothing says they are those of the
pinned key. The first term `2601 / 10 ^ 4` of the bound makes it weak. This is a statement
about the model; it says nothing about the Rust prover. -/
theorem keySwitchKey_publication_finite_security_of_satisfies
    (inst : Stmt → ByteArray) (inputs grid values : Wit → ByteArray)
    (gateWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      List F128 → ℕ → F128)
    (bindWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      List (Event (Profile.keySwitchKey slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
    (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128)
      (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
    (stmt head : List (List UInt8))
    (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
    (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
    (frame : List UInt8 → List (List UInt8))
    {s : Spec.Sections} {e : Spec.Expansion} {R : Spec.Relation}
    (hR : Spec.checkRelation .ks s e = .ok R)
    (hplain : R.plain = true)
    {x : Stmt} {w : Wit} (hw : ksSatisfies s e inst inputs grid values x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyAttempt slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit
      RustBasis.coord RustBasis.basis RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size
      (fun _ => limbs R) (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ =>
      circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
      (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) (ksSatisfies s e
      inst inputs grid values) x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyAttempt slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit
      RustBasis.coord RustBasis.basis RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size
      (fun _ => limbs R) (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ =>
      circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
      (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) (ksSatisfies s e
      inst inputs grid values) x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyAttempt slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit
        RustBasis.coord RustBasis.basis RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size
        (fun _ => limbs R) (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ =>
        circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
        (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) (ksSatisfies s e
        inst inputs grid values) x w).bytesLaw pre prover post)
      (keySwitchKeyProfileSimGame slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit
        RustBasis.coord RustBasis.basis RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size
        (fun _ => limbs R) (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ =>
        circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt)
        (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) x 1 pre
        (encodedPost grp post))
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_publication_finite_security_of_holds slackBits fq2 g (gridData grid)
    (ksPublic R inst) gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
    (Satisfies := ksSatisfies s e inst inputs grid values) hR hplain
    (fun _ _ h => holds_of_satisfies (Spec.checkRelation_eq_ok.mp hR).1 hplain h) hw hpre
    hpost hQ₁ hQ₃ grp prover hmatch

/-- **One key switch authorization publication by a byte prover against the exact check, from
the satisfaction predicate of the specification.** It is
`keySwitchKey_publication_exact_lanePads_finite_security_of_holds` with the same three
instances as `keySwitchKey_publication_finite_security_of_satisfies`, and the same hypotheses:
`hR`, `hplain`, `hw`, the observer's query budgets and `Matches` for the attempt of the exact
check.

`hR` is proved for the sections of no key, and `Matches` for no byte prover; for a byte
prover that follows the Rust, `Matches` is false as the transcript of the model stands (by
reading, module text). The exact check is a classical decision, so the simulator is a law,
not a program. This is a statement about
the model; it says nothing about the Rust prover. -/
theorem keySwitchKey_publication_exact_lanePads_finite_security_of_satisfies
    (inst : Stmt → ByteArray) (inputs grid values : Wit → ByteArray)
    (gateWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      List F128 → ℕ → F128)
    (bindWeight : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      List (Event (Profile.keySwitchKey slackBits) PallasBaseField Fp64.Fq2) → ℕ → F128)
    (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
    (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128)
      (Chunk (sorts PallasBaseField Fp64.Fq2)) F128 → List UInt8)
    (stmt head : List (List UInt8))
    (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
    (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
    (frame : List UInt8 → List (List UInt8))
    {s : Spec.Sections} {e : Spec.Expansion} {R : Spec.Relation}
    (hR : Spec.checkRelation .ks s e = .ok R)
    (hplain : R.plain = true)
    {x : Stmt} {w : Wit} (hw : ksSatisfies s e inst inputs grid values x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyAttemptChk (chk := PublicCheck.exact keySwitchS) slackBits (unitReading
      Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual RustBasis.rho
      g (gridData grid) R.slots.size (fun _ => limbs R) (fun cx e => RelationModel.gate R (ksPublic
      R inst cx.stmt) e) (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser)
      (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂)
      (capFrame frame) (ksSatisfies s e inst inputs grid values) x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyAttemptChk (chk := PublicCheck.exact keySwitchS) slackBits (unitReading
      Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual RustBasis.rho
      g (gridData grid) R.slots.size (fun _ => limbs R) (fun cx e => RelationModel.gate R (ksPublic
      R inst cx.stmt) e) (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser)
      (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂)
      (capFrame frame) (ksSatisfies s e inst inputs grid values) x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyAttemptChk (chk := PublicCheck.exact keySwitchS) slackBits (unitReading Stmt
        Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual RustBasis.rho g
        (gridData grid) R.slots.size (fun _ => limbs R) (fun cx e => RelationModel.gate R (ksPublic
        R inst cx.stmt) e) (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer
        ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂)
        (capFrame frame) (ksSatisfies s e inst inputs grid values) x w).bytesLaw pre prover post)
      (keySwitchKeyProfileSimGameChk (chk := PublicCheck.exact keySwitchS) slackBits (unitReading
        Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
        RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R) (fun cx e =>
        RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R) gateWeight
        bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr)
        (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) x 1 pre (encodedPost grp post))
      (2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_publication_exact_lanePads_finite_security_of_holds slackBits fq2 g (gridData grid)
    (ksPublic R inst) gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
    (Satisfies := ksSatisfies s e inst inputs grid values) hR hplain
    (fun _ _ h => holds_of_satisfies (Spec.checkRelation_eq_ok.mp hR).1 hplain h) hw hpre
    hpost hQ₁ hQ₃ grp prover hmatch

end Satisfies

end PQZcash.Hinoki.TraceRefinement.Internal.Fixed
