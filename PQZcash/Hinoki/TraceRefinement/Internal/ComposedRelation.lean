module
public import PQZcash.Hinoki.TraceRefinement.Internal.ComposedFree
public import PQZcash.Hinoki.ZK.RelationFacts

@[expose] public section

/-!
# One publication of a byte prover, for a relation that the checker read

`Composed.lean` and `ComposedFree.lean` state the one-publication bounds from a circuit record
with ten hypotheses. This file restates them for the limbs and the binary circuit of a relation
record `R` that `Spec.checkRelation` returned for given sections and expansion. Eight of the
ten hypotheses are then theorems (`keySwitchKeyCircuitFacts_of_relation`,
`joinSplit2CircuitFacts_of_relation`): the trace-dual basis, at the basis of the Rust, and the
seven dimension facts. The two that remain are the fields of `KeySwitchKeyRelationFacts` and
`JoinSplit2RelationFacts`.

## Results

With `hR : Spec.checkRelation c s e = .ok R`, the two facts, `Satisfies x w`, the observer's
query budgets and `Matches`:

* `keySwitchKey_publication_finite_security_of_relation`: the bound of
  `keySwitchKey_publication_finite_security_of_facts`.
* `keySwitchKey_publication_exact_lanePads_finite_security_of_relation`: the bound of
  `keySwitchKey_publication_exact_lanePads_finite_security_of_facts`, against the exact check.
* `joinSplit2_rust_publication_finite_security_of_relation`: the bound of
  `joinSplit2_rust_publication_finite_security_of_facts`.

For the key switch authorization the two facts follow from one statement about the record,
`RelationModel.Holds` on the bits of every satisfying witness, when the record has no bit
product and no selection:

* `keySwitchKey_publication_finite_security_of_holds`,
  `keySwitchKey_publication_exact_lanePads_finite_security_of_holds`: the two bounds above with
  the gate `RelationModel.gate` and the hypothesis `Holds` in place of the two facts.

## What is not shown

`hR` is an equation between Lean terms. It is not proved for the sections of any key: the
sections of the pinned keys are megabytes of bytes that no theorem evaluates, and the checker
evaluates `checkRelation` on a capture outside the kernel. Nothing here relates `R` to
`Spec.measure`, `Spec.Preprocesses` or `Spec.Satisfies`, so nothing here says that `R` is the
relation whose key digest is pinned. The two remaining facts, and `Holds`, are proved for the
relation of no key, and `Matches` for no byte prover. These are statements about the model.

Every proof in this file uses only the second half of `hR`, the test `R.WF`. The reader
`parse` is in the statements to name where `R` comes from. A wrong `parse` therefore cannot
make one of these theorems false; it can only make false the reading that `R` is the relation
of the key.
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

section Fixed

variable {Stmt Wit : Type} (slackBits : ℕ) (fq2 : Block → Fp64.Fq2) (g : F128ˣ)
  (data : Stmt → Wit → ℕ → Bool)

/-- **One key switch authorization publication by a byte prover, for a relation that the
checker read.** It is `keySwitchKey_publication_finite_security_of_facts` at the basis of the
Rust and at the slots, limbs and binary circuit of the relation `R` that `Spec.checkRelation`
returned for the sections `s` and the expansion `e`. The dimension hypotheses of the circuit
record are proved from the test. The hypotheses left are `hR`, the two facts of
`KeySwitchKeyRelationFacts`, `Satisfies x w`, the observer's query budgets and `Matches`.

`hR` is proved for the sections of no key, the two facts for no relation and `Matches` for no
byte prover. The first term `2601 / 10 ^ 4` of the bound makes it weak. This is a statement
about the model; it says nothing about the Rust prover. -/
theorem keySwitchKey_publication_finite_security_of_relation
    (gate : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      (Fin 11 → PallasBaseField) → Gate PallasBaseField)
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
    {Satisfies : Stmt → Wit → Prop} {s : Spec.Sections} {e : Spec.Expansion}
    {R : Spec.Relation}
    (hR : Spec.checkRelation .ks s e = .ok R)
    (facts : KeySwitchKeyRelationFacts (Hd := Unit) Satisfies data R gate)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyAttempt slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit
      RustBasis.coord RustBasis.basis RustBasis.dual RustBasis.rho g data R.slots.size
      (fun _ => limbs R) gate (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂
      (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
      (capHdrO hdrO₂) (capFrame frame) Satisfies x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyAttempt slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit
      RustBasis.coord RustBasis.basis RustBasis.dual RustBasis.rho g data R.slots.size
      (fun _ => limbs R) gate (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂
      (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
      (capHdrO hdrO₂) (capFrame frame) Satisfies x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyAttempt slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord
        RustBasis.basis RustBasis.dual RustBasis.rho g data R.slots.size (fun _ => limbs R) gate
        (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
        (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame)
        Satisfies x w).bytesLaw pre prover post)
      (keySwitchKeyProfileSimGame slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit
        RustBasis.coord RustBasis.basis RustBasis.dual RustBasis.rho g data R.slots.size
        (fun _ => limbs R) gate (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂
        (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
        (capHdrO hdrO₂) (capFrame frame) x 1 pre (encodedPost grp post))
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_publication_finite_security_of_facts slackBits fq2 _ _ _ _ g data _ _ _ _ gateWeight
    bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
    (keySwitchKeyCircuitFacts_of_relation (Spec.checkRelation_eq_ok.mp hR).2 facts) hw hpre hpost
    hQ₁ hQ₃ grp prover hmatch

/-- **One key switch authorization publication by a byte prover against the exact check, for a
relation that the checker read.** It is
`keySwitchKey_publication_exact_lanePads_finite_security_of_facts` at the basis of the Rust and
at the slots, limbs and binary circuit of the relation `R` that `Spec.checkRelation` returned.
The hypotheses left are `hR`, the two facts of `KeySwitchKeyRelationFacts`, `Satisfies x w`,
the observer's query budgets and `Matches` for the attempt of the exact check.

`hR` is proved for the sections of no key, the two facts for no relation and `Matches` for no
byte prover. The exact check is a classical decision, so the simulator is a law, not a program.
This is a statement about the model; it says nothing about the Rust prover. -/
theorem keySwitchKey_publication_exact_lanePads_finite_security_of_relation
    (gate : Ctx Stmt (Unit × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      (Fin 11 → PallasBaseField) → Gate PallasBaseField)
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
    {Satisfies : Stmt → Wit → Prop} {s : Spec.Sections} {e : Spec.Expansion}
    {R : Spec.Relation}
    (hR : Spec.checkRelation .ks s e = .ok R)
    (facts : KeySwitchKeyRelationFacts (Hd := Unit) Satisfies data R gate)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyAttemptChk (chk := PublicCheck.exact keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g data R.slots.size (fun _ => limbs R) gate (fun _ => circuit F128 R) gateWeight
      bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr)
      (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) Satisfies x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyAttemptChk (chk := PublicCheck.exact keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g data R.slots.size (fun _ => limbs R) gate (fun _ => circuit F128 R) gateWeight
      bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr)
      (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) Satisfies x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyAttemptChk (chk := PublicCheck.exact keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g data R.slots.size (fun _ => limbs R) gate
        (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
        (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame)
        Satisfies x w).bytesLaw pre prover post)
      (keySwitchKeyProfileSimGameChk (chk := PublicCheck.exact keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g data R.slots.size (fun _ => limbs R) gate
        (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
        (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) x
        1 pre (encodedPost grp post))
      (2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_publication_exact_lanePads_finite_security_of_facts slackBits fq2 _ _ _ _ g data _ _
    _ _ gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
    (keySwitchKeyCircuitFacts_of_relation (Spec.checkRelation_eq_ok.mp hR).2 facts) hw hpre hpost
    hQ₁ hQ₃ grp prover hmatch

/-- **One JS2 publication by a byte prover at the Rust's Pallas pad order, for a relation that
the checker read.** It is `joinSplit2_rust_publication_finite_security_of_facts` at the basis
of the Rust and at the slots, limbs and binary circuit of the relation `R` that
`Spec.checkRelation` returned. The hypotheses left are `hR`, the two facts of
`JoinSplit2RelationFacts`, `Satisfies x w`, the observer's query budgets and `Matches`.

`hR` is proved for the sections of no key, the two facts for no relation and `Matches` for no
byte prover. This is a statement about the model; it says nothing about the Rust prover. -/
theorem joinSplit2_rust_publication_finite_security_of_relation
    (gate : Ctx Stmt (Unit × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) →
      (Fin 15 → PallasBaseField) → Gate PallasBaseField)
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
    {Satisfies : Stmt → Wit → Prop} {s : Spec.Sections} {e : Spec.Expansion}
    {R : Spec.Relation}
    (hR : Spec.checkRelation .js2 s e = .ok R)
    (facts : JoinSplit2RelationFacts (Hd := Unit) Satisfies data R gate)
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (joinSplit2RustAttempt slackBits (unitReading Stmt Geometry.joinSplit2) fq2 Unit
      RustBasis.coord RustBasis.basis RustBasis.dual RustBasis.rho g data R.slots.size
      (fun _ => limbs R) gate (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂
      (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
      (capHdrO hdrO₂) (capFrame frame) Satisfies x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (joinSplit2RustAttempt slackBits (unitReading Stmt Geometry.joinSplit2) fq2 Unit
      RustBasis.coord RustBasis.basis RustBasis.dual RustBasis.rho g data R.slots.size
      (fun _ => limbs R) gate (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂
      (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
      (capHdrO hdrO₂) (capFrame frame) Satisfies x w).Matches prover grp) :
    EventClose
      ((joinSplit2RustAttempt slackBits (unitReading Stmt Geometry.joinSplit2) fq2 Unit
        RustBasis.coord RustBasis.basis RustBasis.dual RustBasis.rho g data R.slots.size
        (fun _ => limbs R) gate (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂
        (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁)
        (capHdrO hdrO₂) (capFrame frame) Satisfies x w).bytesLaw pre prover post)
      (joinSplit2OrderSimGame slackBits (joinSplit2RustOrder slackBits)
        (unitReading Stmt Geometry.joinSplit2) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g data R.slots.size (fun _ => limbs R) gate
        (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
        (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) x
        1 pre (encodedPost grp post))
      (101 / 10 ^ 6 + 1 / 2 ^ 149 + 1 / 2 ^ 149) :=
  joinSplit2_rust_publication_finite_security_of_facts slackBits fq2 _ _ _ _ g data _ _ _ _
    gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
    (joinSplit2CircuitFacts_of_relation (Spec.checkRelation_eq_ok.mp hR).2 facts) hw hpre hpost hQ₁
    hQ₃ grp prover hmatch

/-- **One key switch authorization publication by a byte prover, for a relation that holds on
the witness.** It is `keySwitchKey_publication_finite_security_of_relation` with the gate
`RelationModel.gate` of the relation and the two facts proved from `RelationModel.Holds`
(`keySwitchKeyRelationFacts_of_holds`). The circuit record is reduced to three hypotheses
about the compiled relation, `hR`, `hplain` and `hholds`; none of them is proved for a key.
The hypotheses are: `hR`, that `Spec.checkRelation` returned `R` for the sections; `hplain`,
that `R` has no bit product and no selection; `hholds`, that the equations, gates and bindings
of `R` hold on the bits `data x w` of every satisfying pair, with the public cells `pub x`;
`Satisfies x w`; the observer's query budgets; and `Matches`.

`hR` is proved for the sections of no key, `hholds` for the relation of no key, and
`Matches` for no byte prover. The first term `2601 / 10 ^ 4` of the bound makes it weak. This
is a statement about the model; it says nothing about the Rust prover. -/
theorem keySwitchKey_publication_finite_security_of_holds
    (pub : Stmt → ℕ → PallasBaseField)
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
    {Satisfies : Stmt → Wit → Prop} {s : Spec.Sections} {e : Spec.Expansion}
    {R : Spec.Relation}
    (hR : Spec.checkRelation .ks s e = .ok R)
    (hplain : R.plain = true)
    (hholds : ∀ x w, Satisfies x w → RelationModel.Holds R (pub x) (data x w))
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyAttempt slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit
      RustBasis.coord RustBasis.basis RustBasis.dual RustBasis.rho g data R.slots.size
      (fun _ => limbs R) (fun cx e => RelationModel.gate R (pub cx.stmt) e)
      (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
      (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame)
      Satisfies x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyAttempt slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit
      RustBasis.coord RustBasis.basis RustBasis.dual RustBasis.rho g data R.slots.size
      (fun _ => limbs R) (fun cx e => RelationModel.gate R (pub cx.stmt) e)
      (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
      (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame)
      Satisfies x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyAttempt slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord
        RustBasis.basis RustBasis.dual RustBasis.rho g data R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (pub cx.stmt) e) (fun _ => circuit F128 R) gateWeight
        bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr)
        (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) Satisfies x w).bytesLaw pre prover post)
      (keySwitchKeyProfileSimGame slackBits (unitReading Stmt Geometry.keySwitch) fq2 Unit
        RustBasis.coord RustBasis.basis RustBasis.dual RustBasis.rho g data R.slots.size
        (fun _ => limbs R) (fun cx e => RelationModel.gate R (pub cx.stmt) e)
        (fun _ => circuit F128 R) gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO)
        (capAll stmt) (capAll head) (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) x
        1 pre (encodedPost grp post))
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_publication_finite_security_of_relation slackBits fq2 g data _ gateWeight bindWeight
    paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame hR
    (keySwitchKeyRelationFacts_of_holds pub hplain (Spec.checkRelation_eq_ok.mp hR).2 hholds) hw
    hpre hpost hQ₁ hQ₃ grp prover hmatch

/-- **One key switch authorization publication by a byte prover against the exact check, for a
relation that holds on the witness.** It is
`keySwitchKey_publication_exact_lanePads_finite_security_of_relation` with the gate
`RelationModel.gate` of the relation and the two facts proved from `RelationModel.Holds`. The
hypotheses are `hR`, `hplain`, `hholds`, `Satisfies x w`, the observer's query budgets and
`Matches` for the attempt of the exact check, as in
`keySwitchKey_publication_finite_security_of_holds`.

`hR` is proved for the sections of no key, `hholds` for the relation of no key, and
`Matches` for no byte prover. The exact check is a classical decision, so the simulator is a
law, not a program. This is a statement about the model; it says nothing about the Rust
prover. -/
theorem keySwitchKey_publication_exact_lanePads_finite_security_of_holds
    (pub : Stmt → ℕ → PallasBaseField)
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
    {Satisfies : Stmt → Wit → Prop} {s : Spec.Sections} {e : Spec.Expansion}
    {R : Spec.Relation}
    (hR : Spec.checkRelation .ks s e = .ok R)
    (hplain : R.plain = true)
    (hholds : ∀ x w, Satisfies x w → RelationModel.Holds R (pub x) (data x w))
    {x : Stmt} {w : Wit} (hw : Satisfies x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyAttemptChk (chk := PublicCheck.exact keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g data R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (pub cx.stmt) e) (fun _ => circuit F128 R) gateWeight
      bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr)
      (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) Satisfies x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyAttemptChk (chk := PublicCheck.exact keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g data R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (pub cx.stmt) e) (fun _ => circuit F128 R) gateWeight
      bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr)
      (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) Satisfies x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyAttemptChk (chk := PublicCheck.exact keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g data R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (pub cx.stmt) e) (fun _ => circuit F128 R) gateWeight
        bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr)
        (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) Satisfies x w).bytesLaw pre prover post)
      (keySwitchKeyProfileSimGameChk (chk := PublicCheck.exact keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g data R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (pub cx.stmt) e) (fun _ => circuit F128 R) gateWeight
        bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head) (capHdr hdr)
        (capHdrO hdrO₁) (capHdrO hdrO₂) (capFrame frame) x 1 pre (encodedPost grp post))
      (2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) :=
  keySwitchKey_publication_exact_lanePads_finite_security_of_relation slackBits fq2 g data _
    gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame hR
    (keySwitchKeyRelationFacts_of_holds pub hplain (Spec.checkRelation_eq_ok.mp hR).2 hholds) hw
    hpre hpost hQ₁ hQ₃ grp prover hmatch

end Fixed

end PQZcash.Hinoki.TraceRefinement.Internal.Fixed
