module

public import PQZcash.Hinoki.TraceRefinement.Internal.ComposedFirstUpper
public import PQZcash.Hinoki.ZK.LayoutReplay

@[expose] public section

/-!
# One publication at key switch authorization at the strings of the Rust by their lengths

The publication statements of `ComposedFirstUpper.lean` at `rustOpeningEntries` take any short
framers. This file states them at the framers `LayoutReplay.ksCuts₁`, `ksCuts₂`, `ksCuts₃`: the
framers that cut the message of a step into strings of the lengths that captures of the Rust prover
have at that step (`LayoutReplay.ksStrings`, `Framer.cuts`). These are the statements whose model
transcript has the shape `rust` of the layout replay, by reading: no lemma ties a shape file to a
game.

## What is and is not claimed

Each statement is an instance of one of `ComposedFirstUpper.lean`, with the same bound, and claims
what that one claims at these framers. Nothing here says that the strings of the Rust are these: the
lengths are read from captures and compared with captures. `Matches` stays a hypothesis and stays
false for a byte prover that follows the Rust: prime sampling, the context sample, the digest handed
to the ring switch and Fp64 sampling differ, the headers are parameters, and no serialisation is
given with which the message of a step is the strings of the Rust. The absorbs that are not messages
are narrowed to their lengths and not removed: `Framer.cuts` fills a message that is too short with
zero bytes and drops what is left of a longer one, so the strings are a cut of the message of the
step only for a serialisation that gives exactly the total length of the step (`flatten_cutTo`).
The caps of the searches are the model's. Only the key switch authorization has these statements.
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
open PQZcash.Hinoki.ZK.LayoutReplay

section RustStrings

variable {Stmt Wit : Type} (slackBits : ℕ) (fq2 : Block → Fp64.Fq2) (g : F128ˣ)

/-- **One publication at key switch authorization at the strings of the Rust by their lengths**, at
the pruned check: `keySwitchKey_rustOpening_publication_finite_security_of_satisfies` at the framers
`LayoutReplay.ksCuts₁`, `ksCuts₂`, `ksCuts₃`. So the first opening adds `rustOpeningEntries` to the
transcript, and before a step the chain absorbs the message of the prover cut into strings of the
lengths of `LayoutReplay.ksStrings`. The games, the other hypotheses and the bound are those of that
statement; the hypotheses that the framers are short are `Framer.cuts_short`. The headers stay
parameters.

**`Matches` is still false for a byte prover that follows the Rust**, by reading both sources and
not by a theorem. Five of the listed differences remain: prime sampling, the context sample, the
digest of the reduction transcript handed to the ring switch, Fp64 sampling, and the absorbs that
are not messages. The last is narrowed and not removed: the strings have the lengths of the Rust,
read from captures, and not its bytes, so at these framers it is still a difference of bytes and a
reason for which `Matches` is false. `Framer.cuts` gives strings of the lengths of its table
whatever the message is (`cutTo`): it fills a message that is too short with zero bytes and drops
what is left of a longer one. So the chain absorbs zero bytes where the Rust absorbs a value that
the message of the step does not hold, as the 8 bytes of each accepted prime, and it drops the whole
message at a step whose list of lengths is empty, as a sample of the opening. The strings are a cut
of the message only when `ser` gives a message of exactly the total length of the step
(`flatten_cutTo`), and no serialisation `ser` is given with which that message is the strings of the
Rust. The headers are parameters, and none that gives the strings of the Rust is written. The caps
of the searches are of the model alone.

A reader may conclude: a byte prover that publishes the proof of the designed prover of these games,
with the pruned check, on every table on which that prover publishes, is within this bound of a
simulator that reads the statement alone, for a relation record that the checker of the
specification accepts and a pair that satisfies the specification, when the chains absorb strings of
these lengths. Nothing else. The first term `2601 / 10 ^ 4` is the model's bound on an attempt that
publishes nothing and makes the bound weak;
`keySwitchKey_rustStrings_publication_exact_lanePads_finite_security_of_satisfies` has `2 / 10 ^ 30`
in its place. That the prover of the Rust absorbs strings of these lengths at these steps is
measured on four captures by `hinoki-check layout` at the instance `rust` and is no theorem. This is
a statement about the model; it says nothing about the Rust prover. Nothing on soundness. -/
theorem keySwitchKey_rustStrings_publication_finite_security_of_satisfies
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
    {s : Spec.Sections} {e : Spec.Expansion} {R : Spec.Relation}
    (hR : Spec.checkRelation .ks s e = .ok R)
    (hplain : R.plain = true)
    {x : Stmt} {w : Wit} (hw : ksSatisfies s e inst inputs grid values x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyFirstUpperEncAttempt rustOpeningEntries
      (chk := PublicCheck.pruned keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) ksCuts₁ ksCuts₂ ksCuts₃
      (ksSatisfies s e inst inputs grid values) x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperEncAttempt rustOpeningEntries
      (chk := PublicCheck.pruned keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) ksCuts₁ ksCuts₂ ksCuts₃
      (ksSatisfies s e inst inputs grid values) x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperEncAttempt rustOpeningEntries
        (chk := PublicCheck.pruned keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) ksCuts₁ ksCuts₂ ksCuts₃
        (ksSatisfies s e inst inputs grid values) x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperEncProfileSimGameChk rustOpeningEntries
        (chk := PublicCheck.pruned keySwitchS)
          slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂)
        ksCuts₁ ksCuts₂ ksCuts₃ x 1 pre (encodedPost grp post))
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) := by
  apply keySwitchKey_rustOpening_publication_finite_security_of_satisfies
  case hf₁ => exact Framer.cuts_short _
  case hf₂ => exact Framer.cuts_short _
  case hf₃ => exact Framer.cuts_short _
  case hR => exact hR
  case hplain => exact hplain
  case hw => exact hw
  case hpre => exact hpre
  case hpost => exact hpost
  case hQ₁ => exact hQ₁
  case hQ₃ => exact hQ₃
  case hmatch => exact hmatch

/-- **One publication at key switch authorization at the strings of the Rust by their lengths**, at
the exact check: `keySwitchKey_rustOpening_publication_exact_lanePads_finite_security_of_satisfies`
at the framers `LayoutReplay.ksCuts₁`, `ksCuts₂`, `ksCuts₃`. So the first opening adds
`rustOpeningEntries` to the transcript, and before a step the chain absorbs the message of the
prover cut into strings of the lengths of `LayoutReplay.ksStrings`. The games, the other hypotheses
and the bound are those of that statement; the hypotheses that the framers are short are
`Framer.cuts_short`. The headers stay parameters.

**`Matches` is still false for a byte prover that follows the Rust**, by reading both sources and
not by a theorem. Five of the listed differences remain: prime sampling, the context sample, the
digest of the reduction transcript handed to the ring switch, Fp64 sampling, and the absorbs that
are not messages. The last is narrowed and not removed: the strings have the lengths of the Rust,
read from captures, and not its bytes, so at these framers it is still a difference of bytes and a
reason for which `Matches` is false. `Framer.cuts` gives strings of the lengths of its table
whatever the message is (`cutTo`): it fills a message that is too short with zero bytes and drops
what is left of a longer one. So the chain absorbs zero bytes where the Rust absorbs a value that
the message of the step does not hold, as the 8 bytes of each accepted prime, and it drops the whole
message at a step whose list of lengths is empty, as a sample of the opening. The strings are a cut
of the message only when `ser` gives a message of exactly the total length of the step
(`flatten_cutTo`), and no serialisation `ser` is given with which that message is the strings of the
Rust. The headers are parameters, and none that gives the strings of the Rust is written. The caps
of the searches are of the model alone.

A reader may conclude: a byte prover that publishes the proof of the designed prover of these games,
with the exact check, on every table on which that prover publishes, is within this bound of a
simulator that reads the statement alone, for a relation record that the checker of the
specification accepts and a pair that satisfies the specification, when the chains absorb strings of
these lengths. Nothing else. The first term `2 / 10 ^ 30` is the model's bound on an attempt that
publishes nothing, at the exact check. That the prover of the Rust absorbs strings of these lengths
at these steps is measured on four captures by `hinoki-check layout` at the instance `rust` and is
no theorem. This is a statement about the model; it says nothing about the Rust prover. Nothing on
soundness. -/
theorem keySwitchKey_rustStrings_publication_exact_lanePads_finite_security_of_satisfies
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
    {s : Spec.Sections} {e : Spec.Expansion} {R : Spec.Relation}
    (hR : Spec.checkRelation .ks s e = .ok R)
    (hplain : R.plain = true)
    {x : Stmt} {w : Wit} (hw : ksSatisfies s e inst inputs grid values x w)
    {Aux γ : Type} {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option ByteArray → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64)
    (grp : Grouping)
    (prover : (keySwitchKeyFirstUpperEncAttempt rustOpeningEntries
      (chk := PublicCheck.exact keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) ksCuts₁ ksCuts₂ ksCuts₃
      (ksSatisfies s e inst inputs grid values) x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperEncAttempt rustOpeningEntries
      (chk := PublicCheck.exact keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) ksCuts₁ ksCuts₂ ksCuts₃
      (ksSatisfies s e inst inputs grid values) x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperEncAttempt rustOpeningEntries
        (chk := PublicCheck.exact keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) ksCuts₁ ksCuts₂ ksCuts₃
        (ksSatisfies s e inst inputs grid values) x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperEncProfileSimGameChk rustOpeningEntries
        (chk := PublicCheck.exact keySwitchS)
          slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂)
        ksCuts₁ ksCuts₂ ksCuts₃ x 1 pre (encodedPost grp post))
      (2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) := by
  apply keySwitchKey_rustOpening_publication_exact_lanePads_finite_security_of_satisfies
  case hf₁ => exact Framer.cuts_short _
  case hf₂ => exact Framer.cuts_short _
  case hf₃ => exact Framer.cuts_short _
  case hR => exact hR
  case hplain => exact hplain
  case hw => exact hw
  case hpre => exact hpre
  case hpost => exact hpost
  case hQ₁ => exact hQ₁
  case hQ₃ => exact hQ₃
  case hmatch => exact hmatch

end RustStrings

end PQZcash.Hinoki.TraceRefinement.Internal.Fixed
