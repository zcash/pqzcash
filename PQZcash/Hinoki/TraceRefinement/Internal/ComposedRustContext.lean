module

public import PQZcash.Hinoki.TraceRefinement.Internal.ComposedFirstUpperSpare
public import PQZcash.Hinoki.ZK.LayoutReplayContext

@[expose] public section

/-!
# One publication at key switch authorization at the strings of the Rust, with the context sample

`ComposedRustStrings.lean` states one publication at key switch authorization at the framers
of the strings of the Rust by their lengths. Its games have no sample at the end of the ring
switch, where the Rust samples the context of the opening (`pcs/mod.rs:719-723`, called at
`:445`, at common `2aba31a01`). This file states the same two statements for the games with
spare blocks (`ComposedFirstUpperSpare.lean`) at the record `Recovery.keySwitchContext`: one
spare block after the last round of the step list, and sites with a sample of 32 bytes at the
end of the ring-switch chain, which the opening chain absorbs as its context. The framer of
the first stage is `LayoutReplay.ksContextCuts₁`, whose table has an entry with no string for
the sample. These are the statements whose model transcript has the shape `rust-context` of
the layout replay, by reading: no lemma ties a shape file to a game.

## The numbers, next to those of `ComposedRustStrings.lean`

| | without the context sample | with it |
|---|---|---|
| blocks of streams of the step list | 603 | 604 |
| hypothesis of the zero-knowledge statement | `R₀.nh + 603 ≤ 2 ^ 16` | `R₀.nh + 604 ≤ 2 ^ 16` |
| blocks of the transcript oracle in an attempt | `b` | `b + 3` |
| zero knowledge | `1 / 2 ^ 152` | `1 / 2 ^ 152` |
| publication, pruned check | `2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152` | the same |
| publication, exact check | `2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152` | the same |

The number `1 / 2 ^ 152` does not move because the bound on the blocks of an attempt is taken
at `2 ^ 16` blocks of streams, which both satisfy, and no coin of the designed prover reads the
new block.

## What is and is not claimed

Each statement is an instance of one of `ComposedFirstUpperSpare.lean`, with the same bound,
and claims what that one claims at this record and these framers. `Matches` stays a hypothesis
and stays false for a byte prover that follows the Rust: prime sampling, the digest handed to
the ring switch and Fp64 sampling differ, the headers are parameters, and no serialisation is
given with which the message of a step is the strings of the Rust. The caps of the searches
are the model's. Only the key switch authorization has these statements. The statements of
`ComposedRustStrings.lean` are kept as they are.

The first two statements are at `rustOpeningEntries`, the first opening of the Rust before
upstream #1511; against the Rust at common `2e9acf38a` its siblings, which the Rust no longer
absorbs, are one more difference. The last two,
`keySwitchKey_rustRowsContext_publication_finite_security_of_satisfies` and its form at the
exact check, are the same statements at `rustRowsOpeningEntries`, the rows alone, with the
same bounds.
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

section RustContext

variable {Stmt Wit : Type} (slackBits : ℕ) (fq2 : Block → Fp64.Fq2) (g : F128ˣ)

/-- **One publication at key switch authorization at the strings of the Rust by their lengths, with
the context sample of the ring switch**, at the pruned check:
`keySwitchKey_rustOpeningSpare_publication_finite_security_of_satisfies` at the record
`keySwitchContext` and the framers `LayoutReplay.ksContextCuts₁`, `ksCuts₂`, `ksCuts₃`. It is the
statement of `keySwitchKey_rustStrings_publication_finite_security_of_satisfies` for games whose
ring-switch chain ends with a sample of 32 bytes, which the opening chain absorbs as its context, as
the Rust has it (`pcs/mod.rs:719-723`, called at `:445`, at common `2aba31a01`). The bound is the
same.

The numbers next to those of that statement. The games have `604` blocks of streams of the step list
where they had `603`, the spare block after the last round (`keySwitchContext_roundBlocks`); an
attempt reads three more blocks of the transcript oracle; the table of the framer of the first stage
has one more entry, with no string. The hypothesis on the number of blocks is discharged here as it
is there (`KeySwitchSpare.le`).

**`Matches` is still false for a byte prover that follows the Rust**, by reading both sources and
not by a theorem. Four of the listed differences remain: prime sampling, the digest of the reduction
transcript handed to the ring switch, Fp64 sampling, and the absorbs that are not messages. The last
is narrowed and not removed: the strings have the lengths of the Rust, read from captures, and not
its bytes. `Framer.cuts` fills a message that is too short with zero bytes and drops what is left of
a longer one, and the strings are a cut of the message only when `ser` gives a message of exactly
the total length of the step (`flatten_cutTo`); no such `ser` is given. The headers are parameters,
and none that gives the strings of the Rust is written. The caps of the searches are of the model
alone. That the context sample is no longer a difference is by reading both sources: the model has a
sample of 32 bytes where the Rust has one, and its opening chain absorbs the bytes of that sample.

A reader may conclude: a byte prover that publishes the proof of the designed prover of these games,
with the pruned check, on every table on which that prover publishes, is within this bound of a
simulator that reads the statement alone, for a relation record that the checker of the
specification accepts and a pair that satisfies the specification, when the chains absorb strings of
these lengths. Nothing else. The first term `2601 / 10 ^ 4` is the model's bound on an attempt that
publishes nothing and makes the bound weak;
`keySwitchKey_rustContext_publication_exact_lanePads_finite_security_of_satisfies` has `2 / 10 ^ 30`
in its place. That the prover of the Rust absorbs strings of these lengths and samples at these
steps is measured on four captures by `hinoki-check layout` at the instance `rust-context` and is no
theorem. This is a statement about the model; it says nothing about the Rust prover. Nothing on
soundness. -/
theorem keySwitchKey_rustContext_publication_finite_security_of_satisfies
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
    (prover : (keySwitchKeyFirstUpperSpareAttempt keySwitchContext rustOpeningEntries
      (chk := PublicCheck.pruned keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) ksContextCuts₁ ksCuts₂ ksCuts₃
      (ksSatisfies s e inst inputs grid values) x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperSpareAttempt keySwitchContext rustOpeningEntries
      (chk := PublicCheck.pruned keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) ksContextCuts₁ ksCuts₂ ksCuts₃
      (ksSatisfies s e inst inputs grid values) x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperSpareAttempt keySwitchContext rustOpeningEntries
        (chk := PublicCheck.pruned keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) ksContextCuts₁ ksCuts₂ ksCuts₃
        (ksSatisfies s e inst inputs grid values) x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperSpareProfileSimGameChk (spareAt [602])
          keySwitchKeyContextSites rustOpeningEntries
        (chk := PublicCheck.pruned keySwitchS)
          slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂)
        ksContextCuts₁ ksCuts₂ ksCuts₃ x 1 pre (encodedPost grp post))
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) := by
  apply keySwitchKey_rustOpeningSpare_publication_finite_security_of_satisfies keySwitchContext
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

/-- **One publication at key switch authorization at the strings of the Rust by their lengths, with
the context sample of the ring switch**, at the exact check:
`keySwitchKey_rustOpeningSpare_publication_exact_lanePads_finite_security_of_satisfies` at the
record `keySwitchContext` and the framers `LayoutReplay.ksContextCuts₁`, `ksCuts₂`, `ksCuts₃`. It is
the statement of `keySwitchKey_rustStrings_publication_exact_lanePads_finite_security_of_satisfies`
for games whose ring-switch chain ends with a sample of 32 bytes, which the opening chain absorbs as
its context, as the Rust has it (`pcs/mod.rs:719-723`, called at `:445`, at common `2aba31a01`). The
bound is the same.

The numbers next to those of that statement. The games have `604` blocks of streams of the step list
where they had `603`, the spare block after the last round (`keySwitchContext_roundBlocks`); an
attempt reads three more blocks of the transcript oracle; the table of the framer of the first stage
has one more entry, with no string. The hypothesis on the number of blocks is discharged here as it
is there (`KeySwitchSpare.le`).

**`Matches` is still false for a byte prover that follows the Rust**, by reading both sources and
not by a theorem. Four of the listed differences remain: prime sampling, the digest of the reduction
transcript handed to the ring switch, Fp64 sampling, and the absorbs that are not messages. The last
is narrowed and not removed: the strings have the lengths of the Rust, read from captures, and not
its bytes. `Framer.cuts` fills a message that is too short with zero bytes and drops what is left of
a longer one, and the strings are a cut of the message only when `ser` gives a message of exactly
the total length of the step (`flatten_cutTo`); no such `ser` is given. The headers are parameters,
and none that gives the strings of the Rust is written. The caps of the searches are of the model
alone. That the context sample is no longer a difference is by reading both sources: the model has a
sample of 32 bytes where the Rust has one, and its opening chain absorbs the bytes of that sample.

A reader may conclude: a byte prover that publishes the proof of the designed prover of these games,
with the exact check, on every table on which that prover publishes, is within this bound of a
simulator that reads the statement alone, for a relation record that the checker of the
specification accepts and a pair that satisfies the specification, when the chains absorb strings of
these lengths. Nothing else. The first term `2 / 10 ^ 30` is the model's bound on an attempt that
publishes nothing at the exact check. The reference game at the exact check is a law, not an
execution. That the prover of the Rust absorbs strings of these lengths and samples at these steps
is measured on four captures by `hinoki-check layout` at the instance `rust-context` and is no
theorem. This is a statement about the model; it says nothing about the Rust prover. Nothing on
soundness. -/
theorem keySwitchKey_rustContext_publication_exact_lanePads_finite_security_of_satisfies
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
    (prover : (keySwitchKeyFirstUpperSpareAttempt keySwitchContext rustOpeningEntries
      (chk := PublicCheck.exact keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) ksContextCuts₁ ksCuts₂ ksCuts₃
      (ksSatisfies s e inst inputs grid values) x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperSpareAttempt keySwitchContext rustOpeningEntries
      (chk := PublicCheck.exact keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) ksContextCuts₁ ksCuts₂ ksCuts₃
      (ksSatisfies s e inst inputs grid values) x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperSpareAttempt keySwitchContext rustOpeningEntries
        (chk := PublicCheck.exact keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) ksContextCuts₁ ksCuts₂ ksCuts₃
        (ksSatisfies s e inst inputs grid values) x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperSpareProfileSimGameChk (spareAt [602])
          keySwitchKeyContextSites rustOpeningEntries
        (chk := PublicCheck.exact keySwitchS)
          slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂)
        ksContextCuts₁ ksCuts₂ ksCuts₃ x 1 pre (encodedPost grp post))
      (2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) := by
  apply keySwitchKey_rustOpeningSpare_publication_exact_lanePads_finite_security_of_satisfies
      keySwitchContext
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

/-- **One publication at key switch authorization at the strings of the Rust by their lengths, with
the context sample of the ring switch and the first opening absorbing its rows alone**, at the
pruned check: `keySwitchKey_firstUpperSpare_publication_finite_security_of_satisfies` at the
record `keySwitchContext`, the entries `rustRowsOpeningEntries` and the framers
`LayoutReplay.ksContextCuts₁`, `ksCuts₂`, `ksCuts₃`. It is
`keySwitchKey_rustContext_publication_finite_security_of_satisfies` with the first opening
framed as the Rust frames it after upstream #1511: one string of the opened rows and no
siblings (`pcs/beep/mod.rs:1143`, `:1849`, `:1876-1882` at common `2e9acf38a`). The bound is the
same: the entries enter the proof through `short_rustRowsOpeningEntries` alone.

The profile is that without the flag, so the games are the protocol before #1474 with the
first opening of the protocol after #1511; no pin of the Rust has both. The other differences
from the transcript of the Rust are those of `keySwitchKey_rustContext_publication_…`: prime
sampling, the digest handed to the ring switch, Fp64 sampling and the absorbs that are not
messages (narrowed to lengths read from captures of the Rust before #1474 and #1511). The caps
of the searches are of the model alone. `Matches` is proved for no byte prover. The first term
`2601 / 10 ^ 4` is the model's bound on an attempt of the reference game at the pruned check
that publishes nothing; the statement at the exact check has `2 / 10 ^ 30` in its place. This is
a statement about the model; it says nothing about the Rust prover. Nothing on soundness. -/
theorem keySwitchKey_rustRowsContext_publication_finite_security_of_satisfies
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
    (prover : (keySwitchKeyFirstUpperSpareAttempt keySwitchContext rustRowsOpeningEntries
      (chk := PublicCheck.pruned keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) ksContextCuts₁ ksCuts₂ ksCuts₃
      (ksSatisfies s e inst inputs grid values) x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperSpareAttempt keySwitchContext rustRowsOpeningEntries
      (chk := PublicCheck.pruned keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) ksContextCuts₁ ksCuts₂ ksCuts₃
      (ksSatisfies s e inst inputs grid values) x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperSpareAttempt keySwitchContext rustRowsOpeningEntries
        (chk := PublicCheck.pruned keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) ksContextCuts₁ ksCuts₂ ksCuts₃
        (ksSatisfies s e inst inputs grid values) x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperSpareProfileSimGameChk (spareAt [602])
          keySwitchKeyContextSites rustRowsOpeningEntries
        (chk := PublicCheck.pruned keySwitchS)
          slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂)
        ksContextCuts₁ ksCuts₂ ksCuts₃ x 1 pre (encodedPost grp post))
      (2601 / 10 ^ 4 + 1 / 2 ^ 152 + 1 / 2 ^ 152) := by
  apply keySwitchKey_firstUpperSpare_publication_finite_security_of_satisfies
    keySwitchContext rustRowsOpeningEntries WorkChainLayout.short_rustRowsOpeningEntries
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

/-- **One publication at key switch authorization at the strings of the Rust by their lengths, with
the context sample of the ring switch and the first opening absorbing its rows alone**, at the
exact check: `keySwitchKey_firstUpperSpare_publication_exact_lanePads_finite_security_of_satisfies`
at the record `keySwitchContext`, the entries `rustRowsOpeningEntries` and the framers
`LayoutReplay.ksContextCuts₁`, `ksCuts₂`, `ksCuts₃`. It is
`keySwitchKey_rustContext_publication_exact_lanePads_finite_security_of_satisfies` with the
first opening framed as the Rust frames it after upstream #1511: one string of the opened rows
and no siblings (`pcs/beep/mod.rs:1143`, `:1849`, `:1876-1882` at common `2e9acf38a`). The bound
is the same.

The profile is that without the flag, so the games are the protocol before #1474 with the
first opening of the protocol after #1511; no pin of the Rust has both. The other differences
from the transcript of the Rust are those of `keySwitchKey_rustContext_publication_…`: prime
sampling, the digest handed to the ring switch, Fp64 sampling and the absorbs that are not
messages (narrowed to lengths read from captures of the Rust before #1474 and #1511). The caps
of the searches are of the model alone. `Matches` is proved for no byte prover. The first term
`2 / 10 ^ 30` is the model's bound on an attempt that publishes nothing at the exact check. This
is a statement about the model; it says nothing about the Rust prover. Nothing on soundness. -/
theorem keySwitchKey_rustRowsContext_publication_exact_lanePads_finite_security_of_satisfies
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
    (prover : (keySwitchKeyFirstUpperSpareAttempt keySwitchContext rustRowsOpeningEntries
      (chk := PublicCheck.exact keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) ksContextCuts₁ ksCuts₂ ksCuts₃
      (ksSatisfies s e inst inputs grid values) x w).Ω →
      Digest → Blake2sComp (Option ByteArray))
    (hmatch : (keySwitchKeyFirstUpperSpareAttempt keySwitchContext rustRowsOpeningEntries
      (chk := PublicCheck.exact keySwitchS) slackBits
      (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
      (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
      gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
      (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) ksContextCuts₁ ksCuts₂ ksCuts₃
      (ksSatisfies s e inst inputs grid values) x w).Matches prover grp) :
    EventClose
      ((keySwitchKeyFirstUpperSpareAttempt keySwitchContext rustRowsOpeningEntries
        (chk := PublicCheck.exact keySwitchS) slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂) ksContextCuts₁ ksCuts₂ ksCuts₃
        (ksSatisfies s e inst inputs grid values) x w).bytesLaw pre prover post)
      (keySwitchKeyFirstUpperSpareProfileSimGameChk (spareAt [602])
          keySwitchKeyContextSites rustRowsOpeningEntries
        (chk := PublicCheck.exact keySwitchS)
          slackBits
        (unitReading Stmt Geometry.keySwitch) fq2 Unit RustBasis.coord RustBasis.basis
        RustBasis.dual RustBasis.rho g (gridData grid) R.slots.size (fun _ => limbs R)
        (fun cx e => RelationModel.gate R (ksPublic R inst cx.stmt) e) (fun _ => circuit F128 R)
        gateWeight bindWeight paths₁ paths₂ (capSer ser) (capSer serO) (capAll stmt) (capAll head)
        (capHdr hdr) (capHdrO hdrO₁) (capHdrO hdrO₂)
        ksContextCuts₁ ksCuts₂ ksCuts₃ x 1 pre (encodedPost grp post))
      (2 / 10 ^ 30 + 1 / 2 ^ 152 + 1 / 2 ^ 152) := by
  apply keySwitchKey_firstUpperSpare_publication_exact_lanePads_finite_security_of_satisfies
    keySwitchContext rustRowsOpeningEntries WorkChainLayout.short_rustRowsOpeningEntries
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

end RustContext

end PQZcash.Hinoki.TraceRefinement.Internal.Fixed
