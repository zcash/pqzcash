module

public import PQZcash.Hinoki.ZK.KeyOpeningHiding
public import PQZcash.Hinoki.ZK.KeySwitchValidity.Opening

@[expose] public section

/-!
# Hiding given the check, at the key switch validity

`KeyOpeningHiding.lean` proves, for any opening of a key, that what the retrying prover
publishes has the law of a simulator that takes no witness, when the check of an attempt is the
pruned test. This file states that theorem at the opening of the key switch validity
(`KeySwitchValidity/Opening.lean`): its data layout and the three statements that the four
Recovery keys have there. No proof of a general theorem is repeated.

This is statement 1 of three that are kept apart: hiding given the check. It is exact and has no
probability. It says nothing about how often an attempt fails
(`KeyOpeningWideRoom.lean`, `KeySwitchValidity/RomComplete.lean`) and nothing about the hash layer.

## What stays a hypothesis

`hblocks`: the committed words fill `451` blocks of 256 words, which with the 12 blocks of the
region are the 463 occupied blocks. `H`, the facts on single steps of the clear prover
(`StepFacts`), proved for no Hinoki circuit. `hall`, every header is possible. The statements are
about the prefix model of `KeyOpening.lean`, and the geometry is a literal copied from a key
probe.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Prune

/-- The committed vector as data of the fixed placement at the key switch validity, for committed
words that fill `451` blocks of 256 words: then the region of 3072 words and the data occupy the
463 blocks of the opening (`KeyOpening.keySwitchValidity_occupied`), and the data end at its last
word. -/
def keySwitchValidityLayout (p : Profile) (words : ℕ)
    (h : (dataWords p words + 255) / 256 = 451) :
    LayoutS.DataLayout keySwitchValidityS (DataIdx p words) :=
  KeyOpening.keySwitchValidity.layout p words
    (KeyOpening.keySwitchValidity.fit_of_occupied_block (b := 256) (by norm_num)
      ((KeyOpening.keySwitchValidity_occupied _).2 (by omega)))

section Sizes

open scoped ENNReal

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Why : Type} {OC : Type*} {p : Profile}
  {ν : Laws (sorts Fp Fq2) HC} {Satisfies : Stmt → Wit → Prop} {header : Stmt → HC → Hd}

/-- **Hiding at the key switch validity, with the check a parameter.**
`recovery_compact_successOnly_pruned_hvzk_capstone` for the placement `keySwitchValidityS` and the
layout `keySwitchValidityLayout`. Conditional on `hblocks`: the committed words fill `451` blocks of
256 words, the data lengths that the opening of the key serves. The other assumptions are unchanged,
with `GoodSPruned` at `keySwitchValidityS`.

The statement is about the prefix model. The disclosures of the Rust's message, read on the
model's words extended by zeros, are the model's (`KeyOpeningHiding.lean`, "The prefix model"). -/
theorem keySwitchValidity_successOnly_pruned_hvzk_capstone
    {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.keySwitchValidity.pins → F128)}
    {T : Tables p Fp Fq2 Stmt Hd (Fin Geometry.keySwitchValidity.pins → F128)}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin Geometry.keySwitchValidity.pins →
        F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
    {Part : FinalPub p Fp Fq2 Stmt Hd Geometry.keySwitchValidity OC → Type*}
    (hblocks : (dataWords p P.witnessWords + 255) / 256 = 451)
    (F : Frame F128 Geometry.keySwitchValidity Hd OC)
    (piv : Fin Geometry.keySwitchValidity.pins → keySwitchValidityS.PadIdx) (ν' : PMF OC)
    (good : Hd → (Fin Geometry.keySwitchValidity.pins → F128) →
      FinalPub p Fp Fq2 Stmt Hd Geometry.keySwitchValidity OC → Bool)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (hgood : ∀ x hd h pub oc,
      (publicGame (replay (Why := Why) P header) (schedule p)).SimReachable
        (tapes ν (schedule p)) x hd h pub →
      oc ∈ ν'.support → good hd h (hd, pub, oc) = true →
        GoodSPruned keySwitchValidityS (F.coins hd oc)
          ((keySwitchValidityLayout p P.witnessWords hblocks).extend
            ((replay (Why := Why) P header).query pub)))
    (part : ∀ (_ : Hd) (_ : Fin Geometry.keySwitchValidity.pins → F128)
      (pub : FinalPub p Fp Fq2 Stmt Hd Geometry.keySwitchValidity OC),
      (Fin Geometry.keySwitchValidity.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p))
        (keySwitchValidityLayout p P.witnessWords hblocks) F piv ν' good part c)
      (retrySimulator (replay (Why := Why) P header) ν
        (keySwitchValidityLayout p P.witnessWords hblocks) F piv ν' good c) :=
  recovery_compact_successOnly_pruned_hvzk_capstone _ F piv ν' good H hall hgood part c

/-- **Hiding given the check at the key switch validity.** For every profile and compiled relation
whose committed words fill `451` blocks of 256 words (`hblocks`), and for every satisfying witness,
what the retrying prover publishes has the law of `retrySimulator`, which takes no witness. The
placement is `keySwitchValidityS`, the layout `keySwitchValidityLayout`, and the check of an attempt
is the test `Prune.goodCheckPruned` (`checkOf`).

Named assumptions: `hblocks`. `H`, the facts on single steps of the clear prover. `hall`, every
header is possible. It does not cover the hash layer, the probability that an attempt fails, a view
that contains a failed attempt, or the steps of the list beyond `H`.

The statement is about the prefix model. The disclosures of the Rust's message, read on the
model's words extended by zeros, are the model's (`KeyOpeningHiding.lean`, "The prefix model"). -/
theorem keySwitchValidity_successOnly_checked_hvzk_capstone
    {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.keySwitchValidity.pins → F128)}
    {T : Tables p Fp Fq2 Stmt Hd (Fin Geometry.keySwitchValidity.pins → F128)}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin Geometry.keySwitchValidity.pins →
        F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
    {Part : FinalPub p Fp Fq2 Stmt Hd Geometry.keySwitchValidity OC → Type*}
    (hblocks : (dataWords p P.witnessWords + 255) / 256 = 451)
    (F : Frame F128 Geometry.keySwitchValidity Hd OC)
    (piv : Fin Geometry.keySwitchValidity.pins → keySwitchValidityS.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin Geometry.keySwitchValidity.pins → F128)
      (pub : FinalPub p Fp Fq2 Stmt Hd Geometry.keySwitchValidity OC),
      (Fin Geometry.keySwitchValidity.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p))
        (keySwitchValidityLayout p P.witnessWords hblocks) F piv ν'
        (checkOf (keySwitchValidityLayout p P.witnessWords hblocks) F
          (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν
        (keySwitchValidityLayout p P.witnessWords hblocks) F piv ν'
        (checkOf (keySwitchValidityLayout p P.witnessWords hblocks) F
          (replay (Why := Why) P header).query) c) :=
  recovery_compact_successOnly_checked_hvzk_capstone _ F piv ν' H hall part c

end Sizes

section Sampled

open scoped ENNReal

open Sampling CompElliptic.Fields.Pasta

variable {Fq2 : Type} [Field Fq2] [Fintype Fq2] [DecidableEq Fq2] {Stmt Wit HC Hd Why : Type}
  {OC : Type*} {p : Profile} {ν : Laws (sorts PallasBaseField Fq2) HC}
  {Satisfies : Stmt → Wit → Prop} {header : Stmt → HC → Hd}

/-- **Hiding given the check at the key switch validity, with the sampled Pallas pads.** Under the
assumptions of `keySwitchValidity_successOnly_checked_hvzk_capstone`, with every Pallas pad of the
step list 64 uniform bytes reduced modulo the field size, what the retrying prover publishes is
within `c * (pallasPadCount p * pallasError)` of the law of the same `retrySimulator`. The bound
says nothing about how often an attempt fails, and the XOF that gives the bytes is taken as uniform.

The statement is about the prefix model. The disclosures of the Rust's message, read on the
model's words extended by zeros, are the model's (`KeyOpeningHiding.lean`, "The prefix model").
-/
theorem keySwitchValidity_sampled_successOnly_checked_hvzk_error_bound
    {P : Compiled p PallasBaseField Fq2 Stmt Hd (Fin Geometry.keySwitchValidity.pins → F128)}
    {T : Tables p PallasBaseField Fq2 Stmt Hd (Fin Geometry.keySwitchValidity.pins → F128)}
    {M : ProverModel (sorts PallasBaseField Fq2) (kind p) Stmt Wit Hd
      (Fin Geometry.keySwitchValidity.pins → F128) (Data p P.witnessWords)}
    {C : Committed p P.witnessWords PallasBaseField Fq2 Stmt Wit}
    {Part : FinalPub p PallasBaseField Fq2 Stmt Hd Geometry.keySwitchValidity OC → Type*}
    (hblocks : (dataWords p P.witnessWords + 255) / 256 = 451)
    (F : Frame F128 Geometry.keySwitchValidity Hd OC)
    (piv : Fin Geometry.keySwitchValidity.pins → keySwitchValidityS.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin Geometry.keySwitchValidity.pins → F128)
      (pub : FinalPub p PallasBaseField Fq2 Stmt Hd Geometry.keySwitchValidity OC),
      (Fin Geometry.keySwitchValidity.laterCount → F128) → Part pub) (c : ℕ) :
    StatisticalHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header)
        (sampledTapes (kind p) ν (schedule p) (recoverySampler Fq2))
        (keySwitchValidityLayout p P.witnessWords hblocks) F piv ν'
        (checkOf (keySwitchValidityLayout p P.witnessWords hblocks) F
          (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν
        (keySwitchValidityLayout p P.witnessWords hblocks) F piv ν'
        (checkOf (keySwitchValidityLayout p P.witnessWords hblocks) F
          (replay (Why := Why) P header).query) c)
      (c * (pallasPadCount p * pallasError)) :=
  recovery_compact_sampled_successOnly_checked_hvzk_error_bound _ F piv ν' H hall part c

end Sampled

end Recovery

end PQZcash.Hinoki.ZK
