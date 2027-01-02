module

public import PQZcash.Hinoki.ZK.PruneGood
public import PQZcash.Hinoki.ZK.RecoveryCompact
public import PQZcash.Hinoki.ZK.StepListOpening

@[expose] public section

/-!
# The compact hiding endpoints of Recovery, with the pruned public predicate

`RecoveryCompact.lean` defines the Recovery step list with the compact opening of a placement
S: the law of one attempt, the retrying prover and their simulators. This file proves the
hiding endpoints for them under the hypothesis `hgood`: on completed simulated prefixes and
possible opening coins, the check `good` implies the public predicate `Prune.GoodSPruned`.
That predicate asks `Level.Good` at level 1 only for the singles whose value functional is
not an opened column of level 1. The prover discloses every column, those of the pruned singles
too. Coverage is `Prune.coversSPruned`.

The check `good` is a parameter here. The check of the hashed prover, `Recovery.Decoder.good`,
satisfies `hgood` (`Decoder.goodSPruned_of_good`, `RecoveryRom.lean`). These are statements of
hiding for a check that passes. They do not say how often a check passes: that is
completeness of the retry policy, in `PruneComplete.lean`.

## Results

The names carry `_pruned` for the predicate `GoodSPruned` in `hgood`.

* `recovery_compact_lateChecked_pruned_hvzk_capstone`: one attempt, coins first.
* `recovery_compact_successOnly_pruned_hvzk_capstone`: the retrying prover, success only.
  Both are the theorems for any step list of `StepListOpening.lean`, at the Recovery list.
* `recovery_placementS_successOnly_pruned_hvzk_capstone`: the same at the Recovery geometry.
* `recovery_compact_sampled_successOnly_pruned_hvzk_error_bound`,
  `recovery_placementS_sampled_successOnly_pruned_hvzk_prob_le`: with the sampled Pallas pads.

## What is not covered

What `RecoveryCompact.lean` does not cover is not covered here: the hash layer, the
probability that an attempt fails, a view that contains a failed attempt, and rows 1 to 17
beyond `H`. The endpoints in the random-oracle model are in `RecoveryRom.lean` and the files
after it. They use `Prune.coversSPruned` for the check `Decoder.good`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Prune

section Endpoints

open scoped ENNReal

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Why : Type} {OC : Type*} {p : Profile} {G : Geometry}
  {S : Placement G} {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  {T : Tables p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
    (Data p P.witnessWords)}
  {C : Committed p P.witnessWords Fp Fq2 Stmt Wit} {ν : Laws (sorts Fp Fq2) HC}
  {Satisfies : Stmt → Wit → Prop} {header : Stmt → HC → Hd}

variable (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (F : Frame F128 G Hd OC)
  (piv : Fin G.pins → S.PadIdx) (ν' : PMF OC)
  (good : Hd → (Fin G.pins → F128) → FinalPub p Fp Fq2 Stmt Hd G OC → Bool)

/-- **One attempt of the compact opening after the Recovery step list, coins first, with the pruned
predicate.** The check `good` implies `Prune.GoodSPruned`. Under `H`, `hall` and `hgood`, the whole
view of one attempt with the pin solve and the late check `good` has the law of `attemptSimulator`.
-/
theorem recovery_compact_lateChecked_pruned_hvzk_capstone
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (hgood : ∀ x hd h pub oc,
      (publicGame (replay (Why := Why) P header) (schedule p)).SimReachable
        (tapes ν (schedule p)) x hd h pub →
      oc ∈ ν'.support → good hd h (hd, pub, oc) = true →
        GoodSPruned S (F.coins hd oc) (D.extend ((replay (Why := Why) P header).query pub))) :
    PerfectHVZK Satisfies
      (attemptLaw M (replay (Why := Why) P header) (tapes ν (schedule p)) D F piv ν'
        (lateCheck good))
      (attemptSimulator (replay (Why := Why) P header) ν D F piv ν' good) :=
  StepList.lateChecked_pruned_hvzk_capstone (𝔖 := sorts Fp Fq2) (kind := kind p) D F piv
    (blindSq p P.witnessWords) ν' good H.localFacts.obligations.honest hall
    (fun _ _ _ _ hr => query_blindSq_of_simReachable hr) hgood

/-- **Endpoint 2 with the pruned predicate, exact and conditional: the Recovery step list with the
compact opening of a placement S, success only.** On completed simulated prefixes and possible
opening coins the check `good` implies `Prune.GoodSPruned`. For every satisfying witness, what the
retrying prover publishes has the law of `retrySimulator`, which takes no witness.

Named assumptions: `H`, the facts on single steps of the clear prover. `hall`, every header is
possible. `hgood`. The frame `F`, the law `ν'`, the layout `D`, the pivots `piv`, `part` and
`c` are parameters. It does not cover the hash layer, the probability that an attempt fails, a
view that contains a failed attempt, or rows 1 to 17 beyond `H`. -/
theorem recovery_compact_successOnly_pruned_hvzk_capstone
    {Part : FinalPub p Fp Fq2 Stmt Hd G OC → Type*}
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (hgood : ∀ x hd h pub oc,
      (publicGame (replay (Why := Why) P header) (schedule p)).SimReachable
        (tapes ν (schedule p)) x hd h pub →
      oc ∈ ν'.support → good hd h (hd, pub, oc) = true →
        GoodSPruned S (F.coins hd oc) (D.extend ((replay (Why := Why) P header).query pub)))
    (part : ∀ (_ : Hd) (_ : Fin G.pins → F128) (pub : FinalPub p Fp Fq2 Stmt Hd G OC),
      (Fin G.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p)) D F piv ν' good
        part c)
      (retrySimulator (replay (Why := Why) P header) ν D F piv ν' good c) :=
  StepList.successOnly_pruned_hvzk_capstone (𝔖 := sorts Fp Fq2) (kind := kind p) D F piv
    (blindSq p P.witnessWords) ν' good H.localFacts.obligations.honest hall
    (fun _ _ _ _ hr => query_blindSq_of_simReachable hr) hgood part c

/-- **Endpoint 2 at the Recovery geometry, with the pruned predicate.**
`recovery_compact_successOnly_pruned_hvzk_capstone` for the placement `recoveryS` and the
layout `recoveryLayout`. Conditional on `hwords`: there are at most `30720` committed words.
The other assumptions are unchanged, with `GoodSPruned` at `recoveryS`. -/
theorem recovery_placementS_successOnly_pruned_hvzk_capstone
    {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.recovery.pins → F128)}
    {T : Tables p Fp Fq2 Stmt Hd (Fin Geometry.recovery.pins → F128)}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin Geometry.recovery.pins → F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
    {Part : FinalPub p Fp Fq2 Stmt Hd Geometry.recovery OC → Type*}
    (hwords : dataWords p P.witnessWords ≤ 30720) (F : Frame F128 Geometry.recovery Hd OC)
    (piv : Fin Geometry.recovery.pins → recoveryS.PadIdx) (ν' : PMF OC)
    (good : Hd → (Fin Geometry.recovery.pins → F128) →
      FinalPub p Fp Fq2 Stmt Hd Geometry.recovery OC → Bool)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (hgood : ∀ x hd h pub oc,
      (publicGame (replay (Why := Why) P header) (schedule p)).SimReachable
        (tapes ν (schedule p)) x hd h pub →
      oc ∈ ν'.support → good hd h (hd, pub, oc) = true →
        GoodSPruned recoveryS (F.coins hd oc)
          ((recoveryLayout p P.witnessWords hwords).extend
            ((replay (Why := Why) P header).query pub)))
    (part : ∀ (_ : Hd) (_ : Fin Geometry.recovery.pins → F128)
      (pub : FinalPub p Fp Fq2 Stmt Hd Geometry.recovery OC),
      (Fin Geometry.recovery.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p))
        (recoveryLayout p P.witnessWords hwords) F piv ν' good part c)
      (retrySimulator (replay (Why := Why) P header) ν (recoveryLayout p P.witnessWords hwords)
        F piv ν' good c) :=
  recovery_compact_successOnly_pruned_hvzk_capstone _ F piv ν' good H hall hgood part c

end Endpoints

section Sampled

open scoped ENNReal

open Sampling CompElliptic.Fields.Pasta

variable {Fq2 : Type} [Field Fq2] [Fintype Fq2] [DecidableEq Fq2] {Stmt Wit HC Hd Why : Type}
  {OC : Type*} {p : Profile}

variable {G : Geometry} {S : Placement G}
  {P : Compiled p PallasBaseField Fq2 Stmt Hd (Fin G.pins → F128)}
  {T : Tables p PallasBaseField Fq2 Stmt Hd (Fin G.pins → F128)}
  {M : ProverModel (sorts PallasBaseField Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
    (Data p P.witnessWords)}
  {C : Committed p P.witnessWords PallasBaseField Fq2 Stmt Wit}
  {ν : Laws (sorts PallasBaseField Fq2) HC} {Satisfies : Stmt → Wit → Prop}
  {header : Stmt → HC → Hd}

/-- **Endpoint 2 with the sampled Pallas pads and the pruned predicate.** Under the
assumptions of `recovery_compact_successOnly_pruned_hvzk_capstone`, with every Pallas pad of
the step list 64 uniform bytes reduced modulo the field size, what the retrying prover
publishes is within `c * (pallasPadCount p * pallasError)` of the law of the same
`retrySimulator`. -/
theorem recovery_compact_sampled_successOnly_pruned_hvzk_error_bound
    {Part : FinalPub p PallasBaseField Fq2 Stmt Hd G OC → Type*}
    (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (F : Frame F128 G Hd OC)
    (piv : Fin G.pins → S.PadIdx) (ν' : PMF OC)
    (good : Hd → (Fin G.pins → F128) → FinalPub p PallasBaseField Fq2 Stmt Hd G OC → Bool)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (hgood : ∀ x hd h pub oc,
      (publicGame (replay (Why := Why) P header) (schedule p)).SimReachable
        (tapes ν (schedule p)) x hd h pub →
      oc ∈ ν'.support → good hd h (hd, pub, oc) = true →
        GoodSPruned S (F.coins hd oc) (D.extend ((replay (Why := Why) P header).query pub)))
    (part : ∀ (_ : Hd) (_ : Fin G.pins → F128)
      (pub : FinalPub p PallasBaseField Fq2 Stmt Hd G OC),
      (Fin G.laterCount → F128) → Part pub) (c : ℕ) :
    StatisticalHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header)
        (sampledTapes (kind p) ν (schedule p) (recoverySampler Fq2)) D F piv ν' good part c)
      (retrySimulator (replay (Why := Why) P header) ν D F piv ν' good c)
      (c * (pallasPadCount p * pallasError)) := by
  intro x w hw
  rw [← recovery_compact_successOnly_pruned_hvzk_capstone D F piv ν' good H hall hgood part c x w
    hw]
  exact (Retry.law_eventClose
    ((realCheckedLaw_error_bound _ _ ((tapes ν (schedule p)).withCoins ν') _
      (sampledProverLaw_recovery_close p) x w).map _) c).map _

/-- **Endpoint 2 at the Recovery geometry and profile, with the sampling term and the pruned
predicate.** For the profile `Profile.recovery [2, 3, 4, 5, 3] slackBits`, the placement
`recoveryS` and the layout `recoveryLayout`, what the retrying prover with the sampled Pallas
pads publishes is within `c * 2 ^ -253` of the law of `retrySimulator`.

Named assumptions: `hp`, the profile. `hwords`, at most `30720` committed words. `H`, `hall`
and `hgood` as in `recovery_compact_successOnly_pruned_hvzk_capstone`. The bound says nothing
about how often an attempt fails, and the XOF that gives the bytes is taken as uniform. -/
theorem recovery_placementS_sampled_successOnly_pruned_hvzk_prob_le
    {P : Compiled p PallasBaseField Fq2 Stmt Hd (Fin Geometry.recovery.pins → F128)}
    {T : Tables p PallasBaseField Fq2 Stmt Hd (Fin Geometry.recovery.pins → F128)}
    {M : ProverModel (sorts PallasBaseField Fq2) (kind p) Stmt Wit Hd
      (Fin Geometry.recovery.pins → F128) (Data p P.witnessWords)}
    {C : Committed p P.witnessWords PallasBaseField Fq2 Stmt Wit}
    {Part : FinalPub p PallasBaseField Fq2 Stmt Hd Geometry.recovery OC → Type*}
    {slackBits : ℕ} (hp : p = Profile.recovery [2, 3, 4, 5, 3] slackBits)
    (hwords : dataWords p P.witnessWords ≤ 30720) (F : Frame F128 Geometry.recovery Hd OC)
    (piv : Fin Geometry.recovery.pins → recoveryS.PadIdx) (ν' : PMF OC)
    (good : Hd → (Fin Geometry.recovery.pins → F128) →
      FinalPub p PallasBaseField Fq2 Stmt Hd Geometry.recovery OC → Bool)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (hgood : ∀ x hd h pub oc,
      (publicGame (replay (Why := Why) P header) (schedule p)).SimReachable
        (tapes ν (schedule p)) x hd h pub →
      oc ∈ ν'.support → good hd h (hd, pub, oc) = true →
        GoodSPruned recoveryS (F.coins hd oc)
          ((recoveryLayout p P.witnessWords hwords).extend
            ((replay (Why := Why) P header).query pub)))
    (part : ∀ (_ : Hd) (_ : Fin Geometry.recovery.pins → F128)
      (pub : FinalPub p PallasBaseField Fq2 Stmt Hd Geometry.recovery OC),
      (Fin Geometry.recovery.laterCount → F128) → Part pub) (c : ℕ) :
    StatisticalHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header)
        (sampledTapes (kind p) ν (schedule p) (recoverySampler Fq2))
        (recoveryLayout p P.witnessWords hwords) F piv ν' good part c)
      (retrySimulator (replay (Why := Why) P header) ν (recoveryLayout p P.witnessWords hwords)
        F piv ν' good c)
      (c * ((2 : ℝ≥0∞) ^ 253)⁻¹) := by
  subst hp
  exact fun x w hw =>
    (recovery_compact_sampled_successOnly_pruned_hvzk_error_bound _ F piv ν' good H hall hgood
      part c x w hw).mono (mul_le_mul' le_rfl (recovery_sampling_prob_le slackBits))

end Sampled

end Recovery

end PQZcash.Hinoki.ZK
