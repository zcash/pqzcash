module

public import PQZcash.Hinoki.ZK.PruneGood
public import PQZcash.Hinoki.ZK.RecoveryCompact

@[expose] public section

/-!
# Any step list with the compact opening of a placement S

Neither the opening layer (`CompactS`) nor the masking argument (`Schedule`) reads which steps a
list has. This file states their join for any list of masked steps, any replay on it and any
index type of the committed vector. A variant of the prover that sends more masked messages
before the opening, and commits to more mask words, is then an instance. It needs a new list, a
new layout, the hypothesis `H` for the new list and `hunit` for the new replay. It needs no new
masking or coverage argument.

## Objects

For a schedule `sch` over any labels, a prover model `M`, a replay `R` with data `ι → 𝔖.B`, a
placement `S` with a layout `D : LayoutS.DataLayout S ι`, a frame `F`, pivots `piv` and a data
index `u`:

* `StepList.attemptLaw` is one attempt: the pin solve, the step list, and the later rows under a
  disclosure policy.
* `StepList.publishedLaw` retries up to `c` times and publishes the first passing attempt.
* `StepList.attemptSimulator` and `StepList.retrySimulator` are their simulators. They are built
  from `Schedule.publicGame`, so they take the replay and the list, and no witness, prover model
  or data.

## A known duplication

`StepList.FinalPub`, `AttemptView`, `AttemptCoins`, `opening`, `attemptLaw`, `publishedLaw`,
`attemptSimulator` and `retrySimulator` repeat the definitions of the same names under
`Recovery` (`RecoveryCompact.lean`), with the list, the kinds, the replay and the data index as
arguments. At the Recovery step list and the index `Recovery.blindSq` they unfold to
the Recovery ones, which is how `PruneCompact.lean` uses the theorems below. The two sets are
not merged. The Recovery definitions are the objects of the games and of the endpoint statements
of the later files, and making them abbreviations of these would change definitions that those
statements are read against.

## Results

* `StepList.lateChecked_hvzk_capstone`, `StepList.successOnly_hvzk_capstone`: hiding when the
  check `good` implies coverage.
* `StepList.lateChecked_pruned_hvzk_capstone`, `StepList.successOnly_pruned_hvzk_capstone`: the
  same when `good` implies `Prune.GoodSPruned`, by `Prune.coversSPruned`.

`Recovery.recovery_compact_lateChecked_pruned_hvzk_capstone` and
`Recovery.recovery_compact_successOnly_pruned_hvzk_capstone` (`PruneCompact.lean`) are proved
from the last two, at the Recovery step list. `StepListKeyOpening.lean` has the forms for the
computable check and on a `KeyOpening`.

## Named assumptions

* `H : Schedule.Honest M R ν Satisfies sch`: on every state that the real run reaches from a
  satisfying witness, the clear values of the next step are defined and admissible, and at the
  end the committed data satisfy the final claim. For the Recovery list `StepFacts` gives it. It
  is proved here for no other list.
* `hall`: every header is the header of possible header coins.
* `hunit`: on every completed simulated prefix the query is `1` on the unit vector of `u`. For
  the Recovery replay it is `Recovery.query_blindSq_of_simReachable`.
* `hcov` or `hgood`: the check implies coverage, or `Prune.GoodSPruned`.

## What is not covered

What `RecoveryCompact.lean` does not cover is not covered here: the hash layer, the probability
that an attempt fails, a view that contains a failed attempt of an interleaved prover, and the
Rust. Nothing here says that a given list is the list of an implementation.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle

namespace StepList

open Schedule LayoutS Disclosures Interactive CompactS Prune

section Game

variable {Φ Γ : Type} {𝔖 : Sorts Φ Γ} {L : Type} {kind : L → Kind Φ Γ}
  {Stmt Wit HC Hd Why : Type} {OC : Type*} {G : Geometry} {S : Placement G} {ι : Type}

/-- The final public state of an attempt on a step list: the header, the log of the list, and
the coins of the opening. -/
abbrev FinalPub (𝔖 : Sorts Φ Γ) (kind : L → Kind Φ Γ) (Stmt Hd : Type) (G : Geometry)
    (OC : Type*) :=
  Hd × Pub 𝔖 kind Stmt Hd (Fin G.pins → 𝔖.B) × OC

/-- The view of an attempt: the header, then nothing if the pin solve failed, and otherwise the
pins and either a public abort of the step list or the final public state with `Out` of it. -/
abbrev AttemptView (𝔖 : Sorts Φ Γ) (kind : L → Kind Φ Γ) (Stmt Hd Why : Type) (G : Geometry)
    {OC : Type*} (Out : FinalPub 𝔖 kind Stmt Hd G OC → Type*) :=
  View Hd (Fin G.pins → 𝔖.B) (Halt 𝔖 kind Stmt Hd (Fin G.pins → 𝔖.B) Why) Out

/-- The coins of the simulator of one attempt: header coins, pins, the simulator's tape of the
step list with the opening coins, and pads. -/
abbrev AttemptCoins (𝔖 : Sorts Φ Γ) (kind : L → Kind Φ Γ) (sch : List L) (HC : Type)
    {G : Geometry} (S : Placement G) (OC : Type*) :=
  HC × (Fin G.pins → 𝔖.B) × (SimTape 𝔖 kind sch × OC) × (S.PadIdx → 𝔖.B)

variable [𝔖.Finite] [Fintype ι] [DecidableEq ι]

/-- The opening layout of a step list on a placement: `CompactS.layout` with the query of the
replay and the unit vector of the data index `u`. It reads public data only. -/
def opening (R : Replay 𝔖 kind Stmt HC Hd (Fin G.pins → 𝔖.B) Why (ι → 𝔖.B))
    (D : LayoutS.DataLayout S ι) (F : Frame 𝔖.B G Hd OC) (piv : Fin G.pins → S.PadIdx) (u : ι) :
    OpeningLayout 𝔖.B Hd (FinalPub 𝔖 kind Stmt Hd G OC) (ι → 𝔖.B) (S.PadIdx → 𝔖.B)
      (Disclosures.Words 𝔖.B G) (Fin G.pins → 𝔖.B) (fun _ => Fin G.laterCount → 𝔖.B) :=
  layout D F piv u R.query

/-- The law of the view of one attempt of the prover on the step list `sch`, on tapes with the
laws `τ` and opening coins with the law `ν'`. The prover runs the pin solve, publishes the pins,
runs the step list with them, and shows of its later rows what the policy `disc` shows. It says
nothing about an implementation. -/
noncomputable def attemptLaw {Out : FinalPub 𝔖 kind Stmt Hd G OC → Type*} (sch : List L)
    (M : ProverModel 𝔖 kind Stmt Wit Hd (Fin G.pins → 𝔖.B) (ι → 𝔖.B))
    (R : Replay 𝔖 kind Stmt HC Hd (Fin G.pins → 𝔖.B) Why (ι → 𝔖.B))
    (τ : Tapes HC (ProverTape 𝔖 kind sch) (VerifierTape 𝔖 kind sch) (SimTape 𝔖 kind sch))
    (D : LayoutS.DataLayout S ι) (F : Frame 𝔖.B G Hd OC) (piv : Fin G.pins → S.PadIdx) (u : ι)
    (ν' : PMF OC)
    (disc : Disclose Hd (Fin G.pins → 𝔖.B) (fun _ => Fin G.laterCount → 𝔖.B) Out) :
    Stmt → Wit → PMF (AttemptView 𝔖 kind Stmt Hd Why G Out) :=
  realCheckedLaw ((game M R sch).withCoins OC) (opening R D F piv u) (τ.withCoins ν') disc

/-- The law of what the retrying prover publishes on the step list `sch`. Each of up to `c`
attempts has the law `attemptLaw` with `stagedCheck good part`, on fresh coins. An attempt fails
when the pin solve or the check `good` fails. The first passing attempt is published, and
nothing else. It is not a bound on how often an attempt fails. -/
noncomputable def publishedLaw {Part : FinalPub 𝔖 kind Stmt Hd G OC → Type*} (sch : List L)
    (M : ProverModel 𝔖 kind Stmt Wit Hd (Fin G.pins → 𝔖.B) (ι → 𝔖.B))
    (R : Replay 𝔖 kind Stmt HC Hd (Fin G.pins → 𝔖.B) Why (ι → 𝔖.B))
    (τ : Tapes HC (ProverTape 𝔖 kind sch) (VerifierTape 𝔖 kind sch) (SimTape 𝔖 kind sch))
    (D : LayoutS.DataLayout S ι) (F : Frame 𝔖.B G Hd OC) (piv : Fin G.pins → S.PadIdx) (u : ι)
    (ν' : PMF OC) (good : Hd → (Fin G.pins → 𝔖.B) → FinalPub 𝔖 kind Stmt Hd G OC → Bool)
    (part : ∀ (_ : Hd) (_ : Fin G.pins → 𝔖.B) (pub : FinalPub 𝔖 kind Stmt Hd G OC),
      (Fin G.laterCount → 𝔖.B) → Part pub) (c : ℕ) :
    Stmt → Wit → PMF (Option (AttemptView 𝔖 kind Stmt Hd Why G
      fun _ : FinalPub 𝔖 kind Stmt Hd G OC => Option (Fin G.laterCount → 𝔖.B))) :=
  Retry.realLaw (attemptLaw sch M R τ D F piv u ν' (stagedCheck good part))
    (fun v => Retry.splitBy lateFailed (coarsen v)) c Retry.successOnly

/-- The simulator of one attempt on the step list `sch`: `Interactive.simulator` for the public
side of the list, on header coins from `ν`, uniform pins, the simulator's tape of the list,
opening coins from `ν'` and uniform pads. Its arguments are the replay, the list, the layout, the
frame, the pivots and the check. It takes no witness, prover model or data. -/
noncomputable def attemptSimulator (sch : List L)
    (R : Replay 𝔖 kind Stmt HC Hd (Fin G.pins → 𝔖.B) Why (ι → 𝔖.B)) (ν : Laws 𝔖 HC)
    (D : LayoutS.DataLayout S ι) (F : Frame 𝔖.B G Hd OC) (piv : Fin G.pins → S.PadIdx) (u : ι)
    (ν' : PMF OC) (good : Hd → (Fin G.pins → 𝔖.B) → FinalPub 𝔖 kind Stmt Hd G OC → Bool) :
    Simulator Stmt (AttemptCoins 𝔖 kind sch HC S OC)
      (AttemptView 𝔖 kind Stmt Hd Why G
        fun _ : FinalPub 𝔖 kind Stmt Hd G OC => Option (Fin G.laterCount → 𝔖.B)) :=
  Interactive.simulator ((publicGame R sch).withCoins OC) (opening R D F piv u)
    ((tapes ν sch).withCoins ν') (lateCheck good)

/-- The retrying simulator on the step list `sch`: up to `c` runs of `attemptSimulator` on
independent coins, of which it publishes the first that passes. -/
noncomputable def retrySimulator (sch : List L)
    (R : Replay 𝔖 kind Stmt HC Hd (Fin G.pins → 𝔖.B) Why (ι → 𝔖.B)) (ν : Laws 𝔖 HC)
    (D : LayoutS.DataLayout S ι) (F : Frame 𝔖.B G Hd OC) (piv : Fin G.pins → S.PadIdx) (u : ι)
    (ν' : PMF OC) (good : Hd → (Fin G.pins → 𝔖.B) → FinalPub 𝔖 kind Stmt Hd G OC → Bool)
    (c : ℕ) :
    Simulator Stmt (Fin c → AttemptCoins 𝔖 kind sch HC S OC)
      (Option (AttemptView 𝔖 kind Stmt Hd Why G
        fun _ : FinalPub 𝔖 kind Stmt Hd G OC => Option (Fin G.laterCount → 𝔖.B))) :=
  Retry.simulator (attemptSimulator sch R ν D F piv u ν' good) (Retry.splitBy lateFailed) c
    Retry.successOnly

end Game

/-! ## Hiding for any step list -/

section Hiding

variable {Φ Γ : Type} {𝔖 : Sorts Φ Γ} [𝔖.Finite] {L : Type} {kind : L → Kind Φ Γ}
  {Stmt Wit HC Hd Why : Type} {OC : Type*} {G : Geometry} {S : Placement G} {ι : Type}
  [Fintype ι] [DecidableEq ι] {sch : List L}
  {M : ProverModel 𝔖 kind Stmt Wit Hd (Fin G.pins → 𝔖.B) (ι → 𝔖.B)}
  {R : Replay 𝔖 kind Stmt HC Hd (Fin G.pins → 𝔖.B) Why (ι → 𝔖.B)} {ν : Laws 𝔖 HC}
  {Satisfies : Stmt → Wit → Prop}

variable (D : LayoutS.DataLayout S ι) (F : Frame 𝔖.B G Hd OC) (piv : Fin G.pins → S.PadIdx)
  (u : ι) (ν' : PMF OC) (good : Hd → (Fin G.pins → 𝔖.B) → FinalPub 𝔖 kind Stmt Hd G OC → Bool)

/-- **One attempt on any step list, coins first, when the check implies coverage.** Let the
step list satisfy `Schedule.Honest` (`H`), let every header be possible (`hall`), let the query be
`1` on the unit vector of `u` (`hunit`), and let the check `good` imply that the pads cover the
data against the pins and the later rows (`hcov`). Then the whole view of one attempt with the pin
solve and the late check has the law of `attemptSimulator`. The list, the labels and the index
type are arbitrary. It does not say that `good` ever holds. -/
theorem lateChecked_hvzk_capstone (H : Honest M R ν Satisfies sch)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, R.header x hc = hd)
    (hunit : ∀ x hd h pub, (publicGame R sch).SimReachable (tapes ν sch) x hd h pub →
      R.query pub (Pi.single u 1) = 1)
    (hcov : ∀ x hd h pub oc, (publicGame R sch).SimReachable (tapes ν sch) x hd h pub →
      oc ∈ ν'.support → (pivotSolve (F.J hd ∘ₗ P S) piv).isSome → good hd h (hd, pub, oc) = true →
        Covers (R.query pub) D.E (P S)
          ((Disclosures.J (F.coins hd oc)).prod (Lmap (F.coins hd oc) (D.extend (R.query pub))))) :
    PerfectHVZK Satisfies (attemptLaw sch M R (tapes ν sch) D F piv u ν' (lateCheck good))
      (attemptSimulator sch R ν D F piv u ν' good) :=
  placementS_late_checked_hvzk_capstone D F piv u (simulated H hall) ν' good hunit hcov

/-- **The retrying prover on any step list, success only, when the check implies coverage.**
Under the hypotheses of `lateChecked_hvzk_capstone`, the prover whose failed attempt has shown
`part` of the later rows, and who publishes the first passing attempt of up to `c`, publishes
with the law of `retrySimulator`, which takes no witness. It does not cover a view that contains
a failed attempt, or how often an attempt fails. -/
theorem successOnly_hvzk_capstone {Part : FinalPub 𝔖 kind Stmt Hd G OC → Type*}
    (H : Honest M R ν Satisfies sch)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, R.header x hc = hd)
    (hunit : ∀ x hd h pub, (publicGame R sch).SimReachable (tapes ν sch) x hd h pub →
      R.query pub (Pi.single u 1) = 1)
    (hcov : ∀ x hd h pub oc, (publicGame R sch).SimReachable (tapes ν sch) x hd h pub →
      oc ∈ ν'.support → (pivotSolve (F.J hd ∘ₗ P S) piv).isSome → good hd h (hd, pub, oc) = true →
        Covers (R.query pub) D.E (P S)
          ((Disclosures.J (F.coins hd oc)).prod (Lmap (F.coins hd oc) (D.extend (R.query pub)))))
    (part : ∀ (_ : Hd) (_ : Fin G.pins → 𝔖.B) (pub : FinalPub 𝔖 kind Stmt Hd G OC),
      (Fin G.laterCount → 𝔖.B) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies (publishedLaw sch M R (tapes ν sch) D F piv u ν' good part c)
      (retrySimulator sch R ν D F piv u ν' good c) :=
  placementS_staged_successOnly_hvzk_capstone D F piv u (simulated H hall) ν' good hunit hcov
    part c

/-- **One attempt on any step list, coins first, with the pruned predicate.**
`lateChecked_hvzk_capstone` when the check `good` implies `Prune.GoodSPruned` for the coins of
the frame and the extended weights of the query (`hgood`). Coverage is `Prune.coversSPruned`. -/
theorem lateChecked_pruned_hvzk_capstone (H : Honest M R ν Satisfies sch)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, R.header x hc = hd)
    (hunit : ∀ x hd h pub, (publicGame R sch).SimReachable (tapes ν sch) x hd h pub →
      R.query pub (Pi.single u 1) = 1)
    (hgood : ∀ x hd h pub oc, (publicGame R sch).SimReachable (tapes ν sch) x hd h pub →
      oc ∈ ν'.support → good hd h (hd, pub, oc) = true →
        GoodSPruned S (F.coins hd oc) (D.extend (R.query pub))) :
    PerfectHVZK Satisfies (attemptLaw sch M R (tapes ν sch) D F piv u ν' (lateCheck good))
      (attemptSimulator sch R ν D F piv u ν' good) :=
  lateChecked_hvzk_capstone D F piv u ν' good H hall hunit
    fun x hd h pub oc hr hoc _ hg => coversSPruned D _ _ (hgood x hd h pub oc hr hoc hg)

/-- **Hiding given the check, for any step list.** Let the step list satisfy `Schedule.Honest`
(`H`), let every header be possible (`hall`), let the query be `1` on the unit vector of `u`
(`hunit`), and let the check `good` imply `Prune.GoodSPruned` on completed simulated prefixes and
possible opening coins (`hgood`). For every satisfying witness, what the retrying prover
publishes has the law of `retrySimulator`.

The statement reads the step list only through `H` and `hunit`. So more masked steps before the
opening, and more committed words, change the list, the index type `ι` and the layout `D`, and
nothing else. It does not cover the hash layer, how often an attempt fails, a view that contains
a failed attempt, or an implementation. -/
theorem successOnly_pruned_hvzk_capstone {Part : FinalPub 𝔖 kind Stmt Hd G OC → Type*}
    (H : Honest M R ν Satisfies sch)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, R.header x hc = hd)
    (hunit : ∀ x hd h pub, (publicGame R sch).SimReachable (tapes ν sch) x hd h pub →
      R.query pub (Pi.single u 1) = 1)
    (hgood : ∀ x hd h pub oc, (publicGame R sch).SimReachable (tapes ν sch) x hd h pub →
      oc ∈ ν'.support → good hd h (hd, pub, oc) = true →
        GoodSPruned S (F.coins hd oc) (D.extend (R.query pub)))
    (part : ∀ (_ : Hd) (_ : Fin G.pins → 𝔖.B) (pub : FinalPub 𝔖 kind Stmt Hd G OC),
      (Fin G.laterCount → 𝔖.B) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies (publishedLaw sch M R (tapes ν sch) D F piv u ν' good part c)
      (retrySimulator sch R ν D F piv u ν' good c) :=
  successOnly_hvzk_capstone D F piv u ν' good H hall hunit
    (fun x hd h pub oc hr hoc _ hg => coversSPruned D _ _ (hgood x hd h pub oc hr hoc hg)) part c

end Hiding

end StepList

end PQZcash.Hinoki.ZK
