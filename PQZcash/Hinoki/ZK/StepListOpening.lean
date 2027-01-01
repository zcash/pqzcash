module

public import PQZcash.Hinoki.ZK.KeyOpeningHiding

@[expose] public section

/-!
# Any step list with the compact opening of a placement S

`RecoveryCompact.lean`, `PruneCompact.lean` and `KeyOpeningHiding.lean` join the Recovery step
list to the compact opening of a placement S. Neither the opening layer (`CompactS`) nor the
masking argument (`Schedule`) reads which steps the list has. This file states the join for any
list of masked steps, any replay on it and any index type of the committed vector. A variant of
the prover that sends more masked messages before the opening, and commits to more mask words, is
then an instance: the hiding statement needs a new list, a new layout and the hypothesis `H` for
the new list, and no new masking or coverage argument.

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

At the Recovery step list and the index `Recovery.blindSq` these are, by unfolding,
`Recovery.attemptLaw`, `Recovery.publishedLaw`, `Recovery.attemptSimulator` and
`Recovery.retrySimulator`.

## Results

* `StepList.lateChecked_hvzk_capstone`, `StepList.successOnly_hvzk_capstone`: hiding when the
  check `good` implies coverage.
* `StepList.lateChecked_pruned_hvzk_capstone`, `StepList.successOnly_pruned_hvzk_capstone`: the
  same when `good` implies `Prune.GoodSPruned`, by `Prune.coversSPruned`.
* `StepList.successOnly_checked_hvzk_capstone`: the same for the computable check
  `CompactS.checkOf`, the test `Prune.goodCheckPruned`.
* `StepList.opening_successOnly_checked_hvzk_capstone`: the same on a `KeyOpening` whose words
  hold the committed words after its region.
* `Recovery.recovery_compact_successOnly_pruned_hvzk_capstone_of_stepList` and
  `Recovery.opening_successOnly_checked_hvzk_capstone_of_stepList`: the statements of
  `recovery_compact_successOnly_pruned_hvzk_capstone` and
  `opening_successOnly_checked_hvzk_capstone`, each in one line from the theorems above.

## Named assumptions

* `H : Schedule.Honest M R ν Satisfies sch`: on every state that the real run reaches from a
  satisfying witness, the clear values of the next step are defined and admissible, and at the
  end the committed data satisfy the final claim. For the Recovery list `StepFacts` gives it. It
  is proved here for no other list.
* `hall`: every header is the header of possible header coins.
* `hunit`: on every completed simulated prefix the query is `1` on the unit vector of `u`.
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

/-- **Hiding given the computable check, for any step list.** `successOnly_pruned_hvzk_capstone`
for the check `CompactS.checkOf D F R.query`: the test `Prune.goodCheckPruned` at the coins of
the frame and the extended weights of the query. The hypothesis `hgood` is then a theorem
(`Prune.goodSPruned_of_goodCheckPruned`). Named assumptions: `H`, `hall` and `hunit`. It has no
room condition and does not say how often the check passes. -/
theorem successOnly_checked_hvzk_capstone {Part : FinalPub 𝔖 kind Stmt Hd G OC → Type*}
    (H : Honest M R ν Satisfies sch)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, R.header x hc = hd)
    (hunit : ∀ x hd h pub, (publicGame R sch).SimReachable (tapes ν sch) x hd h pub →
      R.query pub (Pi.single u 1) = 1)
    (part : ∀ (_ : Hd) (_ : Fin G.pins → 𝔖.B) (pub : FinalPub 𝔖 kind Stmt Hd G OC),
      (Fin G.laterCount → 𝔖.B) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw sch M R (tapes ν sch) D F piv u ν' (checkOf D F R.query) part c)
      (retrySimulator sch R ν D F piv u ν' (checkOf D F R.query) c) :=
  successOnly_pruned_hvzk_capstone D F piv u ν' _ H hall hunit
    (fun _ _ _ _ _ _ _ hg => goodSPruned_of_goodCheckPruned _ _ _ hg) part c

end Hiding

section KeyOpening

variable {Φ Γ : Type} {𝔖 : Sorts Φ Γ} [𝔖.Finite] {L : Type} {kind : L → Kind Φ Γ}
  {Stmt Wit HC Hd Why : Type} {OC : Type*} (O : KeyOpening) {ι : Type} [Fintype ι]
  [DecidableEq ι] {sch : List L}
  {M : ProverModel 𝔖 kind Stmt Wit Hd (Fin O.G.pins → 𝔖.B) (ι → 𝔖.B)}
  {R : Replay 𝔖 kind Stmt HC Hd (Fin O.G.pins → 𝔖.B) Why (ι → 𝔖.B)} {ν : Laws 𝔖 HC}
  {Satisfies : Stmt → Wit → Prop}

/-- **Hiding given the check, for any step list on an opening.** Let the `n` committed words be
numbered by `e`, and let them and the region of the opening `O` fit in its words (`hfit`). Then
`successOnly_checked_hvzk_capstone` holds at the placement `O.S` and the layout `O.dataOf e hfit`,
which puts the committed words on the last `n` words of the model. So an opening that has to
hold more committed words needs `hfit` at the larger `n`, and nothing else. Named assumptions:
`hfit`, `H`, `hall` and `hunit`. -/
theorem opening_successOnly_checked_hvzk_capstone
    {Part : FinalPub 𝔖 kind Stmt Hd O.G OC → Type*} {n : ℕ} (e : ι ≃ Fin n)
    (hfit : n + O.region ≤ O.words) (F : Frame 𝔖.B O.G Hd OC) (piv : Fin O.G.pins → O.S.PadIdx)
    (u : ι) (ν' : PMF OC) (H : Honest M R ν Satisfies sch)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, R.header x hc = hd)
    (hunit : ∀ x hd h pub, (publicGame R sch).SimReachable (tapes ν sch) x hd h pub →
      R.query pub (Pi.single u 1) = 1)
    (part : ∀ (_ : Hd) (_ : Fin O.G.pins → 𝔖.B) (pub : FinalPub 𝔖 kind Stmt Hd O.G OC),
      (Fin O.G.laterCount → 𝔖.B) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw sch M R (tapes ν sch) (O.dataOf e hfit) F piv u ν'
        (checkOf (O.dataOf e hfit) F R.query) part c)
      (retrySimulator sch R ν (O.dataOf e hfit) F piv u ν'
        (checkOf (O.dataOf e hfit) F R.query) c) :=
  successOnly_checked_hvzk_capstone _ F piv u ν' H hall hunit part c

end KeyOpening

end StepList

/-! ## The Recovery step list is an instance -/

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Prune

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Why : Type} {OC : Type*} {p : Profile} {G : Geometry}
  {S : Placement G} {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  {T : Tables p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
    (Data p P.witnessWords)}
  {C : Committed p P.witnessWords Fp Fq2 Stmt Wit} {ν : Laws (sorts Fp Fq2) HC}
  {Satisfies : Stmt → Wit → Prop} {header : Stmt → HC → Hd}

/-- **The success-only endpoint of the Recovery step list, as an instance.** The statement of
`recovery_compact_successOnly_pruned_hvzk_capstone`, word for word, from
`StepList.successOnly_pruned_hvzk_capstone` at the Recovery step list and the index `blindSq`.
`StepFacts` gives `Schedule.Honest`, and `query_blindSq_of_simReachable` is the unit hypothesis.
It adds nothing to that capstone: it shows that the Recovery endpoint is the case of one list. -/
theorem recovery_compact_successOnly_pruned_hvzk_capstone_of_stepList
    {Part : FinalPub p Fp Fq2 Stmt Hd G OC → Type*}
    (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (F : Frame F128 G Hd OC)
    (piv : Fin G.pins → S.PadIdx) (ν' : PMF OC)
    (good : Hd → (Fin G.pins → F128) → FinalPub p Fp Fq2 Stmt Hd G OC → Bool)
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

/-- **Hiding given the check at an opening, for the Recovery step list, as an instance.** The
statement of `opening_successOnly_checked_hvzk_capstone`, word for word, from
`StepList.opening_successOnly_checked_hvzk_capstone` at the Recovery step list, the numbering
`flatIdx` of the committed words and the index `blindSq`. It adds nothing to that capstone. -/
theorem opening_successOnly_checked_hvzk_capstone_of_stepList (O : KeyOpening)
    {P : Compiled p Fp Fq2 Stmt Hd (Fin O.G.pins → F128)}
    {T : Tables p Fp Fq2 Stmt Hd (Fin O.G.pins → F128)}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin O.G.pins → F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
    {Part : FinalPub p Fp Fq2 Stmt Hd O.G OC → Type*}
    (hfit : dataWords p P.witnessWords + O.region ≤ O.words) (F : Frame F128 O.G Hd OC)
    (piv : Fin O.G.pins → O.S.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin O.G.pins → F128) (pub : FinalPub p Fp Fq2 Stmt Hd O.G OC),
      (Fin O.G.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p))
        (O.layout p P.witnessWords hfit) F piv ν'
        (checkOf (O.layout p P.witnessWords hfit) F (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν (O.layout p P.witnessWords hfit) F piv ν'
        (checkOf (O.layout p P.witnessWords hfit) F (replay (Why := Why) P header).query) c) :=
  StepList.opening_successOnly_checked_hvzk_capstone (𝔖 := sorts Fp Fq2) (kind := kind p) O
    (flatIdx p P.witnessWords) hfit F piv (blindSq p P.witnessWords) ν'
    H.localFacts.obligations.honest hall (fun _ _ _ _ hr => query_blindSq_of_simReachable hr)
    part c

end Recovery

end PQZcash.Hinoki.ZK
