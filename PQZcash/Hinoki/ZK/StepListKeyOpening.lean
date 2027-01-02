module

public import PQZcash.Hinoki.ZK.StepListOpening
public import PQZcash.Hinoki.ZK.GoodCheckCompact
public import PQZcash.Hinoki.ZK.KeyOpening

@[expose] public section

/-!
# Any step list with the compact opening: the computable check, and an opening of a key

`StepListOpening.lean` proves hiding for any step list when the check `good` implies
`Prune.GoodSPruned`. This file fixes the check and then the layout.

* `StepList.successOnly_checked_hvzk_capstone`: the check is `CompactS.checkOf`, the computable
  test `Prune.goodCheckPruned`. The hypothesis on the check is then a theorem.
* `StepList.opening_successOnly_checked_hvzk_capstone`: the layout is that of a
  `LayoutS.KeyOpening` whose words hold the committed words after its region.

`Recovery.opening_successOnly_checked_hvzk_capstone` (`KeyOpeningHiding.lean`) is proved from the
second, at the Recovery step list and the numbering `Recovery.flatIdx` of the committed words.

The named assumptions are `H`, `hall` and `hunit` of `StepListOpening.lean`, and `hfit`. What
that file does not cover is not covered here. These theorems have no room condition and do not
say how often the check passes.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle

namespace StepList

open Schedule LayoutS Disclosures Interactive CompactS Prune

section Checked

variable {Φ Γ : Type} {𝔖 : Sorts Φ Γ} [𝔖.Finite] {L : Type} {kind : L → Kind Φ Γ}
  {Stmt Wit HC Hd Why : Type} {OC : Type*} {G : Geometry} {S : Placement G} {ι : Type}
  [Fintype ι] [DecidableEq ι] {sch : List L}
  {M : ProverModel 𝔖 kind Stmt Wit Hd (Fin G.pins → 𝔖.B) (ι → 𝔖.B)}
  {R : Replay 𝔖 kind Stmt HC Hd (Fin G.pins → 𝔖.B) Why (ι → 𝔖.B)} {ν : Laws 𝔖 HC}
  {Satisfies : Stmt → Wit → Prop}

variable (D : LayoutS.DataLayout S ι) (F : Frame 𝔖.B G Hd OC) (piv : Fin G.pins → S.PadIdx)
  (u : ι) (ν' : PMF OC)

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

end Checked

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

end PQZcash.Hinoki.ZK
