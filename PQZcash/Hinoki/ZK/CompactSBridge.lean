module

public import PQZcash.Hinoki.ZK.CompactS
public import PQZcash.Hinoki.ZK.FiatShamirBridge

@[expose] public section

/-!
# The compact game, round by round

`CompactS.lean` proves success-only HVZK of the placement S for a prover whose failed attempt has
shown rows. Its game still draws every coin first. This file has what one attempt of that game
keeps, and shows that one attempt of the simulator keeps the same law.

## Objects

* `Interactive.keptView`: what a success-only publication keeps of a late-checked view.

## Results

* `Interactive.staged_attempt_successOnly_eq`: one attempt of the staged game and one attempt
  of the simulator keep the same law. It is `staged_successOnly_hvzk_capstone` with one attempt.

## What is not covered

* No layout of Hinoki's rounds. The games of `Interactive` take all coins of the verifier at once:
  `PrefixGame.real` reads the whole tape, and the later rows read the final public state.
* One tree, no proof of work, as in `FiatShamirHalt.lean`.
* No bound on the probability that an attempt fails.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle
open scoped ENNReal

namespace Interactive

universe uPub uRest uPart

section Layout

variable {B Stmt Wit HC Hd Pins TP TV CS Ab : Type*} {Pub : Type uPub} {Data Pads Words : Type*}
  {Rest : Pub → Type uRest} {Part : Pub → Type uPart} [CommRing B]
  [AddCommGroup Data] [Module B Data] [AddCommGroup Pads] [Module B Pads]
  [AddCommGroup Words] [Module B Words] [AddCommGroup Pins] [Module B Pins]
  [∀ pub, AddCommGroup (Rest pub)] [∀ pub, Module B (Rest pub)]

/-- What a success-only publication keeps of a late-checked view: the view, or `none` if the
pin check or the late check failed. -/
def keptView (v : View Hd Pins Ab fun pub : Pub => Option (Rest pub)) :
    Option (View Hd Pins Ab fun pub : Pub => Option (Rest pub)) :=
  if lateFailed v then none else some v

omit [AddCommGroup Pins] [∀ pub, AddCommGroup (Rest pub)] in
/-- `keptView` is what is kept of the view split by `lateFailed`. -/
theorem kept_splitBy (v : View Hd Pins Ab fun pub : Pub => Option (Rest pub)) :
    Rounds.kept (Retry.splitBy lateFailed v) = keptView v := by
  rw [Retry.splitBy, keptView]
  split_ifs <;> rfl

omit [AddCommGroup Pads] in
/-- Four independent draws, with the first moved behind the second and the third. -/
theorem map_prodLaw_reorder {γ : Type*} (a : PMF HC) (b : PMF TP) (c : PMF Pads) (d : PMF TV)
    (f : HC × TP × Pads × TV → γ) :
    (prodLaw a (prodLaw b (prodLaw c d))).map f =
      (prodLaw b c).bind fun ω => (prodLaw a d).map fun k => f (k.1, ω.1, ω.2, k.2) := by
  simp only [prodLaw_map, prodLaw_bind]
  rw [PMF.bind_comm a b]
  refine congrArg _ (funext fun s => ?_)
  rw [PMF.bind_comm a c]

variable (G : PrefixGame B Stmt Wit HC Hd Pins TP TV CS Ab Pub Data)
  (O : OpeningLayout B Hd Pub Data Pads Words Pins Rest) (τ : Tapes HC TP TV CS)

variable {G O τ} {Satisfies : Stmt → Wit → Prop} [Fintype Pads] [Fintype Pins]

/-- **One attempt of the staged game keeps what one attempt of the simulator keeps.** Under the
hypotheses of `staged_successOnly_hvzk_capstone`, for a satisfying witness, the kept view of an
attempt that has shown `part` of its rows on failure has the law of the kept view of the
simulator of the late-checked game. It is that theorem with one attempt. -/
theorem staged_attempt_successOnly_eq (hsim : G.Simulated τ Satisfies) (hO : O.Sound)
    (good : Hd → Pins → Pub → Bool)
    (hunit : ∀ x hd h pub, G.SimReachable τ x hd h pub → G.query pub (O.unit pub) = 1)
    (hcov : ∀ x hd h pub, G.SimReachable τ x hd h pub → (O.C hd).isSome → good hd h pub = true →
      Covers (G.query pub) (O.E hd) (O.P hd) ((O.J hd).prod (O.L pub)))
    (part : ∀ (_ : Hd) (_ : Pins) (pub : Pub), Rest pub → Part pub) {x : Stmt} {w : Wit}
    (hw : Satisfies x w) :
    (realCheckedLaw G O τ (stagedCheck good part) x w).map (fun v => keptView (coarsen v)) =
      ((Interactive.simulator G O τ (lateCheck good)).law x).map keptView := by
  have h := staged_successOnly_hvzk_capstone hsim hO good hunit hcov part 1 x w hw
  rw [Retry.realLaw, Retry.simulator_law, Rounds.law_one_successOnly, Rounds.law_one_successOnly,
    PMF.map_comp, PMF.map_comp] at h
  have e₁ : (Rounds.kept ∘ fun v => Retry.splitBy lateFailed (coarsen v)) =
      fun v : View Hd Pins Ab fun pub : Pub => Rest pub ⊕ Part pub => keptView (coarsen v) :=
    funext fun v => kept_splitBy (coarsen v)
  have e₂ : (Rounds.kept ∘ Retry.splitBy lateFailed) =
      (keptView : View Hd Pins Ab (fun pub : Pub => Option (Rest pub)) → _) :=
    funext kept_splitBy
  rwa [e₁, e₂] at h

end Layout

end Interactive

end PQZcash.Hinoki.ZK
