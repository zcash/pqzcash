module

public import PQZcash.Hinoki.ZK.CompactSBridge
public import PQZcash.Hinoki.ZK.RoundsDecode

@[expose] public section

/-!
# The compact game in rounds, with decoded challenges

`CompactSBridge.lean` ties the staged game of `CompactS.lean` to a game in rounds by a layout
whose passing view in rounds is a function of the passing view of the staged game. That needs
the staged view to hold every challenge whole. This file removes the restriction. The challenges
are oracle answers, the coins of the staged game are decoded from them, and the simulator draws
the answers again in the fibre of the coins (`RoundsDecode.lean`).

## Objects

* `Interactive.DecodedLayout G O τ Satisfies good n C M Z ε`: a prover in rounds for each
  statement and witness, a decoding `dec` of the `n` challenges into the header coins and the
  verifier's coins whose law is within `ε` of the coins of the staged game, a reading `coinsOf`
  of the coins from a passing staged view, and a rearrangement `lift` of that view and of the
  challenges.
* `Interactive.doneView`: what is kept of a late-checked view when every public stop is a
  failure, also a public abort of the prefix. `keptView` of `CompactSBridge.lean` keeps a view
  whose prefix aborted, as `Retry.lateFailed` does. A prover in rounds retries after such an
  abort, so the layouts of this file use `doneView`.
* `Interactive.DecodedLayout.simLaw`: the law of what the simulator keeps of one attempt. It
  runs the simulator of the late-checked game, keeps the view if it passes `doneView`, draws the
  challenges uniformly among those that decode to the coins of the view, and applies `lift`.
  It is a function of the statement.

## Results

* `Interactive.staged_decoded_successOnly_hvzk_error_bound`: hiding given the public check, for
  the interleaved game. What is kept of one interleaved attempt is within `ε` of `simLaw`. The
  only loss is the distance `ε` of the decoded coins from the coins of the staged game.

Both are conditional on the hypotheses of `staged_successOnly_hvzk_capstone` and on the fields
`hrec`, `hid`, `hgood` of the layout. `PlacementSRounds.lean` builds a layout for the placement
S and proves these fields.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle
open scoped ENNReal

namespace Interactive

universe uPub uRest

section Layout

variable {B Stmt Wit HC Hd Pins TP TV CS Ab : Type*} {Pub : Type uPub} {Data Pads Words : Type*}
  {Rest : Pub → Type uRest} [CommRing B]
  [AddCommGroup Data] [Module B Data] [AddCommGroup Pads] [Module B Pads]
  [AddCommGroup Words] [Module B Words] [AddCommGroup Pins] [Module B Pins]
  [∀ pub, AddCommGroup (Rest pub)] [∀ pub, Module B (Rest pub)]

/-- What is kept of a late-checked view when every public stop is a failure: the view, if the
pin check passed, the prefix completed and the late check passed. A public abort of the prefix
is a failure here. `keptView` keeps it. -/
def doneView (v : View Hd Pins Ab fun pub : Pub => Option (Rest pub)) :
    Option (View Hd Pins Ab fun pub : Pub => Option (Rest pub)) :=
  match v with
  | (_, some (_, .done ⟨_, some _⟩)) => some v
  | _ => none

omit [AddCommGroup Pins] [∀ pub, AddCommGroup (Rest pub)] in
/-- `doneView` keeps less than `keptView`. -/
theorem doneView_eq_bind (v : View Hd Pins Ab fun pub : Pub => Option (Rest pub)) :
    doneView v = (keptView v).bind doneView := by
  obtain ⟨hd, o⟩ := v
  cases o with
  | none => rfl
  | some q =>
    obtain ⟨h, r⟩ := q
    cases r with
    | abort e => rfl
    | done s =>
      obtain ⟨pub, u⟩ := s
      cases u <;> rfl

variable (G : PrefixGame B Stmt Wit HC Hd Pins TP TV CS Ab Pub Data)
  (O : OpeningLayout B Hd Pub Data Pads Words Pins Rest) (τ : Tapes HC TP TV CS)

/-- A completed and passing attempt of the late-checked game, in full: the pin check passed, the
prefix returned a final public state, the late check passed, and the view is the header, the
pins, that state and the later rows of the word. -/
theorem doneView_realRunChecked_eq_some {good : Hd → Pins → Pub → Bool} {x : Stmt} {w : Wit}
    {c : HC × TP × Pads × TV} {v : View Hd Pins Ab fun pub : Pub => Option (Rest pub)}
    (hv : doneView (realRunChecked G O (lateCheck good) x w c) = some v) :
    ∃ pub, (O.C (G.header x c.1)).isSome = true ∧
      G.real x w (G.header x c.1)
        (O.J (G.header x c.1) (O.E (G.header x c.1) (G.data x w c.2.1) +
          O.P (G.header x c.1) c.2.2.1)) c.2.1 c.2.2.2 = .done pub ∧
      good (G.header x c.1)
        (O.J (G.header x c.1) (O.E (G.header x c.1) (G.data x w c.2.1) +
          O.P (G.header x c.1) c.2.2.1)) pub = true ∧
      v = (G.header x c.1,
        some (O.J (G.header x c.1) (O.E (G.header x c.1) (G.data x w c.2.1) +
            O.P (G.header x c.1) c.2.2.1),
          .done ⟨pub, some (O.L pub (O.E (G.header x c.1) (G.data x w c.2.1) +
            O.P (G.header x c.1) c.2.2.1))⟩)) := by
  unfold realRunChecked at hv
  split_ifs at hv with hC
  · dsimp only [realRun] at hv
    cases hr : G.real x w (G.header x c.1)
        (O.J (G.header x c.1) (O.E (G.header x c.1) (G.data x w c.2.1) +
          O.P (G.header x c.1) c.2.2.1)) c.2.1 c.2.2.2 with
    | abort e =>
      rw [hr] at hv
      exact absurd hv (by simp [doneView])
    | done pub =>
      rw [hr] at hv
      by_cases hg : good (G.header x c.1)
          (O.J (G.header x c.1) (O.E (G.header x c.1) (G.data x w c.2.1) +
            O.P (G.header x c.1) c.2.2.1)) pub = true
      · refine ⟨pub, hC, rfl, hg, ?_⟩
        simp only [Result.map_done, lateCheck, hg, ↓reduceIte, doneView, Option.some.injEq] at hv
        exact hv.symm
      · rw [Bool.not_eq_true] at hg
        simp only [Result.map_done, lateCheck, hg, Bool.false_eq_true, ↓reduceIte, doneView] at hv
        cases hv
  · exact absurd hv (by simp [doneView])

/-- A layout in rounds of the late-checked game with the check `good`, with challenges that are
decoded. `C` is the type of a challenge, `M` of a message and `Z` of the final response.

* `dec_close`: the decoded challenges are within `ε` of the coins of the staged game.
* `hrec`: a passing view of the staged game records its header coins and verifier's coins.
  A view passes when `doneView` keeps it: a public abort of the prefix is a failure.
* `hid`: on the same tape, pads and challenges, what is kept of the view in rounds is `lift` of
  what is kept of the staged attempt and of the challenges.
* `hgood`: a view in rounds that passes belongs to a run that did not stop. -/
structure DecodedLayout (Satisfies : Stmt → Wit → Prop) (good : Hd → Pins → Pub → Bool) (n : ℕ)
    (C M Z : Type*) [Fintype C] [Nonempty C] (ε : ℝ≥0∞) where
  /-- The prover in rounds. Its private state is the prover's tape and the pads. -/
  prover : Stmt → Wit → Rounds.Prover (TP × Pads) C M Z
  /-- The header coins and the verifier's coins of the staged game, from the challenges. -/
  dec : Stmt → (Fin n → C) → HC × TV
  dec_close : ∀ x,
    EventClose ((uniform (Fin n → C)).map (dec x)) (prodLaw τ.header τ.verifier) ε
  /-- The public test of a view in rounds. -/
  goodR : Stmt → Rounds.View M C Z → Bool
  /-- The public stop of the game in rounds. -/
  halt : Stmt → List (M × C) → Bool
  /-- The coins of a passing view of the staged game. -/
  coinsOf : Stmt → View Hd Pins Ab (fun pub : Pub => Option (Rest pub)) → HC × TV
  /-- The view in rounds of a passing attempt, from its view in the staged game and the
  challenges. -/
  lift : Stmt → View Hd Pins Ab (fun pub : Pub => Option (Rest pub)) → (Fin n → C) →
    Rounds.View M C Z
  hgood : ∀ x w ω cs, goodR x ((prover x w).view ω cs) = true →
    ∀ i < cs.length, halt x ((prover x w).rounds ω [] (cs.take i)) = false
  hrec : ∀ x w, Satisfies x w → ∀ s ∈ τ.prover.support, ∀ (p : Pads) (k : HC × TV) v,
    doneView (realRunChecked G O (lateCheck good) x w (k.1, s, p, k.2)) = some v →
      coinsOf x v = k
  hid : ∀ x w, Satisfies x w → ∀ s ∈ τ.prover.support, ∀ (p : Pads) (cs : Fin n → C),
    Rounds.pass (goodR x) ((prover x w).view (s, p) (List.ofFn cs)) =
      (doneView (realRunChecked G O (lateCheck good) x w
        ((dec x cs).1, s, p, (dec x cs).2))).map fun v => lift x v cs

variable {G O τ} {Satisfies : Stmt → Wit → Prop} [Fintype Pads] [Fintype Pins]
  {good : Hd → Pins → Pub → Bool} {n : ℕ} {C M Z : Type*} [Fintype C] [Nonempty C] {ε : ℝ≥0∞}

/-- The law of what the simulator keeps of one attempt of the game in rounds. It has no witness
among its arguments. -/
noncomputable def DecodedLayout.simLaw (Λ : DecodedLayout G O τ Satisfies good n C M Z ε)
    (x : Stmt) : PMF (Option (Rounds.View M C Z)) :=
  (((Interactive.simulator G O τ (lateCheck good)).law x).map doneView).bind
    (Rounds.resample (Λ.dec x) (Λ.coinsOf x) (Λ.lift x))

/-- One attempt of the late-checked game keeps what one attempt of its simulator keeps. -/
theorem lateChecked_attempt_successOnly_eq (hsim : G.Simulated τ Satisfies) (hO : O.Sound)
    (good : Hd → Pins → Pub → Bool)
    (hunit : ∀ x hd h pub, G.SimReachable τ x hd h pub → G.query pub (O.unit pub) = 1)
    (hcov : ∀ x hd h pub, G.SimReachable τ x hd h pub → (O.C hd).isSome → good hd h pub = true →
      Covers (G.query pub) (O.E hd) (O.P hd) ((O.J hd).prod (O.L pub)))
    {x : Stmt} {w : Wit} (hw : Satisfies x w) :
    (realCheckedLaw G O τ (lateCheck good) x w).map keptView =
      ((Interactive.simulator G O τ (lateCheck good)).law x).map keptView := by
  have h := staged_attempt_successOnly_eq hsim hO good hunit hcov
    (Part := fun _ => PUnit.{1}) (fun _ _ _ _ => PUnit.unit) hw
  rw [← h, realCheckedLaw, realCheckedLaw, PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun c => ?_)
  exact congrArg keptView (coarsen_realRunChecked G O good _ x w c).symm

/-- The same when a public abort of the prefix is a failure. -/
theorem lateChecked_attempt_done_eq (hsim : G.Simulated τ Satisfies) (hO : O.Sound)
    (good : Hd → Pins → Pub → Bool)
    (hunit : ∀ x hd h pub, G.SimReachable τ x hd h pub → G.query pub (O.unit pub) = 1)
    (hcov : ∀ x hd h pub, G.SimReachable τ x hd h pub → (O.C hd).isSome → good hd h pub = true →
      Covers (G.query pub) (O.E hd) (O.P hd) ((O.J hd).prod (O.L pub)))
    {x : Stmt} {w : Wit} (hw : Satisfies x w) :
    (realCheckedLaw G O τ (lateCheck good) x w).map doneView =
      ((Interactive.simulator G O τ (lateCheck good)).law x).map doneView := by
  have h := congrArg (PMF.map fun o => o.bind doneView)
    (lateChecked_attempt_successOnly_eq hsim hO good hunit hcov hw)
  have e : (fun o : Option (View Hd Pins Ab fun pub : Pub => Option (Rest pub)) =>
      o.bind doneView) ∘ keptView = doneView := funext fun v => (doneView_eq_bind v).symm
  rwa [PMF.map_comp, PMF.map_comp, e] at h

/-- **Hiding given the public check, for the interleaved game with decoded challenges.** Under
the hypotheses of `staged_successOnly_hvzk_capstone` and for a layout `Λ` with decoded
challenges, what a success-only publication keeps of one interleaved attempt, with the stop
`Λ.halt`, is within `ε` of `Λ.simLaw x` on every event. Here `ε` is the distance of the decoded
coins from the coins of the staged game. Nothing is assumed about the rows that a failed attempt
has sent. Conditional on `hsim`, `hunit`, `hcov` and on the fields of `Λ`. -/
theorem staged_decoded_successOnly_hvzk_error_bound (hsim : G.Simulated τ Satisfies)
    (hO : O.Sound)
    (hunit : ∀ x hd h pub, G.SimReachable τ x hd h pub → G.query pub (O.unit pub) = 1)
    (hcov : ∀ x hd h pub, G.SimReachable τ x hd h pub → (O.C hd).isSome → good hd h pub = true →
      Covers (G.query pub) (O.E hd) (O.P hd) ((O.J hd).prod (O.L pub)))
    (Λ : DecodedLayout G O τ Satisfies good n C M Z ε) {x : Stmt} {w : Wit}
    (hw : Satisfies x w) :
    EventClose
      (((Λ.prover x w).interleaved (Λ.halt x) n (prodLaw τ.prover (uniform Pads))).map
        (Rounds.passed (Λ.goodR x)))
      (Λ.simLaw x) ε := by
  rw [(Λ.prover x w).interleaved_passed _ _ (Λ.hgood x w)]
  have h := (Λ.prover x w).coinsFirst_pass_decoded_error_bound (Λ.goodR x) n
    (prodLaw τ.prover (uniform Pads)) (Λ.dec x)
    (fun ω k => doneView (realRunChecked G O (lateCheck good) x w (k.1, ω.1, ω.2, k.2)))
    (Λ.coinsOf x) (Λ.lift x)
    (fun ω hω k v hv => Λ.hrec x w hw ω.1 (mem_support_prodLaw.mp hω).1 ω.2 k v hv)
    (fun ω hω cs => Λ.hid x w hw ω.1 (mem_support_prodLaw.mp hω).1 ω.2 cs) (Λ.dec_close x)
  have hreal : ((prodLaw τ.prover (uniform Pads)).bind fun ω =>
      (prodLaw τ.header τ.verifier).map fun k =>
        doneView (realRunChecked G O (lateCheck good) x w (k.1, ω.1, ω.2, k.2))) =
      (realCheckedLaw G O τ (lateCheck good) x w).map doneView := by
    rw [realCheckedLaw, PMF.map_comp, map_prodLaw_reorder]
    rfl
  rw [hreal, lateChecked_attempt_done_eq hsim hO good hunit hcov hw] at h
  exact h

end Layout

end Interactive

end PQZcash.Hinoki.ZK
