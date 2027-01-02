module

public import PQZcash.Hinoki.ZK.FoldedCover
public import PQZcash.Hinoki.ZK.GoodCheckCompact
public import PQZcash.Hinoki.ZK.StepListOpening

@[expose] public section

/-!
# Hiding with the folded message in the view, and with an unsalted second tree in the clear

`FoldedCover.lean` proves that a placement S with no block-pad block covers the data against the
pins, the later disclosures and **every coordinate of the message of level 1** (the folded
message) whenever the predicate `LanePads.GoodS₀` of level 0 holds. This file puts that
coverage in the interactive game of `Interactive.lean` and in the game of a step list
(`StepListOpening.lean`): the view of an attempt that passes its check holds the whole folded
message beside the later rows, and it has the law of a simulator that takes no witness.

The second Merkle tree of the opening commits to the columns of the encoding of the folded
message. So a view that holds the folded message holds, as a public function of it, the input
of every leaf of a second tree that is hashed **without salts** (`CompactS.bareOut`): the
columns `ColumnCode.column₁` at all positions, opened or not. The statements named `bare` are
the hiding statements for that view. They are what the proof model of this library can say of
removing the leaf salts of the second tree at a key with a pad for every cell of the folded
message, such as the key switch authorization (`notes/second-tree-salt.md`).

## What the simulator does

The simulator is `Interactive.simulator` for the layout with the folded message
(`CompactS.foldedLayout`). As for every layout, it draws the header coins, uniform pins, the
coins of the simulated prefix and fresh pads, takes the dummy data `target • unit`, corrects the
pads to the pins, and opens the dummy word. What is new is only what it opens: the later rows
**and the folded message of the dummy word**. In the `bare` statements it then computes every
column of the second tree from that simulated folded message. It reads no witness, no data and
no tape of the prover.

## Results

* `OpeningLayout.withRows`: a layout with more linear rows in its later disclosures.
  `Interactive.mapOut`, `perfectHVZK_mapOut`: a public function of what the run shows keeps
  perfect HVZK.
* `CompactS.foldedLayout`, `placementS_folded_late_checked_hvzk_capstone`,
  `placementS_folded_staged_successOnly_hvzk_capstone`: the theorems of `CompactS.lean` for the
  view with the folded message, when the check implies coverage against `LanePads.foldedView`.
* `placementS_bare_late_checked_hvzk_capstone`, `placementS_bare_staged_successOnly_hvzk_capstone`:
  the same for the view with the columns of the second tree at all positions.
* `StepList.folded_*` and `StepList.bare_*`: these for any step list.
* `StepList.lanePads_folded_successOnly_hvzk_capstone`,
  `StepList.lanePads_bare_lateChecked_hvzk_capstone`,
  `StepList.lanePads_bare_successOnly_hvzk_capstone`: for a placement with no block-pad block
  and the check `CompactS.level₀CheckOf`, the test of `GoodS₀` at the coins of the opening. The
  coverage hypothesis is then a theorem (`LanePads.coversS_folded`).
* `StepList.lanePads_folded_successOnly_checked_hvzk_capstone`,
  `StepList.lanePads_bare_lateChecked_checked_hvzk_capstone`,
  `StepList.lanePads_bare_successOnly_checked_hvzk_capstone`: the same three for the check
  `CompactS.checkOf`, the pruned test `Prune.goodCheckPruned`, which is the check of the hiding
  theorems of `StepListKeyOpening.lean` and `KeyOpeningHiding.lean`.

## Which check an attempt runs

The two families differ in the public check that decides whether an attempt is published, and
so in the prover that they describe. `level₀CheckOf` tests the coins of level 0 only. `checkOf`
is the check of the existing hiding theorems; it tests level 1 as well, so it rejects more, and
whenever it passes the test of level 0 passes (`LanePads.level₀Check_of_goodCheckPruned`). A
statement for one check is not a statement about a prover that runs the other. The bound
`level₀Bound` on how often an attempt fails (`Check/LanePads.lean`) is for the test of level 0.
It is not a bound for `checkOf`, whose bounds in the library have a term for the opened
positions.

`OpeningLayout.Sound.withRows`, `mapOut_realRunChecked` and `mapOut_simRun` are steps of the
proofs here. Every capstone of this file is a named result: the library has no game that uses
them.

## What is not claimed

* **No hash.** These are statements about the interactive model, where the coins of the opening
  are drawn, not hashed from the transcript. They do not say that an opening with an unsalted
  second tree is simulated in the random-oracle model. Every random-oracle game of the library
  (`KeyPlainRom.lean` and the files around it) salts the leaves of both trees, and its bound
  has a term for the seed of the salts of the second tree. A game without those salts is not
  defined.
* **The first tree is not in the view.** The leaves of the first tree are hidden by their salts
  in the random-oracle games and by nothing here. `FoldedLeaf.lean` proves that the bound on
  guessing a closed leaf of the first tree holds given the folded message.
* **Block-pad keys are not covered.** With a block-pad block the folded message is not hidden
  as a whole, and the coverage hypothesis of the `folded` statements fails. IronwoodJoinSplit
  2×2 and 5×5, OrchardRecovery, SaplingRecovery and the Orchard key switch have block-pad
  blocks.
* The Rust at common `a71b2fe4` salts the second tree (`salted(level) = level > 0`).
* How often the check passes is in `Check/LanePads.lean` and `Check/FoldedCover.lean`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle

/-! ## A layout with more rows, and a public function of what a run shows -/

section WithRows

universe uPub uRest uExtra uOut uOut'

variable {B Stmt Wit HC Hd Pins TP TV CS Ab : Type*} {Pub : Type uPub} {Data Pads Words : Type*}
  {Rest : Pub → Type uRest} {Extra : Pub → Type uExtra} {Out : Pub → Type uOut}
  {Out' : Pub → Type uOut'} [CommRing B]
  [AddCommGroup Data] [Module B Data] [AddCommGroup Pads] [Module B Pads]
  [AddCommGroup Words] [Module B Words] [AddCommGroup Pins] [Module B Pins]
  [∀ pub, AddCommGroup (Rest pub)] [∀ pub, Module B (Rest pub)]
  [∀ pub, AddCommGroup (Extra pub)] [∀ pub, Module B (Extra pub)]

/-- An opening layout with more rows: the later disclosures of a word are those of `O` together
with the linear map `X pub` of the word. The word, the pins and the pin solve are those of
`O`. -/
def OpeningLayout.withRows (O : OpeningLayout B Hd Pub Data Pads Words Pins Rest)
    (X : ∀ pub, Words →ₗ[B] Extra pub) :
    OpeningLayout B Hd Pub Data Pads Words Pins (fun pub => Rest pub × Extra pub) where
  E := O.E
  P := O.P
  J := O.J
  C := O.C
  L pub := (O.L pub).prod (X pub)
  unit := O.unit

/-- A sound layout stays sound with more rows: the pin solve is unchanged. -/
theorem OpeningLayout.Sound.withRows {O : OpeningLayout B Hd Pub Data Pads Words Pins Rest}
    (h : O.Sound) (X : ∀ pub, Words →ₗ[B] Extra pub) : (O.withRows X).Sound :=
  h

namespace Interactive

/-- Apply a public function `g` of the final public state to what a view shows of the later
disclosures. The header, the pins and an abort are unchanged. -/
def mapOut (g : ∀ pub, Out pub → Out' pub) (v : View Hd Pins Ab Out) : View Hd Pins Ab Out' :=
  (v.1, v.2.map fun q => (q.1, q.2.map fun s => ⟨s.1, g s.1 s.2⟩))

variable (G : PrefixGame B Stmt Wit HC Hd Pins TP TV CS Ab Pub Data)
  (O : OpeningLayout B Hd Pub Data Pads Words Pins Rest) (τ : Tapes HC TP TV CS)
  (disc : Disclose Hd Pins Rest Out)

/-- On the same coins, the run that shows `g` of what `disc` shows is `mapOut g` of the run
with `disc`. -/
theorem mapOut_realRunChecked (g : ∀ pub, Out pub → Out' pub) (x : Stmt) (w : Wit)
    (c : HC × TP × Pads × TV) :
    mapOut g (realRunChecked G O disc x w c) =
      realRunChecked G O (fun hd h pub u => g pub (disc hd h pub u)) x w c := by
  unfold realRunChecked
  split_ifs with hC
  · simp only [realRun, mapOut, Option.map_some]
    congr 3
    cases G.real x w (G.header x c.1) _ c.2.1 c.2.2.2 <;> rfl
  · rfl

/-- On the same coins, the simulator that shows `g` of what `disc` shows is `mapOut g` of the
simulator with `disc`: it computes `g` from its own simulated disclosures. -/
theorem mapOut_simRun (g : ∀ pub, Out pub → Out' pub) (x : Stmt) (c : HC × Pins × CS × Pads) :
    mapOut g (simRun G O disc x c) =
      simRun G O (fun hd h pub u => g pub (disc hd h pub u)) x c := by
  unfold simRun
  cases O.C (G.header x c.1) with
  | none => rfl
  | some ci =>
    simp only [mapOut, simFinish, Option.map_some]
    congr 3
    cases G.sim x (G.header x c.1) c.2.1 c.2.2.1 <;> rfl

variable {G O τ disc} {Satisfies : Stmt → Wit → Prop} [Fintype Pads] [Fintype Pins]

/-- **A public function of what the run shows keeps perfect HVZK.** If the view of the prover
with a pin check that shows `disc` of its later disclosures has the law of the simulator, so has
the view that shows `g` of it, for the simulator that applies `g` to its own output. -/
theorem perfectHVZK_mapOut (g : ∀ pub, Out pub → Out' pub)
    (h : PerfectHVZK Satisfies (realCheckedLaw G O τ disc) (simulator G O τ disc)) :
    PerfectHVZK Satisfies (realCheckedLaw G O τ fun hd h pub u => g pub (disc hd h pub u))
      (simulator G O τ fun hd h pub u => g pub (disc hd h pub u)) := by
  intro x w hw
  have e := congrArg (PMF.map (mapOut g)) (h x w hw)
  simpa only [realCheckedLaw, Simulator.law, simulator, PMF.map_comp, Function.comp_def,
    mapOut_realRunChecked, mapOut_simRun] using e

/-- **Success-only HVZK for a public function of a passing attempt.** Let the late-checked game
be perfect HVZK (`h`). Take the prover whose failed attempt has shown `part` of the later rows,
who retries up to `c` times with fresh coins and publishes `g` of the first passing attempt.
Its publication has the law of the retrying simulator that applies `g` to its own output. No
hypothesis is made on `part`: a discarded attempt is not published. -/
theorem staged_mapOut_successOnly_hvzk {Part : Pub → Type*} {Rest' : Pub → Type*}
    (good : Hd → Pins → Pub → Bool)
    (h : PerfectHVZK Satisfies (realCheckedLaw G O τ (lateCheck good))
      (simulator G O τ (lateCheck good)))
    (g : ∀ pub, Option (Rest pub) → Option (Rest' pub))
    (part : ∀ (_ : Hd) (_ : Pins) (pub : Pub), Rest pub → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (Retry.realLaw (realCheckedLaw G O τ (stagedCheck good part))
        (fun v => Retry.splitBy lateFailed (mapOut g (coarsen v))) c Retry.successOnly)
      (Retry.simulator (simulator G O τ fun hd h pub u => g pub (lateCheck good hd h pub u))
        (Retry.splitBy lateFailed) c Retry.successOnly) := by
  intro x w hw
  have h1 : (realCheckedLaw G O τ (stagedCheck good part) x w).map
      (fun v => Retry.splitBy lateFailed (mapOut g (coarsen v))) =
      ((simulator G O τ fun hd h pub u => g pub (lateCheck good hd h pub u)).law x).map
        (Retry.splitBy lateFailed) := by
    rw [← perfectHVZK_mapOut g h x w hw]
    simp only [realCheckedLaw, PMF.map_comp, Function.comp_def, coarsen_realRunChecked,
      mapOut_realRunChecked]
  rw [Retry.realLaw, Retry.simulator_law, h1]

end Interactive

end WithRows

/-! ## The placement S with the folded message in the view -/

namespace CompactS

open Fold Peel Level Disclosures LayoutS Interactive Module

section Layout

variable {B : Type*} [Field B] [DecidableEq B] {G : Geometry} {Hd OC : Type*}
  {S : Placement G} {ι Pub : Type*} [Fintype ι] [DecidableEq ι]

/-- The test of level 0 on a final public state: `LanePads.level₀Check` at the coins that the
frame `F` reads from the header and the coins of the opening. It does not read the query. For a
placement with no block-pad block it implies coverage with the folded message in the view. -/
def level₀CheckOf (S : Placement G) (F : Frame B G Hd OC) :
    Hd → (Fin G.pins → B) → Hd × Pub × OC → Bool :=
  fun hd _ v => LanePads.level₀Check S (F.coins hd v.2.2)

/-- **The opening layout of the placement S with the whole message of level 1.** It is
`CompactS.layout` with one more block of later rows: the folded message `fold₀` of the word at
the coins of the final public state, all `2 ^ lanes₁ * finalWords` cells of it. The word, the
pins and the pin solve are those of `layout`. -/
def foldedLayout (D : DataLayout S ι) (F : Frame B G Hd OC) (piv : Fin G.pins → S.PadIdx) (u : ι)
    (ℓ : Pub → Dual B (ι → B)) :
    OpeningLayout B Hd (Hd × Pub × OC) (ι → B) (S.PadIdx → B) (Words B G) (Fin G.pins → B)
      (fun _ => (Fin G.laterCount → B) × Mid B G) :=
  (layout D F piv u ℓ).withRows fun pub => fold₀ (F.coins pub.1 pub.2.2)

variable (D : DataLayout S ι) (F : Frame B G Hd OC) (piv : Fin G.pins → S.PadIdx) (u : ι)

variable {Stmt Wit HC TP TV CS Ab : Type*}
  {Γ : PrefixGame B Stmt Wit HC Hd (Fin G.pins → B) TP TV CS Ab Pub (ι → B)}
  {τ : Tapes HC TP TV CS} {Satisfies : Stmt → Wit → Prop} {ν : PMF OC}

/-- The coverage hypothesis of the generic theorems for `foldedLayout`, from coverage against
`LanePads.foldedView` at the coins of the frame: the reference rows `Disclosures.Lmap` and the
folded message. -/
theorem foldedLayout_covers {good : Hd → (Fin G.pins → B) → Hd × Pub × OC → Bool}
    (hcov : ∀ x hd h pub oc, Γ.SimReachable τ x hd h pub → oc ∈ ν.support →
      (pivotSolve (F.J hd ∘ₗ P S) piv).isSome → good hd h (hd, pub, oc) = true →
        Covers (Γ.query pub) D.E (P S)
          (LanePads.foldedView (F.coins hd oc) (D.extend (Γ.query pub))))
    (x : Stmt) (hd : Hd) (h : Fin G.pins → B) (pub : Hd × Pub × OC)
    (hr : (Γ.withCoins OC).SimReachable (τ.withCoins ν) x hd h pub)
    (hsome : ((foldedLayout D F piv u Γ.query).C hd).isSome) (hg : good hd h pub = true) :
    Covers ((Γ.withCoins OC).query pub) ((foldedLayout D F piv u Γ.query).E hd)
      ((foldedLayout D F piv u Γ.query).P hd)
      (((foldedLayout D F piv u Γ.query).J hd).prod ((foldedLayout D F piv u Γ.query).L pub)) := by
  obtain ⟨hhd, hr', hoc⟩ := PrefixGame.simReachable_withCoins hr
  obtain ⟨hd', pub, oc⟩ := pub
  change hd' = hd at hhd
  subst hhd
  refine (hcov x hd' h pub oc hr' hoc hsome hg).of_ker_le fun w _ hw => ?_
  have h0 : ((Disclosures.J (F.coins hd' oc)).prod
      (Lmap (F.coins hd' oc) (D.extend (Γ.query pub)))) w = 0 := congrArg Prod.fst hw
  have h1 : Disclosures.J (F.coins hd' oc) w = 0 := congrArg Prod.fst h0
  have h2 : Lmap (F.coins hd' oc) (D.extend (Γ.query pub)) w = 0 := congrArg Prod.snd h0
  have h3 : fold₀ (F.coins hd' oc) w = 0 := congrArg Prod.snd hw
  refine Prod.ext ?_ (Prod.ext ?_ h3)
  · change F.J hd' w = 0
    rw [← F.J_coins hd' oc]
    exact h1
  · exact LmapC_eq_zero_of_Lmap _ _ h2

end Layout

section Hiding

variable {B : Type} [Field B] [DecidableEq B] [Fintype B] {G : Geometry} {Hd OC : Type*}
  {S : Placement G} {ι Pub : Type*} [Fintype ι] [DecidableEq ι] {m₁ m₂ : ℕ}

/-- **What a second tree without salts shows of an opening.** From the later rows and the folded
message `mid`: the later rows, and the column `K.column₁ mid j` of the encoded table of level 1
at **every** position `j`, opened or not. Column `j` is the whole input of leaf `j` of the second
tree when it is hashed without a salt, so every such tree, its root and its paths are public
functions of this. -/
def bareOut (K : ColumnCode B G Hd OC m₁ m₂) (r : (Fin G.laterCount → B) × Mid B G) :
    (Fin G.laterCount → B) × (Fin m₂ → List B) :=
  (r.1, fun j => K.column₁ r.2 j)

/-- The late check for a second tree in the clear: if `good` holds the run shows `bareOut K` of
its later rows and its folded message, and otherwise nothing. -/
def bareCheck (K : ColumnCode B G Hd OC m₁ m₂)
    (good : Hd → (Fin G.pins → B) → Hd × Pub × OC → Bool) :
    Disclose Hd (Fin G.pins → B) (fun _ : Hd × Pub × OC => (Fin G.laterCount → B) × Mid B G)
      (fun _ => Option ((Fin G.laterCount → B) × (Fin m₂ → List B))) :=
  fun hd h pub u =>
    (lateCheck (Rest := fun _ => (Fin G.laterCount → B) × Mid B G) good hd h pub u).map
      (bareOut K)

variable (D : DataLayout S ι) (F : Frame B G Hd OC) (piv : Fin G.pins → S.PadIdx) (u : ι)
  {Stmt Wit HC TP TV CS Ab : Type*}
  {Γ : PrefixGame B Stmt Wit HC Hd (Fin G.pins → B) TP TV CS Ab Pub (ι → B)}
  {τ : Tapes HC TP TV CS} {Satisfies : Stmt → Wit → Prop}

/-- **Perfect HVZK of the placement S with the folded message in the view, one attempt, coins
first.** Let the prefix be simulated (`hsim`), and let the query be `1` on the unit vector of
`u` (`hunit`). If the public check `good` implies that the pads cover the data against the
pins, the reference rows and the whole folded message (`hcov`, coverage against
`LanePads.foldedView`), the view of the prover with the pin solve and the late check, which
shows the later rows **and the folded message** when the check passes, has the law of the
simulator's output. `hcov` holds for a placement with no block-pad block and coins with
`GoodS₀` (`LanePads.coversS_folded`). With a block-pad block it is not proved, and it is
measured to fail (`notes/second-tree-salt.md` §3.5). -/
theorem placementS_folded_late_checked_hvzk_capstone (hsim : Γ.Simulated τ Satisfies)
    (ν : PMF OC) (good : Hd → (Fin G.pins → B) → Hd × Pub × OC → Bool)
    (hunit : ∀ x hd h pub, Γ.SimReachable τ x hd h pub → Γ.query pub (Pi.single u 1) = 1)
    (hcov : ∀ x hd h pub oc, Γ.SimReachable τ x hd h pub → oc ∈ ν.support →
      (pivotSolve (F.J hd ∘ₗ P S) piv).isSome → good hd h (hd, pub, oc) = true →
        Covers (Γ.query pub) D.E (P S)
          (LanePads.foldedView (F.coins hd oc) (D.extend (Γ.query pub)))) :
    PerfectHVZK Satisfies
      (realCheckedLaw (Γ.withCoins OC) (foldedLayout D F piv u Γ.query) (τ.withCoins ν)
        (lateCheck good))
      (simulator (Γ.withCoins OC) (foldedLayout D F piv u Γ.query) (τ.withCoins ν)
        (lateCheck good)) :=
  interactive_late_checked_hvzk_capstone (hsim.withCoins ν)
    ((layout_sound D F piv u Γ.query).withRows _) good (layout_unit D F piv u hunit)
    (foldedLayout_covers D F piv u hcov)

/-- **Success-only HVZK of the placement S with the folded message in the view.** Under the
hypotheses of `placementS_folded_late_checked_hvzk_capstone`, the prover whose failed attempt
has shown `part` of the later rows and the folded message, and who publishes the first passing
attempt of up to `c`, is perfect HVZK. The published attempt holds the whole folded message. -/
theorem placementS_folded_staged_successOnly_hvzk_capstone {Part : Hd × Pub × OC → Type*}
    (hsim : Γ.Simulated τ Satisfies) (ν : PMF OC)
    (good : Hd → (Fin G.pins → B) → Hd × Pub × OC → Bool)
    (hunit : ∀ x hd h pub, Γ.SimReachable τ x hd h pub → Γ.query pub (Pi.single u 1) = 1)
    (hcov : ∀ x hd h pub oc, Γ.SimReachable τ x hd h pub → oc ∈ ν.support →
      (pivotSolve (F.J hd ∘ₗ P S) piv).isSome → good hd h (hd, pub, oc) = true →
        Covers (Γ.query pub) D.E (P S)
          (LanePads.foldedView (F.coins hd oc) (D.extend (Γ.query pub))))
    (part : ∀ (_ : Hd) (_ : Fin G.pins → B) (pub : Hd × Pub × OC),
      (Fin G.laterCount → B) × Mid B G → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (Retry.realLaw
        (realCheckedLaw (Γ.withCoins OC) (foldedLayout D F piv u Γ.query) (τ.withCoins ν)
          (stagedCheck good part))
        (fun v => Retry.splitBy lateFailed (coarsen v)) c Retry.successOnly)
      (Retry.simulator
        (simulator (Γ.withCoins OC) (foldedLayout D F piv u Γ.query) (τ.withCoins ν)
          (lateCheck good))
        (Retry.splitBy lateFailed) c Retry.successOnly) :=
  staged_successOnly_hvzk_capstone (hsim.withCoins ν)
    ((layout_sound D F piv u Γ.query).withRows _) good (layout_unit D F piv u hunit)
    (foldedLayout_covers D F piv u hcov) part c

/-- **Perfect HVZK of the placement S with a second tree in the clear, one attempt, coins
first.** Under the hypotheses of `placementS_folded_late_checked_hvzk_capstone`, for every
column code `K`: the view of the prover with the pin solve and the late check, which shows the
later rows and the columns `K.column₁` of the second tree at **all** positions when the check
passes, has the law of the simulator's output. The simulator computes the columns from the
folded message of its own dummy word.

No salt of the second tree occurs. This is the interactive model: the coins are drawn and no
hash is applied. It is not a statement about a random-oracle game. -/
theorem placementS_bare_late_checked_hvzk_capstone (K : ColumnCode B G Hd OC m₁ m₂)
    (hsim : Γ.Simulated τ Satisfies) (ν : PMF OC)
    (good : Hd → (Fin G.pins → B) → Hd × Pub × OC → Bool)
    (hunit : ∀ x hd h pub, Γ.SimReachable τ x hd h pub → Γ.query pub (Pi.single u 1) = 1)
    (hcov : ∀ x hd h pub oc, Γ.SimReachable τ x hd h pub → oc ∈ ν.support →
      (pivotSolve (F.J hd ∘ₗ P S) piv).isSome → good hd h (hd, pub, oc) = true →
        Covers (Γ.query pub) D.E (P S)
          (LanePads.foldedView (F.coins hd oc) (D.extend (Γ.query pub)))) :
    PerfectHVZK Satisfies
      (realCheckedLaw (Γ.withCoins OC) (foldedLayout D F piv u Γ.query) (τ.withCoins ν)
        (bareCheck K good))
      (simulator (Γ.withCoins OC) (foldedLayout D F piv u Γ.query) (τ.withCoins ν)
        (bareCheck K good)) :=
  perfectHVZK_mapOut (fun _ => Option.map (bareOut K))
    (placementS_folded_late_checked_hvzk_capstone D F piv u hsim ν good hunit hcov)

/-- **Success-only HVZK of the placement S with a second tree in the clear.** Under the
hypotheses of `placementS_folded_late_checked_hvzk_capstone`, for every column code `K`: the
prover whose failed attempt has shown `part` of the later rows and the folded message, and who
publishes, of the first passing attempt of up to `c`, the later rows and the columns of the
second tree at all positions, publishes with the law of the retrying simulator. The scope is
that of `placementS_bare_late_checked_hvzk_capstone`. -/
theorem placementS_bare_staged_successOnly_hvzk_capstone {Part : Hd × Pub × OC → Type*}
    (K : ColumnCode B G Hd OC m₁ m₂) (hsim : Γ.Simulated τ Satisfies) (ν : PMF OC)
    (good : Hd → (Fin G.pins → B) → Hd × Pub × OC → Bool)
    (hunit : ∀ x hd h pub, Γ.SimReachable τ x hd h pub → Γ.query pub (Pi.single u 1) = 1)
    (hcov : ∀ x hd h pub oc, Γ.SimReachable τ x hd h pub → oc ∈ ν.support →
      (pivotSolve (F.J hd ∘ₗ P S) piv).isSome → good hd h (hd, pub, oc) = true →
        Covers (Γ.query pub) D.E (P S)
          (LanePads.foldedView (F.coins hd oc) (D.extend (Γ.query pub))))
    (part : ∀ (_ : Hd) (_ : Fin G.pins → B) (pub : Hd × Pub × OC),
      (Fin G.laterCount → B) × Mid B G → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (Retry.realLaw
        (realCheckedLaw (Γ.withCoins OC) (foldedLayout D F piv u Γ.query) (τ.withCoins ν)
          (stagedCheck good part))
        (fun v => Retry.splitBy lateFailed
          (mapOut (fun _ => Option.map (bareOut K)) (coarsen v))) c Retry.successOnly)
      (Retry.simulator
        (simulator (Γ.withCoins OC) (foldedLayout D F piv u Γ.query) (τ.withCoins ν)
          (bareCheck K good))
        (Retry.splitBy lateFailed) c Retry.successOnly) :=
  staged_mapOut_successOnly_hvzk good
    (placementS_folded_late_checked_hvzk_capstone D F piv u hsim ν good hunit hcov)
    (fun _ => Option.map (bareOut K)) part c

end Hiding

end CompactS

/-! ## Any step list -/

namespace StepList

open Schedule LayoutS Disclosures Interactive CompactS

section Game

variable {Φ Γ : Type} {𝔖 : Sorts Φ Γ} {L : Type} {kind : L → Kind Φ Γ}
  {Stmt Wit HC Hd Why : Type} {OC : Type*} {G : Geometry} {S : Placement G} {ι : Type}
  {m₁ m₂ : ℕ}

variable [𝔖.Finite] [Fintype ι] [DecidableEq ι]

/-- What an attempt opens when the folded message is in the view: the later rows and the whole
message of level 1. -/
abbrev FoldedRows (𝔖 : Sorts Φ Γ) (G : Geometry) : Type :=
  (Fin G.laterCount → 𝔖.B) × Mid 𝔖.B G

/-- What an attempt opens with a second tree in the clear: the later rows and the column of the
second tree at each of the `m₂` positions. -/
abbrev BareRows (𝔖 : Sorts Φ Γ) (G : Geometry) (m₂ : ℕ) : Type :=
  (Fin G.laterCount → 𝔖.B) × (Fin m₂ → List 𝔖.B)

/-- The law of the view of one attempt of the prover on the step list `sch`, **with the folded
message among what it opens**: `StepList.attemptLaw` for the layout `CompactS.foldedLayout`.
The policy `disc` says what the view shows of the later rows and the folded message. -/
noncomputable def foldedAttemptLaw {Out : FinalPub 𝔖 kind Stmt Hd G OC → Type*} (sch : List L)
    (M : ProverModel 𝔖 kind Stmt Wit Hd (Fin G.pins → 𝔖.B) (ι → 𝔖.B))
    (R : Replay 𝔖 kind Stmt HC Hd (Fin G.pins → 𝔖.B) Why (ι → 𝔖.B))
    (τ : Tapes HC (ProverTape 𝔖 kind sch) (VerifierTape 𝔖 kind sch) (SimTape 𝔖 kind sch))
    (D : LayoutS.DataLayout S ι) (F : Frame 𝔖.B G Hd OC) (piv : Fin G.pins → S.PadIdx) (u : ι)
    (ν' : PMF OC)
    (disc : Disclose Hd (Fin G.pins → 𝔖.B) (fun _ => FoldedRows 𝔖 G) Out) :
    Stmt → Wit → PMF (AttemptView 𝔖 kind Stmt Hd Why G Out) :=
  realCheckedLaw ((game M R sch).withCoins OC) (foldedLayout D F piv u R.query)
    (τ.withCoins ν') disc

/-- The simulator of one attempt on the step list `sch` with the folded message among what it
opens: `Interactive.simulator` for the public side of the list and the layout
`CompactS.foldedLayout`. It draws header coins, uniform pins, the simulator's tape of the list,
opening coins and uniform pads, opens the later rows and the folded message **of its dummy
word**, and shows `disc` of them. It takes no witness, prover model or data. -/
noncomputable def foldedAttemptSimulator {Out : FinalPub 𝔖 kind Stmt Hd G OC → Type*}
    (sch : List L) (R : Replay 𝔖 kind Stmt HC Hd (Fin G.pins → 𝔖.B) Why (ι → 𝔖.B))
    (ν : Laws 𝔖 HC) (D : LayoutS.DataLayout S ι) (F : Frame 𝔖.B G Hd OC)
    (piv : Fin G.pins → S.PadIdx) (u : ι) (ν' : PMF OC)
    (disc : Disclose Hd (Fin G.pins → 𝔖.B) (fun _ => FoldedRows 𝔖 G) Out) :
    Simulator Stmt (AttemptCoins 𝔖 kind sch HC S OC) (AttemptView 𝔖 kind Stmt Hd Why G Out) :=
  Interactive.simulator ((publicGame R sch).withCoins OC) (foldedLayout D F piv u R.query)
    ((tapes ν sch).withCoins ν') disc

/-- The law of what the retrying prover publishes when a passing attempt shows the later rows
and the whole folded message. Each of up to `c` attempts has the law `foldedAttemptLaw` with
`stagedCheck good part`, on fresh coins. The first passing attempt is published, and nothing
else. -/
noncomputable def foldedPublishedLaw {Part : FinalPub 𝔖 kind Stmt Hd G OC → Type*}
    (sch : List L) (M : ProverModel 𝔖 kind Stmt Wit Hd (Fin G.pins → 𝔖.B) (ι → 𝔖.B))
    (R : Replay 𝔖 kind Stmt HC Hd (Fin G.pins → 𝔖.B) Why (ι → 𝔖.B))
    (τ : Tapes HC (ProverTape 𝔖 kind sch) (VerifierTape 𝔖 kind sch) (SimTape 𝔖 kind sch))
    (D : LayoutS.DataLayout S ι) (F : Frame 𝔖.B G Hd OC) (piv : Fin G.pins → S.PadIdx) (u : ι)
    (ν' : PMF OC) (good : Hd → (Fin G.pins → 𝔖.B) → FinalPub 𝔖 kind Stmt Hd G OC → Bool)
    (part : ∀ (_ : Hd) (_ : Fin G.pins → 𝔖.B) (pub : FinalPub 𝔖 kind Stmt Hd G OC),
      FoldedRows 𝔖 G → Part pub) (c : ℕ) :
    Stmt → Wit → PMF (Option (AttemptView 𝔖 kind Stmt Hd Why G
      fun _ : FinalPub 𝔖 kind Stmt Hd G OC => Option (FoldedRows 𝔖 G))) :=
  Retry.realLaw (foldedAttemptLaw sch M R τ D F piv u ν' (stagedCheck good part))
    (fun v => Retry.splitBy lateFailed (coarsen v)) c Retry.successOnly

/-- The law of what the retrying prover publishes **with a second tree in the clear**: of the
first passing attempt of up to `c`, the later rows and the columns `K.column₁` of the second
tree at all positions, computed from the folded message of the prover's word. A failed attempt
has shown `part` and is not published. -/
noncomputable def barePublishedLaw {Part : FinalPub 𝔖 kind Stmt Hd G OC → Type*}
    (sch : List L) (M : ProverModel 𝔖 kind Stmt Wit Hd (Fin G.pins → 𝔖.B) (ι → 𝔖.B))
    (R : Replay 𝔖 kind Stmt HC Hd (Fin G.pins → 𝔖.B) Why (ι → 𝔖.B))
    (τ : Tapes HC (ProverTape 𝔖 kind sch) (VerifierTape 𝔖 kind sch) (SimTape 𝔖 kind sch))
    (D : LayoutS.DataLayout S ι) (F : Frame 𝔖.B G Hd OC) (piv : Fin G.pins → S.PadIdx) (u : ι)
    (ν' : PMF OC) (K : ColumnCode 𝔖.B G Hd OC m₁ m₂)
    (good : Hd → (Fin G.pins → 𝔖.B) → FinalPub 𝔖 kind Stmt Hd G OC → Bool)
    (part : ∀ (_ : Hd) (_ : Fin G.pins → 𝔖.B) (pub : FinalPub 𝔖 kind Stmt Hd G OC),
      FoldedRows 𝔖 G → Part pub) (c : ℕ) :
    Stmt → Wit → PMF (Option (AttemptView 𝔖 kind Stmt Hd Why G
      fun _ : FinalPub 𝔖 kind Stmt Hd G OC => Option (BareRows 𝔖 G m₂))) :=
  Retry.realLaw (foldedAttemptLaw sch M R τ D F piv u ν' (stagedCheck good part))
    (fun v => Retry.splitBy lateFailed (mapOut (fun _ => Option.map (bareOut K)) (coarsen v)))
    c Retry.successOnly

/-- The retrying simulator for a policy `disc` of the later rows and the folded message: up to
`c` runs of `foldedAttemptSimulator` on independent coins, of which it publishes the first that
passes. With `lateCheck good` it publishes the folded message of its dummy word; with
`bareCheck K good` it publishes the columns of the second tree that it computes from it. -/
noncomputable def foldedRetrySimulator {Rows : Type*} (sch : List L)
    (R : Replay 𝔖 kind Stmt HC Hd (Fin G.pins → 𝔖.B) Why (ι → 𝔖.B)) (ν : Laws 𝔖 HC)
    (D : LayoutS.DataLayout S ι) (F : Frame 𝔖.B G Hd OC) (piv : Fin G.pins → S.PadIdx) (u : ι)
    (ν' : PMF OC)
    (disc : Disclose Hd (Fin G.pins → 𝔖.B) (fun _ => FoldedRows 𝔖 G)
      (fun _ : FinalPub 𝔖 kind Stmt Hd G OC => Option Rows)) (c : ℕ) :
    Simulator Stmt (Fin c → AttemptCoins 𝔖 kind sch HC S OC)
      (Option (AttemptView 𝔖 kind Stmt Hd Why G
        fun _ : FinalPub 𝔖 kind Stmt Hd G OC => Option Rows)) :=
  Retry.simulator (foldedAttemptSimulator sch R ν D F piv u ν' disc) (Retry.splitBy lateFailed)
    c Retry.successOnly

end Game

section Hiding

variable {Φ Γ : Type} {𝔖 : Sorts Φ Γ} [𝔖.Finite] {L : Type} {kind : L → Kind Φ Γ}
  {Stmt Wit HC Hd Why : Type} {OC : Type*} {G : Geometry} {S : Placement G} {ι : Type}
  [Fintype ι] [DecidableEq ι] {sch : List L} {m₁ m₂ : ℕ}
  {M : ProverModel 𝔖 kind Stmt Wit Hd (Fin G.pins → 𝔖.B) (ι → 𝔖.B)}
  {R : Replay 𝔖 kind Stmt HC Hd (Fin G.pins → 𝔖.B) Why (ι → 𝔖.B)} {ν : Laws 𝔖 HC}
  {Satisfies : Stmt → Wit → Prop}

variable (D : LayoutS.DataLayout S ι) (F : Frame 𝔖.B G Hd OC) (piv : Fin G.pins → S.PadIdx)
  (u : ι) (ν' : PMF OC)

/-- **One attempt on any step list with the folded message in the view, when the check implies
folded coverage.** Let the step list satisfy `Schedule.Honest` (`H`), let every header be
possible (`hall`), let the query be `1` on the unit vector of `u` (`hunit`), and let the check
`good` imply that the pads cover the data against the pins, the later rows and the whole folded
message (`hcov`). Then the whole view of one attempt, which shows the later rows and the folded
message when the check passes, has the law of `foldedAttemptSimulator`. It does not say that
`good` ever holds, and it is the interactive model: no hash. -/
theorem folded_lateChecked_hvzk_capstone
    (good : Hd → (Fin G.pins → 𝔖.B) → FinalPub 𝔖 kind Stmt Hd G OC → Bool)
    (H : Honest M R ν Satisfies sch)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, R.header x hc = hd)
    (hunit : ∀ x hd h pub, (publicGame R sch).SimReachable (tapes ν sch) x hd h pub →
      R.query pub (Pi.single u 1) = 1)
    (hcov : ∀ x hd h pub oc, (publicGame R sch).SimReachable (tapes ν sch) x hd h pub →
      oc ∈ ν'.support → (pivotSolve (F.J hd ∘ₗ P S) piv).isSome → good hd h (hd, pub, oc) = true →
        Covers (R.query pub) D.E (P S)
          (LanePads.foldedView (F.coins hd oc) (D.extend (R.query pub)))) :
    PerfectHVZK Satisfies (foldedAttemptLaw sch M R (tapes ν sch) D F piv u ν' (lateCheck good))
      (foldedAttemptSimulator sch R ν D F piv u ν' (lateCheck good)) :=
  placementS_folded_late_checked_hvzk_capstone D F piv u (simulated H hall) ν' good hunit hcov

/-- **The retrying prover on any step list with the folded message in the view, success
only.** Under the hypotheses of `folded_lateChecked_hvzk_capstone`, the prover who publishes
the first passing attempt of up to `c`, with its later rows and its whole folded message,
publishes with the law of `foldedRetrySimulator`, which takes no witness. -/
theorem folded_successOnly_hvzk_capstone {Part : FinalPub 𝔖 kind Stmt Hd G OC → Type*}
    (good : Hd → (Fin G.pins → 𝔖.B) → FinalPub 𝔖 kind Stmt Hd G OC → Bool)
    (H : Honest M R ν Satisfies sch)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, R.header x hc = hd)
    (hunit : ∀ x hd h pub, (publicGame R sch).SimReachable (tapes ν sch) x hd h pub →
      R.query pub (Pi.single u 1) = 1)
    (hcov : ∀ x hd h pub oc, (publicGame R sch).SimReachable (tapes ν sch) x hd h pub →
      oc ∈ ν'.support → (pivotSolve (F.J hd ∘ₗ P S) piv).isSome → good hd h (hd, pub, oc) = true →
        Covers (R.query pub) D.E (P S)
          (LanePads.foldedView (F.coins hd oc) (D.extend (R.query pub))))
    (part : ∀ (_ : Hd) (_ : Fin G.pins → 𝔖.B) (pub : FinalPub 𝔖 kind Stmt Hd G OC),
      FoldedRows 𝔖 G → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies (foldedPublishedLaw sch M R (tapes ν sch) D F piv u ν' good part c)
      (foldedRetrySimulator sch R ν D F piv u ν' (lateCheck good) c) :=
  placementS_folded_staged_successOnly_hvzk_capstone D F piv u (simulated H hall) ν' good hunit
    hcov part c

/-- **One attempt on any step list with a second tree in the clear, when the check implies
folded coverage.** Under the hypotheses of `folded_lateChecked_hvzk_capstone`, for every column
code `K`: the whole view of one attempt, which shows the later rows and the columns of the
second tree at all positions when the check passes, has the law of `foldedAttemptSimulator`
with `bareCheck K good`. That simulator computes the columns from the folded message of its
dummy word. No salt of the second tree occurs, and no hash: see the module docstring. -/
theorem bare_lateChecked_hvzk_capstone (K : ColumnCode 𝔖.B G Hd OC m₁ m₂)
    (good : Hd → (Fin G.pins → 𝔖.B) → FinalPub 𝔖 kind Stmt Hd G OC → Bool)
    (H : Honest M R ν Satisfies sch)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, R.header x hc = hd)
    (hunit : ∀ x hd h pub, (publicGame R sch).SimReachable (tapes ν sch) x hd h pub →
      R.query pub (Pi.single u 1) = 1)
    (hcov : ∀ x hd h pub oc, (publicGame R sch).SimReachable (tapes ν sch) x hd h pub →
      oc ∈ ν'.support → (pivotSolve (F.J hd ∘ₗ P S) piv).isSome → good hd h (hd, pub, oc) = true →
        Covers (R.query pub) D.E (P S)
          (LanePads.foldedView (F.coins hd oc) (D.extend (R.query pub)))) :
    PerfectHVZK Satisfies
      (foldedAttemptLaw sch M R (tapes ν sch) D F piv u ν' (bareCheck K good))
      (foldedAttemptSimulator sch R ν D F piv u ν' (bareCheck K good)) :=
  placementS_bare_late_checked_hvzk_capstone D F piv u K (simulated H hall) ν' good hunit hcov

/-- **The retrying prover on any step list with a second tree in the clear, success only.**
Under the hypotheses of `folded_lateChecked_hvzk_capstone`, for every column code `K`: what the
retrying prover publishes, the later rows and the columns of the second tree at all positions
of its first passing attempt, has the law of `foldedRetrySimulator` with `bareCheck K good`,
which takes no witness. -/
theorem bare_successOnly_hvzk_capstone {Part : FinalPub 𝔖 kind Stmt Hd G OC → Type*}
    (K : ColumnCode 𝔖.B G Hd OC m₁ m₂)
    (good : Hd → (Fin G.pins → 𝔖.B) → FinalPub 𝔖 kind Stmt Hd G OC → Bool)
    (H : Honest M R ν Satisfies sch)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, R.header x hc = hd)
    (hunit : ∀ x hd h pub, (publicGame R sch).SimReachable (tapes ν sch) x hd h pub →
      R.query pub (Pi.single u 1) = 1)
    (hcov : ∀ x hd h pub oc, (publicGame R sch).SimReachable (tapes ν sch) x hd h pub →
      oc ∈ ν'.support → (pivotSolve (F.J hd ∘ₗ P S) piv).isSome → good hd h (hd, pub, oc) = true →
        Covers (R.query pub) D.E (P S)
          (LanePads.foldedView (F.coins hd oc) (D.extend (R.query pub))))
    (part : ∀ (_ : Hd) (_ : Fin G.pins → 𝔖.B) (pub : FinalPub 𝔖 kind Stmt Hd G OC),
      FoldedRows 𝔖 G → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies (barePublishedLaw sch M R (tapes ν sch) D F piv u ν' K good part c)
      (foldedRetrySimulator sch R ν D F piv u ν' (bareCheck K good) c) :=
  placementS_bare_staged_successOnly_hvzk_capstone D F piv u K (simulated H hall) ν' good hunit
    hcov part c

/-! ### A placement with no block-pad block: the check is the test of level 0 -/

variable [CharP 𝔖.B 2]

/-- **Hiding with the folded message in the view, for a placement with no block-pad block and
any step list.** `folded_successOnly_hvzk_capstone` for the check `CompactS.level₀CheckOf`: the
test `LanePads.level₀Check` of the predicate of level 0 at the coins of the opening. The
coverage hypothesis is then a theorem (`LanePads.coversS_folded`). This is **not** the check of
`successOnly_checked_hvzk_capstone`, which is `checkOf`;
`lanePads_folded_successOnly_checked_hvzk_capstone` is the statement for that one. Named
assumptions: `hS`, no block-pad block; `H`, `hall` and `hunit`. It does not say how often the
check passes (`Check/LanePads.lean` does, for uniform coins), and it has no hash. -/
theorem lanePads_folded_successOnly_hvzk_capstone
    {Part : FinalPub 𝔖 kind Stmt Hd G OC → Type*} (hS : S.blockBlocks = 0)
    (H : Honest M R ν Satisfies sch)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, R.header x hc = hd)
    (hunit : ∀ x hd h pub, (publicGame R sch).SimReachable (tapes ν sch) x hd h pub →
      R.query pub (Pi.single u 1) = 1)
    (part : ∀ (_ : Hd) (_ : Fin G.pins → 𝔖.B) (pub : FinalPub 𝔖 kind Stmt Hd G OC),
      FoldedRows 𝔖 G → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (foldedPublishedLaw sch M R (tapes ν sch) D F piv u ν' (level₀CheckOf S F) part c)
      (foldedRetrySimulator sch R ν D F piv u ν' (lateCheck (level₀CheckOf S F)) c) :=
  folded_successOnly_hvzk_capstone D F piv u ν' _ H hall hunit
    (fun _ _ _ _ _ _ _ _ hg =>
      LanePads.coversS_folded hS D _ _ (LanePads.goodS₀_of_level₀Check S _ hg)) part c

/-- **One attempt with a second tree in the clear, for a placement with no block-pad block and
any step list.** `bare_lateChecked_hvzk_capstone` for the check `CompactS.level₀CheckOf`. The
whole view of one attempt has the law of the simulator: the header, the pins, the log of the
list, the coins of the opening, and, when the test of level 0 passes, the later rows and the
columns of the second tree at all positions. The check is the test of level 0, not `checkOf`
(`lanePads_bare_lateChecked_checked_hvzk_capstone`). Named assumptions: `hS`, `H`, `hall`,
`hunit`. -/
theorem lanePads_bare_lateChecked_hvzk_capstone (hS : S.blockBlocks = 0)
    (K : ColumnCode 𝔖.B G Hd OC m₁ m₂) (H : Honest M R ν Satisfies sch)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, R.header x hc = hd)
    (hunit : ∀ x hd h pub, (publicGame R sch).SimReachable (tapes ν sch) x hd h pub →
      R.query pub (Pi.single u 1) = 1) :
    PerfectHVZK Satisfies
      (foldedAttemptLaw sch M R (tapes ν sch) D F piv u ν' (bareCheck K (level₀CheckOf S F)))
      (foldedAttemptSimulator sch R ν D F piv u ν' (bareCheck K (level₀CheckOf S F))) :=
  bare_lateChecked_hvzk_capstone D F piv u ν' K _ H hall hunit
    fun _ _ _ _ _ _ _ _ hg =>
      LanePads.coversS_folded hS D _ _ (LanePads.goodS₀_of_level₀Check S _ hg)

/-- **Hiding with a second tree in the clear, for a placement with no block-pad block and any
step list.** Let the placement have no block-pad block (`hS`), let the step list satisfy
`Schedule.Honest` (`H`), let every header be possible (`hall`), and let the query be `1` on the
unit vector of `u` (`hunit`). For every column code `K` and every satisfying witness, what the
retrying prover publishes, the later rows and the columns `K.column₁` of the second tree at
**all** positions of its first attempt that passes the test of level 0, has the law of
`foldedRetrySimulator`, which takes no witness and computes the columns from the folded message
of a dummy word. The check of an attempt is `CompactS.level₀CheckOf`, the test of level 0; it
is not `checkOf`, the check of the existing hiding theorems, for which
`lanePads_bare_successOnly_checked_hvzk_capstone` is the statement.

No salt of the second tree occurs in the statement. It is the interactive model: the coins of
the opening are drawn, no hash is applied, and the first tree is not in the view. Block-pad
keys are not covered (`hS`). -/
theorem lanePads_bare_successOnly_hvzk_capstone {Part : FinalPub 𝔖 kind Stmt Hd G OC → Type*}
    (hS : S.blockBlocks = 0) (K : ColumnCode 𝔖.B G Hd OC m₁ m₂)
    (H : Honest M R ν Satisfies sch)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, R.header x hc = hd)
    (hunit : ∀ x hd h pub, (publicGame R sch).SimReachable (tapes ν sch) x hd h pub →
      R.query pub (Pi.single u 1) = 1)
    (part : ∀ (_ : Hd) (_ : Fin G.pins → 𝔖.B) (pub : FinalPub 𝔖 kind Stmt Hd G OC),
      FoldedRows 𝔖 G → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (barePublishedLaw sch M R (tapes ν sch) D F piv u ν' K (level₀CheckOf S F) part c)
      (foldedRetrySimulator sch R ν D F piv u ν' (bareCheck K (level₀CheckOf S F)) c) :=
  bare_successOnly_hvzk_capstone D F piv u ν' K _ H hall hunit
    (fun _ _ _ _ _ _ _ _ hg =>
      LanePads.coversS_folded hS D _ _ (LanePads.goodS₀_of_level₀Check S _ hg)) part c

/-! ### A placement with no block-pad block: the pruned check of the existing theorems -/

/-- **Hiding with the folded message in the view, for a placement with no block-pad block, with
the pruned check.** `lanePads_folded_successOnly_hvzk_capstone` for the check
`CompactS.checkOf D F R.query`, the test `Prune.goodCheckPruned` at the coins of the frame and
the extended weights of the query: the check of `successOnly_checked_hvzk_capstone`
(`StepListKeyOpening.lean`). When it passes, the test of level 0 passes
(`LanePads.level₀Check_of_goodCheckPruned`), and so the pads cover the data against the view
with the folded message. Named assumptions: `hS`, `H`, `hall`, `hunit`. Interactive model: no
hash. -/
theorem lanePads_folded_successOnly_checked_hvzk_capstone
    {Part : FinalPub 𝔖 kind Stmt Hd G OC → Type*} (hS : S.blockBlocks = 0)
    (H : Honest M R ν Satisfies sch)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, R.header x hc = hd)
    (hunit : ∀ x hd h pub, (publicGame R sch).SimReachable (tapes ν sch) x hd h pub →
      R.query pub (Pi.single u 1) = 1)
    (part : ∀ (_ : Hd) (_ : Fin G.pins → 𝔖.B) (pub : FinalPub 𝔖 kind Stmt Hd G OC),
      FoldedRows 𝔖 G → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (foldedPublishedLaw sch M R (tapes ν sch) D F piv u ν' (checkOf D F R.query) part c)
      (foldedRetrySimulator sch R ν D F piv u ν' (lateCheck (checkOf D F R.query)) c) :=
  folded_successOnly_hvzk_capstone D F piv u ν' _ H hall hunit
    (fun _ _ _ _ _ _ _ _ hg => LanePads.coversS_folded hS D _ _
      (LanePads.goodS₀_of_level₀Check S _ (LanePads.level₀Check_of_goodCheckPruned S _ _ hg)))
    part c

/-- **One attempt with a second tree in the clear, for a placement with no block-pad block,
with the pruned check.** `lanePads_bare_lateChecked_hvzk_capstone` for the check
`CompactS.checkOf D F R.query`. The whole view of one attempt has the law of the simulator: the
header, the pins, the log of the list, the coins of the opening, and, when the pruned test
passes, the later rows and the columns of the second tree at all positions. Named assumptions:
`hS`, `H`, `hall`, `hunit`. Interactive model: no hash. -/
theorem lanePads_bare_lateChecked_checked_hvzk_capstone (hS : S.blockBlocks = 0)
    (K : ColumnCode 𝔖.B G Hd OC m₁ m₂) (H : Honest M R ν Satisfies sch)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, R.header x hc = hd)
    (hunit : ∀ x hd h pub, (publicGame R sch).SimReachable (tapes ν sch) x hd h pub →
      R.query pub (Pi.single u 1) = 1) :
    PerfectHVZK Satisfies
      (foldedAttemptLaw sch M R (tapes ν sch) D F piv u ν' (bareCheck K (checkOf D F R.query)))
      (foldedAttemptSimulator sch R ν D F piv u ν' (bareCheck K (checkOf D F R.query))) :=
  bare_lateChecked_hvzk_capstone D F piv u ν' K _ H hall hunit
    fun _ _ _ _ _ _ _ _ hg => LanePads.coversS_folded hS D _ _
      (LanePads.goodS₀_of_level₀Check S _ (LanePads.level₀Check_of_goodCheckPruned S _ _ hg))

/-- **Hiding with a second tree in the clear, for a placement with no block-pad block, with the
pruned check.** `lanePads_bare_successOnly_hvzk_capstone` for the check
`CompactS.checkOf D F R.query`, the check of `successOnly_checked_hvzk_capstone`. For every
column code `K` and every satisfying witness, what the retrying prover publishes, the later
rows and the columns `K.column₁` of the second tree at all positions of its first attempt that
passes the pruned test, has the law of `foldedRetrySimulator`, which takes no witness. Named
assumptions: `hS`, `H`, `hall`, `hunit`. No salt of the second tree occurs. Interactive model:
the coins are drawn, no hash is applied, and the first tree is not in the view. -/
theorem lanePads_bare_successOnly_checked_hvzk_capstone
    {Part : FinalPub 𝔖 kind Stmt Hd G OC → Type*} (hS : S.blockBlocks = 0)
    (K : ColumnCode 𝔖.B G Hd OC m₁ m₂) (H : Honest M R ν Satisfies sch)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, R.header x hc = hd)
    (hunit : ∀ x hd h pub, (publicGame R sch).SimReachable (tapes ν sch) x hd h pub →
      R.query pub (Pi.single u 1) = 1)
    (part : ∀ (_ : Hd) (_ : Fin G.pins → 𝔖.B) (pub : FinalPub 𝔖 kind Stmt Hd G OC),
      FoldedRows 𝔖 G → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (barePublishedLaw sch M R (tapes ν sch) D F piv u ν' K (checkOf D F R.query) part c)
      (foldedRetrySimulator sch R ν D F piv u ν' (bareCheck K (checkOf D F R.query)) c) :=
  bare_successOnly_hvzk_capstone D F piv u ν' K _ H hall hunit
    (fun _ _ _ _ _ _ _ _ hg => LanePads.coversS_folded hS D _ _
      (LanePads.goodS₀_of_level₀Check S _ (LanePads.level₀Check_of_goodCheckPruned S _ _ hg)))
    part c

end Hiding

end StepList

end PQZcash.Hinoki.ZK
