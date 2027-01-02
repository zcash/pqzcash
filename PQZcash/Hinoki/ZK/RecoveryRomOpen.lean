module

public import PQZcash.Hinoki.ZK.Blake2sOpenBridge
public import PQZcash.Hinoki.ZK.SimRun
public import PQZcash.Hinoki.ZK.RecoveryRom
public import PQZcash.Hinoki.ZK.Fp64Rows
public import PQZcash.Hinoki.ZK.ColumnSlices

@[expose] public section

/-!
# The ROM endpoint of Recovery with the first tree opened before the challenges of level 1

A format that opens both trees after the last round is not that of the Rust. The Rust sends and
absorbs the opened columns of level 0, their siblings and their salts (`pcs/beep/mod.rs:909-932`)
before it draws the challenges of level 1 (`:953-954`). `blake2sFormat₃` (`Blake2sOpen.lean`) opens
and absorbs the first tree between two stages of rounds. This file has the positions of the first
opening that this format asks for.

## The three stages

The game in rounds has `nh + np + G.groups` rounds (`romLayout`). The hashed prover cuts them
in three stages.

1. `nh + np + (G.lanes₀ + 1)` rounds, up to the last fold challenge of level 0. Then the second
   tree is committed.
2. `2` rounds: the challenges of groups `G.lanes₀ + 1` (the pin of the switch) and
   `G.lanes₀ + 2` (the positions of level 0). Then the first tree is opened at these positions
   and the opening is absorbed.
3. `G.lanes₁ + 2` rounds: the challenges of the switch, of the folds of level 1 and of the
   positions of level 1. Then the second tree is opened.

## What is asked of the code

`ColumnCode.EarlyPos`: the positions of level 0 are a function of the header and of the groups of
the opening up to group `G.lanes₀ + 2`. With it the hashed prover reads the positions of the first
opening from the blocks before it (`ColumnCode.opened₀`), as the format asks. `ColumnCode.Reads`
does not give it: two positions may have the same column functional.

## The columns of the first opening, and a failed attempt

The first opening of the hashed prover hashes the committed columns of the first tree, in every
run. The view that the simulator programs reads the same columns from the later rows of the passing
view, with a reader. The two agree on a run that passes, and nothing else is used: the bridge of
`Blake2sOpenBridge.lean` compares the two views only after `forgetView`.

A failed attempt that reached the first opening has hashed its opened columns of level 0. They are
in the cache as salted leaf inputs, and inside the transcript inputs of the third stage. The
retry theorem charges a later query that finds one of these entries. A leaf input holds a
uniform salt of 32 bytes, and a transcript input holds the first root, which is fresh. Both
bounds are proved in `FiatShamirOpenRoot.lean` for every state of the prover, with no condition
on the columns. So the columns of a discarded attempt need to be neither hidden nor hard to guess,
and the theorem asks nothing of them. The simulated game leaves nothing for a failed attempt,
and the interactive statement is the success-only one, with error `0`.

## What is still not the transcript of the Rust

* One round absorbs one message and samples one block of 32 bytes, and `E.rd` decodes all coins
  of a group from it. The Rust samples 16 bytes for each field element
  (`transcript/mod.rs:67-83`) and draws the positions by a loop (`pcs/beep/mod.rs:687-693`).
* One context for all rounds. The Rust has five.
* No proof of work: the searches at `proof/prover.rs:63` and `pcs/beep/mod.rs:772, 832, 851,
  908, 953` and their nonces are not in the chain.
* The salts are independent and uniform. `SaltSeedOpen.lean` proves the hop to salts derived
  from a seed for the format, and it is not composed here.
* The last opening is published and not absorbed. In the Rust it is absorbed
  (`pcs/beep/mod.rs:937-949`) and nothing is sampled after it in the opening proof.
* The message of round `nh + np + (G.lanes₀ + 3)`, the first of the third stage, is encoded by
  `serO`. In the model this message holds the opened columns of level 0
  (`Disclosures.stage`), and the format absorbs these columns itself. With a `serO` that leaves
  them out they are absorbed once, as in the Rust. Nothing is asked of `serO` but the bound on its
  length.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace CompactS

open Disclosures Interactive LayoutS Fold Level
open scoped ENNReal

/-! ## The positions of the two openings -/

section Early

variable {B : Type} [Field B] {G : Geometry} {Hd C OC Ab Pub : Type*} {m₁ m₂ : ℕ}

/-- The positions of level 0 of a code are read from the groups of the opening up to group
`G.lanes₀ + 2`, the group of the positions of level 0. So they are known before the challenges
of level 1 are drawn. -/
def ColumnCode.EarlyPos (K : ColumnCode B G Hd (Fin G.groups → C) m₁ m₂) : Prop :=
  ∀ (hd : Hd) (oc oc' : Fin G.groups → C),
    (∀ i : Fin G.groups, (i : ℕ) ≤ G.lanes₀ + 2 → oc i = oc' i) → K.pos₀ hd oc = K.pos₀ hd oc'

/-- The positions of the first opening: those of level 0, in the first tree. -/
def ColumnCode.opened₀ (K : ColumnCode B G Hd OC m₁ m₂) (hd : Hd) (oc : OC) :
    Finset (Fin (m₁ + m₂)) :=
  Finset.univ.image fun a => Fin.castAdd m₂ (K.pos₀ hd oc a)

/-- The positions of the last opening that a response opens: those of level 1, in the second
tree. A response that is not a passing view opens `j₀`, as for `openedOf`. -/
def lastOpenedOf (K : ColumnCode B G Hd (Fin G.groups → C) m₁ m₂) (j₀ : Fin (m₁ + m₂)) :
    Option (StagedView B G Hd Ab Pub C) → Finset (Fin (m₁ + m₂))
  | none => ∅
  | some v =>
    match viewParts v with
    | some (hd, _, _, oc, _) => Finset.univ.image fun a => Fin.natAdd m₁ (K.pos₁ hd oc a)
    | none => {j₀}

/-- With a query of level 1, a response opens a position at the last opening exactly when it
is a view. -/
theorem nonempty_lastOpenedOf_iff (K : ColumnCode B G Hd (Fin G.groups → C) m₁ m₂)
    (hq : 0 < G.queries₁) (j₀ : Fin (m₁ + m₂)) (z : Option (StagedView B G Hd Ab Pub C)) :
    (lastOpenedOf K j₀ z).Nonempty ↔ z.isSome = true := by
  cases z with
  | none => simp [lastOpenedOf]
  | some v =>
    simp only [lastOpenedOf, Option.isSome_some, iff_true]
    cases viewParts v with
    | none => exact Finset.singleton_nonempty j₀
    | some q =>
      obtain ⟨hd, _, _, oc, _⟩ := q
      exact ⟨Fin.natAdd m₁ (K.pos₁ hd oc ⟨0, hq⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- The positions of the last opening are among those that `openedOf` opens in both trees. -/
theorem lastOpenedOf_subset (K : ColumnCode B G Hd (Fin G.groups → C) m₁ m₂) (j₀ : Fin (m₁ + m₂))
    (z : Option (StagedView B G Hd Ab Pub C)) :
    lastOpenedOf K j₀ z ⊆ openedOf K j₀ true z := by
  cases z with
  | none => exact Finset.Subset.refl _
  | some v =>
    simp only [lastOpenedOf, openedOf]
    cases viewParts v with
    | none => exact Finset.Subset.refl _
    | some q =>
      obtain ⟨hd, _, _, oc, _⟩ := q
      exact Finset.subset_union_right

end Early

section Prover

variable {B : Type} [Field B] [DecidableEq B] [Fintype B] {G : Geometry} {Hd C : Type*}
  [Fintype C] [Inhabited C] {S : Placement G} {ι Pub : Type*} [Fintype ι] [DecidableEq ι]
  {Stmt Wit HC TV CS Ab : Type*} {TP : Type} {Mp : Type*} [Inhabited Mp]
  {Γ : PrefixGame B Stmt Wit HC Hd (Fin G.pins → B) TP TV CS Ab Pub (ι → B)}
  {τ : Tapes HC TP TV CS} {nh np : ℕ} {εh εv : ℝ≥0∞} {Pr : PrefixRounds Γ τ nh np C Mp εh εv}
  {D : DataLayout S ι} {piv : Fin G.pins → S.PadIdx} {u : ι}
  {F : Frame B G Hd (Fin G.groups → C)}
  {good : Hd → (Fin G.pins → B) → Hd × Pub × (Fin G.groups → C) → Bool}
  {m₁ m₂ : ℕ} (K : ColumnCode B G Hd (Fin G.groups → C) m₁ m₂)

omit [Fintype B] in
/-- **The positions of level 0, read before the first opening, are positions that a passing
response opens.** Let the positions of level 0 be read early (`hK`), and let `b₁ ++ b₂` hold
the challenges up to group `G.lanes₀ + 2` of the opening. If the final response of
`roundsProver` on `b₁ ++ b₂ ++ b₃` is a view, the positions `opened₀` at the header and the
groups that `b₁ ++ b₂` gives are among the positions that the response opens. -/
theorem placementS_opened₀_subset (hK : K.EarlyPos) (j₀ : Fin (m₁ + m₂)) (both : Bool)
    (x : Stmt) (w : Wit) (ω : TP × (S.PadIdx → B)) (b₁ b₂ b₃ : List C)
    (hlen : nh + np + (G.lanes₀ + 3) ≤ (b₁ ++ b₂).length)
    (hz : ((roundsProver Γ Pr D piv u F good x w).last ω (b₁ ++ b₂ ++ b₃)).isSome = true) :
    K.opened₀ (Γ.header x (Pr.headerCoins (b₁ ++ b₂))) (groupsOf G (nh + np) (b₁ ++ b₂)) ⊆
      openedOf K j₀ both ((roundsProver Γ Pr D piv u F good x w).last ω (b₁ ++ b₂ ++ b₃)) := by
  cases hl : (roundsProver Γ Pr D piv u F good x w).last ω (b₁ ++ b₂ ++ b₃) with
  | none => rw [hl] at hz; cases hz
  | some v =>
    have hv : stagedAttempt Γ Pr D piv u F good x w ω (b₁ ++ b₂ ++ b₃) = some v := by
      simp only [roundsProver] at hl
      split_ifs at hl
      exact hl
    obtain ⟨pub, -, -, -, rfl⟩ := doneView_placementS_eq_some hv
    have hh : Pr.headerCoins (b₁ ++ b₂) = Pr.headerCoins (b₁ ++ b₂ ++ b₃) := by
      have ht : (b₁ ++ b₂ ++ b₃).take (b₁ ++ b₂).length = b₁ ++ b₂ := List.take_left' rfl
      conv_lhs => rw [← ht]
      exact Pr.headerCoins_take _ (by omega)
    have hpos : K.pos₀ (Γ.header x (Pr.headerCoins (b₁ ++ b₂ ++ b₃)))
        (groupsOf G (nh + np) (b₁ ++ b₂)) =
        K.pos₀ (Γ.header x (Pr.headerCoins (b₁ ++ b₂ ++ b₃)))
          (groupsOf G (nh + np) (b₁ ++ b₂ ++ b₃)) :=
      hK _ _ _ fun i hi => (List.getD_append _ _ _ _ (by omega)).symm
    simp only [openedOf, viewParts, ColumnCode.opened, ColumnCode.opened₀]
    rw [hh, hpos]
    exact Finset.subset_union_left

end Prover

end CompactS

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks
open scoped ENNReal

/-! ## The hashed prover and the view of the simulator -/

section View

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} (E : Decoder p Fp Fq2 Stmt HC Hd header G Block) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  {h₁ h₂ : ℕ} (ctx : Context)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  (Kc : ColumnCode F128 G Hd (Fin G.groups → Block) (2 ^ h₁) (2 ^ h₂))
  (Rd : ColumnReader Kc E.frame fun pub => D.extend ((replay (Why := Why) P header).query pub))

/-- The test of the hashed prover on a view of the format with an early opening: the last
opening opens a position. With a query of level 1 this holds exactly when the attempt passed
(`nonempty_lastOpenedOf_iff`). -/
def romGood₃ (h₁ h₂ : ℕ) (v : Blake2sView₃ h₁ h₂) : Bool := decide v.opened.Nonempty

end View

end Recovery

end PQZcash.Hinoki.ZK
