module

public import PQZcash.Hinoki.ZK.GoodCheckCompact
public import PQZcash.Hinoki.ZK.ZeroSuffixRows

@[expose] public section

/-!
# Hiding on the message of `2 ^ n` words, from the prefix model

`CompactS.placementS_late_checked_hvzk_capstone` proves hiding for the opening layout of a
placement S whose words are those of the model. Under the zero-suffix layout the Rust commits
to the message of `2 ^ n` words: the model's words extended by zeros, opened with the geometry
`G.withFinal f` (`ZeroSuffixRows.lean`). This file gives the opening layout of that message and
proves the same hiding statement for it, from the public predicate of the model at the coins
read off the coins of the message.

## Results

* `Frame.restrict`: the frame of the model read off a frame of the message.
* `msgLayout`: the opening layout of the message. The data and the pads sit in the occupied
  prefix and reach the message through `extendMsg`. The pins and the later disclosures are those
  of the message at its coins, and the extended weights are the model's, zero on the zero suffix.
* `msgLayout_covers`: `GoodSPruned` at the coins of the model gives coverage in the message
  (`Disclosures.coversSPruned_extendMsg`).
* `placementS_message_late_checked_hvzk_capstone`: one attempt, coins first, with a check that
  implies `GoodSPruned` at the coins of the model.
* `placementS_message_late_checked_checked_hvzk_capstone`: the same with the check
  `checkOf D F.restrict`, the computable test at the coins of the model.

## What remains a reading

That the Rust's prover commits to `extendMsg G f` of the model's words, with the data and the
pads where `D` puts them in the prefix, and opens it with the geometry `G.withFinal f` and the
extended weights `D.extend ℓ ∘ truncWords`: a reading of `compact_mask.rs` and of
`pcs/beep/mod.rs`. The Rust sends the first `finalWords` final words; `msgLayout` discloses all
`f`, which on the message adds zero rows only (`Disclosures.finalRows_comp_extendMsg`).
-/

namespace PQZcash.Hinoki.ZK

namespace CompactS

open LinearMap Module Fold Peel Level Disclosures LayoutS Interactive

variable {B : Type*} [Field B] {G : Geometry} {f : ℕ} {Hd OC : Type*}

/-- The frame of the model read off a frame `F` of the message: the binding points and the coins
of `F` with every functional of final vectors read on vectors extended by zeros
(`Coins.restrict`). -/
def Frame.restrict (F : Frame B (G.withFinal f) Hd OC) : Frame B G Hd OC where
  pinDir := F.pinDir
  pinMid hd i := ((F.pinMid hd i).1, (F.pinMid hd i).2 ∘ₗ extendFinal)
  coins hd oc := (F.coins hd oc).restrict
  pinDir_coins hd oc := F.pinDir_coins hd oc
  pinMid_coins hd oc := by
    change (fun i => (((F.coins hd oc).pinMid i).1, ((F.coins hd oc).pinMid i).2 ∘ₗ
      extendFinal)) = _
    rw [F.pinMid_coins]

variable [DecidableEq B] {S : Placement G} {ι Pub : Type*} [Fintype ι] [DecidableEq ι]

/-- The opening layout of the message of `2 ^ n` words. The word of data `d` and pads `p` is the
model's word `D.E d + P S p` extended by zeros. The pins are those of the frame `F` of the
message, and `C` solves them on the pads `piv`. The later rows are `LmapC` at the coins of `F`,
for the model's extended weights read on the occupied prefix (`truncWords`). -/
def msgLayout (D : DataLayout S ι) (F : Frame B (G.withFinal f) Hd OC)
    (piv : Fin G.pins → S.PadIdx) (u : ι) (hf : G.finalWords ≤ f) (ℓ : Pub → Dual B (ι → B)) :
    OpeningLayout B Hd (Hd × Pub × OC) (ι → B) (S.PadIdx → B) (Words B (G.withFinal f))
      (Fin G.pins → B) (fun _ => Fin (G.withFinal f).laterCount → B) where
  E _ := extendMsg G f ∘ₗ D.E
  P _ := extendMsg G f ∘ₗ P S
  J := F.J
  C hd := pivotSolve (F.J hd ∘ₗ extendMsg G f ∘ₗ P S) piv
  L pub := LmapC (F.coins pub.1 pub.2.2) (D.extend (ℓ pub.2.1) ∘ₗ truncWords hf)
  unit _ := Pi.single u 1

variable (D : DataLayout S ι) (F : Frame B (G.withFinal f) Hd OC) (piv : Fin G.pins → S.PadIdx)
  (u : ι) (hf : G.finalWords ≤ f)

/-- A returned pin solve of the message layout is a right inverse of its pin map. -/
theorem msgLayout_sound (ℓ : Pub → Dual B (ι → B)) : (msgLayout D F piv u hf ℓ).Sound :=
  fun _ _ h => pivotSolve_sound h

variable {Stmt Wit HC TP TV CS Ab : Type*}
  {Γ : PrefixGame B Stmt Wit HC Hd (Fin G.pins → B) TP TV CS Ab Pub (ι → B)}
  {τ : Tapes HC TP TV CS} {Satisfies : Stmt → Wit → Prop} {ν : PMF OC}

/-- The unit hypothesis of the generic theorems for the message layout, from the one for the
game without coins. -/
theorem msgLayout_unit
    (hunit : ∀ x hd h pub, Γ.SimReachable τ x hd h pub → Γ.query pub (Pi.single u 1) = 1)
    (x : Stmt) (hd : Hd) (h : Fin G.pins → B) (pub : Hd × Pub × OC)
    (hr : (Γ.withCoins OC).SimReachable (τ.withCoins ν) x hd h pub) :
    (Γ.withCoins OC).query pub ((msgLayout D F piv u hf Γ.query).unit pub) = 1 :=
  hunit x hd h pub.2.1 (PrefixGame.simReachable_withCoins hr).2.1

/-- **Coverage in the message from the public predicate of the model.** If the check `good`
implies `GoodSPruned` at the coins of the model, `(F.coins hd oc).restrict`, then at every
reachable completed prefix the pads cover the data in the message against its pins and its later
rows. -/
theorem msgLayout_covers [CharP B 2] {good : Hd → (Fin G.pins → B) → Hd × Pub × OC → Bool}
    (hgood : ∀ x hd h pub oc, Γ.SimReachable τ x hd h pub → oc ∈ ν.support →
      good hd h (hd, pub, oc) = true →
        Prune.GoodSPruned S (F.coins hd oc).restrict (D.extend (Γ.query pub)))
    (x : Stmt) (hd : Hd) (h : Fin G.pins → B) (pub : Hd × Pub × OC)
    (hr : (Γ.withCoins OC).SimReachable (τ.withCoins ν) x hd h pub)
    (hg : good hd h pub = true) :
    Covers ((Γ.withCoins OC).query pub) ((msgLayout D F piv u hf Γ.query).E hd)
      ((msgLayout D F piv u hf Γ.query).P hd)
      (((msgLayout D F piv u hf Γ.query).J hd).prod ((msgLayout D F piv u hf Γ.query).L pub)) := by
  obtain ⟨hhd, hr', hoc⟩ := PrefixGame.simReachable_withCoins hr
  obtain ⟨hd', pub, oc⟩ := pub
  change hd' = hd at hhd
  subst hhd
  have hcov := coversSPruned_extendMsg (F.coins hd' oc) D (Γ.query pub) hf
    (comp_truncWords_comp_extendMsg hf _) (hgood x hd' h pub oc hr' hoc hg)
  refine hcov.of_ker_le fun w _ hw => ?_
  have h1 : Disclosures.J (F.coins hd' oc) w = 0 := congrArg Prod.fst hw
  have h2 : Lmap (F.coins hd' oc) (D.extend (Γ.query pub) ∘ₗ truncWords hf) w = 0 :=
    congrArg Prod.snd hw
  refine Prod.ext ?_ ?_
  · change F.J hd' w = 0
    rw [← F.J_coins hd' oc]
    exact h1
  · exact LmapC_eq_zero_of_Lmap _ _ h2

variable [Fintype B]

/-- **Perfect HVZK on the message of `2 ^ n` words, one attempt, coins first.** Let the prefix
be simulated (`hsim`), let the query be `1` on the unit vector of `u` (`hunit`), and let the
public check `good` imply `GoodSPruned` at the coins of the model read off the coins of the
message (`hgood`). Then the view of the prover that commits to the message extended by zeros,
with the pin solve and the late check, has the law of the simulator's output. It is
`placementS_late_checked_hvzk_capstone` with the words of the model replaced by the message. -/
theorem placementS_message_late_checked_hvzk_capstone [CharP B 2] (hsim : Γ.Simulated τ Satisfies)
    (ν : PMF OC) (good : Hd → (Fin G.pins → B) → Hd × Pub × OC → Bool)
    (hunit : ∀ x hd h pub, Γ.SimReachable τ x hd h pub → Γ.query pub (Pi.single u 1) = 1)
    (hgood : ∀ x hd h pub oc, Γ.SimReachable τ x hd h pub → oc ∈ ν.support →
      good hd h (hd, pub, oc) = true →
        Prune.GoodSPruned S (F.coins hd oc).restrict (D.extend (Γ.query pub))) :
    PerfectHVZK Satisfies
      (realCheckedLaw (Γ.withCoins OC) (msgLayout D F piv u hf Γ.query) (τ.withCoins ν)
        (lateCheck good))
      (simulator (Γ.withCoins OC) (msgLayout D F piv u hf Γ.query) (τ.withCoins ν)
        (lateCheck good)) :=
  interactive_late_checked_hvzk_capstone (hsim.withCoins ν) (msgLayout_sound D F piv u hf _)
    good (msgLayout_unit D F piv u hf hunit)
    fun x hd h pub hr _ hg => msgLayout_covers D F piv u hf hgood x hd h pub hr hg

/-- **Perfect HVZK on the message of `2 ^ n` words with the computable check.** As
`placementS_message_late_checked_hvzk_capstone` with the check `checkOf D F.restrict`: the test
`Prune.goodCheckPruned` at the coins of the model read off the coins of the message. The check
implies `GoodSPruned` (`Prune.goodSPruned_of_goodCheckPruned`), so it is not a hypothesis. -/
theorem placementS_message_late_checked_checked_hvzk_capstone [CharP B 2]
    (hsim : Γ.Simulated τ Satisfies) (ν : PMF OC)
    (hunit : ∀ x hd h pub, Γ.SimReachable τ x hd h pub → Γ.query pub (Pi.single u 1) = 1) :
    PerfectHVZK Satisfies
      (realCheckedLaw (Γ.withCoins OC) (msgLayout D F piv u hf Γ.query) (τ.withCoins ν)
        (lateCheck (checkOf D F.restrict Γ.query)))
      (simulator (Γ.withCoins OC) (msgLayout D F piv u hf Γ.query) (τ.withCoins ν)
        (lateCheck (checkOf D F.restrict Γ.query))) :=
  placementS_message_late_checked_hvzk_capstone D F piv u hf hsim ν _ hunit
    fun _ _ _ _ _ _ _ hg => Prune.goodSPruned_of_goodCheckPruned _ _ _ hg

end CompactS

end PQZcash.Hinoki.ZK
