module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import PQZcash.Hinoki.ZK.CoversS
public import PQZcash.Hinoki.ZK.Retry

@[expose] public section

/-!
# The compact interactive game for the placement S

This file joins the compact interactive game of `Interactive` with the placement S of `LayoutS`
and the disclosure map of `Disclosures`. It gives an `OpeningLayout` for the placement S and
instantiates the late-checked theorems of `Interactive` and `Retry` at it.

## Objects

* `PrefixGame.withCoins` adds the public coins `OC` of the opening to a prefix game. The verifier
  draws them with its other coins, and the final public state becomes the header, the old public
  state and the coins. `Simulated.withCoins` keeps the prefix hypothesis.
* `pivotSolve` is the pin solve: it inverts the pin map on chosen pads by the adjugate, and
  returns `none` exactly when the determinant of that square system is zero.
* `laterRowsC` and `LmapC` are the later rows of `Disclosures.laterRows` with the lanes listed in
  the order of the flat index. They are computable. Every row of `laterRowsC` is a row of
  `laterRows`, so coverage against `Disclosures.Lmap` passes to `LmapC`.
* A `Frame` reads the binding points from the header and the other coins of `Disclosures.Coins`
  from the header and `OC`. `layout` is the `OpeningLayout`: `E` and `P` of `LayoutS`, the pins
  `Frame.J`, the solve `pivotSolve`, the rows `LmapC` and the unit vector of one data index.

## Results

* `placementS_late_checked_hvzk_capstone`: perfect HVZK of one attempt with the pin check and a
  late check `good`, conditional on the prefix hypothesis and on `good` implying coverage against
  the reference rows `Disclosures.Lmap`.
* `staged_successOnly_hvzk_capstone`, `placementS_staged_successOnly_hvzk_capstone`: the prover
  that has already shown some later rows when the check fails, with success-only publication.

## Which order of messages the theorems model

The game of `Interactive` is coins first. The later rows `L pub` and the check `good hd h pub`
read the final public state, so every coin of the opening is in that state before a later row is
shown. On a failed check the view holds the header, the pins, the prefix and all coins, and no
later row. Both worlds produce that view with the same law, whether or not coverage holds.

`prove_or_verify` (zakura-core `common/crates/hinoki/src/pcs/beep/mod.rs:740-976`) interleaves.
The prover sends the DEEP values and the two sumcheck coefficients of a round (`:809-831`) before
the fold challenge of that round (`:833`). It sends the values at the switch binding points
(`:886-894`) before the positions of level 0 (`:909`), and the final message (`:871-877`) before
the positions of level 1. The public predicate `Prune.GoodSPruned` reads all of these coins. Its
part for level 1 reads the positions of level 1, which are the last coin. So when `good` is
known, an interleaved prover has sent every later row except the opened columns of level 1.

What follows for a statement about Hinoki:

1. **A passing attempt.** Its view is the same function of the word and the coins in both orders,
   because honest public coins do not depend on the messages. The theorems here cover it.
2. **A failed attempt, coins first.** Covered: the view has no later row.
3. **A failed attempt, interleaved, with its messages visible.** Not covered. The rows sent
   before the failing coin are fewer than all rows, so they are covered whenever the coins drawn
   so far extend to coins with `GoodSPruned` for the same weights. Nothing here shows that such
   an extension exists: `LayoutS.Level0Forced` and the parts of `Level.Good` that do not read
   the last coin can fail for every extension. The statement with that hypothesis is not
   formalized.
4. **A failed attempt, interleaved, discarded.** `staged_successOnly_hvzk_capstone` covers the
   retrying prover that publishes the first passing attempt only. It needs no hypothesis on the
   rows of a failed attempt, because they are not published.

So the interactive layer supplies the whole-view statement for the coins-first order and the
success-only statement for the interleaved order: the passing views agree and the two worlds fail
with the same probability. A Fiat–Shamir prover that discards a failed attempt has still hashed its
messages. This file says nothing about those oracle queries. `FiatShamirForget.lean` bounds them for
a protocol with one commitment.

## Identifications

* The data are `ι → B` for an index type `ι` with a `LayoutS.DataLayout S ι`. The data of
  `Recovery` have this form with `ι` a sum of four `Fin`s. `DataLayout.comap` moves a layout
  along an injection of indices. No injection of the Recovery index into the index of
  `RecoveryS.recoveryData` is built here.
* The binding points are a function of the header, and the header is drawn from public coins.
  In Hinoki they are a hash of the root, the frame and the number of data words. That step is
  not modelled.
* The values at the switch binding points are later rows (`Disclosures.switchRows`), not pins.
  Their points enter the weights of level 1.

## Named assumptions

* `hsim`: `PrefixGame.Simulated` for the prefix game without the coins of the opening.
* `hunit`: the query is `1` on the unit vector of the chosen data index.
* `hcov`: `good` implies coverage. `Prune.coversSPruned` (`PruneGood.lean`) derives coverage
  from the predicate `Prune.GoodSPruned`, which is a condition on public data only.

No theorem here bounds the probability that `good` fails or that the pin solve returns `none`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle LinearMap Module

/-! ## The coins of the opening in the public state -/

section WithCoins

variable {B Stmt Wit HC Hd Pins TP TV CS Ab Pub Data OC : Type*} [CommRing B]
  [AddCommGroup Data] [Module B Data]

/-- A prefix game with the public coins `OC` of the opening. The verifier draws them with its
other coins and the simulator with its own. The final public state records the header, the old
public state and the coins, so the later rows may read all three. The claim is unchanged. -/
def PrefixGame.withCoins (G : PrefixGame B Stmt Wit HC Hd Pins TP TV CS Ab Pub Data)
    (OC : Type*) :
    PrefixGame B Stmt Wit HC Hd Pins TP (TV × OC) (CS × OC) Ab (Hd × Pub × OC) Data where
  header := G.header
  real x w hd h s v := (G.real x w hd h s v.1).map fun pub => (hd, pub, v.2)
  sim x hd h c := (G.sim x hd h c.1).map fun pub => (hd, pub, c.2)
  data := G.data
  query pub := G.query pub.2.1
  target pub := G.target pub.2.1

/-- The tapes of a prefix game with the coins of the opening, drawn from `ν` in both worlds. -/
noncomputable def Tapes.withCoins (τ : Tapes HC TP TV CS) (ν : PMF OC) :
    Tapes HC TP (TV × OC) (CS × OC) where
  header := τ.header
  prover := τ.prover
  verifier := prodLaw τ.verifier ν
  sim := prodLaw τ.sim ν

variable {G : PrefixGame B Stmt Wit HC Hd Pins TP TV CS Ab Pub Data} {τ : Tapes HC TP TV CS}
  {Satisfies : Stmt → Wit → Prop}

/-- A simulated prefix stays simulated when independent public coins are added to both worlds. -/
theorem PrefixGame.Simulated.withCoins (hsim : G.Simulated τ Satisfies) (ν : PMF OC) :
    (G.withCoins OC).Simulated (τ.withCoins ν) Satisfies where
  prefix_eq x w hw hd h := by
    change (τ.prover.bind fun s => (prodLaw τ.verifier ν).map fun v =>
        (G.real x w hd h s v.1).map fun pub => (hd, pub, v.2)) =
      (prodLaw τ.sim ν).map fun c => (G.sim x hd h c.1).map fun pub => (hd, pub, c.2)
    have h1 := congrArg
      (fun μ : PMF (Result Ab Pub) => μ.bind fun r => ν.map fun oc =>
        r.map fun pub => (hd, pub, oc)) (hsim.prefix_eq x w hw hd h)
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def] at h1
    simp only [prodLaw_map]
    exact h1
  claim x w hw hd h s hs v hv pub hpub := by
    obtain ⟨v, oc⟩ := v
    obtain ⟨hv1, -⟩ := mem_support_prodLaw.mp hv
    change (G.real x w hd h s v).map (fun pub => (hd, pub, oc)) = .done pub at hpub
    change G.query pub.2.1 (G.data x w s) = G.target pub.2.1
    cases hr : G.real x w hd h s v with
    | abort e => simp [hr, Result.map] at hpub
    | done p =>
      rw [hr, Result.map_done, Result.done.injEq] at hpub
      subst hpub
      exact hsim.claim x w hw hd h s hs v hv1 p hr

/-- A reachable public state of the game with coins records its own header, comes from a
reachable state of the game without them, and holds possible coins. -/
theorem PrefixGame.simReachable_withCoins {ν : PMF OC} {x : Stmt} {hd : Hd} {h : Pins}
    {pub : Hd × Pub × OC} (hr : (G.withCoins OC).SimReachable (τ.withCoins ν) x hd h pub) :
    pub.1 = hd ∧ G.SimReachable τ x hd h pub.2.1 ∧ pub.2.2 ∈ ν.support := by
  obtain ⟨hhd, ⟨c, oc⟩, hc, hpub⟩ := hr
  obtain ⟨hc1, hoc⟩ := mem_support_prodLaw.mp hc
  change (G.sim x hd h c).map (fun pub => (hd, pub, oc)) = .done pub at hpub
  cases hs : G.sim x hd h c with
  | abort e => simp [hs, Result.map] at hpub
  | done p =>
    rw [hs, Result.map_done, Result.done.injEq] at hpub
    subst hpub
    exact ⟨rfl, ⟨hhd, c, hc1, hs⟩, hoc⟩

end WithCoins

/-! ## The pin solve -/

section PivotSolve

variable {B : Type*} [Field B] {σ : Type*} [DecidableEq σ] {n : ℕ}

/-- The pin map on the pads `piv j`, as a square matrix: entry `i`, `j` is pin `i` of the unit
vector of pad `piv j`. -/
def pivotMatrix (A : (σ → B) →ₗ[B] (Fin n → B)) (piv : Fin n → σ) : Matrix (Fin n) (Fin n) B :=
  Matrix.of fun i j => A (Pi.single (piv j) 1) i

/-- The pads that are `v j` at `piv j` and zero elsewhere, summed over `j`. -/
def pivotEmbed (piv : Fin n → σ) : (Fin n → B) →ₗ[B] (σ → B) :=
  ∑ j, LinearMap.single B (fun _ : σ => B) (piv j) ∘ₗ LinearMap.proj j

/-- Multiplication of a vector by a square matrix, as a linear map. -/
def mulVecMap (M : Matrix (Fin n) (Fin n) B) : (Fin n → B) →ₗ[B] (Fin n → B) where
  toFun v := M.mulVec v
  map_add' := Matrix.mulVec_add M
  map_smul' c v := Matrix.mulVec_smul M c v

/-- The pin map on pads supported on the pivots is multiplication by the pivot matrix. -/
theorem apply_pivotEmbed (A : (σ → B) →ₗ[B] (Fin n → B)) (piv : Fin n → σ) (v : Fin n → B) :
    A (pivotEmbed piv v) = (pivotMatrix A piv).mulVec v := by
  have h : pivotEmbed piv v = ∑ j, v j • (Pi.single (piv j) (1 : B) : σ → B) := by
    simp only [pivotEmbed, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.coe_single]
    refine Finset.sum_congr rfl fun j _ => ?_
    funext k
    simp [Pi.single_apply]
  rw [h, map_sum]
  funext i
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    pivotMatrix, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

variable [DecidableEq B]

/-- The pin solve. For a pin map `A` on pads and `n` chosen pads `piv`, it returns a right
inverse of `A` with values supported on the chosen pads: the adjugate of the pivot matrix
divided by its determinant. It returns `none` exactly when that determinant is zero
(`pivotSolve_eq_none_iff`). -/
def pivotSolve (A : (σ → B) →ₗ[B] (Fin n → B)) (piv : Fin n → σ) :
    Option ((Fin n → B) →ₗ[B] (σ → B)) :=
  if (pivotMatrix A piv).det = 0 then none
  else some (pivotEmbed piv ∘ₗ
    ((pivotMatrix A piv).det⁻¹ • mulVecMap (pivotMatrix A piv).adjugate))

/-- The pin solve fails exactly when the pivot matrix is singular. -/
theorem pivotSolve_eq_none_iff (A : (σ → B) →ₗ[B] (Fin n → B)) (piv : Fin n → σ) :
    pivotSolve A piv = none ↔ (pivotMatrix A piv).det = 0 := by
  unfold pivotSolve
  split_ifs with h <;> simp [h]

/-- A returned pin solve is a right inverse of the pin map. -/
theorem pivotSolve_sound {A : (σ → B) →ₗ[B] (Fin n → B)} {piv : Fin n → σ}
    {c : (Fin n → B) →ₗ[B] (σ → B)} (h : pivotSolve A piv = some c) : A ∘ₗ c = LinearMap.id := by
  unfold pivotSolve at h
  split_ifs at h with hdet
  rw [Option.some.injEq] at h
  subst h
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, apply_pivotEmbed, LinearMap.smul_apply]
  change (pivotMatrix A piv).mulVec ((pivotMatrix A piv).det⁻¹ •
    (pivotMatrix A piv).adjugate.mulVec v) = v
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hdet, one_smul]

end PivotSolve

/-! ## The later rows, computable -/

namespace Disclosures

open Fold Peel Level

/-- The lanes on `L` bits in the order of the flat index: bit `b` of the position is the bit
`b` of the lane. -/
def lanesC (L : ℕ) : List (Fin L → Fin 2) :=
  (List.finRange (2 ^ L)).map finFunctionFinEquiv.symm

/-- `lanesC L` lists `2 ^ L` lanes, one per flat index. Used to count the opened columns in
`length_laterRowsC` and in `ColumnSlices.lean`. -/
theorem length_lanesC (L : ℕ) : (lanesC L).length = 2 ^ L := by
  simp [lanesC]

/-- Every lane is in `lanesC L`, so the list of lanes misses none. Gives `length_erase_lanesC`. -/
theorem mem_lanesC {L : ℕ} (lam : Fin L → Fin 2) : lam ∈ lanesC L :=
  List.mem_map.mpr ⟨finFunctionFinEquiv lam, List.mem_finRange _, Equiv.symm_apply_apply _ _⟩

/-- `lanesC L` has no repeated lane, being the image of `List.finRange` under a bijection. Used to
erase the omitted lane once, here and in `ColumnSlices.lean`. -/
theorem nodup_lanesC (L : ℕ) : (lanesC L).Nodup :=
  (List.nodup_finRange _).map finFunctionFinEquiv.symm.injective

/-- Erasing one lane from `lanesC L` leaves `2 ^ L - 1` lanes: the count of the opened lanes of a
column of level 1 in `length_laterRowsC` and `ColumnSlices.lean`. -/
theorem length_erase_lanesC {L : ℕ} (p : Fin L → Fin 2) :
    ((lanesC L).erase p).length = 2 ^ L - 1 := by
  rw [List.length_erase_of_mem (mem_lanesC p), length_lanesC]

variable {B : Type*} [Field B] [DecidableEq B] {G : Geometry}

/-- The lane that the final rows omit, with the given test of equality. -/
def omittedC {L : ℕ} (x : Fin L → B) : Fin L → Fin 2 :=
  fun b => if x b = 1 then 1 else 0

/-- The computable `omittedC` is the omitted lane `omitted` of the final rows. It moves results
about `openColumns₁C` to the noncomputable side, here and in `ColumnSlices.lean`. -/
theorem omittedC_eq {L : ℕ} (x : Fin L → B) : omittedC x = omitted x := by
  funext b
  simp only [omittedC, omitted]
  congr

variable (κ : Coins B G) (ℓ' : Dual B (Words B G))

/-- The opened columns of level 0, with the lanes in the order of the flat index. -/
def openColumns₀C : List (Dual B (Words B G)) :=
  (List.finRange G.queries₀).flatMap fun a =>
    (lanesC G.lanes₀).map fun lam => openColumn (evalPt (κ.column₀ a)) lam

/-- The opened columns of level 1 without the omitted lane, in the order of the flat index. -/
def openColumns₁C : List (Dual B (Words B G)) :=
  (List.finRange G.queries₁).flatMap fun a =>
    ((lanesC G.lanes₁).erase (omittedC κ.level₁.x)).map fun lam =>
      openColumn (κ.column₁ a) lam ∘ₗ fold₀ κ

/-- The later rows in transcript order, with the lanes of an opened column in the order of
the flat index. It has the rows of `laterRows` (`mem_laterRows_of_mem_laterRowsC`). -/
def laterRowsC : List (Dual B (Words B G)) :=
  foldRows (level₀ κ) (weight₀ κ ℓ') ++ switchRows κ ++ openColumns₀C κ ++
    (foldRows κ.level₁ (weight₁ κ ℓ')).map (· ∘ₗ fold₀ κ) ++ finalRows κ ++ openColumns₁C κ

/-- `laterRowsC` has `G.laterCount` rows, as many as the later rows of the geometry. This sizes the
computable list of later rows as a map into `Fin G.laterCount`. -/
theorem length_laterRowsC : (laterRowsC κ ℓ').length = G.laterCount := by
  simp only [laterRowsC, switchRows, openColumns₀C, finalRows, openColumns₁C, length_foldRows,
    length_lanesC, length_erase_lanesC, List.length_flatMap, Geometry.laterCount,
    List.length_append, List.length_map, List.length_finRange, List.map_const',
    List.sum_replicate, smul_eq_mul]

/-- Every row of `laterRowsC` is a row of `laterRows`. -/
theorem mem_laterRows_of_mem_laterRowsC {φ : Dual B (Words B G)} (h : φ ∈ laterRowsC κ ℓ') :
    φ ∈ laterRows κ ℓ' := by
  simp only [laterRowsC, List.mem_append, or_assoc] at h
  rw [mem_laterRows]
  rcases h with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr (Or.inl ?_))
    obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
    obtain ⟨lam, -, rfl⟩ := List.mem_map.mp h
    exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨lam, mem_lanes lam, rfl⟩⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
    obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
    obtain ⟨lam, hlam, rfl⟩ := List.mem_map.mp h
    have hne : lam ≠ omitted κ.level₁.x := by
      rw [← omittedC_eq]
      exact ((nodup_lanesC _).mem_erase_iff.mp hlam).1
    exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨lam, by simp [lanesBut, hne], rfl⟩⟩

/-- The later disclosures as a linear map, from the computable list of rows. -/
def LmapC : Words B G →ₗ[B] (Fin G.laterCount → B) :=
  LinearMap.pi fun i => (laterRowsC κ ℓ').get (i.cast (length_laterRowsC κ ℓ').symm)

/-- A word on which the reference rows `Lmap` vanish is one on which `LmapC` vanishes. -/
theorem LmapC_eq_zero_of_Lmap {w : Words B G} (h : Lmap κ ℓ' w = 0) : LmapC κ ℓ' w = 0 := by
  have hall : ∀ φ ∈ laterRows κ ℓ', φ w = 0 := by
    intro φ hφ
    obtain ⟨i, hi⟩ := List.get_of_mem hφ
    have e : (i.cast (length_laterRows κ ℓ')).cast (length_laterRows κ ℓ').symm = i :=
      Fin.ext rfl
    have h0 := congrFun h (i.cast (length_laterRows κ ℓ'))
    change (laterRows κ ℓ').get ((i.cast (length_laterRows κ ℓ')).cast
      (length_laterRows κ ℓ').symm) w = 0 at h0
    rwa [e, hi] at h0
  funext i
  exact hall _ (mem_laterRows_of_mem_laterRowsC κ ℓ' (List.get_mem _ _))

end Disclosures

/-! ## The layout -/

namespace LayoutS

open Fold Peel Level Disclosures

variable {B : Type*} [Field B] {G : Geometry} {S : Placement G} {ι ι' : Type*}

/-- A data layout along an injection of indices: data word `d` sits where `f d` sat. -/
def DataLayout.comap (D : DataLayout S ι) (f : ι' → ι) (hf : Function.Injective f) :
    DataLayout S ι' where
  pos d := D.pos (f d)
  pos_injective := D.pos_injective.comp hf
  copy d := D.copy (f d)
  pad_pos d := D.pad_pos (f d)

/-- Equality of pad indices is decidable. The instance is stated because the search through the
nested sums and products exceeds the default size. -/
instance Placement.instDecidableEqPadIdx (S : Placement G) : DecidableEq S.PadIdx :=
  have : DecidableEq (Lane₀ G × Lane₁ G × Fin S.cubeBlocks) := inferInstance
  have : DecidableEq (Lane₁ G × Fin S.homeBlocks) := inferInstance
  have : DecidableEq S.HPad := inferInstance
  have : DecidableEq ((Lane₁ G × Fin S.homeBlocks) ⊕ S.HPad) := instDecidableEqSum
  instDecidableEqSum

end LayoutS

namespace CompactS

open Fold Peel Level Disclosures LayoutS Interactive

variable {B : Type*} [Field B] {G : Geometry} {Hd OC : Type*}

/-- How the public coins of an opening are read. The binding points are a function of the
header: they are fixed before the pins. All coins of `Disclosures.Coins` are a function of the
header and the coins `OC` of the opening, and they have the binding points of the header. -/
structure Frame (B : Type*) [Field B] (G : Geometry) (Hd OC : Type*) where
  /-- The directions of each binding point on the lane bits of level 0. -/
  pinDir : Hd → Fin G.pins → Fin G.lanes₀ → B
  /-- Each binding point on the message of level 1. -/
  pinMid : Hd → Fin G.pins → Point B (Final B G) G.lanes₁
  /-- The coins of the opening. -/
  coins : Hd → OC → Coins B G
  pinDir_coins : ∀ hd oc, (coins hd oc).pinDir = pinDir hd
  pinMid_coins : ∀ hd oc, (coins hd oc).pinMid = pinMid hd

/-- The binding evaluations of a word at the binding points of the header. -/
def Frame.J (F : Frame B G Hd OC) (hd : Hd) : Words B G →ₗ[B] (Fin G.pins → B) :=
  LinearMap.pi fun i => tens (F.pinDir hd i) (evalPt (F.pinMid hd i))

/-- The pins of the frame are the pins of its coins. -/
theorem Frame.J_coins (F : Frame B G Hd OC) (hd : Hd) (oc : OC) :
    Disclosures.J (F.coins hd oc) = F.J hd := by
  unfold Disclosures.J Frame.J
  congr 1
  funext i
  rw [pinRow, F.pinDir_coins, F.pinMid_coins]

variable [DecidableEq B] {S : Placement G} {ι Pub : Type*} [Fintype ι] [DecidableEq ι]

/-- The opening layout of the placement S. The word of data `d` and pads `p` is
`D.E d + P S p`. The binding evaluations are those at the header's binding points, and `C`
solves them on the pads `piv`. The later rows are `LmapC` at the coins of the final public
state, for the extended weights of the query `ℓ` of that state. The unit vector is that of the
data index `u`. -/
def layout (D : DataLayout S ι) (F : Frame B G Hd OC) (piv : Fin G.pins → S.PadIdx) (u : ι)
    (ℓ : Pub → Dual B (ι → B)) :
    OpeningLayout B Hd (Hd × Pub × OC) (ι → B) (S.PadIdx → B) (Words B G) (Fin G.pins → B)
      (fun _ => Fin G.laterCount → B) where
  E _ := D.E
  P _ := P S
  J := F.J
  C hd := pivotSolve (F.J hd ∘ₗ P S) piv
  L pub := LmapC (F.coins pub.1 pub.2.2) (D.extend (ℓ pub.2.1))
  unit _ := Pi.single u 1

variable (D : DataLayout S ι) (F : Frame B G Hd OC) (piv : Fin G.pins → S.PadIdx) (u : ι)

/-- A returned pin solve of the layout is a right inverse of its pin map. -/
theorem layout_sound (ℓ : Pub → Dual B (ι → B)) : (layout D F piv u ℓ).Sound :=
  fun _ _ h => pivotSolve_sound h

variable {Stmt Wit HC TP TV CS Ab : Type*}
  {Γ : PrefixGame B Stmt Wit HC Hd (Fin G.pins → B) TP TV CS Ab Pub (ι → B)}
  {τ : Tapes HC TP TV CS} {Satisfies : Stmt → Wit → Prop} {ν : PMF OC}

/-- The unit hypothesis of the generic theorems, from the one for the game without coins. -/
theorem layout_unit
    (hunit : ∀ x hd h pub, Γ.SimReachable τ x hd h pub → Γ.query pub (Pi.single u 1) = 1)
    (x : Stmt) (hd : Hd) (h : Fin G.pins → B) (pub : Hd × Pub × OC)
    (hr : (Γ.withCoins OC).SimReachable (τ.withCoins ν) x hd h pub) :
    (Γ.withCoins OC).query pub ((layout D F piv u Γ.query).unit pub) = 1 :=
  hunit x hd h pub.2.1 (PrefixGame.simReachable_withCoins hr).2.1

/-- The coverage hypothesis of the generic theorems, from coverage against the reference rows
`Disclosures.Lmap` at the coins of the frame. -/
theorem layout_covers {good : Hd → (Fin G.pins → B) → Hd × Pub × OC → Bool}
    (hcov : ∀ x hd h pub oc, Γ.SimReachable τ x hd h pub → oc ∈ ν.support →
      (pivotSolve (F.J hd ∘ₗ P S) piv).isSome → good hd h (hd, pub, oc) = true →
        Covers (Γ.query pub) D.E (P S)
          ((Disclosures.J (F.coins hd oc)).prod
            (Lmap (F.coins hd oc) (D.extend (Γ.query pub)))))
    (x : Stmt) (hd : Hd) (h : Fin G.pins → B) (pub : Hd × Pub × OC)
    (hr : (Γ.withCoins OC).SimReachable (τ.withCoins ν) x hd h pub)
    (hsome : ((layout D F piv u Γ.query).C hd).isSome) (hg : good hd h pub = true) :
    Covers ((Γ.withCoins OC).query pub) ((layout D F piv u Γ.query).E hd)
      ((layout D F piv u Γ.query).P hd)
      (((layout D F piv u Γ.query).J hd).prod ((layout D F piv u Γ.query).L pub)) := by
  obtain ⟨hhd, hr', hoc⟩ := PrefixGame.simReachable_withCoins hr
  obtain ⟨hd', pub, oc⟩ := pub
  change hd' = hd at hhd
  subst hhd
  refine (hcov x hd' h pub oc hr' hoc hsome hg).of_ker_le fun w _ hw => ?_
  have h1 : Disclosures.J (F.coins hd' oc) w = 0 := congrArg Prod.fst hw
  have h2 : Lmap (F.coins hd' oc) (D.extend (Γ.query pub)) w = 0 := congrArg Prod.snd hw
  refine Prod.ext ?_ ?_
  · change F.J hd' w = 0
    rw [← F.J_coins hd' oc]
    exact h1
  · exact LmapC_eq_zero_of_Lmap _ _ h2

variable [Fintype B]

/-- **Perfect HVZK of the placement S with a late check, one attempt, coins first.** Let the
prefix be simulated (`hsim`), and let the query be `1` on the unit vector of `u` (`hunit`). If
the public check `good` implies that the pads cover the data against the pins and the reference
rows `Disclosures.Lmap` (`hcov`), the view of the prover with the pin solve and the late check
has the law of the simulator's output. The view holds the coins of the opening. A failed check
shows no later row: see `§ Which order of messages the theorems model`. -/
theorem placementS_late_checked_hvzk_capstone (hsim : Γ.Simulated τ Satisfies) (ν : PMF OC)
    (good : Hd → (Fin G.pins → B) → Hd × Pub × OC → Bool)
    (hunit : ∀ x hd h pub, Γ.SimReachable τ x hd h pub → Γ.query pub (Pi.single u 1) = 1)
    (hcov : ∀ x hd h pub oc, Γ.SimReachable τ x hd h pub → oc ∈ ν.support →
      (pivotSolve (F.J hd ∘ₗ P S) piv).isSome → good hd h (hd, pub, oc) = true →
        Covers (Γ.query pub) D.E (P S)
          ((Disclosures.J (F.coins hd oc)).prod
            (Lmap (F.coins hd oc) (D.extend (Γ.query pub))))) :
    PerfectHVZK Satisfies
      (realCheckedLaw (Γ.withCoins OC) (layout D F piv u Γ.query) (τ.withCoins ν)
        (lateCheck good))
      (simulator (Γ.withCoins OC) (layout D F piv u Γ.query) (τ.withCoins ν)
        (lateCheck good)) :=
  interactive_late_checked_hvzk_capstone (hsim.withCoins ν) (layout_sound D F piv u Γ.query) good
    (layout_unit D F piv u hunit) (layout_covers D F piv u hcov)

end CompactS

/-! ## A failed attempt that has shown some rows -/

namespace Interactive

universe uPub uRest uPart

variable {B Stmt Wit HC Hd Pins TP TV CS Ab : Type*} {Pub : Type uPub} {Data Pads Words : Type*}
  {Rest : Pub → Type uRest} {Part : Pub → Type uPart} [CommRing B]
  [AddCommGroup Data] [Module B Data] [AddCommGroup Pads] [Module B Pads]
  [AddCommGroup Words] [Module B Words] [AddCommGroup Pins] [Module B Pins]
  [∀ pub, AddCommGroup (Rest pub)] [∀ pub, Module B (Rest pub)]

/-- A late check after some rows were shown. If `good` holds the run shows all later rows. If it
fails the run shows `part` of them: what an interleaved prover had sent before the failing coin.
`part` may be any public function of the rows. -/
def stagedCheck (good : Hd → Pins → Pub → Bool) (part : ∀ (_ : Hd) (_ : Pins) (pub : Pub), Rest pub → Part pub) :
    Disclose Hd Pins Rest (fun pub => Rest pub ⊕ Part pub) :=
  fun hd h pub u => if good hd h pub then .inl u else .inr (part hd h pub u)

/-- Forget the rows of a failed staged attempt: the view of the late-checked game. -/
def coarsen (v : View Hd Pins Ab fun pub => Rest pub ⊕ Part pub) :
    View Hd Pins Ab fun pub => Option (Rest pub) :=
  (v.1, v.2.map fun q => (q.1, q.2.map fun s => ⟨s.1, Sum.elim some (fun _ => none) s.2⟩))

variable (G : PrefixGame B Stmt Wit HC Hd Pins TP TV CS Ab Pub Data)
  (O : OpeningLayout B Hd Pub Data Pads Words Pins Rest) (τ : Tapes HC TP TV CS)

/-- On the same coins, the staged run without the rows of a failure is the late-checked run. -/
theorem coarsen_realRunChecked (good : Hd → Pins → Pub → Bool)
    (part : ∀ (_ : Hd) (_ : Pins) (pub : Pub), Rest pub → Part pub) (x : Stmt) (w : Wit)
    (c : HC × TP × Pads × TV) :
    coarsen (realRunChecked G O (stagedCheck good part) x w c) =
      realRunChecked G O (lateCheck good) x w c := by
  unfold realRunChecked
  split_ifs with hC
  · simp only [realRun, coarsen, Option.map_some]
    congr 3
    cases G.real x w (G.header x c.1) _ c.2.1 c.2.2.2 with
    | abort e => rfl
    | done pub =>
      simp only [Result.map_done, stagedCheck, lateCheck]
      split_ifs <;> rfl
  · rfl

variable {G O τ} {Satisfies : Stmt → Wit → Prop} [Fintype Pads] [Fintype Pins]

/-- **Success-only HVZK when a failed attempt has shown rows.** Under the hypotheses of
`interactive_late_checked_hvzk_capstone`, take the prover whose failed attempt has shown `part`
of the later rows, for any `part`. Let it retry up to `c` times with fresh coins and publish the
first passing attempt only. Its publication has the law of the retrying simulator of the
late-checked game. No hypothesis is made on `part`: a discarded attempt is not published. -/
theorem staged_successOnly_hvzk_capstone (hsim : G.Simulated τ Satisfies) (hO : O.Sound)
    (good : Hd → Pins → Pub → Bool)
    (hunit : ∀ x hd h pub, G.SimReachable τ x hd h pub → G.query pub (O.unit pub) = 1)
    (hcov : ∀ x hd h pub, G.SimReachable τ x hd h pub → (O.C hd).isSome → good hd h pub = true →
      Covers (G.query pub) (O.E hd) (O.P hd) ((O.J hd).prod (O.L pub)))
    (part : ∀ (_ : Hd) (_ : Pins) (pub : Pub), Rest pub → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (Retry.realLaw (realCheckedLaw G O τ (stagedCheck good part))
        (fun v => Retry.splitBy lateFailed (coarsen v)) c Retry.successOnly)
      (Retry.simulator (simulator G O τ (lateCheck good)) (Retry.splitBy lateFailed) c
        Retry.successOnly) := by
  intro x w hw
  have h1 : (realCheckedLaw G O τ (stagedCheck good part) x w).map
      (fun v => Retry.splitBy lateFailed (coarsen v)) =
      ((simulator G O τ (lateCheck good)).law x).map (Retry.splitBy lateFailed) := by
    rw [← interactive_late_checked_hvzk_capstone hsim hO good hunit hcov x w hw]
    simp only [realCheckedLaw, PMF.map_comp, Function.comp_def, coarsen_realRunChecked]
  rw [Retry.realLaw, Retry.simulator_law, h1]

end Interactive

namespace CompactS

open Fold Peel Level Disclosures LayoutS Interactive

variable {B : Type*} [Field B] [DecidableEq B] [Fintype B] {G : Geometry} {Hd OC : Type*}
  {S : Placement G} {ι Pub : Type*} [Fintype ι] [DecidableEq ι]
  (D : DataLayout S ι) (F : Frame B G Hd OC) (piv : Fin G.pins → S.PadIdx) (u : ι)
  {Stmt Wit HC TP TV CS Ab : Type*}
  {Γ : PrefixGame B Stmt Wit HC Hd (Fin G.pins → B) TP TV CS Ab Pub (ι → B)}
  {τ : Tapes HC TP TV CS} {Satisfies : Stmt → Wit → Prop}

/-- **Success-only HVZK of the placement S in the interleaved order.** Under the hypotheses of
`placementS_late_checked_hvzk_capstone`, the prover whose failed attempt has shown `part` of the
later rows, and who publishes the first passing attempt of up to `c`, is perfect HVZK. This is
the form for a prover that sends rows before the last coin and discards failed attempts. -/
theorem placementS_staged_successOnly_hvzk_capstone {Part : Hd × Pub × OC → Type*}
    (hsim : Γ.Simulated τ Satisfies) (ν : PMF OC)
    (good : Hd → (Fin G.pins → B) → Hd × Pub × OC → Bool)
    (hunit : ∀ x hd h pub, Γ.SimReachable τ x hd h pub → Γ.query pub (Pi.single u 1) = 1)
    (hcov : ∀ x hd h pub oc, Γ.SimReachable τ x hd h pub → oc ∈ ν.support →
      (pivotSolve (F.J hd ∘ₗ P S) piv).isSome → good hd h (hd, pub, oc) = true →
        Covers (Γ.query pub) D.E (P S)
          ((Disclosures.J (F.coins hd oc)).prod
            (Lmap (F.coins hd oc) (D.extend (Γ.query pub)))))
    (part : ∀ (_ : Hd) (_ : Fin G.pins → B) (pub : Hd × Pub × OC),
      (Fin G.laterCount → B) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (Retry.realLaw
        (realCheckedLaw (Γ.withCoins OC) (layout D F piv u Γ.query) (τ.withCoins ν)
          (stagedCheck good part))
        (fun v => Retry.splitBy lateFailed (coarsen v)) c Retry.successOnly)
      (Retry.simulator
        (simulator (Γ.withCoins OC) (layout D F piv u Γ.query) (τ.withCoins ν) (lateCheck good))
        (Retry.splitBy lateFailed) c Retry.successOnly) :=
  staged_successOnly_hvzk_capstone (hsim.withCoins ν) (layout_sound D F piv u Γ.query) good
    (layout_unit D F piv u hunit) (layout_covers D F piv u hcov) part c

end CompactS

end PQZcash.Hinoki.ZK
