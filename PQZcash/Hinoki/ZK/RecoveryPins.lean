module

public import Mathlib.LinearAlgebra.Vandermonde
public import PQZcash.Hinoki.ZK.RecoveryRomRustPass
public import PQZcash.Hinoki.ZK.RustDecoderLaw

@[expose] public section

/-!
# The pin solve at Recovery

An attempt of the designed prover first solves the pins: it fixes the pads `piv i`, one for
each binding point, so that the values at the binding points are the pins it drew. The solve
fails when the matrix of the pin map on these pads is singular (`CompactS.pivotSolve`). The
pivots are a parameter of every endpoint, and for a bad choice the solve fails for every
header. This file gives pivots for any placement with a cube block at final index `0`, and
the exact event on which the solve fails. It is about completeness of the retry policy. It
proves no hiding statement.

## The pivots

`cubePiv S c`: pivot `i` is the cube pad of cube block `c`, lane `0` of level 1 and the lane of
level 0 with number `i`. The pad at lane `j` of level 0, lane `0` of level 1 and final index `0` is
the coefficient of `z ^ j` in the value at the binding point `z`. So the matrix of the pin map on
these pivots is the Vandermonde matrix of the binding points.

## Results

* `P_single_cubePad`, `pin_cubePad`: a cube pad alone, and its pins.
* `pivotMatrix_cubePiv`: the pivot matrix is `Matrix.vandermonde z`.
* `cubePiv_pinFail_prob_le`: for uniform binding points it is at most `pairs / 2 ^ 128`, by
  `recovery_pinFailure_prob_le` for the Vandermonde polynomial, where `pairs` is the number
  of pairs of binding points.
* `recovery_cubePiv_pinFail_prob_le`: at Recovery, with the pivots `recoveryPiv`, at most
  `1 / 2 ^ 128`.

## Conditions and scope

`hz`: the binding points of the header of uniform blocks are uniform. `HeaderSampled.lean`
proves it for readings with sampled binding points. The Rust at the pinned revision has no
pin solve: it masks the witness with a masking seed. The pivots are a choice for the designed
prover.
-/

namespace PQZcash.Hinoki.ZK

namespace CompactS

open PQZcash.Oracle PQZcash.Fields LinearMap Module Fold Peel Level Disclosures LayoutS
  NovelCoins NovelRows
open scoped ENNReal

/-! ## A cube pad and its pins -/

section CubePad

variable {B : Type*} [Field B] {G : Geometry} (S : Placement G)

/-- **A cube pad alone gives the unit word at its place**: the word that is `1` at its lanes
and its cube block and zero elsewhere. -/
theorem P_single_cubePad (l : Lane₀ G) (l' : Lane₁ G) (i : Fin S.cubeBlocks) :
    P S (Pi.single (.inl (l, l', i)) (1 : B)) =
      Pi.single l (Pi.single l' (Pi.single (S.blk (.inl i)) 1)) := by
  funext j j' b
  obtain ⟨s, rfl⟩ := S.blk.surjective b
  rw [P_apply_blk]
  have hR : (Pi.single l (Pi.single l' (Pi.single (S.blk (.inl i)) 1)) : Words B G) j j'
      (S.blk s) = if j = l ∧ j' = l' ∧ s = .inl i then 1 else 0 := by
    by_cases hj : j = l
    · by_cases hj' : j' = l'
      · subst hj hj'
        by_cases hs : s = .inl i
        · subst hs
          rw [Pi.single_eq_same, Pi.single_eq_same, ite_eq_left ⟨rfl, rfl, rfl⟩]
          exact Pi.single_eq_same _ _
        · have hne : S.blk s ≠ S.blk (.inl i) := fun e => hs (S.blk.injective e)
          simp [hs, hne]
      · simp [hj, hj']
    · simp [hj]
  rw [hR]
  rcases s with i' | i' | i' | i'
  · change (Pi.single (Sum.inl (l, l', i)) (1 : B) : S.PadIdx → B) (.inl (j, j', i')) = _
    by_cases h : j = l ∧ j' = l' ∧ (Sum.inl i' : S.Blocks) = Sum.inl i
    · obtain ⟨rfl, rfl, h3⟩ := h
      obtain rfl := Sum.inl.inj h3
      exact (Pi.single_eq_same _ _).trans (ite_eq_left ⟨rfl, rfl, rfl⟩).symm
    · refine (Pi.single_eq_of_ne (fun e => h ?_) _).trans (ite_eq_right h).symm
      have e' := Sum.inl.inj e
      exact ⟨congrArg Prod.fst e', congrArg (fun x => x.2.1) e',
        congrArg (fun x => Sum.inl x.2.2) e'⟩
  · simp only [padFun, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      coord_apply, Pi.single_apply, reduceCtorEq, ite_false, smul_zero,
      Finset.sum_const_zero, add_zero, and_false]
  · simp [padFun]
  · simp [padFun]

variable {Hd OC : Type*} (β : ℕ → B)

/-- **The pins of a cube pad at final index `0` and lane `0` of level 1.** For a frame whose
binding point `i` has the directions `z i ^ 2 ^ b` on the lane bits of level 0 (`hdir`) and a
point of the novel basis on the message of level 1 (`hmid`), pin `i` of the pad of lane `l`
is `z i ^ laneVal l`: the word is the coefficient of that power in the interleaved
evaluation. -/
theorem pin_cubePad (F : Frame B G Hd OC) (hd : Hd) (z y : Fin G.pins → B)
    (hdir : ∀ i b, F.pinDir hd i b = z i ^ 2 ^ (b : ℕ))
    (hmid : ∀ i, F.pinMid hd i = shiftPoint β 0 G.lanes₁ G.finalWords (y i))
    (c : Fin S.cubeBlocks) (hc : (S.blk (.inl c) : ℕ) = 0) (l : Lane₀ G) (i : Fin G.pins) :
    (F.J hd ∘ₗ P S) (Pi.single (.inl (l, (0 : Lane₁ G), c)) 1) i = z i ^ laneVal l := by
  rw [LinearMap.comp_apply, P_single_cubePad]
  change tens (F.pinDir hd i) (evalPt (F.pinMid hd i)) _ = _
  rw [RecoveryRomMini.tens_single, hmid]
  change _ * tens (fun b : Fin G.lanes₁ => shatVal β (0 + b) (y i))
    (typeVal β (0 + G.lanes₁) G.finalWords (y i))
    (Pi.single 0 (Pi.single (S.blk (.inl c)) 1) : Tab G.lanes₁ (Final B G)) = _
  rw [RecoveryRomMini.tens_single]
  have ht : typeVal β (0 + G.lanes₁) G.finalWords (y i) (Pi.single (S.blk (.inl c)) 1) = 1 := by
    change ∑ a, (Pi.single (S.blk (.inl c)) (1 : B) : Final B G) a *
      xVal β (2 ^ (0 + G.lanes₁) * a) (y i) = 1
    rw [Finset.sum_eq_single (S.blk (.inl c)) (fun a _ ha => by
      rw [Pi.single_eq_of_ne ha, zero_mul]) (fun h => absurd (Finset.mem_univ _) h),
      Pi.single_eq_same, one_mul, hc, Nat.mul_zero]
    rfl
  have h0 : (∏ k : Fin G.lanes₁,
      if (0 : Lane₁ G) k = 0 then (1 : B) else shatVal β (0 + k) (y i)) = 1 :=
    Finset.prod_eq_one fun k _ => by simp
  rw [ht, h0, mul_one, mul_one, ← laneWeight_pow]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [hdir]
  generalize l b = cc
  fin_cases cc <;> simp

end CubePad

/-! ## The pivots -/

/-- The lane of `L` bits with the number `n`: bit `b` of the lane is bit `b` of `n`. -/
def bitsLane (L n : ℕ) : Fin L → Fin 2 := fun b => if n.testBit b then 1 else 0

/-- The lane of the bits of a number below `2 ^ L` has that number. -/
theorem laneVal_bitsLane {L n : ℕ} (hn : n < 2 ^ L) : laneVal (bitsLane L n) = n := by
  have h := Novel.sum_testBit n L
  rw [Nat.mod_eq_of_lt hn] at h
  refine Eq.trans ?_ h
  unfold laneVal bitsLane
  rw [← Fin.sum_univ_eq_sum_range (fun b => if n.testBit b then 2 ^ b else 0) L]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

section Pivots

variable {B : Type*} [Field B] [DecidableEq B] {G : Geometry} (S : Placement G)

/-- **Pivots of the pin solve, for a placement with a cube block.** Pivot `i` is the cube pad
of cube block `c` in lane `0` of level 1 and in the lane of level 0 with the number `i`. -/
def cubePiv (c : Fin S.cubeBlocks) : Fin G.pins → S.PadIdx :=
  fun i => .inl (bitsLane G.lanes₀ i, (0 : Lane₁ G), c)

variable {Hd OC : Type*} (β : ℕ → B)

omit [DecidableEq B] in
/-- **The pivot matrix on `cubePiv` is the Vandermonde matrix of the binding points.**
Conditions: the frame reads the binding points `z` as `RustDecoder.rustDecoder` does (`hdir`,
`hmid`), the cube block `c` is at final index `0` (`hc`), and level 0 has a lane for each
binding point (`hp`). -/
theorem pivotMatrix_cubePiv (F : Frame B G Hd OC) (hd : Hd) (z y : Fin G.pins → B)
    (hdir : ∀ i b, F.pinDir hd i b = z i ^ 2 ^ (b : ℕ))
    (hmid : ∀ i, F.pinMid hd i = shiftPoint β 0 G.lanes₁ G.finalWords (y i))
    (c : Fin S.cubeBlocks) (hc : (S.blk (.inl c) : ℕ) = 0) (hp : G.pins ≤ 2 ^ G.lanes₀) :
    pivotMatrix (F.J hd ∘ₗ P S) (cubePiv S c) = Matrix.vandermonde z := by
  ext i j
  rw [pivotMatrix, Matrix.of_apply, Matrix.vandermonde_apply]
  change (F.J hd ∘ₗ P S) (Pi.single (.inl (bitsLane G.lanes₀ j, (0 : Lane₁ G), c)) 1) i = _
  rw [pin_cubePad S β F hd z y hdir hmid c hc, laneVal_bitsLane (lt_of_lt_of_le j.isLt hp)]

end Pivots

/-! ## The Vandermonde polynomial -/

section Poly

variable {K : Type*} [Field K] {n : ℕ}

/-- The Vandermonde polynomial in `n` variables: the product of `X j - X i` over the pairs
`i < j`. -/
noncomputable def vandermondePoly (K : Type*) [Field K] (n : ℕ) : MvPolynomial (Fin n) K :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i)

/-- The number of pairs `i < j` below `n`. -/
def pairCount (n : ℕ) : ℕ := ∑ i : Fin n, (Finset.Ioi i).card

/-- The Vandermonde polynomial at the points `z` is the determinant of their Vandermonde
matrix. -/
theorem eval_vandermondePoly (z : Fin n → K) :
    MvPolynomial.eval z (vandermondePoly K n) = (Matrix.vandermonde z).det := by
  rw [Matrix.det_vandermonde, vandermondePoly, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X]

/-- The Vandermonde polynomial is not zero. -/
theorem vandermondePoly_ne_zero : vandermondePoly K n ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  rw [sub_ne_zero]
  exact fun e => (Finset.mem_Ioi.mp hj).ne' (MvPolynomial.X_injective e)

/-- The Vandermonde polynomial has total degree at most the number of pairs. -/
theorem totalDegree_vandermondePoly_le : (vandermondePoly K n).totalDegree ≤ pairCount n := by
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (MvPolynomial.totalDegree_sub _ _).trans ?_
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X, max_self]

end Poly

end CompactS

/-! ## The pin solve of the decoder of the Rust -/

namespace RustDecoder

open PQZcash.Oracle PQZcash.Fields LinearMap Module Fold Peel Level Disclosures LayoutS
  Schedule Checks Recovery CompactS NovelCoins GoodProb BlockField
open scoped ENNReal

section Decoder

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  {G : Geometry} {S : Placement G} (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2)
  (β : ℕ → F128) (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) {Why : Type} {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords))

local notation "ℰ" => rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p

omit [Fintype Fp] [Fintype Fq2] in
/-- The pivot matrix of the decoder of the Rust on `cubePiv` is the Vandermonde matrix of the
binding points of the header. -/
theorem rustDecoder_pivotMatrix_cubePiv (c : Fin S.cubeBlocks) (hc : (S.blk (.inl c) : ℕ) = 0)
    (hp : G.pins ≤ 2 ^ G.lanes₀) (hd : Hd) :
    pivotMatrix ((ℰ).frame.J hd ∘ₗ LayoutS.P S) (cubePiv S c) = Matrix.vandermonde (R.z hd) :=
  pivotMatrix_cubePiv S β (ℰ).frame hd (R.z hd) (fun i => R.z hd i ^ 2 ^ G.lanes₀)
    (fun _ _ => rfl) (fun _ => rfl) c hc hp

/-- **The pin solve on `cubePiv` fails with probability at most `pairCount pins / 2 ^ 128`
for uniform binding points.** `recovery_pinFailure_prob_le` for the Vandermonde polynomial of
the binding points, which is not zero and has total degree at most the number of pairs.
Conditional on `hz`: the binding points of the header of uniform blocks are uniform. This is
completeness of the retry policy of the designed prover. -/
theorem cubePiv_pinFail_prob_le (c : Fin S.cubeBlocks) (hc : (S.blk (.inl c) : ℕ) = 0)
    (hp : G.pins ≤ 2 ^ G.lanes₀) (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin G.pins → F128)) :
    pinFailProb (replay (Why := Why) P header) (ℰ).laws D (ℰ).frame (cubePiv S c)
        (uniform (Fin G.groups → Fin k → Block)) x ≤ (pairCount G.pins : ℝ≥0∞) / 2 ^ 128 :=
  recovery_pinFailure_prob_le (replay (Why := Why) P header) (ℰ).laws D (ℰ).frame (cubePiv S c)
    (uniform (Fin G.groups → Fin k → Block)) x (fun hc => R.z (header x hc))
    (rustDecoder_hzlaw R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p x hz) (vandermondePoly F128 G.pins)
    vandermondePoly_ne_zero totalDegree_vandermondePoly_le fun hc' => by
      change (pivotMatrix ((ℰ).frame.J (header x hc') ∘ₗ LayoutS.P S) (cubePiv S c)).det = _
      rw [rustDecoder_pivotMatrix_cubePiv R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ c hc hp,
        eval_vandermondePoly]

end Decoder

/-! ## Recovery -/

section Recovery

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (R : HeaderReading Stmt HC Hd header Geometry.recovery) (fq2 : Block → Fq2) (k : ℕ)
  [NeZero k] {Why : Type}
  {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.recovery.pins → F128)}
  (D : LayoutS.DataLayout recoveryS (DataIdx p P.witnessWords))

/-- **The pivots of the pin solve at Recovery**: `cubePiv` for the first cube block of
`recoveryS`, which is at final index `0`. They are the two cube pads of that block in lane `0`
of level 1 and lanes `0` and `1` of level 0. -/
def recoveryPiv : Fin Geometry.recovery.pins → recoveryS.PadIdx :=
  cubePiv recoveryS (⟨0, by decide⟩ : Fin recoveryS.cubeBlocks)

/-- Recovery has one pair of binding points. -/
theorem recovery_pairCount : pairCount Geometry.recovery.pins = 1 := by decide

/-- **The pin solve of the designed prover fails with probability at most `1 / 2 ^ 128` at
Recovery**, on the pivots `recoveryPiv`: it fails exactly when the two binding points are equal.
Conditional on `hz`: the binding points of the header of uniform blocks are uniform. This is
completeness of the retry policy of the designed prover, not zero knowledge. -/
theorem recovery_cubePiv_pinFail_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.recovery.pins → F128)) :
    pinFailProb (replay (Why := Why) P header)
        (recoveryRustDecoder (Fp := Fp) R fq2 k p).laws D
        (recoveryRustDecoder (Fp := Fp) R fq2 k p).frame recoveryPiv
        (uniform (Fin Geometry.recovery.groups → Fin k → Block)) x ≤ 1 / 2 ^ 128 := by
  have h := cubePiv_pinFail_prob_le (Fp := Fp) (P := P) (Why := Why) R fq2 Novel.beta128 k 17
    16 64 64 recovery_queries₀_le recovery_queries₁_le D
    (⟨0, by decide⟩ : Fin recoveryS.cubeBlocks) rfl (by decide) x hz
  rwa [recovery_pairCount, Nat.cast_one] at h

end Recovery

end RustDecoder

end PQZcash.Hinoki.ZK
