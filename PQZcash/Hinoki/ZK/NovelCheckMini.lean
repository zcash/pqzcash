module

public import PQZcash.Hinoki.ZK.RustDecoderLaw
public import PQZcash.Hinoki.ZK.RecoveryRomMiniCheck

@[expose] public section

/-!
# A miniature at which the public check passes on the coins of the decoder

A consistency check for the hypotheses on the public check `Prune.goodCheckPruned`: at a small
geometry and a placement with cube, home and block-pad blocks, there are wide challenges whose
coins, read by `RustDecoder.rustDecoder`, pass the check, and wide challenges whose coins fail
it. The coins are `NovelCoins.novelCoins` of field elements and of distinct positions that the
decoder reads from blocks, not the artificial coins of `RecoveryRomMiniCheck.lean`.

The check of the three results below is that of the prover: the pruned check together with
the reject of a zero fold challenge or batching scalar, `LayoutS.H0`. It fails when
`goodCheckPruned` is false or `H0` fails. At the miniature `H0` tests `20` coins
(`nv_h0Count`), of which the pruned check tests `7`.

## Main results

* `nv_coinLawPins_fail_le`: under the model law `GoodProb.coinLawPins` at the binding points
  `nvZ` the check of the miniature fails with probability at most `1 / 4`.
* `nv_rust_goodCheckPruned_fail_le`: over uniform wide challenges read by `rustDecoder` it fails
  with probability at most `1 / 2`.
* `exists_nv_goodCheckPruned_true`: for every header and every weight vector there are wide
  challenges at which the check passes.
* `nv_coinFree`: the part of the test of level 1 that reads no coin, `GoodProb.CoinFree`, at
  the two positions of each level.

## The miniature

`nvG n` has three lane bits at level 0 with `1`, `2` and `1` DEEP points, one lane bit at
level 1 with one DEEP point, two queries at each level, two binding points and one point of
the switch. `nvS n` has `8` cube blocks, `n / 14 + 1` home blocks, no lane-pad block and `n`
block-pad blocks, so that it holds `16 * n` data words (`nvData`). Each level has `2 ^ 1`
positions and the loops read at most `4` blocks.

## What is degenerate

* The passing challenges are not exhibited. They exist because the failure probability is
  below `1`: the bound is the sum of the completeness bounds for `novelCoins`
  (`GoodProb.goodCheck_fail_pins_prob_le`, `GoodProb.rankCheck_fail_posOf_pins_prob_le`,
  `GoodProb.level₁Check_fail_prob_le`), of `13 / 2 ^ 128` for the other coins of `H0`, and of
  the cap bound of the two loops. The first bounds are for the check without pruning,
  `GoodCheck.goodCheck`; the pruned check fails at most as often
  (`Prune.goodCheckPruned_of_goodCheck`).
* Both positions of each level are opened, so a loop of positions chooses nothing: only the
  number of blocks that it reads is random.
* The binding points are the constants `nvZ`, not a function of the header.
* There is no lane-pad block.
* `n ≤ 2 ^ 64` block-pad blocks.
-/

namespace PQZcash.Hinoki.ZK.NovelCheckMini

open PQZcash.Oracle PQZcash.Fields LinearMap Module Submodule Fold Peel Level Disclosures LayoutS
  Schedule Checks Recovery CompactS RustDecoder NovelCoins GoodProb GoodCheck Novel NovelRows
  PositionsLoop BlockField
open scoped ENNReal

section Generic

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt HC Hd : Type} {header : Stmt → HC → Hd} {G : Geometry}
  (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2) (β : ℕ → F128) (k : ℕ)
  [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁) (hq₁ : G.queries₁ ≤ 2 ^ h₂)

/-- **Over uniform wide challenges the check of the prover fails at most as often as under the
model law, up to the cap of the two loops.** The check is the pruned check with the reject of
a zero fold challenge or batching scalar: it fails when `goodCheckPruned` is false or `H0`
fails (`Decoder.good_eq_checkOf`). The coins are those that `rustDecoder` reads. This is one
side of `rustDecoder_coinLaw_eventClose` at the event that the check fails. -/
theorem rust_goodCheck_fail_le (p : Profile) (S : Placement G) (ℓ' : Dual F128 (Words F128 G))
    (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) (hh₁ : h₁ ≤ 64) (hh₂ : h₂ ≤ 64) (hd : Hd) :
    (uniform (Fin G.groups → Fin k → Block)).toOuterMeasure
        {oc | Prune.goodCheckPruned S
          ((rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p).frame.coins hd oc) ℓ' =
            false ∨
          ¬ H0 ((rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p).frame.coins hd oc)} ≤
      (coinLawPins β (2 ^ h₁) (2 ^ h₂) hq₀ hq₁ (R.z hd)).toOuterMeasure
          {raw | Prune.goodCheckPruned S (novelCoins β raw) ℓ' = false ∨
            ¬ H0 (novelCoins β raw)} +
        (loopLaw (α := Fin (2 ^ h₁)) G.queries₀ K₀ none +
          loopLaw (α := Fin (2 ^ h₂)) G.queries₁ K₁ none) := by
  have h := (rustDecoder_coinLaw_eventClose (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p hk hh₁
    hh₂ hd {κ | Prune.goodCheckPruned S κ ℓ' = false ∨ ¬ H0 κ}).1
  rwa [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply] at h

/-- An event of probability below `1` has a point outside it. -/
theorem exists_notMem_of_prob_lt_one {α : Type*} (μ : PMF α) (s : Set α)
    (h : μ.toOuterMeasure s < 1) : ∃ x, x ∉ s := by
  by_contra hne
  have h1 : μ.toOuterMeasure s = 1 :=
    (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun x _ => not_not.mp fun hx => hne ⟨x, hx⟩
  exact h.ne h1

end Generic

/-! ## The geometry -/

/-- The number of home blocks for `n` block-pad blocks: a home block has `7 * 2` free slots,
one for each lane of level 0 but the top one and each lane of level 1. -/
def nvHome (n : ℕ) : ℕ := n / 14 + 1

/-- The numbers of DEEP points of the three rounds of level 0. -/
def nvDeep₀ : Fin 3 → ℕ := ![1, 2, 1]

/-- The number of DEEP points of the round of level 1. -/
def nvDeep₁ : Fin 1 → ℕ := ![1]

/-- The geometry of the miniature with `n` block-pad blocks: three lane bits at level 0, one at
level 1, two queries at each level, two binding points, one point of the switch, and final
vectors of `8 + (n / 14 + 1) + n` words. -/
abbrev nvG (n : ℕ) : Geometry where
  lanes₀ := 3
  lanes₁ := 1
  finalWords := 8 + (nvHome n + (0 + n))
  deep₀ := nvDeep₀
  deep₁ := nvDeep₁
  queries₀ := 2
  queries₁ := 2
  pins := 2
  switchPins := 1

/-- The blocks of the final index: `8` cube blocks first, then the home blocks, no lane-pad
block, and the `n` block-pad blocks. -/
def nvBlk (n : ℕ) : Fin 8 ⊕ Fin (nvHome n) ⊕ Fin 0 ⊕ Fin n ≃ Fin (nvG n).finalWords :=
  (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

/-- A block that is not a cube block has index at least `8`. -/
theorem nvBlk_inr (n : ℕ) (s : Fin (nvHome n) ⊕ Fin 0 ⊕ Fin n) :
    8 ≤ ((nvBlk n (.inr s) : Fin (nvG n).finalWords) : ℕ) :=
  Nat.le_add_right _ _

/-- The lanes of level 0, numbered. -/
def lane8 : (Fin 3 → Fin 2) ≃ Fin 8 := finFunctionFinEquiv

/-- The lanes of level 1, numbered. -/
def lane2 : (Fin 1 → Fin 2) ≃ Fin 2 := finFunctionFinEquiv

/-- The top lane of level 0 has number `7`. -/
theorem lane8_top : lane8 (fun _ => 1) = 7 := by decide

/-- The home slot of block-pad block `i`: lane `i % 7` of level 0, which is not the top lane,
lane `i / 7 % 2` of level 1 and home block `i / 14`. -/
def nvHomeSlot (n : ℕ) :
    (Lane₁ (nvG n) × Fin 0) ⊕ Fin n → Lane₀ (nvG n) × Lane₁ (nvG n) × Fin (nvHome n)
  | .inl x => x.2.elim0
  | .inr i => (lane8.symm ⟨i % 7, by omega⟩, lane2.symm ⟨i / 7 % 2, by omega⟩,
      ⟨i / 14, by unfold nvHome; omega⟩)

/-- Distinct block-pad blocks have distinct home slots. -/
theorem nvHomeSlot_injective (n : ℕ) : Function.Injective (nvHomeSlot n) := by
  rintro (⟨_, i⟩ | i) (⟨_, j⟩ | j) h
  · exact i.elim0
  · exact i.elim0
  · exact j.elim0
  · simp only [nvHomeSlot, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have e : i = j := Fin.ext (by omega)
    rw [e]

/-- No home slot is in the top lane of level 0. -/
theorem nvHomeSlot_ne (n : ℕ) (σ : (Lane₁ (nvG n) × Fin 0) ⊕ Fin n) :
    (nvHomeSlot n σ).1 ≠ top (nvG n) := by
  rcases σ with ⟨_, i⟩ | i
  · exact i.elim0
  · intro h
    have h1 := congrArg lane8 h
    change lane8 (lane8.symm _) = lane8 (fun _ => 1) at h1
    rw [lane8_top, Equiv.apply_symm_apply, Fin.ext_iff] at h1
    change (i : ℕ) % 7 = 7 at h1
    omega

/-- The placement of the miniature: `8` cube blocks, `n / 14 + 1` home blocks, no lane-pad
block and `n` block-pad blocks. -/
def nvS (n : ℕ) : Placement (nvG n) where
  cubeBlocks := 8
  homeBlocks := nvHome n
  laneBlocks := 0
  blockBlocks := n
  blk := nvBlk n
  home := nvHomeSlot n
  home_injective := nvHomeSlot_injective n
  home_ne := nvHomeSlot_ne n

instance (n : ℕ) : DecidableEq (nvS n).PadIdx := Placement.instDecidableEqPadIdx (nvS n)

/-- In the placement `nvS n` the cube blocks are the first blocks of the final index. -/
theorem nvS_cube_first (n : ℕ) (s : Fin (nvS n).homeBlocks ⊕ Fin (nvS n).laneBlocks ⊕
    Fin (nvS n).blockBlocks) : (nvS n).cubeBlocks ≤ ((nvS n).blk (.inr s) : ℕ) :=
  nvBlk_inr n s

/-- The position of data word `d`: lane `d % 8` of level 0, lane `d / 8 % 2` of level 1 and
block-pad block `d / 16`. -/
def nvPos (n : ℕ) (d : Fin (16 * n)) : Pos (nvG n) :=
  (lane8.symm ⟨d % 8, by omega⟩, lane2.symm ⟨d / 8 % 2, by omega⟩,
    nvBlk n (.inr (.inr (.inr (⟨d / 16, by omega⟩ : Fin n)))))

/-- The pad of data word `d`: that of its block-pad block. -/
def nvCopy (n : ℕ) (d : Fin (16 * n)) : (nvS n).HPad := .inr (⟨d / 16, by omega⟩ : Fin n)

/-- The data layout of the miniature: `16 * n` data words in the `n` block-pad blocks. -/
def nvData (n : ℕ) : DataLayout (nvS n) (Fin (16 * n)) where
  pos := nvPos n
  pos_injective := by
    intro d e h
    have h1 := congrArg (fun x : Pos (nvG n) => (lane8 x.1 : ℕ)) h
    have h2 := congrArg (fun x : Pos (nvG n) => (lane2 x.2.1 : ℕ)) h
    have h3 := (nvBlk n).injective (congrArg (fun x : Pos (nvG n) => x.2.2) h)
    simp only [nvPos, Equiv.apply_symm_apply] at h1 h2
    simp only [Sum.inr.injEq, Fin.mk.injEq] at h3
    exact Fin.ext (by omega)
  copy := nvCopy n
  pad_pos := fun d => by
    change (nvS n).padOf ((nvBlk n).symm (nvBlk n _)) _ = _
    rw [Equiv.symm_apply_apply]
    rfl

/-! ## The positions -/

section Positions

variable {B : Type*} [AddCommMonoid B] (β : ℕ → B)

/-- A set of two of two positions holds both, in order. -/
theorem posSet_two_apply (s : PosSet (2 ^ 1) 2) (a : Fin 2) :
    ((s.1.orderEmbOfFin s.2 a : Fin (2 ^ 1)) : ℕ) = a := by
  have hlt := (s.1.orderEmbOfFin s.2).strictMono (by decide : (0 : Fin 2) < 1)
  have h0 := (s.1.orderEmbOfFin s.2 0).isLt
  have h1 := (s.1.orderEmbOfFin s.2 1).isLt
  rw [Fin.lt_def] at hlt
  fin_cases a
  · change ((s.1.orderEmbOfFin s.2 0 : Fin (2 ^ 1)) : ℕ) = 0
    omega
  · change ((s.1.orderEmbOfFin s.2 1 : Fin (2 ^ 1)) : ℕ) = 1
    omega

/-- The field elements of the two positions of a level: `0` and `β 0`. -/
theorem posOf_two (s : PosSet (2 ^ 1) 2) : posOf β s = ![0, β 0] := by
  funext a
  change bitsPoint β (s.1.orderEmbOfFin s.2 a : Fin (2 ^ 1)) = _
  rw [posSet_two_apply]
  fin_cases a
  · simp [bitsPoint]
  · simp [bitsPoint]

end Positions

/-! ## The basis polynomials at the two positions -/

section Values

variable {B : Type*} [Field B] [CharP B 2] [Module (ZMod 2) B] (β : ℕ → B) {N : ℕ}

/-- At `0` every basis polynomial but the first vanishes. -/
theorem xVal_zero (i : ℕ) : xVal β i 0 = if i = 0 then 1 else 0 := by
  rw [xVal_eq]
  by_cases hi : i = 0
  · rw [hi, Xpoly_zero, ite_eq_left rfl, Polynomial.eval_one]
  · rw [ite_eq_right hi]
    exact eval_Xpoly_of_mem β (c := 0) (Submodule.zero_mem _) (by rw [pow_zero]; omega)

/-- At `β 0` the first two basis polynomials are `1` and the others vanish. -/
theorem xVal_beta_zero (hβ : LinearIndependent (ZMod 2) fun i : Fin N => β i) (hN : 0 < N)
    (i : ℕ) : xVal β i (β 0) = if i ≤ 1 then 1 else 0 := by
  rw [xVal_eq]
  by_cases hi : i ≤ 1
  · rw [ite_eq_left hi]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [Xpoly_zero, Polynomial.eval_one]
    · rw [Xpoly_eq_prod_range β (k := 1) (by decide)]
      simp [eval_Shat_beta β hβ hN]
  · rw [ite_eq_right hi]
    refine eval_Xpoly_of_mem β (c := 1) (Submodule.subset_span ⟨⟨0, by decide⟩, rfl⟩) ?_
    rw [pow_one]
    omega

end Values

/-! ## The part of the test of level 1 that reads no coin -/

section CoinFree

variable {B : Type*} [Field B] [CharP B 2] [Module (ZMod 2) B] (β : ℕ → B) {N : ℕ} (n : ℕ)

omit [CharP B 2] [Module (ZMod 2) B] in
/-- A sum over the final index whose terms from index `2` on vanish is its first two terms:
cube blocks `0` and `1` are the indices `0` and `1`. -/
theorem sum_final_two (u : Final B (nvG n)) (c : ℕ → B) (hc : ∀ i, 2 ≤ i → c i = 0) :
    ∑ i, u i * c i = u (nvBlk n (.inl 0)) * c 0 + u (nvBlk n (.inl 1)) * c 1 := by
  rw [Fintype.sum_eq_add (nvBlk n (.inl 0)) (nvBlk n (.inl 1))
    (fun h => Nat.zero_ne_one (congrArg Fin.val h))]
  · rfl
  · intro i hi
    have h2 : 2 ≤ (i : ℕ) := by
      by_contra hlt
      obtain h | h : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
      · exact hi.1 (Fin.ext h)
      · exact hi.2 (Fin.ext h)
    rw [hc _ h2, mul_zero]

/-- The coordinate of cube block `j` of a final vector, as a functional of the tables on no
lane bit. -/
def cubeFn (j : Fin 8) : Dual B (Tab 0 (Final B (nvG n))) :=
  (LinearMap.proj (nvBlk n (.inl j)) : Final B (nvG n) →ₗ[B] B) ∘ₗ
    (tab0 (B := B) (M := Final B (nvG n))).toLinearMap

/-- The two functionals that the round of level 1 has without a coin: cube block `0`, and the
sum of cube blocks `0` and `1`. -/
def fixedFn : Fin 2 → Dual B (Tab 0 (Final B (nvG n))) :=
  ![cubeFn n 0, cubeFn n 0 + cubeFn n 1]

/-- The opened column of level 1 at position `a` is `fixedFn n a`. -/
theorem openColumn_columns₁ (hβ : LinearIndependent (ZMod 2) fun i : Fin N => β i) (hN : 0 < N)
    (a : Fin 2) (lam : Fin 0 → Fin 2) :
    openColumn (rows₁ β (nvG n) ![0, β 0] a) lam = fixedFn n a := by
  refine LinearMap.ext fun T => ?_
  have hlam : T lam = tab0 (B := B) T := congrArg T (Subsingleton.elim _ _)
  change ∑ i, T lam i * xVal β (2 ^ 0 * i) ((![0, β 0] : Fin 2 → B) a) = _
  rw [hlam]
  fin_cases a
  · change ∑ i, tab0 (B := B) T i * xVal β (2 ^ 0 * i) 0 = tab0 (B := B) T (nvBlk n (.inl 0))
    rw [sum_final_two n _ (fun i => xVal β (2 ^ 0 * i) 0)
      (fun i hi => by rw [xVal_zero, ite_eq_right (by omega)])]
    simp [xVal_zero]
  · change ∑ i, tab0 (B := B) T i * xVal β (2 ^ 0 * i) (β 0) =
      tab0 (B := B) T (nvBlk n (.inl 0)) + tab0 (B := B) T (nvBlk n (.inl 1))
    rw [sum_final_two n _ (fun i => xVal β (2 ^ 0 * i) (β 0))
      (fun i hi => by rw [xVal_beta_zero β hβ hN, ite_eq_right (by omega)])]
    simp [xVal_beta_zero β hβ hN]

/-- The upper functional of the opened position `a` of level 0 is `fixedFn n 0`, for both
positions. -/
theorem tailPt_fixedSingle (hβ : LinearIndependent (ZMod 2) fun i : Fin N => β i) (hN : 0 < N)
    (a : Fin 2) :
    evalPt (tailPt (shiftPoint β 0 (nvG n).lanes₁ (nvG n).finalWords
      ((![0, β 0] : Fin 2 → B) a))) = fixedFn n 0 := by
  refine LinearMap.ext fun T => ?_
  change ∑ i, tab0 (B := B) T i * xVal β (2 ^ (0 + 1) * i) ((![0, β 0] : Fin 2 → B) a) =
    tab0 (B := B) T (nvBlk n (.inl 0))
  fin_cases a
  · change ∑ i, tab0 (B := B) T i * xVal β (2 ^ (0 + 1) * i) 0 = _
    rw [sum_final_two n _ (fun i => xVal β (2 ^ (0 + 1) * i) 0)
      (fun i hi => by rw [xVal_zero, ite_eq_right (by omega)])]
    simp [xVal_zero]
  · change ∑ i, tab0 (B := B) T i * xVal β (2 ^ (0 + 1) * i) (β 0) = _
    rw [sum_final_two n _ (fun i => xVal β (2 ^ (0 + 1) * i) (β 0))
      (fun i hi => by rw [xVal_beta_zero β hβ hN, ite_eq_right (by omega)])]
    simp [xVal_beta_zero β hβ hN]

/-- The functionals without a coin of the round of level 1 are the two of `fixedFn`. -/
theorem fixedUppers_eq (hβ : LinearIndependent (ZMod 2) fun i : Fin N => β i) (hN : 0 < N) :
    fixedUppers (rows₁ β (nvG n) ![0, β 0]) (L := 0) (fixedSingles β (nvG n) ![0, β 0]) =
      Set.range (fixedFn (B := B) n) := by
  ext ψ
  constructor
  · rintro (⟨⟨a, lam⟩, rfl⟩ | ⟨p, ⟨a, rfl⟩, rfl⟩)
    · exact ⟨a, (openColumn_columns₁ β n hβ hN a lam).symm⟩
    · exact ⟨0, (tailPt_fixedSingle β n hβ hN a).symm⟩
  · rintro ⟨a, rfl⟩
    exact Or.inl ⟨(a, default), openColumn_columns₁ β n hβ hN a default⟩

omit [CharP B 2] [Module (ZMod 2) B] in
/-- A family whose image under `D` is linearly independent stays so when it is indexed by its
range. -/
theorem linearIndependent_subtype_of_range {K V W ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] (D : V → W) (g : ι → V) {s : Set V}
    (hs : s = Set.range g) (h : LinearIndependent K fun i => D (g i)) :
    LinearIndependent K fun ψ : ↥s => D ψ := by
  subst hs
  have hg : Function.Injective g := fun i j e => h.injective (congrArg D e)
  exact (linearIndependent_equiv (Equiv.ofInjective g hg)
    (f := fun ψ : ↥(Set.range g) => D ψ)).mp h

/-- The tables dual to `fixedFn`: cube blocks `0` and `1` together, and cube block `1`. -/
def fixedVec : Fin 2 → Tab 0 (Final B (nvG n)) :=
  ![fun _ => Pi.single (nvBlk n (.inl 0)) 1 + Pi.single (nvBlk n (.inl 1)) 1,
    fun _ => Pi.single (nvBlk n (.inl 1)) 1]

omit [CharP B 2] [Module (ZMod 2) B] in
/-- The unit vector of a cube block is zero on the pad blocks. -/
theorem single_cube_mem (j : Fin 8) :
    (Pi.single (nvBlk n (.inl j)) 1 : Final B (nvG n)) ∈ lowFinal (nvS n) := by
  intro s
  exact Pi.single_eq_of_ne (fun e => by simpa using (nvBlk n).injective e) _

omit [CharP B 2] [Module (ZMod 2) B] in
/-- The tables `fixedVec` are cube tables. -/
theorem fixedVec_mem (j : Fin 2) :
    (fixedVec n j : Tab 0 (Final B (nvG n))) ∈ cube (lowFinal (nvS n)) 0 := by
  refine Submodule.mem_pi.mpr fun _ _ => ?_
  fin_cases j
  · exact add_mem (single_cube_mem n 0) (single_cube_mem n 1)
  · exact single_cube_mem n 1

omit [Module (ZMod 2) B] in
/-- The tables `fixedVec` are dual to the functionals `fixedFn`, in characteristic `2`. -/
theorem fixedFn_fixedVec (i j : Fin 2) :
    fixedFn (B := B) n i (fixedVec n j) = if i = j then 1 else 0 := by
  have h01 : nvBlk n (.inl 0) ≠ nvBlk n (.inl 1) := fun h =>
    Nat.zero_ne_one (congrArg Fin.val h)
  have h11 : (1 : B) + 1 = 0 := CharTwo.add_self_eq_zero 1
  fin_cases i <;> fin_cases j
  · change ((Pi.single (nvBlk n (.inl 0)) 1 + Pi.single (nvBlk n (.inl 1)) 1 :
      Final B (nvG n)) (nvBlk n (.inl 0))) = 1
    simp [h01]
  · change ((Pi.single (nvBlk n (.inl 1)) 1 : Final B (nvG n)) (nvBlk n (.inl 0))) = 0
    simp [h01]
  · change ((Pi.single (nvBlk n (.inl 0)) 1 + Pi.single (nvBlk n (.inl 1)) 1 :
        Final B (nvG n)) (nvBlk n (.inl 0))) +
      ((Pi.single (nvBlk n (.inl 0)) 1 + Pi.single (nvBlk n (.inl 1)) 1 :
        Final B (nvG n)) (nvBlk n (.inl 1))) = 0
    simp [h01, h01.symm, h11]
  · change ((Pi.single (nvBlk n (.inl 1)) 1 : Final B (nvG n)) (nvBlk n (.inl 0))) +
      ((Pi.single (nvBlk n (.inl 1)) 1 : Final B (nvG n)) (nvBlk n (.inl 1))) = 1
    simp [h01]

/-- `CoinFree` at one round, from a family `f` of functionals that are the fixed upper
functionals and have a dual family `u` of tables in the cube. `nv_coinFree` uses it: stated for
any `M`, it keeps the instances of the tables of the miniature out of the unification. -/
theorem coinFree_one_of_eval {K M ι κ : Type*} [Field K] [AddCommGroup M] [Module K M]
    [DecidableEq κ] (N : Submodule K M) (ρ : ι → Dual K M) (S : Set (Point K M 1))
    (f : κ → Dual K (Tab 0 M)) (u : κ → Tab 0 M) (hu : ∀ j, u j ∈ cube N 0)
    (h : ∀ i j, f i (u j) = if i = j then 1 else 0) (hS : fixedUppers ρ S = Set.range f)
    (hcarry : CoinFree N ρ (carryFixed S)) : CoinFree N ρ S :=
  ⟨linearIndependent_subtype_of_range (K := K)
    (fun ψ : Dual K (Tab 0 M) => ψ.domRestrict (cube N 0)) f hS
    (Level0.linearIndependent_domRestrict_of_eval (cube N 0) f u hu h), hcarry⟩

/-- The part of the test of level 1 that reads no coin holds at the miniature, at the two
positions of each level. The opened columns of level 1 are `fixedFn n 0` and `fixedFn n 1`, and
both opened positions of level 0 have the upper functional `fixedFn n 0`; the two are
independent on the cube blocks `0` and `1`. -/
theorem nv_coinFree (hβ : LinearIndependent (ZMod 2) fun i : Fin N => β i) (hN : 0 < N) :
    CoinFree (lowFinal (nvS n)) (rows₁ β (nvG n) ![0, β 0])
      (fixedSingles β (nvG n) ![0, β 0]) := by
  exact coinFree_one_of_eval _ _ _ (fixedFn n) (fixedVec n) (fixedVec_mem n) (fixedFn_fixedVec n)
    (fixedUppers_eq β n hβ hN) trivial

end CoinFree

/-! ## The check fails rarely on the coins of the model law -/

section Bound

attribute [local instance] zmodModule128

/-- The two binding points of the miniature: the words `2` and `4`, which are `X` and `X ^ 2`.
They are constants. -/
def nvZ : Fin 2 → F128 := ![beta128 1, beta128 2]

/-- The two binding points are different. -/
theorem nvZ_ne : nvZ 0 ≠ nvZ 1 := by decide

/-- The product of the two binding points is not `1`. -/
theorem nvZ_mul_ne : nvZ 0 * nvZ 1 ≠ 1 := by decide +kernel

/-- The eighth power of a binding point is neither `0` nor `beta128 0`, the field elements of
the two positions of level 0. -/
theorem nvZ_pow : ∀ i : Fin 2, nvZ i ^ 2 ^ 3 ≠ 0 ∧ nvZ i ^ 2 ^ 3 ≠ beta128 0 := by
  decide +kernel

/-- The binding points are distinct. -/
theorem nvZ_injective : Function.Injective nvZ := by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd h nvZ_ne
  · exact absurd h.symm nvZ_ne
  · rfl

/-- No point at which a binding point reads the lanes is the field element of a position. -/
theorem nvZ_pow_ne_bitsPoint (i : Fin 2) (j : ℕ) (hj : j < 2 ^ 1) :
    nvZ i ^ 2 ^ 3 ≠ bitsPoint beta128 j := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · simpa [bitsPoint] using (nvZ_pow i).1
  · simpa [bitsPoint] using (nvZ_pow i).2

/-- Two queries fit two positions. -/
theorem nv_queries_le : (2 : ℕ) ≤ 2 ^ 1 := by decide

/-- A count of at most `2 ^ 126` values of a field coin has probability at most `1 / 4`. -/
theorem mul_inv_card_le_quarter (c : ℕ) (hc : c ≤ 2 ^ 126) :
    (c : ℝ≥0∞) * (Fintype.card F128 : ℝ≥0∞)⁻¹ ≤ 1 / 4 := by
  rw [mul_inv_card_F128]
  refine ENNReal.div_le_of_le_mul ?_
  have h : (1 / 4 : ℝ≥0∞) * 2 ^ 128 = ((2 ^ 126 : ℕ) : ℝ≥0∞) := by
    rw [show (2 : ℝ≥0∞) ^ 128 = 4 * 2 ^ 126 by norm_num, ← mul_assoc, one_div,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    norm_num
  rw [h]
  exact Nat.cast_le.mpr hc

/-- The final vectors of the miniature have at most `2 ^ 66` words. -/
theorem nv_finalWords_le {n : ℕ} (hn : n ≤ 2 ^ 64) : (nvG n).finalWords ≤ 2 ^ 66 := by
  change 8 + (nvHome n + (0 + n)) ≤ 2 ^ 66
  unfold nvHome
  omega

/-- `H0` tests `20` coins at the miniature: `4` fold challenges and `16` batching scalars. -/
theorem nv_h0Count (n : ℕ) : h0Count (nvG n) = 20 := by
  simp [h0Count, Fin.sum_univ_three, nvDeep₀, nvDeep₁]

/-- `13` of the `20` coins of `H0` at the miniature are not tested by `H0'`. -/
theorem nv_h0ExtraCount (n : ℕ) : h0ExtraCount (nvG n) = 13 := by
  simp [h0ExtraCount, Fin.sum_univ_three, nvDeep₀, nvDeep₁]

/-- **Under the model law of the coins the check of the miniature fails with probability at
most `1 / 4`**, for every weight vector and at most `2 ^ 64` block-pad blocks. The check is
the pruned check with the reject of a zero among the `20` coins of `H0`. The bound for the
pruned check is proved for the check without pruning `goodCheck`; the pruned check passes
whenever that one does (`Prune.goodCheckPruned_of_goodCheck`). The `13` coins of `H0` outside
`H0'` add `13 / 2 ^ 128` (`Prune.goodCheckPruned_h0_fail_pins_prob_le`). -/
theorem nv_coinLawPins_fail_le (n : ℕ) (hn : n ≤ 2 ^ 64)
    (ℓ' : Dual F128 (Words F128 (nvG n))) :
    (coinLawPins (G := nvG n) beta128 (2 ^ 1) (2 ^ 1) nv_queries_le nv_queries_le
        nvZ).toOuterMeasure
        {raw | Prune.goodCheckPruned (nvS n) (novelCoins beta128 raw) ℓ' = false ∨
          ¬ H0 (novelCoins beta128 raw)} ≤
      1 / 4 := by
  refine (Prune.goodCheckPruned_h0_fail_pins_prob_le (G := nvG n) beta128 (2 ^ 1) (2 ^ 1)
    nv_queries_le nv_queries_le (nvS n) ℓ' nvZ).trans ?_
  have hpr := prob_mono (s := {raw | Prune.goodCheckPruned (nvS n) (novelCoins beta128 raw) ℓ' =
      false}) (t := {raw | goodCheck (nvS n) (novelCoins beta128 raw) ℓ' = false})
    (coinLawPins (G := nvG n) beta128 (2 ^ 1) (2 ^ 1) nv_queries_le nv_queries_le nvZ)
    fun raw (hraw : Prune.goodCheckPruned (nvS n) (novelCoins beta128 raw) ℓ' = false) =>
      (Bool.not_eq_true _).mp fun hne => by
        rw [Prune.goodCheckPruned_of_goodCheck _ _ ℓ' hne] at hraw
        exact absurd hraw (by simp)
  have hfw := nv_finalWords_le hn
  have h13 : 1 < (nvG n).lanes₀ := show 1 < 3 by decide
  have h23 : 2 < (nvG n).lanes₀ := show 2 < 3 by decide
  have hrank : ∀ s : PosSet (2 ^ 1) (nvG n).queries₀ × PosSet (2 ^ 1) (nvG n).queries₁,
      (uniform (FieldIdx (nvG n) → F128)).toOuterMeasure
        {f | rankCheck (nvS n) (novelCoins beta128
          (rawOf (withPins nvZ f) (posOf beta128 s.1) (posOf beta128 s.2))) ℓ' = false} ≤
        ((h2Count nvDeep₀ 0 * (2 ^ 3 * (2 ^ 1 * (nvG n).finalWords)) : ℕ) : ℝ≥0∞) *
            (Fintype.card F128 : ℝ≥0∞)⁻¹ +
          ((4 + goodCount (2 ^ (1 + 1) * (nvG n).finalWords) (2 ^ 1) 2 nvDeep₁ (1 + 1) : ℕ) :
            ℝ≥0∞) * (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
    intro s
    have hcf : CoinFree (lowFinal (nvS n)) (rows₁ beta128 (nvG n) (posOf beta128 s.2))
        (fixedSingles beta128 (nvG n) (posOf beta128 s.1)) := by
      rw [posOf_two beta128 s.1, posOf_two beta128 s.2]
      exact nv_coinFree beta128 n linearIndependent_beta128 (by decide)
    have hroomL : RoomL 2 (8 + nvHome n + 0) 2 nvDeep₁ (1 + 1) := by
      refine ⟨?_, trivial⟩
      change 2 * 2 ^ 0 + 2 + (1 + (1 + 1) + 2) ≤ 2 ^ 0 * (8 + nvHome n + 0)
      unfold nvHome
      omega
    have hk₂ : ((⟨1, h13⟩ : Fin (nvG n).lanes₀) : ℕ) + 2 = (nvG n).lanes₀ := rfl
    have hk₃ : ((⟨2, h23⟩ : Fin (nvG n).lanes₀) : ℕ) + 1 = (nvG n).lanes₀ := rfl
    have hfin : 2 ^ ((nvG n).lanes₁ + 1) * (nvG n).finalWords ≤ 2 ^ 128 := by
      change 2 ^ (1 + 1) * (nvG n).finalWords ≤ 2 ^ 128
      omega
    have hfin' : 2 ^ ((nvG n).lanes₀ + (nvG n).lanes₁) * (nvG n).finalWords ≤ 2 ^ 128 := by
      change 2 ^ (3 + 1) * (nvG n).finalWords ≤ 2 ^ 128
      omega
    have h₁ := level₁Check_fail_prob_le (G := nvG n) (n := 128) beta128
      linearIndependent_beta128 (by decide : (1 : ℕ) < 128) hfin (nvS n) ℓ' nvZ
      (posOf beta128 s.1) (posOf beta128 s.2) ⟨1, h13⟩ ⟨2, h23⟩ hk₂ hk₃
      (by decide : (1 : ℕ) ≠ 0) (_root_.id : Fin 2 → Fin 2) Function.injective_id hcf hroomL
    exact rankCheck_fail_posOf_pins_prob_le (G := nvG n) (n := 128) beta128 (nvS n)
      linearIndependent_beta128 (by decide : (3 : ℕ) ≤ 128) hfin' (nvS_cube_first n)
      (⟨by decide, by decide, by decide, trivial⟩ : Room 2 (2 ^ 1 * 8) nvDeep₀ 2 0)
      (by decide : 2 + 2 ≤ 2 ^ 1 * 8)
      (by decide : 2 ^ 1 ≤ 2 ^ 128) ℓ' nvZ nvZ_injective nvZ_pow_ne_bitsPoint s h₁
  have h := goodCheck_fail_pins_prob_le (G := nvG n) beta128 (2 ^ 1) (2 ^ 1) nv_queries_le
    nv_queries_le (nvS n) ℓ' 0 rfl (0 : Fin 2) (1 : Fin 2) (0 : Fin 1) nvZ nvZ_ne nvZ_mul_ne ∅
    fun s _ => hrank s
  rw [MeasureTheory.measure_empty, zero_add] at h
  refine (add_le_add (hpr.trans h) le_rfl).trans ?_
  have hs : scalarCount (nvG n) = 36 := by
    simp [scalarCount, deepCount, Fin.sum_univ_three, nvDeep₀]
  have hg : goodCount (2 ^ (1 + 1) * (nvG n).finalWords) (2 ^ 1) 2 nvDeep₁ (1 + 1) =
      12 + 5 * (4 * (nvG n).finalWords) := by
    simp [goodCount, nvDeep₁]
  have hh : h2Count nvDeep₀ 0 = 8 := by decide
  rw [← add_mul, ← add_mul, ← add_mul, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, hs, hg,
    hh, nv_h0ExtraCount]
  refine mul_inv_card_le_quarter _ ?_
  omega

end Bound

/-! ## Wide challenges at which the check passes, and at which it fails -/

section Exists

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt HC Hd : Type} {header : Stmt → HC → Hd}

/-- No group of the opening of the miniature has more than `5` squeezes, for loops of at most
`4` blocks. -/
theorem nv_groupWidth_le (n g : ℕ) : groupWidth (nvG n) 4 4 g ≤ 8 := by
  unfold groupWidth
  change (if g = 0 then 1 + 2 + deepAt nvDeep₀ 0
    else if g ≤ 3 then 2 + deepAt nvDeep₀ (g - 1) + deepAt nvDeep₀ g
    else if g = 3 + 1 then 1
    else if g = 3 + 2 then 4
    else if g = 3 + 3 then 1 + 1 + 2 + deepAt nvDeep₁ 0
    else if g ≤ 3 + 3 + 1 then 2 + deepAt nvDeep₁ (g - (3 + 4)) + deepAt nvDeep₁ (g - (3 + 3))
    else 4) ≤ 8
  have h₀ : ∀ j, deepAt nvDeep₀ j ≤ 2 := by
    intro j
    unfold deepAt
    split
    · rename_i hj
      have : ∀ i : Fin 3, nvDeep₀ i ≤ 2 := by decide
      exact this _
    · omega
  have h₁ : ∀ j, deepAt nvDeep₁ j ≤ 1 := by
    intro j
    unfold deepAt
    split
    · rename_i hj
      have : ∀ i : Fin 1, nvDeep₁ i ≤ 1 := by decide
      exact this _
    · omega
  have a := h₀ 0
  have b := h₀ (g - 1)
  have c := h₀ g
  have d := h₁ 0
  have e := h₁ (g - (3 + 4))
  have f := h₁ (g - (3 + 3))
  split_ifs <;> omega

/-- The loop of two of two positions with at most four blocks reaches its cap with probability
at most `1 / 8`. -/
theorem nv_loopLaw_none_le : loopLaw (α := Fin (2 ^ 1)) 2 4 none ≤ 1 / 8 := by
  refine (loopLaw_none_le_capBound 2 4 nv_queries_le).trans ?_
  refine (capBound_le_of_nat (e := 3) (by norm_num) (by decide)).trans (le_of_eq ?_)
  norm_num

variable (n : ℕ) (R : HeaderReading Stmt HC Hd header (nvG n)) (fq2 : Block → Fq2)

/-- `1 / 4 + (1 / 8 + 1 / 8) = 1 / 2` in the extended non-negative reals. -/
theorem quarter_add_eighths : (1 / 4 : ℝ≥0∞) + (1 / 8 + 1 / 8) = 1 / 2 := by
  have h8 : (8 : ℝ≥0∞)⁻¹ = 4⁻¹ * 2⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have h4 : (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  simp only [one_div]
  rw [h8, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one, h4, ← mul_add,
    ENNReal.inv_two_add_inv_two, mul_one]

/-- **The check of the miniature fails with probability at most `1 / 2` over uniform wide
challenges**, with the coins read by `rustDecoder` in loops of at most four blocks, for a
header reading whose binding points are `nvZ`. The check is the pruned check with the reject
of a zero among the `20` coins of `H0`. The bound is `1 / 4` for the model law
(`nv_coinLawPins_fail_le`) and `1 / 8` for the cap of each loop. -/
theorem nv_rust_goodCheckPruned_fail_le (hz : ∀ hd, R.z hd = nvZ) (hn : n ≤ 2 ^ 64) (p : Profile)
    (ℓ' : Dual F128 (Words F128 (nvG n))) (hd : Hd) :
    (uniform (Fin (nvG n).groups → Fin 8 → Block)).toOuterMeasure
        {oc | Prune.goodCheckPruned (nvS n) ((rustDecoder (Fp := Fp) R fq2 beta128 8 1 1 4 4
            nv_queries_le nv_queries_le p).frame.coins hd oc) ℓ' = false ∨
          ¬ H0 ((rustDecoder (Fp := Fp) R fq2 beta128 8 1 1 4 4 nv_queries_le nv_queries_le
            p).frame.coins hd oc)} ≤ 1 / 2 := by
  refine (rust_goodCheck_fail_le (Fp := Fp) R fq2 beta128 8 1 1 4 4 nv_queries_le
    nv_queries_le p (nvS n) ℓ' (nv_groupWidth_le n) (by decide) (by decide) hd).trans ?_
  rw [hz hd, ← quarter_add_eighths]
  exact add_le_add (nv_coinLawPins_fail_le n hn ℓ')
    (add_le_add nv_loopLaw_none_le nv_loopLaw_none_le)

/-- **There are wide challenges at which the check of the miniature passes**, for every header
and every weight vector: the pruned check passes and no coin of `H0` is zero. The coins are
`novelCoins` of field elements and positions that `rustDecoder` reads from blocks. The
challenges are not exhibited: they exist because the check fails with probability at most
`1 / 2` (`nv_rust_goodCheckPruned_fail_le`). -/
theorem exists_nv_goodCheckPruned_true (hz : ∀ hd, R.z hd = nvZ) (hn : n ≤ 2 ^ 64) (p : Profile)
    (ℓ' : Dual F128 (Words F128 (nvG n))) (hd : Hd) :
    ∃ oc : Fin (nvG n).groups → Fin 8 → Block,
      Prune.goodCheckPruned (nvS n) ((rustDecoder (Fp := Fp) R fq2 beta128 8 1 1 4 4
          nv_queries_le nv_queries_le p).frame.coins hd oc) ℓ' = true ∧
        H0 ((rustDecoder (Fp := Fp) R fq2 beta128 8 1 1 4 4 nv_queries_le nv_queries_le
          p).frame.coins hd oc) := by
  obtain ⟨oc, hoc⟩ := exists_notMem_of_prob_lt_one _ _
    ((nv_rust_goodCheckPruned_fail_le (Fp := Fp) n R fq2 hz hn p ℓ' hd).trans_lt
      (by rw [one_div]; exact ENNReal.one_half_lt_one))
  rw [Set.mem_ofPred_eq, not_or, Bool.not_eq_false, not_not] at hoc
  exact ⟨oc, hoc⟩

end Exists

end PQZcash.Hinoki.ZK.NovelCheckMini
