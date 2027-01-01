module

public import PQZcash.Hinoki.ZK.NovelCheckMini
public import PQZcash.Hinoki.ZK.RecoveryRomRust
public import PQZcash.Hinoki.ZK.RecoveryRomOpen
public import PQZcash.Hinoki.ZK.SimRun
public import PQZcash.Hinoki.ZK.RecoveryRom
public import PQZcash.Hinoki.ZK.Fp64Rows
public import PQZcash.Hinoki.ZK.ColumnSlices
public import PQZcash.Hinoki.ZK.RecoveryRomMini
public import PQZcash.Hinoki.ZK.GoodProbRom

@[expose] public section

/-!
# A miniature with the coins of the Rust on which a simulated attempt passes

This file has the miniature of `NovelCheckMini.lean` with the decoder `RustDecoder.rustDecoder`, and
proves two facts about its simulated side: one simulated interactive attempt keeps something with
positive probability, and the simulator function returns a view on some randomness. Neither is about
the hashed real game. That the real game with proofs of work hands a proof to the observer, with a
value, is proved in `RealPassWork.lean`. The sizes are not those of Recovery.

## Results

* `Recovery.exists_simCoin_of_ones`, `Recovery.romFailProb_lt_one_of_ones`: a criterion for
  `romFailProb < 1`. The challenge `1` has to be possible for the codes `pallas 1` and `f128 1`, and
  the opening challenges on which the check passes may depend on the public state of the step list.
* `Recovery.exists_simAttempt_isSome_of_lt_one`: if `romFailProb < 1`, the function
  `Recovery.simAttempt` returns a view on some randomness.
* `rustDecoder_pallas_one`, `rustDecoder_f128_one`: the challenge `1` is possible for
  `rustDecoder`.
* `nvSolve_isSome`: the pin solve of the miniature succeeds on the pivots `nvPiv`, for two
  different binding points. The pivot matrix has the rows `(1, z i)`.
* `exists_nv_good_true`: the check `Decoder.good` of the miniature passes on some wide challenges.
* `nv_romFailProb_lt_one`, `exists_nv_sqSimView₃_isSome`: one simulated interactive attempt
  keeps something with positive probability, and the simulator function `sqSimView₃` of the
  endpoint returns a view on some randomness.

## The instance

* Step list and table model: those of `TablesMini.lean`, with `164` committed words.
* Opening: the geometry `nvG 11` and the placement `nvS 11` of `NovelCheckMini.lean`, with
  `8` cube blocks, one home block and `11` block-pad blocks, which hold `176` data words. The
  pivots `nvPiv` are two cube pads of cube block `0`.
* Decoder: `RustDecoder.rustDecoder` with the basis `Novel.beta128`, wide challenges of `8`
  blocks, `2 ^ 1` positions at each level and the caps `4` of the two loops. The header is
  `nvReading`: one header coin, a bit, and the constant binding points `nvZ`.
* Column code: `RustDecoder.rustCode`. Encodings: `nvSer`, the empty encoding.

## What is degenerate

Both positions of each level are opened. The binding points do not depend on the header. The
wide challenges on which the check passes are not exhibited: they exist because the check
fails with probability at most `1 / 2` (`nv_rust_goodCheckPruned_fail_le`). No value of the
probability that an attempt passes is proved in this file, and nothing is proved in it about
the probability that the hashed prover publishes a proof. `RealPassMini.lean` proves that one
simulated attempt keeps something with probability at least `(1 / 2) ^ 4`, and
`RealPassWork.lean` bounds the probability that the hashed prover with proofs of work publishes.
-/

namespace PQZcash.Hinoki.ZK

open scoped ENNReal

namespace Recovery

open PQZcash.Oracle PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS

/-! ## Steps that do not stop -/

section Rules

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Why Q : Type}

variable (ν : (c : CoinCode) → PMF ((sorts Fp Fq2).Coin c))
  (hp : (fun _ => 1) ∈ (ν (.pallas 1)).support) (hf : (fun _ => 1) ∈ (ν (.f128 1)).support)

include hp hf in
/-- **Every step of the Recovery proof has possible coins on which its rule does not stop**,
when the challenge `1` is possible for the two codes of the products with a sacrifice,
`pallas 1` and `f128 1`, and the layers of the product trees are not checked at one point
(`hpt`). No other rule of `Recovery.rule` then stops, on any coins. With the point the
challenge `1` is a node, on which the point stops, so this criterion does not apply. -/
theorem exists_simCoin_of_ones (p : Profile) (hpt : p.pointTrees = false) (l : Label) :
    ∃ t ∈ ((kind p l).simLaw ν).support,
      ∀ q : Q, (kind p l).Continues (rule (Fp := Fp) (Fq2 := Fq2) (Why := Why) p Q l) q t := by
  have hs : ∀ c, ∃ s, s ∈ (ν c).support := fun c => (ν c).support_nonempty
  cases l with
  | slack => exact Kind.exists_free ν _ _ _
  | headerWork =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_coins ν _ _ s hs fun _ => rfl
  | pallasLinear =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_mask ν _ _ _ _ s hs fun _ _ => rfl
  | pallasRound _ =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_mask ν _ _ _ _ s hs fun _ _ => rfl
  | terminalFactor _ _ =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_mask ν _ _ _ _ s hs fun _ _ => rfl
  | productOperands _ _ =>
    change ∃ t ∈ ((if p.batched then Kind.mask FieldCode.pallas 2 CoinCode.none
        else Kind.triple FieldCode.pallas (CoinCode.pallas 1) :
          Kind FieldCode CoinCode).simLaw ν).support,
      ∀ q : Q, (if p.batched then Kind.mask FieldCode.pallas 2 CoinCode.none
        else Kind.triple FieldCode.pallas (CoinCode.pallas 1) :
          Kind FieldCode CoinCode).Continues
            (productRule (Fp := Fp) (Fq2 := Fq2) (Why := Why) p.batched Q) q t
    cases p.batched
    · exact Kind.exists_triple ν _ _ _ (fun _ => 1) hp fun _ _ => one_ne_zero
    · obtain ⟨s, hs⟩ := hs _
      exact Kind.exists_mask ν _ _ _ _ s hs fun _ _ => rfl
  | projection =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_coins ν _ _ s hs fun _ => rfl
  | batchMix =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_coins ν _ _ s hs fun _ => rfl
  | batchRound _ =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_mask ν _ _ _ _ s hs fun _ _ => rfl
  | batchTerminal =>
    exact Kind.exists_triple ν _ _ _ (fun _ => 1) hp fun _ _ => one_ne_zero
  | pallasFinal =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_coins ν _ _ s hs fun _ => rfl
  | columns =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_xor ν _ _ _ _ s hs fun _ _ => rfl
  | fp64Round _ =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_mask ν _ _ _ _ s hs fun _ _ => rfl
  | context =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_coins ν _ _ s hs fun _ => rfl
  | folds =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_xor ν _ _ _ _ s hs fun _ _ => rfl
  | pallasQuotient =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_xor ν _ _ _ _ s hs fun _ _ => rfl
  | fingerprintQuotients =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_xor ν _ _ _ _ s hs fun _ _ => rfl
  | coordinateQuotients =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_xor ν _ _ _ _ s hs fun _ _ => rfl
  | gkrRound _ _ =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_mask ν _ _ _ _ s hs fun _ _ => rfl
  | gkrChildren _ =>
    exact Kind.exists_triple ν _ _ _ (fun _ => 1) hf fun _ _ => one_ne_zero
  | gkrJoin _ =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_coins ν _ _ s hs fun _ => rfl
  | gkrFinish =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_coins ν _ _ s hs fun _ => rfl
  | gateBatch =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_coins ν _ _ s hs fun _ => rfl
  | gateClaim =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_mask ν _ _ _ _ s hs fun _ _ => rfl
  | gateRound _ =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_mask ν _ _ _ _ s hs fun _ _ => rfl
  | gateChildren =>
    exact Kind.exists_triple ν _ _ _ (fun _ => 1) hf fun _ _ => one_ne_zero
  | gateEta =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_coins ν _ _ s hs fun _ => rfl
  | gateFinish =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_coins ν _ _ s hs fun _ => rfl
  | bindingSeed =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_coins ν _ _ s hs fun _ => rfl
  | batchBeta =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_coins ν _ _ s hs fun _ => rfl
  | openingRound _ =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_mask ν _ _ _ _ s hs fun _ _ => rfl
  | trace =>
    exact Kind.exists_trace ν _ _ _ _ _ _ (hs _).choose_spec (hs _).choose_spec fun _ _ =>
      ⟨_, rfl, fun _ => ⟨_, rfl⟩⟩
  | productPair _ _ =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_mask ν _ _ _ _ s hs fun _ _ => rfl
  | pallasPoint =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_coins ν _ _ s hs fun _ => rfl
  | pallasEvals =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_mask ν _ _ _ _ s hs fun _ _ => rfl
  | gkrKids _ =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_mask ν _ _ _ _ s hs fun _ _ => rfl
  | gkrPoint =>
    obtain ⟨s, hs⟩ := hs _
    refine Kind.exists_coins ν _ _ s hs fun _ => ?_
    change (if p.pointTrees then _ else none) = none
    simp only [hpt, Bool.false_eq_true, ↓reduceIte]
  | gkrEvals =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_mask ν _ _ _ _ s hs fun _ _ => rfl
  | gkrFinishPoint =>
    obtain ⟨s, hs⟩ := hs _
    exact Kind.exists_coins ν _ _ s hs fun _ => rfl

end Rules

/-! ## One simulated attempt keeps something -/

section Pass

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {C : Type} [Fintype C] [Inhabited C] {header : Stmt → HC → Hd}
  (E : Decoder p Fp Fq2 Stmt HC Hd header G C) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)

/-- **One simulated attempt keeps something with positive probability.** Let the challenge `1` be
possible for the codes `pallas 1` and `f128 1` (`hp`, `hf`). Let `f` be header challenges at whose
header the pin solve on the pivots `piv` succeeds (`hsolve`), and for every completed step list let
there be opening challenges on which the check `Decoder.good` passes (`hgood`). Then `romFailProb`
is less than `1`. The coins of the other codes are arbitrary, and the opening challenges may depend
on the public state. It gives no value for the probability. The layers of the product trees
are not checked at one point (`hpt`): see `exists_simCoin_of_ones`. -/
theorem romFailProb_lt_one_of_ones (x : Stmt) (hpt : p.pointTrees = false)
    (hp : (fun _ => 1) ∈ (E.laws.coin (.pallas 1)).support)
    (hf : (fun _ => 1) ∈ (E.laws.coin (.f128 1)).support) (f : Fin E.nh → C)
    (hsolve : (pivotSolve (E.frame.J (header x (E.decH f)) ∘ₗ LayoutS.P S) piv).isSome)
    (hgood : ∀ pub, ∃ oc : Fin G.groups → C, E.good (Why := Why) D (header x (E.decH f)) 0
      (header x (E.decH f), pub, oc) = true) :
    romFailProb E Why D piv x < 1 := by
  refine lt_of_le_of_ne (toOuterMeasure_apply_le_one _ _) fun h1 => ?_
  replace h1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).mp h1
  obtain ⟨t, ht, htc⟩ := exists_tapeContinues (replay (Why := Why) P header) E.laws
    (fun l => exists_simCoin_of_ones E.laws.coin hp hf p hpt l) (schedule p)
  obtain ⟨pub, hpub⟩ := simulate_isDone (replay (Why := Why) P header) (schedule p)
    (start (sorts Fp Fq2) (kind p) x (header x (E.decH f)) 0) t htc
  obtain ⟨oc, hoc⟩ := hgood pub
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hsolve
  have hmem : attemptSimRun (replay (Why := Why) P header) D E.frame piv
      (E.good (Why := Why) D) x (E.decH f, 0, (t, oc), 0) ∈
      ((attemptSimulator (replay (Why := Why) P header) E.laws D E.frame piv
        (uniform (Fin G.groups → C)) (E.good (Why := Why) D)).law x).support := by
    refine (PMF.mem_support_map_iff _ _ _).mpr ⟨(E.decH f, 0, (t, oc), 0), ?_, rfl⟩
    refine mem_support_prodLaw.mpr ⟨(PMF.mem_support_map_iff _ _ _).mpr
      ⟨f, mem_support_uniform f, rfl⟩, mem_support_prodLaw.mpr ⟨mem_support_uniform _,
        mem_support_prodLaw.mpr ⟨mem_support_prodLaw.mpr ⟨ht, mem_support_uniform _⟩,
          mem_support_uniform _⟩⟩⟩
  have hnone := h1 hmem
  change doneView (header x (E.decH f),
    (pivotSolve (E.frame.J (header x (E.decH f)) ∘ₗ LayoutS.P S) piv).map _) = none at hnone
  rw [hci, Option.map_some] at hnone
  unfold Interactive.simFinish at hnone
  change doneView (header x (E.decH f), some ((0 : Fin G.pins → F128),
    ((simulate (replay (Why := Why) P header) (schedule p)
      (start (sorts Fp Fq2) (kind p) x (header x (E.decH f)) 0) t).map
        fun pub => (header x (E.decH f), pub, oc)).map _)) = none at hnone
  rw [hpub] at hnone
  change doneView (header x (E.decH f), some ((0 : Fin G.pins → F128),
    Result.done ⟨(header x (E.decH f), pub, oc),
      if E.good (Why := Why) D (header x (E.decH f)) 0 (header x (E.decH f), pub, oc) = true
      then some _ else none⟩)) = none at hnone
  rw [ite_eq_left hoc] at hnone
  exact Option.some_ne_none _ hnone

variable (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
  (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)

variable [chk : PublicCheck S] in
/-- `romLayout_simLaw_none` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `romLayout_simLaw_none` is the case
`PublicCheck.pruned`. -/
theorem romLayout_simLaw_none_chk (x : Stmt) :
    ((romLayoutChk (Why := Why) E D M piv Sat).simLaw x).toOuterMeasure {none} =
      romFailProbChk E Why D piv x := by
  have h : (romLayoutChk (Why := Why) E D M piv Sat).simLaw x =
      (((attemptSimulator (replay (Why := Why) P header) E.laws D E.frame piv
          (uniform (Fin G.groups → C)) (E.goodChk (Why := Why) D)).law x).map doneView).bind
        (Rounds.resample ((romLayoutChk (Why := Why) E D M piv Sat).dec x)
          ((romLayoutChk (Why := Why) E D M piv Sat).coinsOf x)
          ((romLayoutChk (Why := Why) E D M piv Sat).lift x)) := rfl
  rw [h, Rounds.resample_none_prob, PMF.toOuterMeasure_map_apply]
  rfl

/-- The simulated law of the layout in rounds gives `none` with probability `romFailProb`, for every
prover model and relation. -/
theorem romLayout_simLaw_none (x : Stmt) :
    ((romLayout (Why := Why) E D M piv Sat).simLaw x).toOuterMeasure {none} =
      romFailProb E Why D piv x :=
  romLayout_simLaw_none_chk (chk := PublicCheck.pruned S) E Why D piv M Sat x

include M Sat in
/-- **The simulator of one attempt returns a view on some randomness, when `romFailProb` is
less than `1`.** The function `simAttempt`, which the simulated games evaluate, is not the
constant `none`. The model `M` and the relation `Sat` only name the layout in rounds whose
simulated law is the law of `simAttempt`; that law does not read them. -/
theorem exists_simAttempt_isSome_of_lt_one (x : Stmt) (h : romFailProb E Why D piv x < 1) :
    ∃ ρ, (simAttempt E Why D piv x ρ).isSome = true := by
  refine exists_simAttempt_isSome E D piv M Sat x fun hn => ?_
  have h1 := romLayout_simLaw_none E Why D piv M Sat x
  rw [hn, PMF.toOuterMeasure_apply_singleton, PMF.pure_apply_self] at h1
  exact h.ne h1.symm

end Pass

end Recovery

namespace NovelCheckMini

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields LinearMap Module Fold Peel
  Level Disclosures LayoutS Schedule Checks Recovery CompactS RustDecoder NovelCoins GoodProb
  GoodCheck Novel NovelRows PositionsLoop BlockField

/-! ## The challenge `1` is possible for the decoder of the Rust -/

/-- The block whose first byte is `1` and whose other bytes are `0`. -/
def unitBlock : Block := (Vector.replicate 32 0).set 0 1

/-- The field element of `unitBlock` is `1`. -/
theorem f128OfBlock_unitBlock : f128OfBlock unitBlock = 1 := by decide +kernel

/-- The block of zero bytes. -/
def nullBlock : Block := Vector.replicate 32 0

/-- The integer of the 32 bytes of `unitBlock` is `1`. -/
theorem leNat_unitBlock : leNat (firstBytes 32 le_rfl unitBlock) = 1 := by decide +kernel

/-- The integer of the 32 bytes of `nullBlock` is `0`. -/
theorem leNat_nullBlock : leNat (firstBytes 32 le_rfl nullBlock) = 0 := by decide +kernel

/-- The Pallas coin of the 64 bytes of `unitBlock` and `nullBlock` is `1`. -/
theorem pallasOfBlocks_unitBlock {Fp : Type} [Field Fp] :
    pallasOfBlocks (Fp := Fp) unitBlock nullBlock = 1 := by
  unfold pallasOfBlocks
  rw [leNat_unitBlock, leNat_nullBlock, Nat.mul_zero, Nat.add_zero, Nat.cast_one]

section Ones

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {header : Stmt → HC → Hd} {G : Geometry}
  (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2) (β : ℕ → F128) (k : ℕ)
  [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁) (hq₁ : G.queries₁ ≤ 2 ^ h₂)

/-- The Pallas challenge `1` is possible for `rustDecoder`: it is the coin of `unitBlock` as
the low 32 bytes and `nullBlock` as the high 32 bytes. -/
theorem rustDecoder_pallas_one (p : Profile) (n : ℕ) :
    (fun _ => 1) ∈ ((rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p).laws.coin
      (.pallas n)).support :=
  (PMF.mem_support_map_iff _ _ _).mpr
    ⟨fun j _ => if (j : ℕ) % 2 = 0 then unitBlock else nullBlock, mem_support_uniform _,
      funext fun i => by
        change pallasOfBlocks (if 2 * (i : ℕ) % 2 = 0 then unitBlock else nullBlock)
          (if (2 * (i : ℕ) + 1) % 2 = 0 then unitBlock else nullBlock) = 1
        rw [ite_eq_left (by omega), ite_eq_right (by omega)]
        exact pallasOfBlocks_unitBlock⟩

/-- The challenge `1` of `F128` is possible for `rustDecoder`: it is the coin of
`unitBlock`. -/
theorem rustDecoder_f128_one (p : Profile) (n : ℕ) :
    (fun _ => 1) ∈ ((rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p).laws.coin
      (.f128 n)).support :=
  (PMF.mem_support_map_iff _ _ _).mpr ⟨fun _ _ => unitBlock, mem_support_uniform _,
    funext fun _ => f128OfBlock_unitBlock⟩

end Ones

/-! ## The pivots and the pin solve -/

section Pivots

variable {B : Type*} [Field B] (β : ℕ → B) (n : ℕ)

/-- The pivots of the pin solve: the cube pads of cube block `0` in lane `0` of level 1 and in
the lanes `0` and `1` of level 0. -/
def nvPiv : Fin 2 → (nvS n).PadIdx :=
  ![.inl ((0 : Lane₀ (nvG n)), (0 : Lane₁ (nvG n)), (0 : Fin 8)),
    .inl ((Pi.single 0 1 : Lane₀ (nvG n)), (0 : Lane₁ (nvG n)), (0 : Fin 8))]

/-- A cube pad alone gives the word that is `1` at its lanes and its cube block and zero
elsewhere. -/
theorem P_single_cube [DecidableEq B] (l : Lane₀ (nvG n)) (l' : Lane₁ (nvG n)) (i : Fin 8) :
    P (nvS n) (Pi.single (.inl (l, l', i)) (1 : B)) =
      Pi.single l (Pi.single l' (Pi.single (nvBlk n (.inl i)) 1)) := by
  funext j j' b
  obtain ⟨s, rfl⟩ := (nvS n).blk.surjective b
  rw [P_apply_blk]
  have hR : (Pi.single l (Pi.single l' (Pi.single (nvBlk n (.inl i)) 1)) : Words B (nvG n)) j j'
      ((nvS n).blk s) = if j = l ∧ j' = l' ∧ s = .inl i then 1 else 0 := by
    change (Pi.single l (Pi.single l' (Pi.single (nvBlk n (.inl i)) 1)) : Words B (nvG n)) j j'
      (nvBlk n s) = _
    by_cases hj : j = l
    · by_cases hj' : j' = l'
      · subst hj hj'
        by_cases hs : s = .inl i
        · subst hs
          rw [Pi.single_eq_same, Pi.single_eq_same, ite_eq_left ⟨rfl, rfl, rfl⟩]
          exact Pi.single_eq_same _ _
        · have hne : nvBlk n s ≠ nvBlk n (.inl i) := fun e => hs ((nvBlk n).injective e)
          simp [hs, hne]
      · simp [hj, hj']
    · simp [hj]
  rw [hR]
  rcases s with i' | i' | i' | i'
  · change (Pi.single (Sum.inl (l, l', i)) (1 : B) : (nvS n).PadIdx → B) (.inl (j, j', i')) = _
    by_cases h : j = l ∧ j' = l' ∧
        (Sum.inl i' : Fin 8 ⊕ Fin (nvHome n) ⊕ Fin 0 ⊕ Fin n) = Sum.inl i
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
  · exact i'.elim0
  · simp [padFun]

variable {Hd OC : Type*}

/-- **The pivot matrix of the miniature** for a frame whose binding points are those of
`rustDecoder` at the points `z`: row `i` is `(1, z i)`. -/
theorem nv_pivotMatrix [DecidableEq B] (F : Frame B (nvG n) Hd OC) (hd : Hd) (z y : Fin 2 → B)
    (hdir : ∀ i b, F.pinDir hd i b = z i ^ 2 ^ (b : ℕ))
    (hmid : ∀ i, F.pinMid hd i = shiftPoint β 0 (nvG n).lanes₁ (nvG n).finalWords (y i))
    (i j : Fin 2) :
    pivotMatrix (F.J hd ∘ₗ P (nvS n)) (nvPiv n) i j = if j = 0 then 1 else z i := by
  have hval : ∀ lam : Lane₀ (nvG n), tens (F.pinDir hd i) (evalPt (F.pinMid hd i))
      (Pi.single lam (Pi.single 0 (Pi.single (nvBlk n (.inl 0)) 1)) : Words B (nvG n)) =
        ∏ k, if lam k = 0 then 1 else z i ^ 2 ^ (k : ℕ) := by
    intro lam
    rw [RecoveryRomMini.tens_single, hmid]
    change _ * tens (fun b : Fin 1 => shatVal β (0 + b) (y i))
      (typeVal β (0 + 1) (nvG n).finalWords (y i))
      (Pi.single 0 (Pi.single (nvBlk n (.inl 0)) 1) : Tab 1 (Final B (nvG n))) = _
    rw [RecoveryRomMini.tens_single]
    have ht : typeVal β (0 + 1) (nvG n).finalWords (y i)
        (Pi.single (nvBlk n (.inl 0)) 1) = 1 := by
      change ∑ a, (Pi.single (nvBlk n (.inl 0)) (1 : B) : Final B (nvG n)) a *
        xVal β (2 ^ (0 + 1) * a) (y i) = 1
      rw [Finset.sum_eq_single (nvBlk n (.inl 0)) (fun a _ ha => by
        rw [Pi.single_eq_of_ne ha, zero_mul]) (fun h => absurd (Finset.mem_univ _) h),
        Pi.single_eq_same, one_mul]
      rfl
    rw [ht]
    simp [hdir]
  rw [pivotMatrix, Matrix.of_apply, LinearMap.comp_apply]
  fin_cases j
  · change (F.J hd) (P (nvS n) (Pi.single (.inl ((0 : Lane₀ (nvG n)), (0 : Lane₁ (nvG n)),
      (0 : Fin 8))) 1)) i = 1
    rw [P_single_cube]
    change tens (F.pinDir hd i) (evalPt (F.pinMid hd i)) _ = 1
    rw [hval]
    simp
  · change (F.J hd) (P (nvS n) (Pi.single (.inl ((Pi.single 0 1 : Lane₀ (nvG n)),
      (0 : Lane₁ (nvG n)), (0 : Fin 8))) 1)) i = z i
    rw [P_single_cube]
    change tens (F.pinDir hd i) (evalPt (F.pinMid hd i)) _ = z i
    rw [hval]
    simp [Pi.single_apply]

/-- **The pin solve of the miniature succeeds** on the pivots `nvPiv`, for a frame whose
binding points are those of `rustDecoder` at two different points `z`: the pivot matrix has
determinant `z 1 - z 0`. -/
theorem nvSolve_isSome [DecidableEq B] (F : Frame B (nvG n) Hd OC) (hd : Hd) (z y : Fin 2 → B)
    (hdir : ∀ i b, F.pinDir hd i b = z i ^ 2 ^ (b : ℕ))
    (hmid : ∀ i, F.pinMid hd i = shiftPoint β 0 (nvG n).lanes₁ (nvG n).finalWords (y i))
    (hz : z 0 ≠ z 1) : (pivotSolve (F.J hd ∘ₗ P (nvS n)) (nvPiv n)).isSome := by
  rw [Option.isSome_iff_ne_none, Ne, pivotSolve_eq_none_iff, Matrix.det_fin_two,
    nv_pivotMatrix β n F hd z y hdir hmid, nv_pivotMatrix β n F hd z y hdir hmid,
    nv_pivotMatrix β n F hd z y hdir hmid, nv_pivotMatrix β n F hd z y hdir hmid]
  simp only [↓reduceIte, one_ne_zero, one_mul, mul_one]
  exact fun h => hz (sub_eq_zero.mp h).symm

end Pivots

/-! ## The pieces of the instance -/

/-- The header of the miniature: one header coin, the bit of one block, which is the header.
The binding points are the constants `nvZ`. -/
def nvReading (n : ℕ) : HeaderReading F128 Bool Bool RecoveryRomMini.romHeader (nvG n) where
  nh := 1
  decH f := RecoveryRomMini.bit (f 0)
  recH _ hd := hd
  recH_header _ _ := rfl
  z _ := nvZ

/-- Every header of the miniature is the header of some block. -/
theorem nvReading_hall (n : ℕ) (x : F128) (hd : Bool) :
    ∃ f : Fin (nvReading n).nh → Block,
      RecoveryRomMini.romHeader x ((nvReading n).decH f) = hd := by
  cases hd
  · exact ⟨fun _ => RecoveryRomMini.zeroBlock, RecoveryRomMini.bit_zeroBlock⟩
  · exact ⟨fun _ => RecoveryRomMini.oneBlock, RecoveryRomMini.bit_oneBlock⟩

/-- The committed vector of a profile as data of `nvS n`, when the `16 * n` words of the
block-pad blocks hold it: a committed word is the data word of its flat index. -/
def nvDataLayout (p : Profile) (W n : ℕ) (h : dataWords p W ≤ 16 * n) :
    LayoutS.DataLayout (nvS n) (DataIdx p W) :=
  (nvData n).comap (fun d => (flatIdx p W d).castLE h)
    fun _ _ e => (flatIdx p W).injective (Fin.castLE_injective _ e)

/-- The committed vector of `TablesMini.profile` with one witness word fits `11` block-pad
blocks: `164 ≤ 176`. -/
theorem nv_dataWords_le : dataWords TablesMini.profile 1 ≤ 16 * 11 := by decide

/-- The encoding of a message of the miniature: no byte. -/
def nvSer {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
    (_ : Interactive.RoundMsg (Fin (nvG 11).pins → F128) (Chunk (sorts Fp Fq2)) F128) :
    List UInt8 := []

/-- The pins of the miniature. -/
abbrev NvPins : Type := Fin (nvG 11).pins → F128

/-! ## The endpoint at the miniature, and a simulated attempt that passes -/

section Instance

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Why : Type}

variable (k : F128) (basis dual : Fin 128 → F128) (rho : F128)

local notation "𝒫" => (TablesMini.compiled (Fp := Fp) (Fq2 := Fq2) (Hd := Bool)
  (Pins := NvPins) k basis dual rho)

local notation "ℬ" => (TablesMini.base (Fp := Fp) (Fq2 := Fq2) (Hd := Bool)
  (Pins := NvPins))

local notation "ℰ" => (rustDecoder (Fp := Fp) (Fq2 := Fq2) (nvReading 11) (fun _ => 0)
  Novel.beta128 8 1 1 4 4 nv_queries_le nv_queries_le TablesMini.profile)

local notation "𝒟" => (nvDataLayout TablesMini.profile 1 11 nv_dataWords_le)

variable {Aux γ : Type}

omit [Fintype Fp] [Fintype Fq2] in
/-- **The check `Decoder.good` of the miniature passes on some wide challenges**, for every
header, every pins and every public state of the step list. -/
theorem exists_nv_good_true (hd : Bool) (h : Fin (nvG 11).pins → F128)
    (pub : Pub (sorts Fp Fq2) (kind TablesMini.profile) F128 Bool (Fin (nvG 11).pins → F128)) :
    ∃ oc : Fin (nvG 11).groups → Fin 8 → Block,
      Decoder.good (Why := Why) (P := 𝒫) ℰ 𝒟 hd h (hd, pub, oc) = true := by
  obtain ⟨oc, hoc⟩ := exists_nv_goodCheckPruned_true (Fp := Fp) 11 (nvReading 11)
    (fun _ => (0 : Fq2)) (fun _ => rfl) (by decide) TablesMini.profile
    ((𝒟).extend ((replay (Why := Why) 𝒫 RecoveryRomMini.romHeader).query pub)) hd
  refine ⟨oc, ?_⟩
  rw [Decoder.good_eq_checkOf]
  exact hoc

/-- **One simulated attempt of the miniature keeps something with positive probability.** The
probability `romFailProb` that it keeps nothing is less than `1`, for every statement. No
value of the probability is proved. -/
theorem nv_romFailProb_lt_one (x : F128) :
    romFailProb (P := 𝒫) ℰ Why 𝒟 (nvPiv 11) x < 1 :=
  romFailProb_lt_one_of_ones (P := 𝒫) ℰ Why 𝒟 (nvPiv 11) x rfl
    (rustDecoder_pallas_one _ _ _ _ _ _ _ _ _ _ _ 1) (rustDecoder_f128_one _ _ _ _ _ _ _ _ _ _ _ 1)
    (fun _ _ => RecoveryRomMini.oneBlock)
    (nvSolve_isSome Novel.beta128 11 _ _ nvZ (fun i => nvZ i ^ 2 ^ (nvG 11).lanes₀)
      (fun _ _ => rfl) (fun _ => rfl) nvZ_ne)
    fun pub => exists_nv_good_true k basis dual rho _ 0 pub

/-- **The simulator of one attempt of the miniature returns a view on some randomness.** The
function `sqSimView₃`, which the simulated game of the endpoint evaluates on each attempt, is
not the constant `none`. -/
theorem exists_nv_sqSimView₃_isSome (x : F128) :
    ∃ ρ, (sqSimView₃ (P := 𝒫) ℰ Why 𝒟 (nvPiv 11) nvSer nvSer
      (stage₁ (nvG 11) 4 4 ((nvReading 11).nh + (ℰ).np)) (stage₂ (nvG 11) 4)
      (stage₃ (nvG 11) 4 4)
      (wideSlices (P := 𝒫) ℰ Why 𝒟
        (rustCode_reads (nvReading 11) (fun _ => (0 : Fq2)) Novel.beta128 8 1 1 4 4
          nv_queries_le nv_queries_le TablesMini.profile))
      (stop₂ (nvG 11) 1) (stop₃ (nvG 11) 4 4 1) x ρ).isSome = true := by
  obtain ⟨ρ, hρ⟩ := exists_simAttempt_isSome_of_lt_one (P := 𝒫) ℰ Why 𝒟 (nvPiv 11) ℬ
    (TablesMini.Sat k dual) x (nv_romFailProb_lt_one k basis dual rho x)
  refine ⟨ρ, ?_⟩
  unfold sqSimView₃ sqSimViewChk₃
  rw [Option.isSome_map, Option.isSome_map]
  exact hρ

end Instance

end NovelCheckMini

end PQZcash.Hinoki.ZK
