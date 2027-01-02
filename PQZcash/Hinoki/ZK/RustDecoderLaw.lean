module

public import PQZcash.Hinoki.ZK.RecoveryRomRust
public import PQZcash.Hinoki.ZK.GoodProbLevelRecovery

@[expose] public section

/-!
# The law of the coins that the decoder of the Rust reads

The completeness bounds of `GoodProbAssembled.lean` and `PruneComplete.lean` take a
hypothesis `hdec`: the coins that the frame of the decoder reads from uniform challenges are
`δ`-close on events to the model law `GoodProb.coinLawPins`. This file proves it for
`RustDecoder.rustDecoder`, with `δ` the probability that one of the two loops of the positions
reaches its cap. It is about completeness of the retry policy. It says nothing about hiding.

## Results

* `cellOf_inj`, `cellOf_slot_lt`: two field elements of the opening other than the binding
  points are read from two blocks, and the slot of a field element is below the number of
  squeezes of its group.
* `map_readTapes`: for uniform wide challenges, the field elements other than the binding points
  and the positions of the first `K₀` and `K₁` blocks of the two groups of positions are
  uniform and independent.
* `rustDecoder_coinLaw_eventClose`: `hdec` with
  `δ = loopLaw queries₀ K₀ none + loopLaw queries₁ K₁ none`, for `2 ^ h₁` and `2 ^ h₂`
  positions with `h₁, h₂ ≤ 64` and a wide challenge that holds every group.
* `recovery_rustDecoder_hdec`: at `Geometry.recovery`, the basis `beta128`, `2 ^ 17` and
  `2 ^ 16` positions and the caps `64`, `δ ≤ 2 ^ -280 + 2 ^ -380`.
* `rustDecoder_hzlaw`: the hypothesis `hzlaw` of the bounds, from the same statement about the
  blocks of the header: the header coins are a parameter.

The bounds on the public check for this decoder, with `hdec` proved and `δ` a number, are
`recovery_rust_check_fail_struct_prob_le` and `recovery_rust_check_fail_indep_prob_le` of
`RecoveryComplete.lean`.

Exact equality with the model law does not hold: with a cap the loop gives the first positions
with positive probability. Without a cap, as in the Rust, the distance is zero; the loop
without a cap is not modelled.
-/

namespace PQZcash.Hinoki.ZK

/-- **A uniform function, mapped at each place, is uniform** if the map sends the uniform law
to the uniform law. -/
theorem map_uniform_pi_map {ι X Y : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (φ : X → Y) (hφ : (PQZcash.Oracle.uniform X).map φ =
      PQZcash.Oracle.uniform Y) :
    (PQZcash.Oracle.uniform (ι → X)).map (fun t i => φ (t i)) =
      PQZcash.Oracle.uniform (ι → Y) := by
  let e := Fintype.equivFin ι
  have hfin : (PQZcash.Oracle.uniform (Fin (Fintype.card ι) → X)).map (fun t i => φ (t i)) =
      PQZcash.Oracle.uniform (Fin (Fintype.card ι) → Y) := by
    rw [← piLaw_uniform, Retry.piLaw_const_map φ _ (PQZcash.Oracle.uniform X), hφ, piLaw_uniform]
  have hfun : (fun (t : ι → X) i => φ (t i)) =
      (Equiv.arrowCongr e (Equiv.refl Y)).symm ∘ (fun t i => φ (t i)) ∘
        Equiv.arrowCongr e (Equiv.refl X) := by
    funext t i
    simp [Equiv.arrowCongr]
  rw [hfun, ← PMF.map_comp, ← PMF.map_comp, map_uniform_equiv, hfin, map_uniform_equiv]

namespace RustDecoder

open PQZcash.Oracle PQZcash.Fields LinearMap Module Fold Peel Level Disclosures LayoutS
  Schedule Checks Recovery CompactS NovelCoins GoodProb PositionsLoop BlockField
open scoped ENNReal

/-! ## The cells of the field elements -/

section Cells

variable {G : Geometry}

/-- At a round `j` of the level, `deepAt` is the number of DEEP points `d j` of that round. -/
theorem deepAt_val {L : ℕ} (d : Fin L → ℕ) (j : Fin L) : deepAt d (j : ℕ) = d j := by
  unfold deepAt
  rw [dite_eq_left j.isLt]

/-- In round `0`, DEEP point `m` sits at slot `first + m`, after the `gamma` of the batch. -/
theorem deepSlot_zero {L : ℕ} (d : Fin L → ℕ) (first m : ℕ) :
    deepSlot d first 0 m = first + m := by
  simp [deepSlot]

/-- In round `j + 1`, DEEP point `m` sits after the fold challenge and the `gamma` of round
`j`: at slot `2 + deepAt d j + m`. -/
theorem deepSlot_succ {L : ℕ} (d : Fin L → ℕ) (first j m : ℕ) :
    deepSlot d first (j + 1) m = 2 + deepAt d j + m := by
  simp [deepSlot]

/-- Whether a name is a binding point. The binding points are read from the header. -/
def isPin : FieldIdx G → Bool
  | .pinPoint _ => true
  | _ => false

/-- `isPin` holds on every binding point, so a hypothesis `isPin a = false` rules out the case
`a = .pinPoint i`. -/
theorem not_isPin_pinPoint (i : Fin G.pins) : ¬isPin (.pinPoint i : FieldIdx G) = false :=
  fun h => Bool.noConfusion h

variable (G) (K₀ K₁ : ℕ)

/-- Group `0` has the scale and the coefficients of the binding points and the DEEP points of
the first round of level 0. This and the lemmas below read each case of `groupWidth`; they feed
`cellOf_slot_lt` and the widths of the stages in `ShadowFreeRust`. -/
theorem groupWidth_zero : groupWidth G K₀ K₁ 0 = 1 + G.pins + deepAt G.deep₀ 0 := by
  unfold groupWidth
  rw [ite_eq_left rfl]

/-- Group `j + 1` of level 0 has the fold challenge, the `gamma` of round `j` and the DEEP
points of round `j + 1`. -/
theorem groupWidth_fold₀ {j : ℕ} (hj : j < G.lanes₀) :
    groupWidth G K₀ K₁ (j + 1) = 2 + deepAt G.deep₀ j + deepAt G.deep₀ (j + 1) := by
  unfold groupWidth
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]

/-- The group after the folds of level 0 has the `G.switchPins` binding points of the switch. -/
theorem groupWidth_switchPoints : groupWidth G K₀ K₁ (G.lanes₀ + 1) = G.switchPins := by
  unfold groupWidth
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

/-- The group of the positions of level 0 has the `K₀` squeezes of its loop. -/
theorem groupWidth_pos₀ : groupWidth G K₀ K₁ (G.lanes₀ + 2) = K₀ := by
  unfold groupWidth
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left rfl]

/-- The switch group has one scale, the coefficients of the switch binding points and of the
opened columns of level 0, and the DEEP points of the first round of level 1. -/
theorem groupWidth_switch :
    groupWidth G K₀ K₁ (G.lanes₀ + 3) =
      1 + G.switchPins + G.queries₀ + deepAt G.deep₁ 0 := by
  unfold groupWidth
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]

/-- Group `j` of the folds of level 1 has the fold challenge, the `gamma` of round `j` and the
DEEP points of round `j + 1`, as at level 0. -/
theorem groupWidth_fold₁ {j : ℕ} (hj : j < G.lanes₁) :
    groupWidth G K₀ K₁ (G.lanes₀ + 4 + j) =
      2 + deepAt G.deep₁ j + deepAt G.deep₁ (j + 1) := by
  have e₁ : G.lanes₀ + 4 + j - (G.lanes₀ + 4) = j := by omega
  have e₂ : G.lanes₀ + 4 + j - (G.lanes₀ + 3) = j + 1 := by omega
  unfold groupWidth
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), e₁, e₂]

/-- The last group, of the positions of level 1, has the `K₁` squeezes of its loop. -/
theorem groupWidth_pos₁ : groupWidth G K₀ K₁ (G.lanes₀ + G.lanes₁ + 4) = K₁ := by
  unfold groupWidth
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

variable {G}

/-- The group of a cell is a group of the opening. -/
theorem cellOf_group_lt (a : FieldIdx G) : (cellOf G a).1 < G.groups := by
  have hg : G.groups = G.lanes₀ + G.lanes₁ + 5 := rfl
  cases a <;> simp only [cellOf, hg] <;> omega

/-- No field element is read from a group of positions. -/
theorem cellOf_group_ne (a : FieldIdx G) (ha : isPin a = false) :
    (cellOf G a).1 ≠ G.lanes₀ + 2 ∧ (cellOf G a).1 ≠ G.lanes₀ + G.lanes₁ + 4 := by
  cases a <;> (simp only [cellOf]; omega)

/-- **The slot of a field element is below the number of squeezes of its group.** -/
theorem cellOf_slot_lt (a : FieldIdx G) (ha : isPin a = false) :
    (cellOf G a).2 < groupWidth G K₀ K₁ (cellOf G a).1 := by
  cases a with
  | pinPoint i => exact absurd ha (not_isPin_pinPoint _)
  | pinScale =>
    change 0 < groupWidth G K₀ K₁ 0
    rw [groupWidth_zero]
    omega
  | pinCoeff i =>
    change 1 + (i : ℕ) < groupWidth G K₀ K₁ 0
    rw [groupWidth_zero]
    omega
  | x₀ j =>
    change 0 < groupWidth G K₀ K₁ (j + 1)
    rw [groupWidth_fold₀ G K₀ K₁ j.isLt]
    omega
  | scale₀ j =>
    change 1 < groupWidth G K₀ K₁ (j + 1)
    rw [groupWidth_fold₀ G K₀ K₁ j.isLt]
    omega
  | deepPoint₀ j m =>
    change deepSlot G.deep₀ (1 + G.pins) j m < groupWidth G K₀ K₁ j
    have e := deepAt_val G.deep₀ j
    have hm := m.isLt
    have hj := j.isLt
    by_cases h0 : (j : ℕ) = 0
    · rw [h0] at e ⊢
      rw [deepSlot_zero, groupWidth_zero]
      omega
    · obtain ⟨i, hi⟩ : ∃ i, (j : ℕ) = i + 1 := ⟨j - 1, by omega⟩
      rw [hi] at e ⊢
      rw [deepSlot_succ, groupWidth_fold₀ G K₀ K₁ (by omega)]
      omega
  | coeff₀ j m =>
    change 2 + (m : ℕ) < groupWidth G K₀ K₁ (j + 1)
    have e := deepAt_val G.deep₀ j
    have hm := m.isLt
    rw [groupWidth_fold₀ G K₀ K₁ j.isLt]
    omega
  | switchScale =>
    change 0 < groupWidth G K₀ K₁ (G.lanes₀ + 3)
    rw [groupWidth_switch]
    omega
  | switchPoint i =>
    change (i : ℕ) < groupWidth G K₀ K₁ (G.lanes₀ + 1)
    rw [groupWidth_switchPoints]
    exact i.isLt
  | switchCoeff i =>
    change 1 + (i : ℕ) < groupWidth G K₀ K₁ (G.lanes₀ + 3)
    rw [groupWidth_switch]
    omega
  | columnCoeff a =>
    change 1 + G.switchPins + (a : ℕ) < groupWidth G K₀ K₁ (G.lanes₀ + 3)
    rw [groupWidth_switch]
    omega
  | x₁ j =>
    change 0 < groupWidth G K₀ K₁ (G.lanes₀ + 4 + j)
    rw [groupWidth_fold₁ G K₀ K₁ j.isLt]
    omega
  | scale₁ j =>
    change 1 < groupWidth G K₀ K₁ (G.lanes₀ + 4 + j)
    rw [groupWidth_fold₁ G K₀ K₁ j.isLt]
    omega
  | deepPoint₁ j m =>
    change deepSlot G.deep₁ (1 + G.switchPins + G.queries₀) j m <
      groupWidth G K₀ K₁ (G.lanes₀ + 3 + j)
    have e := deepAt_val G.deep₁ j
    have hm := m.isLt
    have hj := j.isLt
    by_cases h0 : (j : ℕ) = 0
    · rw [h0] at e ⊢
      rw [deepSlot_zero, Nat.add_zero, groupWidth_switch]
      omega
    · obtain ⟨i, hi⟩ : ∃ i, (j : ℕ) = i + 1 := ⟨j - 1, by omega⟩
      rw [hi] at e ⊢
      have hgrp : G.lanes₀ + 3 + (i + 1) = G.lanes₀ + 4 + i := by omega
      rw [deepSlot_succ, hgrp, groupWidth_fold₁ G K₀ K₁ (by omega)]
      omega
  | coeff₁ j m =>
    change 2 + (m : ℕ) < groupWidth G K₀ K₁ (G.lanes₀ + 4 + j)
    have e := deepAt_val G.deep₁ j
    have hm := m.isLt
    rw [groupWidth_fold₁ G K₀ K₁ j.isLt]
    omega

/-- **Two field elements other than the binding points have two cells.** -/
theorem cellOf_inj {a b : FieldIdx G} (ha : isPin a = false) (hb : isPin b = false)
    (h : cellOf G a = cellOf G b) : a = b := by
  -- A scalar of a DEEP point and a DEEP point of the next round are in one group.
  have hcd₀ : ∀ (j j' : Fin G.lanes₀) (m : Fin (G.deep₀ j)) (m' : Fin (G.deep₀ j')),
      cellOf G (.coeff₀ j m) = cellOf G (.deepPoint₀ j' m') → False := by
    intro j j' m m' h
    have hg : (j : ℕ) + 1 = j' := congrArg Prod.fst h
    have hs : 2 + (m : ℕ) = deepSlot G.deep₀ (1 + G.pins) j' m' := congrArg Prod.snd h
    have hm := m.isLt
    rw [← hg, deepSlot_succ, deepAt_val] at hs
    omega
  have hcd₁ : ∀ (j j' : Fin G.lanes₁) (m : Fin (G.deep₁ j)) (m' : Fin (G.deep₁ j')),
      cellOf G (.coeff₁ j m) = cellOf G (.deepPoint₁ j' m') → False := by
    intro j j' m m' h
    have hg : G.lanes₀ + 4 + (j : ℕ) = G.lanes₀ + 3 + j' := congrArg Prod.fst h
    have hs : 2 + (m : ℕ) = deepSlot G.deep₁ (1 + G.switchPins + G.queries₀) j' m' :=
      congrArg Prod.snd h
    have hm := m.isLt
    have e : (j' : ℕ) = j + 1 := by omega
    rw [e, deepSlot_succ, deepAt_val] at hs
    omega
  have hdd₀ : ∀ (j j' : Fin G.lanes₀) (m : Fin (G.deep₀ j)) (m' : Fin (G.deep₀ j')),
      cellOf G (.deepPoint₀ j m) = cellOf G (.deepPoint₀ j' m') →
        FieldIdx.deepPoint₀ j m = FieldIdx.deepPoint₀ j' m' := by
    intro j j' m m' h
    have hg : (j : ℕ) = j' := congrArg Prod.fst h
    obtain rfl : j = j' := Fin.ext hg
    have hs : deepSlot G.deep₀ (1 + G.pins) j m = deepSlot G.deep₀ (1 + G.pins) j m' :=
      congrArg Prod.snd h
    have hm : (m : ℕ) = m' := by
      unfold deepSlot at hs
      split_ifs at hs <;> omega
    exact congrArg _ (Fin.ext hm)
  have hdd₁ : ∀ (j j' : Fin G.lanes₁) (m : Fin (G.deep₁ j)) (m' : Fin (G.deep₁ j')),
      cellOf G (.deepPoint₁ j m) = cellOf G (.deepPoint₁ j' m') →
        FieldIdx.deepPoint₁ j m = FieldIdx.deepPoint₁ j' m' := by
    intro j j' m m' h
    have hg : G.lanes₀ + 3 + (j : ℕ) = G.lanes₀ + 3 + j' := congrArg Prod.fst h
    obtain rfl : j = j' := Fin.ext (by omega)
    have hs : deepSlot G.deep₁ (1 + G.switchPins + G.queries₀) j m =
        deepSlot G.deep₁ (1 + G.switchPins + G.queries₀) j m' := congrArg Prod.snd h
    have hm : (m : ℕ) = m' := by
      unfold deepSlot at hs
      split_ifs at hs <;> omega
    exact congrArg _ (Fin.ext hm)
  have hcc₀ : ∀ (j j' : Fin G.lanes₀) (m : Fin (G.deep₀ j)) (m' : Fin (G.deep₀ j')),
      cellOf G (.coeff₀ j m) = cellOf G (.coeff₀ j' m') →
        FieldIdx.coeff₀ j m = FieldIdx.coeff₀ j' m' := by
    intro j j' m m' h
    have hg : (j : ℕ) + 1 = j' + 1 := congrArg Prod.fst h
    obtain rfl : j = j' := Fin.ext (by omega)
    have hs : 2 + (m : ℕ) = 2 + m' := congrArg Prod.snd h
    exact congrArg _ (Fin.ext (by omega))
  have hcc₁ : ∀ (j j' : Fin G.lanes₁) (m : Fin (G.deep₁ j)) (m' : Fin (G.deep₁ j')),
      cellOf G (.coeff₁ j m) = cellOf G (.coeff₁ j' m') →
        FieldIdx.coeff₁ j m = FieldIdx.coeff₁ j' m' := by
    intro j j' m m' h
    have hg : G.lanes₀ + 4 + (j : ℕ) = G.lanes₀ + 4 + j' := congrArg Prod.fst h
    obtain rfl : j = j' := Fin.ext (by omega)
    have hs : 2 + (m : ℕ) = 2 + m' := congrArg Prod.snd h
    exact congrArg _ (Fin.ext (by omega))
  cases a <;> cases b <;>
    first
      | exact absurd ha (not_isPin_pinPoint _)
      | exact absurd hb (not_isPin_pinPoint _)
      | rfl
      | exact (hcd₀ _ _ _ _ h).elim
      | exact (hcd₀ _ _ _ _ h.symm).elim
      | exact (hcd₁ _ _ _ _ h).elim
      | exact (hcd₁ _ _ _ _ h.symm).elim
      | exact hdd₀ _ _ _ _ h
      | exact hdd₁ _ _ _ _ h
      | exact hcc₀ _ _ _ _ h
      | exact hcc₁ _ _ _ _ h
      | (exfalso
         have hg := congrArg Prod.fst h
         have hs := congrArg Prod.snd h
         dsimp only [cellOf] at hg hs
         omega)
      | (exfalso
         have hg := congrArg Prod.fst h
         have hs := congrArg Prod.snd h
         dsimp only [cellOf, deepSlot] at hg hs
         split_ifs at hs <;> omega)
      | (have hg := congrArg Prod.fst h
         have hs := congrArg Prod.snd h
         dsimp only [cellOf] at hg hs
         exact congrArg _ (Fin.ext (by omega)))

end Cells

/-! ## The tapes of the opening are uniform -/

section Tapes

variable {G : Geometry} {k : ℕ} [NeZero k]

/-- The names of the field elements of the opening other than the binding points. -/
abbrev NonPin (G : Geometry) : Type := {a : FieldIdx G // isPin a = false}

/-- Field elements for every name, from field elements for the names other than the binding
points. The binding points get `0`; `withPins` replaces them. -/
def extendPins (g : NonPin G → F128) (a : FieldIdx G) : F128 :=
  if h : isPin a = false then g ⟨a, h⟩ else 0

omit [NeZero k] in
/-- The field coins with given binding points read the other names only. -/
theorem withPins_congr (z : Fin G.pins → F128) {f f' : FieldIdx G → F128}
    (h : ∀ a, isPin a = false → f a = f' a) : withPins z f = withPins z f' := by
  funext a
  cases a <;> first
    | rfl
    | exact h _ rfl

omit [NeZero k] in
/-- Restricting the field coins to the names other than the binding points and extending them
again loses nothing once `withPins` sets the binding points. Used for
`map_withPins_uniform`. -/
theorem withPins_extendPins (z : Fin G.pins → F128) (f : FieldIdx G → F128) :
    withPins z (extendPins fun a => f a.1) = withPins z f :=
  withPins_congr z fun a ha => by
    unfold extendPins
    rw [dite_eq_left ha]

omit [NeZero k] in
/-- The model law of the field coins with given binding points, from uniform field elements
for the other names. -/
theorem map_withPins_uniform (z : Fin G.pins → F128) :
    (uniform (FieldIdx G → F128)).map (withPins z) =
      (uniform (NonPin G → F128)).map fun g => withPins z (extendPins g) := by
  rw [← map_uniform_comp_injective (X := F128) (Subtype.val : NonPin G → FieldIdx G)
    Subtype.val_injective, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun f => (withPins_extendPins z f).symm)

variable (G k) (K₀ K₁ : ℕ)

/-- The cell of each coordinate of the tapes: the squeezes of the two loops and the field
elements other than the binding points. -/
def tapeCell : (Fin K₀ ⊕ Fin K₁) ⊕ NonPin G → Fin G.groups × Fin k
  | .inl (.inl i) =>
    (⟨G.lanes₀ + 2, by change _ < G.lanes₀ + G.lanes₁ + 5; omega⟩, Fin.ofNat k i)
  | .inl (.inr i) =>
    (⟨G.lanes₀ + G.lanes₁ + 4, by change _ < G.lanes₀ + G.lanes₁ + 5; omega⟩, Fin.ofNat k i)
  | .inr a => (⟨(cellOf G a.1).1, cellOf_group_lt a.1⟩, Fin.ofNat k (cellOf G a.1).2)

variable {G k K₀ K₁}

/-- **The coordinates of the tapes are read from distinct blocks**, when a wide challenge
holds every group. -/
theorem tapeCell_injective (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) :
    Function.Injective (tapeCell G k K₀ K₁) := by
  have hK₀ : K₀ ≤ k := by
    have h := hk (G.lanes₀ + 2)
    rwa [groupWidth_pos₀] at h
  have hK₁ : K₁ ≤ k := by
    have h := hk (G.lanes₀ + G.lanes₁ + 4)
    rwa [groupWidth_pos₁] at h
  have hslot : ∀ a : NonPin G, (cellOf G a.1).2 < k := fun a =>
    lt_of_lt_of_le (cellOf_slot_lt K₀ K₁ a.1 a.2) (hk _)
  have hval : ∀ {i j : ℕ}, i < k → j < k → (Fin.ofNat k i : Fin k) = Fin.ofNat k j → i = j := by
    intro i j hi hj h
    have := congrArg Fin.val h
    rwa [val_ofNat_of_lt k hi, val_ofNat_of_lt k hj] at this
  rintro ((i | i) | a) ((j | j) | b) h
  · have h₂ := hval (lt_of_lt_of_le i.isLt hK₀) (lt_of_lt_of_le j.isLt hK₀)
      (congrArg Prod.snd h)
    exact congrArg _ (congrArg _ (Fin.ext h₂))
  · have h₁ : G.lanes₀ + 2 = G.lanes₀ + G.lanes₁ + 4 := congrArg (fun x => (x.1 : ℕ)) h
    omega
  · have h₁ : G.lanes₀ + 2 = (cellOf G b.1).1 := congrArg (fun x => (x.1 : ℕ)) h
    exact absurd h₁.symm (cellOf_group_ne b.1 b.2).1
  · have h₁ : G.lanes₀ + G.lanes₁ + 4 = G.lanes₀ + 2 := congrArg (fun x => (x.1 : ℕ)) h
    omega
  · have h₂ := hval (lt_of_lt_of_le i.isLt hK₁) (lt_of_lt_of_le j.isLt hK₁)
      (congrArg Prod.snd h)
    exact congrArg _ (congrArg _ (Fin.ext h₂))
  · have h₁ : G.lanes₀ + G.lanes₁ + 4 = (cellOf G b.1).1 := congrArg (fun x => (x.1 : ℕ)) h
    exact absurd h₁.symm (cellOf_group_ne b.1 b.2).2
  · have h₁ : (cellOf G a.1).1 = G.lanes₀ + 2 := congrArg (fun x => (x.1 : ℕ)) h
    exact absurd h₁ (cellOf_group_ne a.1 a.2).1
  · have h₁ : (cellOf G a.1).1 = G.lanes₀ + G.lanes₁ + 4 := congrArg (fun x => (x.1 : ℕ)) h
    exact absurd h₁ (cellOf_group_ne a.1 a.2).2
  · have h₁ : (cellOf G a.1).1 = (cellOf G b.1).1 := congrArg (fun x => (x.1 : ℕ)) h
    have h₂ := hval (hslot a) (hslot b) (congrArg Prod.snd h)
    exact congrArg _ (Subtype.ext (cellOf_inj a.2 b.2 (Prod.ext h₁ h₂)))

variable (h₁ h₂ : ℕ) (K₀ K₁)

/-- What the decoder reads of the wide challenges of the opening, before the loops: the
positions of the first `K₀` and `K₁` blocks of the two groups of positions, and the field
elements of the names other than the binding points. -/
def readTapes (oc : Fin G.groups → Fin k → Block) :
    ((Fin K₀ → Fin (2 ^ h₁)) × (Fin K₁ → Fin (2 ^ h₂))) × (NonPin G → F128) :=
  ((fun i => posOfBlock h₁ (blk (grpAt oc (G.lanes₀ + 2)) i),
    fun i => posOfBlock h₂ (blk (grpAt oc (G.lanes₀ + G.lanes₁ + 4)) i)),
    fun a => fieldsOf oc a.1)

variable {K₀ K₁ h₁ h₂}

/-- **For uniform wide challenges, the positions of the squeezes of the two loops and the
field elements other than the binding points are uniform and independent.** Conditions: a wide
challenge holds every group (`hk`), and a level has at most `2 ^ 64` positions. -/
theorem map_readTapes (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) (hh₁ : h₁ ≤ 64) (hh₂ : h₂ ≤ 64) :
    (uniform (Fin G.groups → Fin k → Block)).map (readTapes K₀ K₁ h₁ h₂) =
      uniform (((Fin K₀ → Fin (2 ^ h₁)) × (Fin K₁ → Fin (2 ^ h₂))) × (NonPin G → F128)) := by
  have hlt₀ : G.lanes₀ + 2 < G.groups := by
    change _ < G.lanes₀ + G.lanes₁ + 5
    omega
  have hlt₁ : G.lanes₀ + G.lanes₁ + 4 < G.groups := by
    change _ < G.lanes₀ + G.lanes₁ + 5
    omega
  let U : (Fin G.groups → Fin k → Block) ≃ (Fin G.groups × Fin k → Block) :=
    (Equiv.curry _ _ _).symm
  let S : ((Fin K₀ ⊕ Fin K₁) ⊕ NonPin G → Block) ≃
      ((Fin K₀ → Block) × (Fin K₁ → Block)) × (NonPin G → Block) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow _ _ _) (Equiv.refl _))
  let A₀ : (Fin K₀ → Block) → Fin K₀ → Fin (2 ^ h₁) := fun t i => posOfBlock h₁ (t i)
  let A₁ : (Fin K₁ → Block) → Fin K₁ → Fin (2 ^ h₂) := fun t i => posOfBlock h₂ (t i)
  let A₂ : (NonPin G → Block) → NonPin G → F128 := fun t a => f128OfBlock (t a)
  have hA₀ : (uniform (Fin K₀ → Block)).map A₀ = uniform (Fin K₀ → Fin (2 ^ h₁)) :=
    map_uniform_pi_map _ (map_posOfBlock hh₁)
  have hA₁ : (uniform (Fin K₁ → Block)).map A₁ = uniform (Fin K₁ → Fin (2 ^ h₂)) :=
    map_uniform_pi_map _ (map_posOfBlock hh₂)
  have hA₂ : (uniform (NonPin G → Block)).map A₂ = uniform (NonPin G → F128) :=
    map_uniform_pi_map _ map_f128OfBlock
  have hfun : readTapes (G := G) (k := k) K₀ K₁ h₁ h₂ =
      (fun x : ((Fin K₀ → Block) × (Fin K₁ → Block)) × (NonPin G → Block) =>
        ((fun y : (Fin K₀ → Block) × (Fin K₁ → Block) => (A₀ y.1, A₁ y.2)) x.1, A₂ x.2)) ∘
        S ∘ (fun u => u ∘ tapeCell G k K₀ K₁) ∘ U := by
    funext oc
    refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) (funext fun a => ?_)
    · change posOfBlock h₁ (blk (grpAt oc (G.lanes₀ + 2)) i) = _
      rw [grpAt_of_lt oc hlt₀]
      rfl
    · change posOfBlock h₂ (blk (grpAt oc (G.lanes₀ + G.lanes₁ + 4)) i) = _
      rw [grpAt_of_lt oc hlt₁]
      rfl
    · change slotF (grpAt oc (cellOf G a.1).1) (cellOf G a.1).2 = _
      rw [grpAt_of_lt oc (cellOf_group_lt a.1)]
      rfl
  rw [hfun, ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, map_uniform_equiv,
    map_uniform_comp_injective _ (tapeCell_injective hk), map_uniform_equiv, ← prodLaw_uniform,
    ← prodLaw_uniform,
    prodLaw_map_prodMap _ _
      (fun y : (Fin K₀ → Block) × (Fin K₁ → Block) => (A₀ y.1, A₁ y.2)) A₂,
    prodLaw_map_prodMap _ _ A₀ A₁, hA₀, hA₁, hA₂, prodLaw_uniform, prodLaw_uniform]

end Tapes

/-! ## `hdec` -/

section Hdec

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt HC Hd : Type} {header : Stmt → HC → Hd} {G : Geometry}
  (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2) (β : ℕ → F128) (k : ℕ)
  [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁) (hq₁ : G.queries₁ ≤ 2 ^ h₂)

/-- **The coins that the decoder of the Rust reads from uniform wide challenges are close to
the model law of the coins**: the hypothesis `hdec` of the completeness bounds. The distance is
`loopLaw queries₀ K₀ none + loopLaw queries₁ K₁ none`, the probability that one of the two
loops of the positions does not stop within its cap. The field coins are exact, by
`BlockField.map_f128OfBlock`. Conditions: a wide challenge holds every group, and a level has
at most `2 ^ 64` positions. This is about completeness; it is not a statement of hiding. -/
theorem rustDecoder_coinLaw_eventClose (p : Profile) (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k)
    (hh₁ : h₁ ≤ 64) (hh₂ : h₂ ≤ 64) (hd : Hd) :
    EventClose
      ((uniform (Fin G.groups → Fin k → Block)).map
        ((rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p).frame.coins hd))
      ((coinLawPins β (2 ^ h₁) (2 ^ h₂) hq₀ hq₁ (R.z hd)).map (novelCoins β))
      (loopLaw (α := Fin (2 ^ h₁)) G.queries₀ K₀ none +
        loopLaw (α := Fin (2 ^ h₂)) G.queries₁ K₁ none) := by
  -- The coins, from the sets of positions and the field elements other than the pins.
  let Φ : (PosSet (2 ^ h₁) G.queries₀ × PosSet (2 ^ h₂) G.queries₁) × (NonPin G → F128) →
      Coins F128 G := fun x =>
    novelCoins β (rawOf (withPins (R.z hd) (extendPins x.2)) (posOf β x.1.1) (posOf β x.1.2))
  -- The two loops.
  let L₀ : (Fin K₀ → Fin (2 ^ h₁)) → PosSet (2 ^ h₁) G.queries₀ := fun b =>
    loopSetOr (firstSet hq₀) (List.ofFn b)
  let L₁ : (Fin K₁ → Fin (2 ^ h₂)) → PosSet (2 ^ h₂) G.queries₁ := fun b =>
    loopSetOr (firstSet hq₁) (List.ofFn b)
  have hfun : (rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p).frame.coins hd =
      Φ ∘ (fun x : ((Fin K₀ → Fin (2 ^ h₁)) × (Fin K₁ → Fin (2 ^ h₂))) × (NonPin G → F128) =>
        ((fun y : (Fin K₀ → Fin (2 ^ h₁)) × (Fin K₁ → Fin (2 ^ h₂)) => (L₀ y.1, L₁ y.2)) x.1,
          id x.2)) ∘ readTapes K₀ K₁ h₁ h₂ := by
    funext oc
    rw [rustFrame_coins]
    change _ = novelCoins β (rawOf (withPins (R.z hd) (extendPins fun a => fieldsOf oc a.1))
      _ _)
    rw [withPins_extendPins]
    rfl
  have hmodel : (coinLawPins β (2 ^ h₁) (2 ^ h₂) hq₀ hq₁ (R.z hd)).map (novelCoins β) =
      (prodLaw (prodLaw (posLaw (2 ^ h₁) G.queries₀ hq₀) (posLaw (2 ^ h₂) G.queries₁ hq₁))
        (uniform (NonPin G → F128))).map Φ := by
    have h₁' : (fun x : (PosSet (2 ^ h₁) G.queries₀ × PosSet (2 ^ h₂) G.queries₁) ×
        (FieldIdx G → F128) =>
          novelCoins β (rawOf (withPins (R.z hd) x.2) (posOf β x.1.1) (posOf β x.1.2))) =
        (fun y : (PosSet (2 ^ h₁) G.queries₀ × PosSet (2 ^ h₂) G.queries₁) ×
          (FieldIdx G → F128) => novelCoins β (rawOf y.2 (posOf β y.1.1) (posOf β y.1.2))) ∘
          fun x => (id x.1, withPins (R.z hd) x.2) := rfl
    have h₂' : Φ = (fun y : (PosSet (2 ^ h₁) G.queries₀ × PosSet (2 ^ h₂) G.queries₁) ×
          (FieldIdx G → F128) => novelCoins β (rawOf y.2 (posOf β y.1.1) (posOf β y.1.2))) ∘
        fun x => (id x.1, (fun g => withPins (R.z hd) (extendPins g)) x.2) := rfl
    rw [coinLawPins, PMF.map_comp, patternLaw]
    change PMF.map (fun x : (PosSet (2 ^ h₁) G.queries₀ × PosSet (2 ^ h₂) G.queries₁) ×
      (FieldIdx G → F128) =>
        novelCoins β (rawOf (withPins (R.z hd) x.2) (posOf β x.1.1) (posOf β x.1.2))) _ = _
    rw [h₁', h₂', ← PMF.map_comp, ← PMF.map_comp,
      prodLaw_map_prodMap _ _ id (withPins (R.z hd)),
      prodLaw_map_prodMap _ _ id (fun g : NonPin G → F128 => withPins (R.z hd) (extendPins g)),
      map_withPins_uniform]
  have hreal : (uniform (Fin G.groups → Fin k → Block)).map
      ((rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p).frame.coins hd) =
      (prodLaw (prodLaw ((uniform (Fin K₀ → Fin (2 ^ h₁))).map L₀)
        ((uniform (Fin K₁ → Fin (2 ^ h₂))).map L₁)) (uniform (NonPin G → F128))).map Φ := by
    rw [hfun, ← PMF.map_comp, ← PMF.map_comp, map_readTapes hk hh₁ hh₂, ← prodLaw_uniform,
      ← prodLaw_uniform,
      prodLaw_map_prodMap _ _
        (fun y : (Fin K₀ → Fin (2 ^ h₁)) × (Fin K₁ → Fin (2 ^ h₂)) => (L₀ y.1, L₁ y.2)) id,
      prodLaw_map_prodMap _ _ L₀ L₁, PMF.map_id]
  rw [hreal, hmodel]
  have hclose := (Retry.eventClose_prodLaw
    (Retry.eventClose_prodLaw (loopSetOr_eventClose_posLaw (firstSet hq₀) K₀ hq₀)
      (loopSetOr_eventClose_posLaw (firstSet hq₁) K₁ hq₁))
    (EventClose.refl (uniform (NonPin G → F128)))).map Φ
  rwa [add_zero] at hclose

/-- Block `j` of a uniform wide challenge is a uniform block. -/
theorem map_uniform_blk (j : ℕ) :
    (uniform (Fin k → Block)).map (fun c => blk c j) = uniform Block := by
  have hfun : (fun c : Fin k → Block => blk c j) =
      Equiv.funUnique Unit Block ∘ fun u => u ∘ fun _ : Unit => Fin.ofNat k j := rfl
  rw [hfun, ← PMF.map_comp, map_uniform_comp_injective _ (fun _ _ _ => rfl),
    map_uniform_equiv]

/-- **The hypothesis `hzlaw` for the decoder, from the blocks of the header.** If the binding
points of the header of uniform blocks are uniform, they are uniform under the law of the
header coins of the decoder. The header coins are a parameter, so the statement about the
blocks is not proved here. -/
theorem rustDecoder_hzlaw (p : Profile) (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin G.pins → F128)) :
    (rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p).laws.header.map
        (fun hc => R.z (header x hc)) = uniform (Fin G.pins → F128) := by
  have hwide : (uniform (Fin R.nh → Fin k → Block)).map (fun f i => blk (f i) 0) =
      uniform (Fin R.nh → Block) := map_uniform_pi_map _ (map_uniform_blk k 0)
  change ((uniform (Fin R.nh → Fin k → Block)).map
    (fun f => R.decH fun i => blk (f i) 0)).map _ = _
  rw [PMF.map_comp, ← hz, ← hwide, PMF.map_comp]
  rfl

end Hdec

/-! ## Recovery, as numbers -/

section RecoveryNumbers

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (R : HeaderReading Stmt HC Hd header Geometry.recovery) (fq2 : Block → Fq2) (k : ℕ)
  [NeZero k]

/-- At Recovery the opened positions of level 0 are at most `2 ^ 17`, the number of positions
of the Rust decoder. -/
theorem recovery_queries₀_le : Geometry.recovery.queries₀ ≤ 2 ^ 17 := by decide

/-- At Recovery the opened positions of level 1 are at most `2 ^ 16`, the number of positions
of the Rust decoder. -/
theorem recovery_queries₁_le : Geometry.recovery.queries₁ ≤ 2 ^ 16 := by decide

/-- The decoder of the Rust at Recovery: the basis `beta128`, `2 ^ 17` and `2 ^ 16` positions,
and the caps `64` of the two loops. -/
abbrev recoveryRustDecoder (p : Profile) :
    Decoder p Fp Fq2 Stmt HC Hd header Geometry.recovery (Fin k → Block) :=
  rustDecoder (Fp := Fp) R fq2 Novel.beta128 k 17 16 64 64 recovery_queries₀_le
    recovery_queries₁_le p

omit [Fintype Fp] [Fintype Fq2] in
/-- **`hdec` at Recovery, with the distance a number.** For the decoder of the Rust with the
caps `64` and a wide challenge of at least `64` blocks, the coins of the opening are within
`2 ^ -280 + 2 ^ -380` of the model law on every event. -/
theorem recovery_rustDecoder_hdec (p : Profile) (hk : 64 ≤ k) (hd : Hd) :
    EventClose
      ((uniform (Fin Geometry.recovery.groups → Fin k → Block)).map
        ((recoveryRustDecoder (Fp := Fp) R fq2 k p).frame.coins hd))
      ((coinLawPins Novel.beta128 (2 ^ 17) (2 ^ 16) (by decide) (by decide) (R.z hd)).map
        (novelCoins Novel.beta128))
      (((2 : ℝ≥0∞) ^ 280)⁻¹ + ((2 : ℝ≥0∞) ^ 380)⁻¹) := by
  have hwide : ∀ g, groupWidth Geometry.recovery 64 64 g ≤ k := fun g =>
    ((recovery_squeezes 0).2.2.2 g).trans hk
  exact (rustDecoder_coinLaw_eventClose (Fp := Fp) R fq2 Novel.beta128 k 17 16 64 64
    recovery_queries₀_le recovery_queries₁_le p hwide (by decide) (by decide) hd).mono
    (add_le_add
      ((loopLaw_none_le_capBound (P := 2 ^ 17) 37 64 (by decide)).trans capBound_recovery₀)
      ((loopLaw_none_le_capBound (P := 2 ^ 16) 28 64 (by decide)).trans capBound_recovery₁))

omit [Fintype Fp] [Fintype Fq2] in
/-- `hzlaw` at Recovery, from the blocks of the header. -/
theorem recovery_rustDecoder_hzlaw (p : Profile) (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.recovery.pins → F128)) :
    (recoveryRustDecoder (Fp := Fp) R fq2 k p).laws.header.map
        (fun hc => R.z (header x hc)) = uniform (Fin Geometry.recovery.pins → F128) :=
  rustDecoder_hzlaw R fq2 Novel.beta128 k 17 16 64 64 recovery_queries₀_le
    recovery_queries₁_le p x hz

end RecoveryNumbers

end RustDecoder

end PQZcash.Hinoki.ZK
