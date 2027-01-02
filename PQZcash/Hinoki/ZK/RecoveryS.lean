module

public import PQZcash.Hinoki.ZK.CoversS

@[expose] public section

/-!
# The placement S at the Recovery geometry

The instance of `LayoutS.Placement` of notes/coverage.md, section 4.3, for the Recovery geometry:
`2^15` words with index `n = j + 16 j' + 128 B`, 8 cube blocks, 8 home blocks, 64 lane-pad blocks
and 176 block-pad blocks. The copied pad number `σ` has its home slot at `j = σ mod 15`,
`j' = (σ / 15) mod 8` and block `8 + σ / 120`, as in the note. The data are the words
`n ≥ start` for any `start ≥ 2048`.

## What is proved

* `recoveryData`: for `2048 ≤ start` the words from `start` on form a `DataLayout`: every data
  word sits in a lane-pad or a block-pad block.
-/

namespace PQZcash.Hinoki.ZK.LayoutS

open Module Disclosures

/-- The lanes of level 0 of the Recovery geometry, numbered by their bits, lowest first. -/
def lane16 : Lane₀ Geometry.recovery ≃ Fin 16 := finFunctionFinEquiv

/-- The lanes of level 1 of the Recovery geometry, numbered by their bits, lowest first. -/
def lane8 : Lane₁ Geometry.recovery ≃ Fin 8 := finFunctionFinEquiv

/-- The top lane of level 0, all bits set, is lane `15`. `recoveryHome_ne` uses it: a home slot sits
at lane `σ mod 15 < 15`, never at the top lane, which holds fresh pads. -/
theorem lane16_top : lane16 (top Geometry.recovery) = 15 := by decide

/-- The blocks of the Recovery placement: `0..7` cube, `8..15` home, `16..79` lane-pad,
`80..255` block-pad. -/
def recoveryBlk : Fin 8 ⊕ Fin 8 ⊕ Fin 64 ⊕ Fin 176 ≃ Fin Geometry.recovery.finalWords :=
  (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

/-- Lane-pad block `i` is block `16 + i`. Used by `recoveryS_pad_lane` and `GoodProbFinal.lean`. -/
theorem recoveryBlk_lane (i : Fin 64) : (recoveryBlk (.inr (.inr (.inl i))) : ℕ) = 16 + i := by
  change 8 + (8 + (i : ℕ)) = 16 + i
  omega

/-- Block-pad block `i` is block `80 + i`. Used by `recoveryS_pad_block`, and by the
bounds that locate the block-pad blocks (`CoinFreeBound.lean`, `GoodProbFinal.lean`,
`KeyOpeningRoom.lean`). -/
theorem recoveryBlk_block (i : Fin 176) : (recoveryBlk (.inr (.inr (.inr i))) : ℕ) = 80 + i := by
  change 8 + (8 + (64 + (i : ℕ))) = 80 + i
  omega

/-- The number `σ` of a copied pad: `j' + 8 (B - 16)` for the pad of lane `j'` of lane-pad block
`B`, and `512 + (B - 80)` for the pad of block-pad block `B`. -/
def padNum : (Lane₁ Geometry.recovery × Fin 64) ⊕ Fin 176 → ℕ
  | .inl n => lane8 n.1 + 8 * n.2
  | .inr i => 512 + i

/-- There are `688 = 8 · 64 + 176` copied pads, so every pad number is below `688`. This keeps the
home block `σ / 120` of `recoveryHome` below `8`. -/
theorem padNum_lt (σ : (Lane₁ Geometry.recovery × Fin 64) ⊕ Fin 176) : padNum σ < 688 := by
  rcases σ with ⟨j', i⟩ | i
  · have h1 := (lane8 j').isLt
    have h2 := i.isLt
    simp only [padNum]
    omega
  · have h2 := i.isLt
    simp only [padNum]
    omega

/-- Distinct copied pads get distinct numbers: lane-pad numbers are below `512` and block-pad
numbers start there. The step to `recoveryHome_injective`. -/
theorem padNum_injective : Function.Injective padNum := by
  rintro (⟨j', i⟩ | i) (⟨k', l⟩ | l) h <;> simp only [padNum] at h
  · have h1 := (lane8 j').isLt
    have h2 := (lane8 k').isLt
    have e1 : lane8 j' = lane8 k' := Fin.ext (by omega)
    have e2 : i = l := Fin.ext (by omega)
    rw [lane8.injective e1, e2]
  · have h1 := (lane8 j').isLt
    have h2 := i.isLt
    omega
  · have h1 := (lane8 k').isLt
    have h2 := l.isLt
    omega
  · have e : i = l := Fin.ext (by omega)
    rw [e]

/-- The home slot of the copied pad number `σ`: lane `σ mod 15`, lane `(σ / 15) mod 8`, home
block `σ / 120`. -/
def recoveryHome (σ : (Lane₁ Geometry.recovery × Fin 64) ⊕ Fin 176) :
    Lane₀ Geometry.recovery × Lane₁ Geometry.recovery × Fin 8 :=
  (lane16.symm ⟨padNum σ % 15, by omega⟩, lane8.symm ⟨padNum σ / 15 % 8, by omega⟩,
    ⟨padNum σ / 120, by have := padNum_lt σ; omega⟩)

/-- Distinct copied pads have distinct home slots, since `σ` is recovered from `σ mod 15`,
`(σ / 15) mod 8` and `σ / 120`. This is the field `home_injective` of `recoveryS`. -/
theorem recoveryHome_injective : Function.Injective recoveryHome := by
  intro σ τ h
  simp only [recoveryHome, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact padNum_injective (by omega)

/-- No home slot is at the top lane of level 0, which holds fresh pads. This is the field `home_ne`
of `recoveryS`. -/
theorem recoveryHome_ne (σ : (Lane₁ Geometry.recovery × Fin 64) ⊕ Fin 176) :
    (recoveryHome σ).1 ≠ top Geometry.recovery := by
  intro h
  have h1 := congrArg lane16 h
  rw [lane16_top] at h1
  simp only [recoveryHome, Equiv.apply_symm_apply, Fin.ext_iff] at h1
  change padNum σ % 15 = 15 at h1
  omega

/-- The placement S at the Recovery geometry. -/
def recoveryS : Placement Geometry.recovery where
  cubeBlocks := 8
  homeBlocks := 8
  laneBlocks := 64
  blockBlocks := 176
  blk := recoveryBlk
  home := recoveryHome
  home_injective := recoveryHome_injective
  home_ne := recoveryHome_ne

/-- Every word of the lane-pad block `16 + i` at lane `j'` of level 1 carries the copied pad
`(j', i)`. Used by `recoveryData` for the data words below block `80`. -/
theorem recoveryS_pad_lane (j : Lane₀ Geometry.recovery) (j' : Lane₁ Geometry.recovery)
    (b : Fin Geometry.recovery.finalWords) (i : Fin 64) (hb : (b : ℕ) = 16 + i) :
    recoveryS.pad (j, j', b) = some (.inl (j', i)) := by
  have h : b = recoveryS.blk (.inr (.inr (.inl i))) :=
    Fin.ext (hb.trans (recoveryBlk_lane i).symm)
  rw [h, Placement.pad_blk]
  rfl

/-- Every word of the block-pad block `80 + i` carries the copied pad `i` of its block. Used by
`recoveryData` for the data words from block `80` on. -/
theorem recoveryS_pad_block (j : Lane₀ Geometry.recovery) (j' : Lane₁ Geometry.recovery)
    (b : Fin Geometry.recovery.finalWords) (i : Fin 176) (hb : (b : ℕ) = 80 + i) :
    recoveryS.pad (j, j', b) = some (.inr i) := by
  have h : b = recoveryS.blk (.inr (.inr (.inr i))) :=
    Fin.ext (hb.trans (recoveryBlk_block i).symm)
  rw [h, Placement.pad_blk]
  rfl

/-- The position of the word with flat index `n = j + 16 j' + 128 B`. -/
def recoveryPos (n : ℕ) (hn : n < 32768) : Pos Geometry.recovery :=
  (lane16.symm ⟨n % 16, by omega⟩, lane8.symm ⟨n / 16 % 8, by omega⟩,
    (⟨n / 128, by omega⟩ : Fin 256))

/-- The copied pad at the word with flat index `n ≥ 2048`. -/
def recoveryCopy (n : ℕ) (hn : n < 32768) (h : 2048 ≤ n) : recoveryS.HPad :=
  if h80 : n / 128 < 80 then
    .inl (lane8.symm ⟨n / 16 % 8, by omega⟩, (⟨n / 128 - 16, by omega⟩ : Fin 64))
  else .inr (⟨n / 128 - 80, by omega⟩ : Fin 176)

/-- The data of the Recovery layout: the words with flat index `start` and above, for
`start ≥ 2048`. The Recovery key has `30231` data words, so `start = 2537`. -/
def recoveryData (start : ℕ) (hs : 2048 ≤ start) (hs' : start ≤ 32768) :
    DataLayout recoveryS (Fin (32768 - start)) where
  pos d := recoveryPos (start + d) (by omega)
  pos_injective := by
    intro d e h
    have h1 := congrArg (fun n : Pos Geometry.recovery => (lane16 n.1 : ℕ)) h
    have h2 := congrArg (fun n : Pos Geometry.recovery => (lane8 n.2.1 : ℕ)) h
    have h3 := congrArg (fun n : Pos Geometry.recovery => (n.2.2 : ℕ)) h
    simp only [recoveryPos, Equiv.apply_symm_apply] at h1 h2 h3
    exact Fin.ext (by omega)
  copy d := recoveryCopy (start + d) (by omega) (by omega)
  pad_pos d := by
    unfold recoveryCopy recoveryPos
    split_ifs with h80
    · refine recoveryS_pad_lane _ _ _ _ ?_
      change (start + d) / 128 = 16 + ((start + d) / 128 - 16)
      omega
    · refine recoveryS_pad_block _ _ _ _ ?_
      change (start + d) / 128 = 80 + ((start + d) / 128 - 80)
      omega

end PQZcash.Hinoki.ZK.LayoutS
