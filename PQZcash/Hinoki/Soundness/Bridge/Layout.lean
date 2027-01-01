module

public import PQZcash.Hinoki.Key

@[expose] public section

/-!
# The BitZ bridge: what the layout of a key has

The lemmas of the bridge need a few facts of the layout that a key fixes for the BitZ reduction
(`Key.bitz?`): the grid is one that key generation takes, so it has at most `2 ^ 25` rows, a
column of the bridge has the bits that the key derives for it, between 1 and 63, and every slot
splits into 13 limbs at most. `KeyLayout` collects them, and `keyLayout_of_bitz?` proves them of
the layout of any key that has one.
-/

namespace PQZcash.Hinoki.Bitz.Bridge

/-- What widening a grid keeps: the grid stays one that key generation takes, with the same
rows, and the layout has the bits of a column and the Pallas layout that it was given. -/
theorem of_widen {witnessBits columnBits : ℕ} {pallas : PallasLayout}
    {arithmeticBits : Option ℕ} {layout : BitzLayout} :
    ∀ {fuel : ℕ} {grid : Grid},
      BitzLayout.widen witnessBits pallas columnBits arithmeticBits fuel grid = some layout →
        grid.valid = true →
          layout.grid.valid = true ∧ layout.columnBits = columnBits ∧ layout.pallas = pallas
  | 0, _, h, _ => by simp [BitzLayout.widen] at h
  | fuel + 1, grid, h, hvalid => by
    rw [BitzLayout.widen] at h
    dsimp only at h
    split at h
    · rw [Option.some.injEq] at h
      rw [← h]
      exact ⟨hvalid, rfl, rfl⟩
    · split at h
      · rename_i hwider
        exact of_widen h hwider
      · exact absurd h (by simp)

/-- **What the layout of a key has**, of what the lemmas of the bridge need. -/
structure KeyLayout (key : Key) (layout : BitzLayout) : Prop where
  /-- The grid is one that key generation takes: a row holds a word at least, and the grid has
  at most `2 ^ 25` bits. -/
  valid : layout.grid.valid = true
  /-- The grid has the number of bits of the key's. -/
  logBits_eq : layout.grid.logBits = key.logBits
  /-- A column of the bridge has the bits that the key derives for it. -/
  columnBits_eq : layout.columnBits = key.relation.columnBits
  /-- A column of the bridge has a bit at least. -/
  columnBits_pos : 0 < layout.columnBits
  /-- A column of the bridge has at most 63 bits. -/
  columnBits_le : layout.columnBits ≤ 63
  /-- The folds are over no more columns than the grid has. -/
  activeColumns_le : layout.activeColumns ≤ layout.grid.columns
  /-- The Pallas layout is the key's. -/
  pallas_eq : layout.pallas = key.relation.pallasLayout
  /-- Every slot splits into limbs. -/
  slotsSplit : key.relation.slotsSplit = true

/-- **The layout of a key has these**: `Key.bitz?` returns a layout only on a grid that key
generation takes, with the bits of a column that the key derives, and only if they are between
1 and 63 and every slot splits. -/
theorem keyLayout_of_bitz? {key : Key} {layout : BitzLayout} (h : key.bitz? = some layout) :
    KeyLayout key layout := by
  unfold Key.bitz? at h
  dsimp only at h
  split at h
  · rename_i hsplit
    obtain ⟨hbind, hbits⟩ := Option.filter_eq_some_iff.mp h
    obtain ⟨grid, hgrid, hnew⟩ := Option.bind_eq_some_iff.mp hbind
    unfold BitzLayout.new? at hnew
    obtain ⟨hwiden, hfilter⟩ := Option.filter_eq_some_iff.mp hnew
    have hvalid : grid.valid = true := by
      unfold Key.firstGrid? at hgrid
      dsimp only at hgrid
      split at hgrid
      · rename_i hfirst
        rw [Option.some.injEq] at hgrid
        rw [← hgrid]
        exact hfirst.2
      · exact absurd hgrid (by simp)
    obtain ⟨hlayout, hcolumn, hpallas⟩ := of_widen hwiden hvalid
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfilter hbits
    exact
      { valid := hlayout
        logBits_eq := hbits
        columnBits_eq := hcolumn
        columnBits_pos := hcolumn ▸ hfilter.1.1.1.2
        columnBits_le := hcolumn ▸ hfilter.1.1.2
        activeColumns_le := hfilter.1.1.1.1
        pallas_eq := hpallas
        slotsSplit := hsplit }
  · exact absurd h (by simp)

/-- The grid of a key's layout has at most 25 bits of a row address. -/
theorem KeyLayout.logRows_le {key : Key} {layout : BitzLayout} (h : KeyLayout key layout) :
    layout.grid.logRows ≤ 25 := by
  have hvalid := h.valid
  simp only [Grid.valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  unfold Grid.logBits at hvalid
  omega

/-- The grid of a key's layout has at most `2 ^ 25` rows. -/
theorem KeyLayout.rows_le {key : Key} {layout : BitzLayout} (h : KeyLayout key layout) :
    layout.grid.rows ≤ 2 ^ 25 :=
  Nat.pow_le_pow_right (by norm_num) h.logRows_le

/-- A slot of a key with a layout has at most 260 bits. -/
theorem KeyLayout.width_le {key : Key} {layout : BitzLayout} (h : KeyLayout key layout)
    {slot : Relation.Slot} (hslot : slot ∈ key.relation.slots) : slot.width ≤ 260 := by
  have hsplit := h.slotsSplit
  simp only [Relation.slotsSplit, Array.all_eq_true_iff_forall_mem, Bool.and_eq_true,
    decide_eq_true_eq] at hsplit
  exact (hsplit slot hslot).1

end PQZcash.Hinoki.Bitz.Bridge
