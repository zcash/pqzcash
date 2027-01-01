module

public import PQZcash.Hinoki.Soundness.Bridge.Masks

@[expose] public section

/-!
# The BitZ bridge: the equation of the Pallas bridge

`Bitz.pallasBridge` computes the terms and the target of an equation modulo the Pallas modulus,
in two loops (`PQZcash/Hinoki/Bitz/Claim.lean`). This file proves what the loops compute.

* Every coefficient and the target are residues: they are below the Pallas modulus
  (`coefficient_lt_of_mem_pallasBridge`, `target_pallasBridge_lt`). The bound on the residual of
  the bridge rests on this.
* In the Pallas base field, the sum of the set bits less the target is the 25 hidden columns,
  column `k` with the weight `2 ^ (20 k)`, less the value of the Pallas claim at the pads
  (`cast_pallasBridge`). So the equation of the bridge says that the hidden columns recompose
  the claim: `Recomposes`, by `recomposes_of_bridge`.

A hidden column is the integer that the pad of a column hides (`hiddenColumn`). The verifier has
only what the prover announced, which is that integer masked.
-/

namespace PQZcash.Hinoki.Bitz.Bridge

open Finset CompElliptic.Fields.Pasta

/-- The Pallas base field. -/
local notation "Fp" => PallasBaseField

/-! ## Residues of the Pallas modulus, in the field -/

/-- The order of the Pallas base field is positive. -/
theorem pallasModulus_pos : 0 < pallasModulus := by
  unfold pallasModulus
  norm_num

/-- A residue is its integer, in the field. -/
theorem cast_mod (a : ℕ) : ((a % pallasModulus : ℕ) : Fp) = a := ZMod.natCast_mod a PALLAS_BASE_CARD

/-- The modulus is zero in the field. -/
theorem cast_pallasModulus : ((pallasModulus : ℕ) : Fp) = 0 := ZMod.natCast_self PALLAS_BASE_CARD

/-- The residue of the modulus less `c` is `-c`, in the field. -/
theorem cast_sub_mod {c : ℕ} (h : c ≤ pallasModulus) :
    (((pallasModulus - c) % pallasModulus : ℕ) : Fp) = -(c : Fp) := by
  rw [cast_mod, Nat.cast_sub h, cast_pallasModulus, zero_sub]

/-! ## The loops, step by step -/

/-- A step of the loop over the bits of a column's pad: the state is the terms and the
coefficient of the next bit. -/
def columnStep (start masked : ℕ) (s : Array BitTerm × ℕ) (j : ℕ) : Array BitTerm × ℕ :=
  (s.1.push
      { bit := start + j
        coefficient :=
          if masked.testBit j then (pallasModulus - s.2) % pallasModulus else s.2 },
    s.2 * 2 % pallasModulus)

/-- **The state of the loop over the columns**: the terms, the target, the weight of the next
column, and its index. -/
structure ColumnsState where
  /-- The terms. -/
  terms : Array BitTerm
  /-- The target. -/
  target : ℕ
  /-- The weight of the next column. -/
  weight : ℕ
  /-- The index of the next column. -/
  index : ℕ

/-- A step of the loop over the columns: the state is the terms, the target, the weight of the
next column, and its index. -/
def columnsStep (layout : BitzLayout) (s : ColumnsState) (masked : ℕ) : ColumnsState :=
  { terms := (List.foldl (columnStep (layout.columnStart + 64 * s.index) masked)
      (s.terms, s.weight) (List.range' 0 layout.columnBits)).1,
    target := (s.target + pallasModulus - s.weight * (masked % pallasModulus) % pallasModulus)
      % pallasModulus,
    weight := s.weight * 2 ^ 20 % pallasModulus, index := s.index + 1 }

/-- A step of the loop over the bits of a Pallas pad. -/
def padStep (start : ℕ) (s : Array BitTerm × ℕ) (j : ℕ) : Array BitTerm × ℕ :=
  (s.1.push { bit := start + j, coefficient := s.2 }, s.2 * 2 % pallasModulus)

/-- A step of the loop over the Pallas pads: the state is the terms and the index of the next
pad. -/
def padsStep (layout : BitzLayout) (s : Array BitTerm × ℕ) (padWeight : ℕ) : Array BitTerm × ℕ :=
  if padWeight % pallasModulus ≠ 0 then
    ((List.foldl (padStep (layout.pallasStart + 256 * s.2))
        (s.1, (pallasModulus - padWeight % pallasModulus) % pallasModulus)
        (List.range' 0 256)).1, s.2 + 1)
  else (s.1, s.2 + 1)

/-- A loop whose two branches both go on is a loop that goes on with one of two states. -/
theorem ite_pure_yield {m : Type → Type} [Monad m] {β : Type} (c : Prop) [Decidable c]
    (a b : β) :
    (if c then (pure (ForInStep.yield a) : m (ForInStep β)) else pure (ForInStep.yield b))
      = pure (ForInStep.yield (if c then a else b)) := by
  split <;> rfl

/-- **The bridge, as two loops over lists**: over the announced columns, and then over the
weights of the Pallas pads. -/
theorem pallasBridge_eq_foldl (layout : BitzLayout) (x : Inputs) :
    pallasBridge layout x
      = { terms := (List.foldl (padsStep layout)
            ((List.foldl (columnsStep layout)
              { terms := #[], target := x.pallasTarget % pallasModulus, weight := 1, index := 0 }
              x.announcedColumns).terms, 0) x.pallasWeights).1
          target := (List.foldl (columnsStep layout)
            { terms := #[], target := x.pallasTarget % pallasModulus, weight := 1, index := 0 }
            x.announcedColumns).target } := by
  unfold pallasBridge
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, pure_bind,
    ite_pure_yield, Std.Legacy.Range.size, Id.run_pure, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  rw [List.foldl_hom (fun s : ColumnsState => (s.terms, s.target, s.weight, s.index))
    (g₁ := columnsStep layout) (init := ⟨_, _, _, _⟩)]
  · rfl
  · intro _ _
    rfl

/-! ## What the loops keep -/

/-- **The bits of a column's pad.** From terms of residues and a residue `c` for the first
coefficient, the loop leaves terms of residues, whose set bits sum, in the field, to what they
did before plus `c` times what the pad adds to the announced column. -/
theorem foldl_columnStep (bit : ℕ → Bool) (start masked n : ℕ) (terms : Array BitTerm) (c : ℕ)
    (hterms : ∀ term ∈ terms, term.coefficient < pallasModulus) (hc : c < pallasModulus) :
    let last := List.foldl (columnStep start masked) (terms, c) (List.range' 0 n)
    (∀ term ∈ last.1, term.coefficient < pallasModulus)
      ∧ ((setSum bit last.1.toList : ℕ) : Fp)
        = (setSum bit terms.toList : ℕ) + (c : Fp) * (correction bit start n masked : Fp) := by
  have hpos := pallasModulus_pos
  have h := foldl_range'_induction (columnStep start masked)
    (fun j s => s.2 < pallasModulus ∧ ((s.2 : ℕ) : Fp) = (c : Fp) * 2 ^ j
      ∧ (∀ term ∈ s.1, term.coefficient < pallasModulus)
      ∧ ((setSum bit s.1.toList : ℕ) : Fp)
        = (setSum bit terms.toList : ℕ) + (c : Fp) * (correction bit start j masked : Fp))
    (terms, c) n ⟨hc, by simp, hterms, by simp [correction]⟩ ?_
  · exact ⟨h.2.2.1, h.2.2.2⟩
  · rintro j - s ⟨hlt, hcast, hres, hsum⟩
    refine ⟨Nat.mod_lt _ hpos, ?_, ?_, ?_⟩
    · rw [columnStep, cast_mod, Nat.cast_mul, hcast, pow_succ]
      push_cast
      ring
    · intro term hterm
      rw [columnStep, Array.mem_push] at hterm
      rcases hterm with hterm | rfl
      · exact hres term hterm
      · dsimp only
        split
        · exact Nat.mod_lt _ hpos
        · exact hlt
    · rw [columnStep, setSum_push, Nat.cast_add, hsum, correction_succ]
      dsimp only
      cases bit (start + j) <;> cases masked.testBit j <;>
        simp [cast_sub_mod (Nat.le_of_lt hlt), hcast] <;> ring

/-- **The columns.** The loop leaves terms of residues and a target that is a residue. In the
field, the target is the first one less the announced columns, column `k` with the weight
`2 ^ (20 k)`, and the set bits sum to what the pads add to the columns, with the same weights. -/
theorem foldl_columnsStep (layout : BitzLayout) (bit : ℕ → Bool) (target : ℕ)
    (columns : List ℕ) :
    let last := List.foldl (columnsStep layout)
      { terms := #[], target := target % pallasModulus, weight := 1, index := 0 } columns
    (∀ term ∈ last.terms, term.coefficient < pallasModulus) ∧ last.target < pallasModulus
      ∧ ((last.target : ℕ) : Fp)
        = (target : Fp) - ∑ k ∈ range columns.length, (2 ^ 20 : Fp) ^ k * (columns.getD k 0 : Fp)
      ∧ ((setSum bit last.terms.toList : ℕ) : Fp)
        = ∑ k ∈ range columns.length, (2 ^ 20 : Fp) ^ k
          * (correction bit (layout.columnStart + 64 * k) layout.columnBits
            (columns.getD k 0) : Fp) := by
  have hpos := pallasModulus_pos
  have hone : 1 < pallasModulus := by
    unfold pallasModulus
    norm_num
  have h := foldl_index_induction (columnsStep layout)
    (fun k s => s.index = k ∧ s.weight < pallasModulus ∧ ((s.weight : ℕ) : Fp) = (2 ^ 20 : Fp) ^ k
      ∧ (∀ term ∈ s.terms, term.coefficient < pallasModulus) ∧ s.target < pallasModulus
      ∧ ((s.target : ℕ) : Fp)
        = (target : Fp) - ∑ i ∈ range k, (2 ^ 20 : Fp) ^ i * (columns.getD i 0 : Fp)
      ∧ ((setSum bit s.terms.toList : ℕ) : Fp)
        = ∑ i ∈ range k, (2 ^ 20 : Fp) ^ i
          * (correction bit (layout.columnStart + 64 * i) layout.columnBits
            (columns.getD i 0) : Fp))
    { terms := #[], target := target % pallasModulus, weight := 1, index := 0 } columns
    ⟨rfl, hone, by simp, by simp, Nat.mod_lt _ hpos, by simp [cast_mod], by simp⟩ ?_
  · exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  · rintro k masked hmasked s ⟨hindex, hlt, hweight, hres, htarget, hcast, hsum⟩
    have hget : columns.getD k 0 = masked := by
      rw [List.getD_eq_getElem?_getD, hmasked, Option.getD_some]
    obtain ⟨hres', hsum'⟩ := foldl_columnStep bit (layout.columnStart + 64 * s.index) masked
      layout.columnBits s.terms s.weight hres hlt
    refine ⟨by rw [columnsStep, hindex], Nat.mod_lt _ hpos, ?_, hres', Nat.mod_lt _ hpos, ?_, ?_⟩
    · rw [columnsStep, cast_mod, Nat.cast_mul, hweight, pow_succ]
      push_cast
      ring
    · have hle : s.weight * (masked % pallasModulus) % pallasModulus ≤ s.target + pallasModulus :=
        Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ hpos)) (Nat.le_add_left _ _)
      rw [columnsStep, cast_mod, Nat.cast_sub hle, Nat.cast_add, cast_pallasModulus, cast_mod,
        Nat.cast_mul, cast_mod, hcast, hweight, Finset.sum_range_succ, hget]
      ring
    · rw [columnsStep, hsum', hsum, hweight, hindex, Finset.sum_range_succ, hget]

/-- **The bits of a Pallas pad.** From terms of residues and a residue `c` for the first
coefficient, the loop leaves terms of residues, whose set bits sum, in the field, to what they
did before plus `c` times the pad. -/
theorem foldl_padStep (bit : ℕ → Bool) (start n : ℕ) (terms : Array BitTerm) (c : ℕ)
    (hterms : ∀ term ∈ terms, term.coefficient < pallasModulus) (hc : c < pallasModulus) :
    let last := List.foldl (padStep start) (terms, c) (List.range' 0 n)
    (∀ term ∈ last.1, term.coefficient < pallasModulus)
      ∧ ((setSum bit last.1.toList : ℕ) : Fp)
        = (setSum bit terms.toList : ℕ) + (c : Fp) * (integerAt bit start n : Fp) := by
  have hpos := pallasModulus_pos
  have h := foldl_range'_induction (padStep start)
    (fun j s => s.2 < pallasModulus ∧ ((s.2 : ℕ) : Fp) = (c : Fp) * 2 ^ j
      ∧ (∀ term ∈ s.1, term.coefficient < pallasModulus)
      ∧ ((setSum bit s.1.toList : ℕ) : Fp)
        = (setSum bit terms.toList : ℕ) + (c : Fp) * (integerAt bit start j : Fp))
    (terms, c) n ⟨hc, by simp, hterms, by simp [integerAt, ofBits]⟩ ?_
  · exact ⟨h.2.2.1, h.2.2.2⟩
  · rintro j - s ⟨hlt, hcast, hres, hsum⟩
    refine ⟨Nat.mod_lt _ hpos, ?_, ?_, ?_⟩
    · rw [padStep, cast_mod, Nat.cast_mul, hcast, pow_succ]
      push_cast
      ring
    · intro term hterm
      rw [padStep, Array.mem_push] at hterm
      rcases hterm with hterm | rfl
      · exact hres term hterm
      · exact hlt
    · rw [padStep, setSum_push, Nat.cast_add, hsum, integerAt_succ]
      dsimp only
      cases bit (start + j)
      · simp
      · simp only [↓reduceIte, hcast]
        push_cast
        ring

/-- **The Pallas pads.** From terms of residues, the loop leaves terms of residues, whose set
bits sum, in the field, to what they did before less the pads, each with its weight. A pad whose
weight is zero in the field has no terms, and counts for nothing in the sum. -/
theorem foldl_padsStep (layout : BitzLayout) (bit : ℕ → Bool) (terms : Array BitTerm)
    (weights : List ℕ) (hterms : ∀ term ∈ terms, term.coefficient < pallasModulus) :
    let last := List.foldl (padsStep layout) (terms, 0) weights
    (∀ term ∈ last.1, term.coefficient < pallasModulus)
      ∧ ((setSum bit last.1.toList : ℕ) : Fp)
        = (setSum bit terms.toList : ℕ) - ∑ i ∈ range weights.length,
          (weights.getD i 0 : Fp) * (integerAt bit (layout.pallasStart + 256 * i) 256 : Fp) := by
  have hpos := pallasModulus_pos
  have h := foldl_index_induction (padsStep layout)
    (fun k s => s.2 = k ∧ (∀ term ∈ s.1, term.coefficient < pallasModulus)
      ∧ ((setSum bit s.1.toList : ℕ) : Fp)
        = (setSum bit terms.toList : ℕ) - ∑ i ∈ range k,
          (weights.getD i 0 : Fp) * (integerAt bit (layout.pallasStart + 256 * i) 256 : Fp))
    (terms, 0) weights ⟨rfl, hterms, by rw [Finset.range_zero, Finset.sum_empty, sub_zero]⟩ ?_
  · exact ⟨h.2.1, h.2.2⟩
  · rintro k weight hweight s ⟨hindex, hres, hsum⟩
    have hget : weights.getD k 0 = weight := by
      rw [List.getD_eq_getElem?_getD, hweight, Option.getD_some]
    rw [padsStep]
    split
    · obtain ⟨hres', hsum'⟩ := foldl_padStep bit (layout.pallasStart + 256 * s.2) 256 s.1
        ((pallasModulus - weight % pallasModulus) % pallasModulus) hres (Nat.mod_lt _ hpos)
      refine ⟨by rw [hindex], hres', ?_⟩
      rw [hsum', hsum, cast_sub_mod (Nat.le_of_lt (Nat.mod_lt _ hpos)), cast_mod, hindex,
        Finset.sum_range_succ, hget]
      ring
    · rename_i hzero
      have hcast : (weight : Fp) = 0 := by
        rw [← cast_mod, not_not.mp hzero, Nat.cast_zero]
      refine ⟨by rw [hindex], hres, ?_⟩
      rw [hsum, Finset.sum_range_succ, hget, hcast, zero_mul, add_zero]

/-! ## The bridge -/

/-- The loops of the bridge, put together, for the bits of the committed message. -/
theorem pallasBridge_spec (layout : BitzLayout) (x : Inputs) (bit : ℕ → Bool) :
    (∀ term ∈ (pallasBridge layout x).terms, term.coefficient < pallasModulus)
      ∧ (pallasBridge layout x).target < pallasModulus
      ∧ (((pallasBridge layout x).target : ℕ) : Fp)
        = (x.pallasTarget : Fp) - ∑ k ∈ range x.announcedColumns.length,
          (2 ^ 20 : Fp) ^ k * (x.announcedColumns.getD k 0 : Fp)
      ∧ ((setSum bit (pallasBridge layout x).terms.toList : ℕ) : Fp)
        = ∑ k ∈ range x.announcedColumns.length, (2 ^ 20 : Fp) ^ k
            * (correction bit (layout.columnStart + 64 * k) layout.columnBits
              (x.announcedColumns.getD k 0) : Fp)
          - ∑ i ∈ range x.pallasWeights.length, (x.pallasWeights.getD i 0 : Fp)
            * (integerAt bit (layout.pallasStart + 256 * i) 256 : Fp) := by
  obtain ⟨hres, htarget, hcast, hsum⟩ :=
    foldl_columnsStep layout bit x.pallasTarget x.announcedColumns
  obtain ⟨hres', hsum'⟩ := foldl_padsStep layout bit _ x.pallasWeights hres
  rw [pallasBridge_eq_foldl]
  exact ⟨hres', htarget, hcast, by rw [hsum', hsum]⟩

/-- **The terms of the bridge are residues**: every coefficient is below the Pallas modulus. -/
theorem coefficient_lt_of_mem_pallasBridge (layout : BitzLayout) (x : Inputs) {term : BitTerm}
    (h : term ∈ (pallasBridge layout x).terms) : term.coefficient < pallasModulus :=
  (pallasBridge_spec layout x fun _ => false).1 term h

/-- **The target of the bridge is a residue**: it is below the Pallas modulus. -/
theorem target_pallasBridge_lt (layout : BitzLayout) (x : Inputs) :
    (pallasBridge layout x).target < pallasModulus :=
  (pallasBridge_spec layout x fun _ => false).2.1

/-- **The integer that the pad of a column hides**: column `k` of the bridge was announced
masked by the bits of its pad, and this is the integer that the mask hides. -/
def hiddenColumn (layout : BitzLayout) (bit : ℕ → Bool) (columns : List ℕ) (k : ℕ) : ℕ :=
  unmasked bit (layout.columnStart + 64 * k) layout.columnBits (columns.getD k 0)

/-- A hidden column is an integer of as many bits as a column has. -/
theorem hiddenColumn_lt (layout : BitzLayout) (bit : ℕ → Bool) (columns : List ℕ) (k : ℕ) :
    hiddenColumn layout bit columns k < 2 ^ layout.columnBits :=
  ofBits_lt _ _

/-- **A Pallas pad**, as an element of the field: the integer of its 256 bits. -/
def pallasPad (layout : BitzLayout) (bit : ℕ → Bool) (i : ℕ) : Fp :=
  (integerAt bit (layout.pallasStart + 256 * i) 256 : Fp)

/-- **What the bridge's equation is about, in the field.** The sum of the set bits less the
target is the hidden columns, column `k` with the weight `2 ^ (20 k)`, less the constant of the
Pallas claim and less the Pallas pads, each with its weight. It is for columns that were
announced below `2 ^ columnBits`, which the bit sumcheck refuses otherwise. -/
theorem cast_pallasBridge (layout : BitzLayout) (x : Inputs) (bit : ℕ → Bool)
    (hcolumns : ∀ masked ∈ x.announcedColumns, masked < 2 ^ layout.columnBits) :
    ((setSum bit (pallasBridge layout x).terms.toList : ℕ) : Fp)
        - (((pallasBridge layout x).target : ℕ) : Fp)
      = ∑ k ∈ range x.announcedColumns.length,
          (2 ^ 20 : Fp) ^ k * (hiddenColumn layout bit x.announcedColumns k : Fp)
        - ((x.pallasTarget : Fp) + ∑ i ∈ range x.pallasWeights.length,
          (x.pallasWeights.getD i 0 : Fp) * pallasPad layout bit i) := by
  obtain ⟨-, -, htarget, hsum⟩ := pallasBridge_spec layout x bit
  have hhidden : ∀ k ∈ range x.announcedColumns.length,
      (2 ^ 20 : Fp) ^ k * (hiddenColumn layout bit x.announcedColumns k : Fp)
        = (2 ^ 20 : Fp) ^ k * (x.announcedColumns.getD k 0 : Fp)
          + (2 ^ 20 : Fp) ^ k * (correction bit (layout.columnStart + 64 * k) layout.columnBits
            (x.announcedColumns.getD k 0) : Fp) := by
    intro k hk
    have hlt : x.announcedColumns.getD k 0 < 2 ^ layout.columnBits := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Finset.mem_range.mp hk),
        Option.getD_some]
      exact hcolumns _ (List.getElem_mem _)
    rw [hiddenColumn, cast_unmasked bit _ hlt, mul_add]
  rw [htarget, hsum, Finset.sum_congr rfl hhidden, Finset.sum_add_distrib]
  unfold pallasPad
  ring

/-- **The hidden columns recompose the Pallas claim**, for the bits of the committed message:
the 25 integers that the pads of the announced columns hide, column `k` with the weight
`2 ^ (20 k)`, sum in the Pallas base field to the value of the claim at the Pallas pads. This is
the claim of the masked Pallas reduction as the bridge takes it. -/
def Recomposes (layout : BitzLayout) (bit : ℕ → Bool) (claim : Pallas.Claim)
    (columns : List ℕ) : Prop :=
  ∑ k ∈ range 25, (2 ^ 20 : Fp) ^ k * (hiddenColumn layout bit columns k : Fp)
    = claim.eval (pallasPad layout bit)

/-- **The equation of the bridge says that the hidden columns recompose the Pallas claim.** If
the sum of the set bits, among the terms of the bridge, is the target plus a multiple of the
Pallas modulus, then `Recomposes` holds, for columns that were announced below
`2 ^ columnBits`. -/
theorem recomposes_of_bridge (layout : BitzLayout) (grid : Grid) (pallas : Pallas.Claim)
    (terminal : BitSumcheck.Terminal) (bits : BitSumcheckProof) (bit : ℕ → Bool) (quotient : ℕ)
    (hcolumns : ∀ column ∈ bits.columns.toList, column.toNat < 2 ^ layout.columnBits)
    (h : setSum bit (pallasBridge layout (Inputs.of grid pallas terminal bits)).terms.toList
      = (pallasBridge layout (Inputs.of grid pallas terminal bits)).target
        + pallasModulus * quotient) :
    Recomposes layout bit pallas (bits.columns.toList.map (·.toNat)) := by
  have hcast := cast_pallasBridge layout (Inputs.of grid pallas terminal bits) bit (by
    intro masked hmasked
    obtain ⟨column, hcolumn, rfl⟩ := List.mem_map.mp hmasked
    exact hcolumns column hcolumn)
  rw [h, Nat.cast_add, Nat.cast_mul, cast_pallasModulus, zero_mul, add_zero, sub_self] at hcast
  have hlength : (Inputs.of grid pallas terminal bits).announcedColumns.length = 25 := by
    simp [Inputs.of]
  have hweights : ∀ i ∈ range (Inputs.of grid pallas terminal bits).pallasWeights.length,
      ((Inputs.of grid pallas terminal bits).pallasWeights.getD i 0 : Fp)
          * pallasPad layout bit i
        = pallas.weights.getD i 0 * pallasPad layout bit i := by
    intro i _
    congr 1
    simp only [Inputs.of, List.getD_eq_getElem?_getD, List.getElem?_map,
      Array.getD_eq_getD_getElem?, Array.getElem?_toList]
    cases pallas.weights[i]? <;> simp
  rw [hlength, Finset.sum_congr rfl hweights] at hcast
  have hsize : (Inputs.of grid pallas terminal bits).pallasWeights.length
      = pallas.weights.size := by
    simp [Inputs.of]
  have hannounced : ((Inputs.of grid pallas terminal bits).pallasTarget : Fp)
      = pallas.announced := by
    simp [Inputs.of]
  rw [hsize, hannounced] at hcast
  exact (sub_eq_zero.mp hcast.symm)

end PQZcash.Hinoki.Bitz.Bridge
