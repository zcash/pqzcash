module

public import PQZcash.Hinoki.Soundness.Pallas

@[expose] public section

/-!
# The batch of the equations of the masked Pallas reduction is sound

The third stage starts by batching the equations of the compiled circuit: the transcript gives
a point, and an equation's weight is the point's weight at the equation's index
(`Relation.batch`). This file proves that batch sound, one coordinate of the point at a time.

* `tableAt` is the table that the first coordinates of a point leave of a table: one more
  coordinate folds it (`tableAt_append`), and with all the coordinates its entry 0 is the batch
  of the table at the point.
* `foldSet` is the set of a coordinate: the challenges at which a table that is not zero folds
  to zero. It has at most one element (`card_foldSet_le_one`), and the table and the
  coordinates before fix it.
* `zeroBelow_or_mem_of_batch` is the soundness of a batch at a point: if the batch of a table
  is zero, then *either* the table is zero *or* a coordinate is in its set.
* `equations_of_batch`: the weights that `Relation.batch` gives the equations are those of a
  point with a coordinate for each bit of an equation's index.

The values of the equations are any function of the index here. Not proved in this file: that the
claim which the gate sumcheck takes is the batch of the equations' values at the slots.
`Pallas.gate_claim_eq_batch` proves it (`PQZcash/Hinoki/Soundness/Pallas/Gate.lean`), with what
`Relation.batch` gives the slots and the constant, and the gate polynomial of the relation.
-/

namespace PQZcash.Hinoki.Pallas

open CompPoly CompElliptic.Fields.Pasta
open PQZcash.Polynomial
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

local notation "Fp" => PallasBaseField

variable {O : blake3.Tables}

/-! ## The weights of a cube at a point -/

/-- The weights at a point with one more coordinate: the weights without it, times one less the
coordinate, and then times the coordinate. -/
theorem eqTable_append (point : List Fp) (c : Fp) :
    eqTable (point ++ [c]) = Array.zipWith (· - ·) (eqTable point) ((eqTable point).map (· * c))
      ++ (eqTable point).map (· * c) := by
  rw [eqTable, List.foldl_append]
  rfl

/-- A point of `n` coordinates has `2 ^ n` weights. -/
theorem size_eqTable (point : List Fp) : (eqTable point).size = 2 ^ point.length := by
  induction point using List.reverseRecOn with
  | nil => rfl
  | append_singleton point c ih =>
    rw [eqTable_append, Array.size_append, Array.size_zipWith, Array.size_map, ih, min_self,
      List.length_append, List.length_singleton, pow_succ]
    omega

/-- The table of `eq` at a point with one more coordinate `c`: its lower half is the table of the
point times `1 - c`, and its upper half that table times `c`. -/
theorem getD_eqTable_append (point : List Fp) (c : Fp) (i : ℕ) :
    (eqTable (point ++ [c])).getD i 0
      = if i < 2 ^ point.length then (eqTable point).getD i 0 * (1 - c)
        else (eqTable point).getD (i - 2 ^ point.length) 0 * c := by
  rw [eqTable_append]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, Array.size_zipWith,
    Array.size_map, min_self, size_eqTable, Array.getElem?_zipWith, Array.getElem?_map]
  split
  · next h =>
    have hsome : (eqTable point)[i]? = some ((eqTable point)[i]'(by rw [size_eqTable]; exact h))
        := Array.getElem?_eq_getElem _
    rw [hsome]
    simp only [Option.map_some, Option.getD_some]
    ring
  · next h =>
    cases (eqTable point)[i - 2 ^ point.length]? with
    | none => simp
    | some v => simp

/-! ## A table batched at a point -/

/-- A table folded at a challenge: entry `j` is the entries `2 * j` and `2 * j + 1`, with the
weights of a bit at the challenge. -/
def foldAt (c : Fp) (table : ℕ → Fp) : ℕ → Fp :=
  fun j => (1 - c) * table (2 * j) + c * table (2 * j + 1)

/-- **The table that a point leaves of a table**: the low bits of an index go with the weights
of the point, and the other bits are left. With no coordinate it is the table, and its entry 0
at all the coordinates is the batch of the table at the point. -/
def tableAt (point : List Fp) (table : ℕ → Fp) : ℕ → Fp :=
  fun j => ∑ i ∈ Finset.range (2 ^ point.length),
    (eqTable point).getD i 0 * table (i + 2 ^ point.length * j)

/-- With no coordinate, the table that a point leaves of a table is the table. -/
theorem tableAt_nil (table : ℕ → Fp) : tableAt [] table = table := by
  funext j
  simp [tableAt, eqTable]

/-- One more coordinate folds the table at it. -/
theorem tableAt_append (point : List Fp) (c : Fp) (table : ℕ → Fp) :
    tableAt (point ++ [c]) table = foldAt c (tableAt point table) := by
  funext j
  simp only [tableAt, foldAt, List.length_append, List.length_singleton, pow_succ, mul_two,
    Finset.sum_range_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hindex : i + (2 ^ point.length + 2 ^ point.length) * j
        = i + 2 ^ point.length * (2 * j) := by ring
    have hlt : i < 2 ^ point.length := Finset.mem_range.mp hi
    simp only [getD_eqTable_append, hlt, ↓reduceIte, hindex]
    ring
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hindex : 2 ^ point.length + i + (2 ^ point.length + 2 ^ point.length) * j
        = i + 2 ^ point.length * (2 * j + 1) := by ring
    have hge : ¬2 ^ point.length + i < 2 ^ point.length := by omega
    simp only [getD_eqTable_append, hge, ↓reduceIte, Nat.add_sub_cancel_left, hindex]
    ring

/-- A table is zero below a bound. -/
def ZeroBelow (bound : ℕ) (table : ℕ → Fp) : Prop :=
  ∀ j < bound, table j = 0

open Classical in
/-- **The set of a coordinate of a batch**, for the table that the coordinates before leave and
the number of coordinates after: the challenges at which a table that is not zero folds to
zero. -/
noncomputable def foldSet (bits : ℕ) (table : ℕ → Fp) : Finset Fp :=
  Finset.univ.filter fun c =>
    ¬ZeroBelow (2 ^ (bits + 1)) table ∧ ZeroBelow (2 ^ bits) (foldAt c table)

/-- **The set of a coordinate has at most one element.** -/
theorem card_foldSet_le_one (bits : ℕ) (table : ℕ → Fp) : (foldSet bits table).card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr fun c hc c' hc' => ?_
  simp only [foldSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc hc'
  obtain ⟨hnot, hzero⟩ := hc
  obtain ⟨-, hzero'⟩ := hc'
  by_contra hne
  refine hnot fun m hm => ?_
  have hj : m / 2 < 2 ^ bits := by
    rw [pow_succ] at hm
    omega
  have h1 := hzero (m / 2) hj
  have h2 := hzero' (m / 2) hj
  simp only [foldAt] at h1 h2
  have hsame : table (2 * (m / 2)) = table (2 * (m / 2) + 1) := by
    have hsub : (c - c') * (table (2 * (m / 2) + 1) - table (2 * (m / 2))) = 0 := by
      linear_combination h1 - h2
    rcases mul_eq_zero.mp hsub with hc | ht
    · exact absurd (sub_eq_zero.mp hc) hne
    · exact (sub_eq_zero.mp ht).symm
  have hlow : table (2 * (m / 2)) = 0 := by linear_combination h1 - c * hsame.symm
  rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
  · have : m = 2 * (m / 2) := by omega
    rw [this]
    exact hlow
  · have : m = 2 * (m / 2) + 1 := by omega
    rw [this, ← hsame]
    exact hlow

/-- If the table that a point leaves is zero below `2 ^ bits`, then *either* the table is zero
below `2 ^ (bits + n)`, for the `n` coordinates of the point, *or* a coordinate is in its set. -/
theorem zeroBelow_or_mem_foldSet (point : List Fp) (table : ℕ → Fp) (bits : ℕ)
    (h : ZeroBelow (2 ^ bits) (tableAt point table)) :
    ZeroBelow (2 ^ (bits + point.length)) table ∨ ∃ (i : ℕ) (hi : i < point.length),
      point[i] ∈ foldSet (bits + point.length - i - 1) (tableAt (point.take i) table) := by
  classical
  induction point using List.reverseRecOn generalizing bits with
  | nil =>
    rw [tableAt_nil] at h
    exact .inl h
  | append_singleton point c ih =>
    rw [tableAt_append] at h
    by_cases hzero : ZeroBelow (2 ^ (bits + 1)) (tableAt point table)
    · rcases ih (bits + 1) hzero with hall | ⟨i, hi, hmem⟩
      · left
        rw [List.length_append, List.length_singleton]
        rwa [Nat.add_right_comm] at hall
      · right
        refine ⟨i, by rw [List.length_append]; omega, ?_⟩
        rw [List.getElem_append_left hi, List.take_append_of_le_length hi.le,
          List.length_append, List.length_singleton]
        have hindex : bits + (point.length + 1) - i - 1 = bits + 1 + point.length - i - 1 := by
          omega
        rw [hindex]
        exact hmem
    · right
      refine ⟨point.length, by simp, ?_⟩
      have hindex : bits + (point ++ [c]).length - point.length - 1 = bits := by
        rw [List.length_append, List.length_singleton]
        omega
      rw [hindex, List.take_left' rfl, List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero, foldSet, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨hzero, h⟩

/-- **A batch at a point is sound.** If the batch of a table at a point is zero, then *either*
the table is zero below `2 ^ n`, for the `n` coordinates of the point, *or* a coordinate is in
its set, which the table and the coordinates before fix. -/
theorem zeroBelow_or_mem_of_batch {point : List Fp} {table : ℕ → Fp}
    (h : ∑ i ∈ Finset.range (2 ^ point.length), (eqTable point).getD i 0 * table i = 0) :
    ZeroBelow (2 ^ point.length) table ∨ ∃ (i : ℕ) (hi : i < point.length),
      point[i] ∈ foldSet (point.length - i - 1) (tableAt (point.take i) table) := by
  have hzero : ZeroBelow (2 ^ 0) (tableAt point table) := by
    intro j hj
    have hj0 : j = 0 := by simpa using hj
    rw [hj0]
    simpa [tableAt] using h
  simpa using zeroBelow_or_mem_foldSet point table 0 hzero

/-! ## The batch of the equations -/

/-- What holds before a loop of computations with the oracles and is kept by each turn holds
after the loop, when no turn ends it early. -/
theorem runTables_forIn {α β : Type} (P : List α → β → Prop)
    (f : α → β → Blake3Comp (ForInStep β)) (l : List α)
    (hstep : ∀ (passed : List α) (a : α) (b : β), P passed b →
      ∃ b', (f a b).runTables O = .yield b' ∧ P (passed ++ [a]) b')
    {init : β} (h0 : P [] init) : P l ((forIn l init f).runTables O) := by
  suffices hgen : ∀ (passed rest : List α) (init : β), P passed init →
      P (passed ++ rest) ((forIn rest init f).runTables O) from hgen [] l init h0
  intro passed rest
  induction rest generalizing passed with
  | nil =>
    intro init hP
    rw [List.forIn_nil, runTables_pure, List.append_nil]
    exact hP
  | cons a rest ih =>
    intro init hP
    obtain ⟨b', hb', hP'⟩ := hstep passed a init hP
    rw [List.forIn_cons, runTables_bind, hb']
    have := ih (passed ++ [a]) b' hP'
    rwa [List.append_assoc, List.singleton_append] at this

/-- **The weights of the equations are those of a sampled point**, with a coordinate for each
bit of an equation's index, and the mix of the coordinates of a selected point is the first
coordinate. -/
theorem equations_of_batch (r : Relation) (publicInputs : List (List PallasBaseField))
    (t : Transcript) :
    ∃ point : List Fp, point.length = arity r.equations.size
      ∧ ((r.batch publicInputs t).runTables O).1.equations = eqTable point
      ∧ ((r.batch publicInputs t).runTables O).1.coordinateMix = (point[0]?).getD 0 := by
  unfold Relation.batch
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, runTables_bind, runTables_pure]
  refine ⟨_, ?_, rfl, by rw [Array.getElem?_toList]⟩
  rw [Array.length_toList]
  refine Eq.trans (runTables_forIn
    (P := fun passed (b : Transcript × Array Fp) => b.2.size = passed.length) _ _ ?_ rfl)
    List.length_range'
  intro passed a b hP
  refine ⟨_, by rw [runTables_bind, runTables_pure], ?_⟩
  rw [Array.size_push, hP, List.length_append]
  rfl

end PQZcash.Hinoki.Pallas
