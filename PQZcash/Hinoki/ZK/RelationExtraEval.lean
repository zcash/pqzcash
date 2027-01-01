module

public import PQZcash.Hinoki.ZK.RelationExtra
public import PQZcash.Hinoki.ZK.ReadPair

@[expose] public section

/-!
# The evaluator with the optional section decides `PallasHoldsExtra`

`Relation.evalFieldExtra` computes, for each equation, an integer sum with the bit products
and the selections of the optional section, and compares it with the public sum modulo the
Pallas base field. This file shows that the comparison holds for every equation if and only
if `PallasHoldsExtra` holds (`evalFieldExtra_iff`), for every record: nothing is assumed about
the optional section.

The steps:

* `indicators_cast`: the two loops of `FieldRelation.indicators`, on an array with entries
  below the modulus, compute entrywise the inclusion and exclusion of `indicator`, cast to the
  field. An entry outside the array reads `0` on both sides, so the lemma needs no size.
* `selectionSum_cast`: the double sum of a selection row, cast to the field.
* `extraSums_getD`, `extraSums_cast`: entry `i` of the sums after the optional section is the
  entry before it plus `extraVal` at `i`.

## What is not shown

This relates the evaluator `Relation.evalFieldExtra` to the statement `PallasHoldsExtra`.
It says nothing about the specification; `RelationSatisfiesExtra.lean` has that half.
-/

namespace PQZcash.Hinoki.ZK.RelationModel

open PQZcash.Fields CompElliptic.Fields.Pasta Checks
open PQZcash.Hinoki.Spec (Relation)
open PQZcash.Hinoki.ZK.ReadPair (range_size)

/-! ## Casts modulo the field

The lemmas of this file are stated over a commutative ring `K` in which the modulus of the
specification casts to zero (`hp`), and are used at the Pallas base field. -/

/-- The modulus of the specification is positive. -/
theorem modulus_pos : 0 < Spec.FieldRelation.modulus := by
  rw [modulus_eq]
  exact Nat.pos_of_ne_zero (by decide)

/-- The modulus of the specification casts to zero in the Pallas base field. -/
theorem cast_modulus : ((Spec.FieldRelation.modulus : ℕ) : PallasBaseField) = 0 := by
  rw [modulus_eq]
  exact ZMod.natCast_self PALLAS_BASE_CARD

section Ring

variable {K : Type} [CommRing K]

/-- Reducing modulo the modulus of the specification does not change the cast. -/
theorem cast_mod (hp : ((Spec.FieldRelation.modulus : ℕ) : K) = 0) (a : ℕ) :
    ((a % Spec.FieldRelation.modulus : ℕ) : K) = a := by
  conv_rhs => rw [← Nat.mod_add_div a Spec.FieldRelation.modulus]
  rw [Nat.cast_add, Nat.cast_mul, hp, zero_mul, add_zero]

/-- The specification subtracts `c` by adding the modulus first; for `c` at most the modulus
the cast is the difference. -/
theorem cast_add_sub (hp : ((Spec.FieldRelation.modulus : ℕ) : K) = 0) (a : ℕ) {c : ℕ}
    (h : c ≤ Spec.FieldRelation.modulus) :
    ((a + Spec.FieldRelation.modulus - c : ℕ) : K) = a - c := by
  rw [Nat.cast_sub (Nat.le_trans h (Nat.le_add_left _ _)), Nat.cast_add, hp, add_zero]

end Ring

/-- An entry outside an array reads `0`. -/
theorem getD_of_size_le (a : Array ℕ) {i : ℕ} (h : a.size ≤ i) : a.getD i 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h, Option.getD_none]

/-- A sum over `Finset.range` is the sum of the list of its terms. -/
theorem sum_range_eq {K : Type} [AddCommMonoid K] (f : ℕ → K) :
    ∀ n, ∑ j ∈ Finset.range n, f j = ((List.range n).map f).sum
  | 0 => by rw [Finset.range_zero, Finset.sum_empty, List.range_zero, List.map_nil, List.sum_nil]
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_range_eq f n, List.range_succ, List.map_append,
      List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-! ## The integers the evaluator computes -/

/-- One step of a pass of `FieldRelation.indicators` over bit `b`: at a mask without bit `b`,
subtract the entry of the mask with bit `b`. -/
def indPass (b : ℕ) (row : Array ℕ) (mask : ℕ) : Array ℕ :=
  if mask &&& 2 ^ b == 0 then
    row.set! mask ((row[mask]! + Spec.FieldRelation.modulus - row[mask + 2 ^ b]!) %
      Spec.FieldRelation.modulus)
  else row

/-- `FieldRelation.indicators` as two folds: over the bits, and for each bit over the masks. -/
theorem indicators_eq_foldl (bits : ℕ) (side : Array ℕ) :
    Spec.FieldRelation.indicators bits side =
      (List.range' 0 bits).foldl
        (fun row b => (List.range' 0 row.size).foldl (indPass b) row) side := by
  unfold Spec.FieldRelation.indicators
  have h : ∀ (b mask : ℕ) (s : Array ℕ),
      (if (mask &&& 2 ^ b == 0) = true then
        (pure (ForInStep.yield (s.set! mask ((s[mask]! + Spec.FieldRelation.modulus -
          s[mask + 2 ^ b]!) % Spec.FieldRelation.modulus))) : Id (ForInStep (Array ℕ)))
      else pure (ForInStep.yield s)) = pure (ForInStep.yield (indPass b s mask)) := by
    intro b mask s
    unfold indPass
    split <;> rfl
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_size, h,
    List.forIn_pure_yield_eq_foldl, pure_bind, bind_pure, Id.run_pure]

/-- A step of a pass keeps the size. -/
theorem size_indPass (b : ℕ) (row : Array ℕ) (mask : ℕ) :
    (indPass b row mask).size = row.size := by
  unfold indPass
  split
  · rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
  · rfl

/-- The condition of a step: the mask does not have bit `b`. -/
theorem and_two_pow_beq (k b : ℕ) : (k &&& 2 ^ b == 0) = !k.testBit b := by
  rw [Nat.and_two_pow]
  cases k.testBit b
  · rw [Bool.toNat_false, Nat.zero_mul]
    rfl
  · rw [Bool.toNat_true, Nat.one_mul, Bool.not_true, beq_eq_false_iff_ne]
    exact Nat.ne_of_gt (Nat.two_pow_pos b)

/-- The first `k` steps of a pass, at any modulus `m` and for any step function `f` that is
the step of the pass. The modulus is a variable here so that no check of this lemma unfolds
the modulus of the specification. -/
theorem pass_getD_of (m b : ℕ) (f : Array ℕ → ℕ → Array ℕ)
    (hf : ∀ row mask, f row mask = if (mask &&& 2 ^ b == 0) = true then
      row.set! mask ((row[mask]! + m - row[mask + 2 ^ b]!) % m) else row)
    (row : Array ℕ) (k : ℕ) (hk : k ≤ row.size) :
    ((List.range' 0 k).foldl f row).size = row.size ∧
      ∀ i, ((List.range' 0 k).foldl f row).getD i 0 =
        if i < k ∧ i.testBit b = false then (row.getD i 0 + m - row.getD (i + 2 ^ b) 0) % m
        else row.getD i 0 := by
  induction k with
  | zero =>
    exact ⟨rfl, fun i => by
      simp only [Nat.not_lt_zero, false_and, ↓reduceIte, List.range'_zero, List.foldl_nil]⟩
  | succ k ih =>
    obtain ⟨hs, hg⟩ := ih (Nat.le_of_succ_le hk)
    rw [List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add]
    generalize (List.range' 0 k).foldl f row = row' at hs hg ⊢
    have hk' : k < row'.size := by rw [hs]; exact hk
    have hsz : (f row' k).size = row.size := by
      rw [hf]
      split
      · rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hs]
      · exact hs
    refine ⟨hsz, fun i => ?_⟩
    rw [hf, and_two_pow_beq]
    cases ht : k.testBit b
    · simp only [Bool.not_false, ↓reduceIte]
      rw [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds, Array.getElem!_eq_getD, Array.getElem!_eq_getD]
      by_cases hik : k = i
      · subst hik
        have h2 : (k + 2 ^ b).testBit b = true := by
          rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, ht]
          rfl
        have e1 := hg k
        have e2 := hg (k + 2 ^ b)
        simp only [Nat.lt_irrefl, false_and, ↓reduceIte] at e1
        simp only [h2, Bool.true_eq_false, and_false, ↓reduceIte] at e2
        simp only [↓reduceIte, hk', Option.getD_some, Nat.lt_succ_self, ht, and_self]
        rw [show (default : ℕ) = 0 from rfl, e1, e2]
      · have hlt : i < k + 1 ↔ i < k := by omega
        simp only [hik, ↓reduceIte, hlt]
        rw [← Array.getD_eq_getD_getElem?]
        exact hg i
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hg i]
      by_cases hik : i = k
      · subst hik
        simp only [ht, Bool.true_eq_false, and_false, ↓reduceIte]
      · have hlt : i < k + 1 ↔ i < k := by omega
        simp only [hlt]

/-- **The first `k` steps of a pass.** The entries at masks below `k` without bit `b` have
the entry of the mask with bit `b` subtracted; the others are unchanged. The entry subtracted
is at a mask with bit `b`, so it is the entry before the pass. -/
theorem pass_getD (b : ℕ) (row : Array ℕ) (k : ℕ) (hk : k ≤ row.size) :
    ((List.range' 0 k).foldl (indPass b) row).size = row.size ∧
      ∀ i, ((List.range' 0 k).foldl (indPass b) row).getD i 0 =
        if i < k ∧ i.testBit b = false then
          (row.getD i 0 + Spec.FieldRelation.modulus - row.getD (i + 2 ^ b) 0) %
            Spec.FieldRelation.modulus
        else row.getD i 0 :=
  pass_getD_of Spec.FieldRelation.modulus b (indPass b) (fun _ _ => rfl) row k hk

/-- An entry of the subset monomials of one side is below the modulus when the values are. -/
theorem sideNat_lt (vals : Array ℕ) (hlt : ∀ s, vals.getD s 0 < Spec.FieldRelation.modulus)
    (side : Array (Option ℕ)) (i : ℕ) :
    (Relation.sideNat vals side).getD i 0 < Spec.FieldRelation.modulus := by
  unfold Relation.sideNat
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases side[i]? with
  | none => exact modulus_pos
  | some o =>
    cases o with
    | none => exact modulus_pos
    | some s => exact hlt s

/-- What a selection row adds to entry `i` of the sums, as an integer. -/
def rowNat (table vals : Array ℕ) (row : Relation.SelectionRow) (i : ℕ) : ℕ :=
  (if row.eq = i then
      Relation.selectionSum table (Spec.FieldRelation.indicators 3 (Relation.sideNat vals row.low))
        (Spec.FieldRelation.indicators 3 (Relation.sideNat vals row.mid))
        (Spec.FieldRelation.indicators 4 (Relation.sideNat vals row.high)) 0
    else 0) +
    if row.eq + 1 = i then
      Relation.selectionSum table (Spec.FieldRelation.indicators 3 (Relation.sideNat vals row.low))
        (Spec.FieldRelation.indicators 3 (Relation.sideNat vals row.mid))
        (Spec.FieldRelation.indicators 4 (Relation.sideNat vals row.high)) 16
    else 0

/-- A fold whose steps keep the size and add `val a i` to entry `i` adds the sum of the
`val a i` over the list. -/
theorem getD_foldl_step {α : Type} (step : Array ℕ → α → Array ℕ) (val : α → ℕ → ℕ)
    (hsize : ∀ acc a, (step acc a).size = acc.size)
    (hget : ∀ acc a i, i < acc.size → (step acc a).getD i 0 = acc.getD i 0 + val a i) :
    ∀ (l : List α) (acc : Array ℕ), (l.foldl step acc).size = acc.size ∧
      ∀ i, i < acc.size →
        (l.foldl step acc).getD i 0 = acc.getD i 0 + (l.map fun a => val a i).sum
  | [], acc => ⟨rfl, fun i _ => by
      rw [List.foldl_nil, List.map_nil, List.sum_nil, Nat.add_zero]⟩
  | a :: l, acc => by
    obtain ⟨hs, hg⟩ := getD_foldl_step step val hsize hget l (step acc a)
    rw [List.foldl_cons]
    refine ⟨by rw [hs, hsize], fun i hi => ?_⟩
    rw [hg i (by rw [hsize]; exact hi), hget acc a i hi, List.map_cons, List.sum_cons,
      Nat.add_assoc]

/-- Adding a selection row keeps the size. -/
theorem size_addRow (table vals acc : Array ℕ) (row : Relation.SelectionRow) :
    (Relation.addRow table vals acc row).size = acc.size := by
  unfold Relation.addRow
  dsimp +zetaHave only
  rw [size_addAt, size_addAt]

/-- Adding a selection row adds `rowNat` to each entry. -/
theorem getD_addRow (table vals acc : Array ℕ) (row : Relation.SelectionRow) (i : ℕ)
    (hi : i < acc.size) :
    (Relation.addRow table vals acc row).getD i 0 = acc.getD i 0 + rowNat table vals row i := by
  unfold Relation.addRow rowNat
  dsimp +zetaHave only
  rw [getD_addAt _ _ _ (by rw [size_addAt]; exact hi), getD_addAt _ _ _ hi, Nat.add_assoc]

/-- The rows of one selection keep the size and add the sum of their `rowNat`. -/
theorem rows_getD (table vals : Array ℕ) (rows : List Relation.SelectionRow) (acc : Array ℕ) :
    (rows.foldl (Relation.addRow table vals) acc).size = acc.size ∧
      ∀ i, i < acc.size → (rows.foldl (Relation.addRow table vals) acc).getD i 0 =
        acc.getD i 0 + (rows.map fun row => rowNat table vals row i).sum :=
  getD_foldl_step (Relation.addRow table vals) (rowNat table vals) (size_addRow table vals)
    (getD_addRow table vals) rows acc

/-- The optional section keeps the number of sums. -/
theorem size_extraSums (R : Relation) (vals acc : Array ℕ) :
    (R.extraSums vals acc).size = acc.size := by
  unfold Relation.extraSums
  dsimp +zetaHave only
  simp only [← Array.foldl_toList]
  rw [(getD_foldl_step
    (fun acc (s : Relation.Selection) => s.rows.toList.foldl (Relation.addRow s.table vals) acc)
    (fun s i => (s.rows.toList.map fun row => rowNat s.table vals row i).sum)
    (fun acc s => (rows_getD s.table vals s.rows.toList acc).1)
    (fun acc s => (rows_getD s.table vals s.rows.toList acc).2) R.selections.toList _).1,
    (getD_foldl_step
    (fun acc (b : Relation.BitProduct) => Relation.addAt acc b.eq
      (vals.getD b.left 0 * vals.getD b.right 0 + Spec.FieldRelation.modulus -
        vals.getD b.out 0))
    (fun b i => if b.eq = i then
      vals.getD b.left 0 * vals.getD b.right 0 + Spec.FieldRelation.modulus -
        vals.getD b.out 0 else 0)
    (fun acc b => size_addAt acc _ _) (fun acc b i hi => getD_addAt acc _ _ hi)
    R.bitProducts.toList acc).1]

/-- **Entry `i` of the sums after the optional section**, as an integer: the entry before,
plus the bit products of equation `i`, plus the selection rows at `i`. -/
theorem extraSums_getD (R : Relation) (vals acc : Array ℕ) {i : ℕ} (hi : i < acc.size) :
    (R.extraSums vals acc).getD i 0 =
      acc.getD i 0 +
        (R.bitProducts.toList.map fun b => if b.eq = i then
          vals.getD b.left 0 * vals.getD b.right 0 + Spec.FieldRelation.modulus -
            vals.getD b.out 0 else 0).sum +
        (R.selections.toList.map fun s =>
          (s.rows.toList.map fun row => rowNat s.table vals row i).sum).sum := by
  unfold Relation.extraSums
  dsimp +zetaHave only
  simp only [← Array.foldl_toList]
  obtain ⟨hs, hg⟩ := getD_foldl_step
    (fun acc (b : Relation.BitProduct) => Relation.addAt acc b.eq
      (vals.getD b.left 0 * vals.getD b.right 0 + Spec.FieldRelation.modulus -
        vals.getD b.out 0))
    (fun b i => if b.eq = i then
      vals.getD b.left 0 * vals.getD b.right 0 + Spec.FieldRelation.modulus -
        vals.getD b.out 0 else 0)
    (fun acc b => size_addAt acc _ _) (fun acc b i hi => getD_addAt acc _ _ hi)
    R.bitProducts.toList acc
  have hg' := fun acc0 => (getD_foldl_step
    (fun acc (s : Relation.Selection) => s.rows.toList.foldl (Relation.addRow s.table vals) acc)
    (fun s i => (s.rows.toList.map fun row => rowNat s.table vals row i).sum)
    (fun acc s => (rows_getD s.table vals s.rows.toList acc).1)
    (fun acc s => (rows_getD s.table vals s.rows.toList acc).2) R.selections.toList acc0).2
  rw [hg' _ i ?_, hg i hi]
  rw [hs]
  exact hi

/-- The sums of the equations have one entry for each equation. -/
theorem size_fieldSums (R : Relation) (vals : Array ℕ) :
    (R.fieldSums vals).size = R.equations.size := by
  unfold Relation.fieldSums
  rw [← Array.foldl_toList, (getD_foldl_step _
    (fun P i => if P.eq = i then Relation.productNat R.coeffs vals P else 0)
    (fun acc P => size_addAt acc _ _) (fun acc P i hi => getD_addAt acc _ _ hi) _ _).1,
    Array.size_map]

/-- An entry of the values reduced modulo the modulus. -/
theorem getD_map_modulus (vals : Array ℕ) (s : ℕ) :
    (vals.map (· % Spec.FieldRelation.modulus)).getD s 0 =
      vals.getD s 0 % Spec.FieldRelation.modulus := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getD_eq_getD_getElem?]
  cases vals[s]? with
  | none => simp only [Option.map_none, Option.getD_none, Nat.zero_mod]
  | some x => simp only [Option.map_some, Option.getD_some]

/-! ## The casts -/

section Ring

variable {K : Type} [CommRing K] (hp : ((Spec.FieldRelation.modulus : ℕ) : K) = 0)
include hp

/-- **One pass, cast to the field.** If the entries cast to `m` and are below the modulus,
the entries after the pass over bit `b` cast to `indStep b m` and are below the modulus. -/
theorem pass_cast (b : ℕ) (row : Array ℕ) (m : ℕ → K)
    (hm : ∀ i, ((row.getD i 0 : ℕ) : K) = m i)
    (hlt : ∀ i, row.getD i 0 < Spec.FieldRelation.modulus) :
    (∀ i, ((((List.range' 0 row.size).foldl (indPass b) row).getD i 0 : ℕ) : K) =
        indStep b m i) ∧
      ∀ i, ((List.range' 0 row.size).foldl (indPass b) row).getD i 0 <
        Spec.FieldRelation.modulus := by
  obtain ⟨-, hg⟩ := pass_getD b row row.size (Nat.le_refl _)
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [hg i, indStep]
    cases ht : i.testBit b
    · by_cases hi : i < row.size
      · simp only [hi, true_and, ↓reduceIte, Bool.false_eq_true]
        rw [cast_mod hp, cast_add_sub hp _ (Nat.le_of_lt (hlt _)), hm, hm]
      · simp only [hi, false_and, ↓reduceIte, Bool.false_eq_true]
        rw [← hm, ← hm, getD_of_size_le row (Nat.le_of_not_lt hi),
          getD_of_size_le row (Nat.le_trans (Nat.le_of_not_lt hi) (Nat.le_add_right _ _)),
          sub_self, Nat.cast_zero]
    · simp only [Bool.true_eq_false, and_false, ↓reduceIte, hm]
  · rw [hg i]
    split
    · exact Nat.mod_lt _ modulus_pos
    · exact hlt i

/-- The passes over a list of bits, cast to the field. -/
theorem passes_cast : ∀ (l : List ℕ) (row : Array ℕ) (m : ℕ → K),
    (∀ i, ((row.getD i 0 : ℕ) : K) = m i) →
    (∀ i, row.getD i 0 < Spec.FieldRelation.modulus) →
    (∀ i, (((l.foldl (fun row b => (List.range' 0 row.size).foldl (indPass b) row) row).getD
        i 0 : ℕ) : K) = (l.foldl (fun m b => indStep b m) m) i) ∧
      ∀ i, (l.foldl (fun row b => (List.range' 0 row.size).foldl (indPass b) row) row).getD
        i 0 < Spec.FieldRelation.modulus
  | [], _, _, hm, hlt => ⟨hm, hlt⟩
  | b :: l, row, m, hm, hlt => by
    rw [List.foldl_cons, List.foldl_cons]
    exact passes_cast l _ _ (pass_cast hp b row m hm hlt).1 (pass_cast hp b row m hm hlt).2

/-- **`FieldRelation.indicators` computes `indicator`.** If the entries of `side` cast to `m`
and are below the modulus, then every entry of `FieldRelation.indicators bits side` casts to
`indicator bits m` and is below the modulus. Entries outside the array read `0`. -/
theorem indicators_cast (bits : ℕ) (side : Array ℕ) (m : ℕ → K)
    (hm : ∀ i, ((side.getD i 0 : ℕ) : K) = m i)
    (hlt : ∀ i, side.getD i 0 < Spec.FieldRelation.modulus) :
    (∀ i, (((Spec.FieldRelation.indicators bits side).getD i 0 : ℕ) : K) =
        indicator bits m i) ∧
      ∀ i, (Spec.FieldRelation.indicators bits side).getD i 0 < Spec.FieldRelation.modulus := by
  rw [indicators_eq_foldl, indicator, List.range_eq_range']
  exact passes_cast hp _ side m hm hlt

omit hp in
/-- An entry of the subset monomials of one side, cast to the field. -/
theorem sideNat_cast (vals : Array ℕ) (v : ℕ → K)
    (hv : ∀ s, ((vals.getD s 0 : ℕ) : K) = v s) (side : Array (Option ℕ))
    (i : ℕ) : (((Relation.sideNat vals side).getD i 0 : ℕ) : K) =
      sideVal v side i := by
  unfold Relation.sideNat sideVal
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getD_eq_getD_getElem?]
  cases side[i]? with
  | none => simp only [Option.map_none, Option.getD_none, Nat.cast_zero]
  | some o =>
    cases o with
    | none => simp only [Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
        Nat.cast_zero]
    | some s => simp only [Option.map_some, Option.getD_some, hv]

/-- **The double sum of a selection row, cast to the field.** -/
theorem selectionSum_cast (table low mid high : Array ℕ) (off : ℕ)
    (l m h : ℕ → K)
    (hl : ∀ i, ((low.getD i 0 : ℕ) : K) = l i)
    (hm : ∀ i, ((mid.getD i 0 : ℕ) : K) = m i)
    (hh : ∀ i, ((high.getD i 0 : ℕ) : K) = h i) :
    ((Relation.selectionSum table low mid high off : ℕ) : K) =
      ∑ j ∈ Finset.range 64, ∑ k ∈ Finset.range 16,
        l (j % 8) * m (j / 8) * h k * ((table.getD (j * 32 + off + k) 0 : ℕ) : K) := by
  unfold Relation.selectionSum
  simp only [foldl_add_eq_sum, sum_range_eq]
  rw [Nat.zero_add]
  refine cast_sum_map _ _ (fun j => ?_) _
  refine cast_sum_map _ _ (fun k => ?_) _
  rw [Nat.cast_mul, cast_mod hp, Nat.cast_mul, cast_mod hp, Nat.cast_mul, hl, hm, hh]

/-- **What a selection row adds, cast to the field**: the two coordinates of `selVal`. -/
theorem rowNat_cast (table vals : Array ℕ) (v : ℕ → K)
    (hv : ∀ s, ((vals.getD s 0 : ℕ) : K) = v s)
    (hlt : ∀ s, vals.getD s 0 < Spec.FieldRelation.modulus) (row : Relation.SelectionRow)
    (i : ℕ) : ((rowNat table vals row i : ℕ) : K) =
      (if row.eq = i then selVal v table row 0 else 0) +
        if row.eq + 1 = i then selVal v table row 16 else 0 := by
  have hsel : ∀ off, ((Relation.selectionSum table
      (Spec.FieldRelation.indicators 3 (Relation.sideNat vals row.low))
      (Spec.FieldRelation.indicators 3 (Relation.sideNat vals row.mid))
      (Spec.FieldRelation.indicators 4 (Relation.sideNat vals row.high)) off : ℕ) :
        K) = selVal v table row off := fun off =>
    selectionSum_cast hp table _ _ _ off _ _ _
      (indicators_cast hp 3 _ _ (sideNat_cast vals v hv row.low) (sideNat_lt vals hlt row.low)).1
      (indicators_cast hp 3 _ _ (sideNat_cast vals v hv row.mid) (sideNat_lt vals hlt row.mid)).1
      (indicators_cast hp 4 _ _ (sideNat_cast vals v hv row.high) (sideNat_lt vals hlt row.high)).1
  unfold rowNat
  rw [Nat.cast_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · by_cases h : row.eq = i
    · simp only [h, ↓reduceIte, hsel]
    · simp only [h, ↓reduceIte, Nat.cast_zero]
  · by_cases h : row.eq + 1 = i
    · simp only [h, ↓reduceIte, hsel]
    · simp only [h, ↓reduceIte, Nat.cast_zero]

/-- **Entry `i` of the sums after the optional section, cast to the field**: the entry before
plus `extraVal` at `i`. The values must be below the modulus, because the specification
subtracts the product slot of a bit product by adding the modulus first. -/
theorem extraSums_cast (R : Relation) (vals : Array ℕ) (v : ℕ → K)
    (hv : ∀ s, ((vals.getD s 0 : ℕ) : K) = v s)
    (hlt : ∀ s, vals.getD s 0 < Spec.FieldRelation.modulus) (acc : Array ℕ) {i : ℕ}
    (hi : i < acc.size) :
    (((R.extraSums vals acc).getD i 0 : ℕ) : K) =
      ((acc.getD i 0 : ℕ) : K) + extraVal R v i := by
  have h1 : (((R.bitProducts.toList.map fun b => if b.eq = i then
      vals.getD b.left 0 * vals.getD b.right 0 + Spec.FieldRelation.modulus -
        vals.getD b.out 0 else 0).sum : ℕ) : K) =
      (R.bitProducts.toList.map fun b =>
        if b.eq = i then v b.left * v b.right - v b.out else 0).sum :=
    cast_sum_map _ _ (fun b => by
      by_cases h : b.eq = i
      · simp only [h, ↓reduceIte]
        rw [cast_add_sub hp _ (Nat.le_of_lt (hlt _)), Nat.cast_mul, hv, hv, hv]
      · simp only [h, ↓reduceIte, Nat.cast_zero]) _
  have hrow : ∀ (s : Relation.Selection) (row : Relation.SelectionRow),
      ((rowNat s.table vals row i : ℕ) : K) =
        (if row.eq = i then selVal v s.table row 0 else 0) +
          (if row.eq + 1 = i then selVal v s.table row 16 else 0) :=
    fun s row => rowNat_cast hp s.table vals v hv hlt row i
  have hsel : ∀ (s : Relation.Selection),
      (((s.rows.toList.map fun row => rowNat s.table vals row i).sum : ℕ) : K) =
        (s.rows.toList.map fun row => (if row.eq = i then selVal v s.table row 0 else 0) +
          (if row.eq + 1 = i then selVal v s.table row 16 else 0)).sum :=
    fun s => cast_sum_map _ _ (hrow s) _
  have h2 : (((R.selections.toList.map fun s =>
      (s.rows.toList.map fun row => rowNat s.table vals row i).sum).sum : ℕ) :
        K) =
      (R.selections.toList.map fun s => (s.rows.toList.map fun row =>
        (if row.eq = i then selVal v s.table row 0 else 0) +
          (if row.eq + 1 = i then selVal v s.table row 16 else 0)).sum).sum :=
    cast_sum_map _ _ hsel _
  rw [extraSums_getD R vals acc hi, Nat.cast_add, Nat.cast_add, h1, h2, extraVal, add_assoc]

end Ring

/-! ## The evaluator -/

/-- Two integers have the same cast exactly when they agree modulo the modulus of the
specification. -/
theorem natCast_eq_iff (a b : ℕ) : ((a : ℕ) : PallasBaseField) = b ↔
    a % Spec.FieldRelation.modulus = b % Spec.FieldRelation.modulus := by
  rw [modulus_eq]
  exact ZMod.natCast_eq_natCast_iff' a b PALLAS_BASE_CARD

/-- **The evaluator with the optional section decides `PallasHoldsExtra`.**
`R.evalFieldExtra pub grid` returns `true` if and only if every equation of `R`, with the bit
products and the selections of the optional section, has value zero in the Pallas base field,
on the public cells `pub` and on the integer of the bits of each slot. This holds for every
record. It relates the evaluator to the statement; it does not mention the specification. -/
theorem evalFieldExtra_iff (R : Relation) (pub : ℕ → ℕ) (grid : ByteArray) :
    R.evalFieldExtra pub grid = true ↔
      PallasHoldsExtra R (fun c => ((pub c : ℕ) : PallasBaseField)) (fun s =>
        ((((R.slots[s]?).map fun x => bitsVal (gridBits grid) x.bit x.width).getD 0 : ℕ) :
          PallasBaseField)) := by
  have hv : ∀ s, (((R.slotValues grid).getD s 0 : ℕ) : PallasBaseField) =
      ((((R.slots[s]?).map fun x => bitsVal (gridBits grid) x.bit x.width).getD 0 : ℕ) :
        PallasBaseField) := fun s => by rw [slotValues_getD, gridBits_eq]
  have hvr : ∀ s, ((((R.slotValues grid).map (· % Spec.FieldRelation.modulus)).getD s 0 : ℕ) :
      PallasBaseField) =
      ((((R.slots[s]?).map fun x => bitsVal (gridBits grid) x.bit x.width).getD 0 : ℕ) :
        PallasBaseField) := fun s => by rw [getD_map_modulus, cast_mod cast_modulus, hv]
  have hltr : ∀ s, ((R.slotValues grid).map (· % Spec.FieldRelation.modulus)).getD s 0 <
      Spec.FieldRelation.modulus := fun s => by
    rw [getD_map_modulus]
    exact Nat.mod_lt _ modulus_pos
  have key : ∀ i, i < R.equations.size →
      equationValExtra R (fun c => ((pub c : ℕ) : PallasBaseField)) (fun s =>
        ((((R.slots[s]?).map fun x => bitsVal (gridBits grid) x.bit x.width).getD 0 : ℕ) :
          PallasBaseField)) i =
        (((R.extraSums ((R.slotValues grid).map (· % Spec.FieldRelation.modulus))
          (R.fieldSums (R.slotValues grid))).getD i 0 : ℕ) : PallasBaseField) -
          (((R.publicSums pub).getD i 0 : ℕ) : PallasBaseField) := fun i hi => by
    rw [extraSums_cast cast_modulus R _ _ hvr hltr _ (by rw [size_fieldSums]; exact hi),
      fieldSums_cast R _ _ hv hi, publicSums_cast R pub hi, equationValExtra, equationVal]
    ring
  unfold Relation.evalFieldExtra PallasHoldsExtra
  dsimp +zetaHave only
  rw [List.all_eq_true]
  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · rw [key i hi, sub_eq_zero]
    exact (natCast_eq_iff _ _).mpr (beq_iff_eq.mp (h i (List.mem_range.mpr hi)))
  · have hi' := List.mem_range.mp hi
    have := h i hi'
    rw [key i hi', sub_eq_zero] at this
    rw [beq_iff_eq]
    exact (natCast_eq_iff _ _).mp this

end PQZcash.Hinoki.ZK.RelationModel
