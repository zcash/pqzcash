module

public import PQZcash.Hinoki.ZK.PlacementSColumns

@[expose] public section

/-!
# A reader of the opened columns by slices of the later rows

`PlacementSColumns.lean` asks for a `ColumnReader`: a public function that reads, from the later
rows of an opening, the committed column at each opened position. This file builds the reader that
a verifier runs. It takes slices of the vector of later rows at offsets that the geometry fixes,
and solves the lane that the opened columns of level 1 omit from the final message (`final_rows`,
`pcs/beep/mod.rs:612-651`).

## The reader

The later rows are, in order: the rounds of level 0 and the binding evaluations at the switch
(`offset₀ G` values), the opened columns of level 0 (`2 ^ lanes₀` values for each query), the
rounds of level 1, the final message (`finalWords` values, from `offsetFinal G`), and the opened
columns of level 1
(`2 ^ lanes₁ - 1` values for each query, from `offset₁ G`). `sliceColumn` reads the list of these
values.

* At a position `j` of the first tree it takes the first query `a` of level 0 with
  `pos₀ a = j` and returns `slice₀`: block `a` of the opened columns of level 0.
* At a position `j` of the second tree it takes the first query `a` of level 1 with
  `pos₁ a = j` and returns `fullColumn₁`: block `a` of the opened columns of level 1, with the
  omitted lane put back at its flat index `om = omittedIdx x`. Its value is
  `(column₁ a final - ∑ i ≠ om, eqAt x i * v i) / eqAt x om`, for the final message `final` and
  the sent lanes `v`.
* At a position that no query opens it returns `[]`.

The reader does not read the final public state of the prefix, and it reads the coins through
`column₁`, `level₁.x`, `pos₀` and `pos₁` only. A lane is addressed by its flat index, a number
below `2 ^ L` (`laneAt`, `omittedIdx`, `eqAt`), so that `sliceColumn` and every definition under
it depend on no axiom but `propext` and `Quot.sound`. `lanesC`, `Fold.eqTable` and
`Geometry.laterCount` reach `Classical.choice` through proofs inside Mathlib's `Fin.fintype`.
The type of `ColumnReader.columnOf` mentions `Geometry.laterCount`, and the two laws are proofs,
so `ColumnReader.ofSlices` itself is a plain definition that is pinned with `+choice`.

## Results

* `lanesC_eq_map_range`, `laneAt_omittedIdx`, `erase_omittedC`, `eqAt_eq`: the lanes, the
  omitted lane and the equality weights by flat index are those of `lanesC`, `omittedC` and
  `Fold.eqTable`.
* `slice₀_LmapC`, `sliceFinal_LmapC`, `slice₁_LmapC`: the three slices of the later rows of a
  word are the opened columns of level 0, the final message and the sent lanes of level 1.
* `fullColumn₁_eq`: the omitted lane is recovered, in characteristic two.
* `ColumnReader.ofSlices`: the reader, for every code that the frame reads (`ColumnCode.Reads`),
  in characteristic two. There is no hypothesis on the positions: two queries at one position
  have the same column, since `Reads` makes both the functional of that position.

## What is not covered

* That the code of the Rust is a `ColumnCode` that the frame reads.
* The Rust opens the columns of level 0 inside the loop of level 1 (`pcs/beep/mod.rs:913-932`).
  Here every column is read from the final response.
* The paths of the two trees. The reader gives columns, and the format hashes them.
* That the laws of the simulated view are computable: they are `PMF`s. What is pinned is that
  the reading of a view has no component defined by choice.
-/

namespace PQZcash.Hinoki.ZK.CompactS

open Disclosures Interactive LayoutS Fold Level

/-! ## Blocks of a list -/

section Lists

variable {α β : Type*}

/-- Block `a` of a concatenation of `q` blocks of length `n`, by its offset. -/
theorem drop_take_flatMap_finRange (n : ℕ) : ∀ {q : ℕ} (g : Fin q → List α),
    (∀ i, (g i).length = n) → ∀ (a : Fin q) (tl : List α),
      ((((List.finRange q).flatMap g) ++ tl).drop (a * n)).take n = g a
  | 0, _, _, a, _ => a.elim0
  | q + 1, g, hg, a, tl => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.append_assoc]
    refine Fin.cases ?_ (fun a' => ?_) a
    · rw [Fin.val_zero, Nat.zero_mul, List.drop_zero, List.take_left' (hg 0)]
    · rw [Fin.val_succ, Nat.add_mul, Nat.one_mul, Nat.add_comm, ← List.drop_drop,
        List.drop_left' (hg 0)]
      exact drop_take_flatMap_finRange n (fun i => g i.succ) (fun i => hg _) a' tl

/-- The values `len` from offset `off` on, for a list that has a block of length `len` after
`off` entries. -/
theorem take_drop_block {pre l tl : List α} {off len : ℕ} (hpre : pre.length = off)
    (hl : l.length = len) : ((pre ++ (l ++ tl)).drop off).take len = l := by
  rw [List.drop_left' hpre, List.take_left' hl]

/-- Entry `i` of a list, found in the list without its entry `om`: at `i` before `om`, and at
`i - 1` after it. -/
theorem getD_map_eraseIdx (l : List α) (f : α → β) (d : β) {om i : ℕ} (hi : i < l.length)
    (hne : i ≠ om) :
    ((l.eraseIdx om).map f).getD (if i < om then i else i - 1) d = f l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eraseIdx]
  by_cases h : i < om
  · simp only [h, ↓reduceIte, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  · have h1 : ¬ i - 1 < om := by omega
    have h2 : i - 1 + 1 = i := by omega
    simp only [h, h1, ↓reduceIte, h2, List.getElem?_eq_getElem hi, Option.map_some,
      Option.getD_some]

/-- A sum over the numbers below `n`, with the term at `om` taken out. -/
theorem sum_map_range_split {M : Type*} [AddCommMonoid M] (g : ℕ → M) (om : ℕ) :
    ∀ n, om < n → ((List.range n).map g).sum =
      g om + ((List.range n).map fun i => if i = om then 0 else g i).sum
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append,
      List.map_singleton, List.map_singleton, List.sum_singleton, List.sum_singleton]
    by_cases hn : n = om
    · have hmap : ((List.range n).map fun i => if i = om then 0 else g i) =
          (List.range n).map g := List.map_congr_left fun i hi => by
        rw [ite_eq_right]
        have := List.mem_range.mp hi
        omega
      rw [hmap, ite_eq_left hn, add_zero, hn, add_comm]
    · rw [sum_map_range_split g om n (by omega), ite_eq_right hn, add_assoc]

/-- The first index that satisfies a test, when one does. -/
theorem exists_find?_finRange {n : ℕ} (p : Fin n → Bool) (a : Fin n) (ha : p a = true) :
    ∃ a', (List.finRange n).find? p = some a' ∧ p a' = true := by
  cases h : (List.finRange n).find? p with
  | none =>
    have := List.find?_eq_none.mp h a (List.mem_finRange a)
    exact absurd ha this
  | some a' => exact ⟨a', rfl, List.find?_some h⟩

end Lists

/-! ## Lanes by their flat index -/

section Lanes

variable {B : Type} [Field B] [DecidableEq B] {L : ℕ}

/-- The lane with flat index `i`: bit `b` of the lane is bit `b` of `i`. -/
def laneAt (L i : ℕ) : Fin L → Fin 2 := fun b => ⟨i / 2 ^ (b : ℕ) % 2, Nat.mod_lt _ Nat.two_pos⟩

/-- Below `2 ^ L`, `laneAt` is the inverse of the bits-to-number equivalence
`finFunctionFinEquiv`. The bridge between the flat index and Mathlib's sums over lanes. -/
theorem laneAt_val (i : Fin (2 ^ L)) : laneAt L i = finFunctionFinEquiv.symm i := by
  funext b
  refine Fin.ext ?_
  rw [finFunctionFinEquiv_symm_apply_val]
  rfl

/-- The lanes in the order of the flat index are the lanes of the indices `0, …, 2 ^ L - 1`. -/
theorem lanesC_eq_map_range (L : ℕ) : lanesC L = (List.range (2 ^ L)).map (laneAt L) := by
  rw [lanesC, ← List.map_coe_finRange_eq_range, List.map_map]
  exact List.map_congr_left fun i _ => (laneAt_val i).symm

/-- Entry `i` of the lanes in the order of the flat index is the lane of index `i`. -/
theorem getElem_lanesC {i : ℕ} (h : i < (lanesC L).length) : (lanesC L)[i] = laneAt L i := by
  simp only [lanesC_eq_map_range, List.getElem_map, List.getElem_range]

omit [DecidableEq B] in
/-- A sum over the lanes, in the order of the flat index. -/
theorem sum_lanes_eq (f : (Fin L → Fin 2) → B) :
    ∑ lam, f lam = ((List.range (2 ^ L)).map fun i => f (laneAt L i)).sum := by
  rw [← Equiv.sum_comp finFunctionFinEquiv.symm f, Fin.sum_univ_def,
    ← List.map_coe_finRange_eq_range, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun i _ => by
    rw [Function.comp_apply, laneAt_val])

/-- The flat index of the lane that the opened columns of level 1 omit: bit `b` is set when the fold
challenge of that bit is `1`. -/
def omittedIdx (x : Fin L → B) : ℕ :=
  ((List.finRange L).map fun b => if x b = 1 then 2 ^ (b : ℕ) else 0).sum

/-- `omittedIdx x` is the number whose bits are the omitted lane `omittedC x`. -/
theorem omittedIdx_eq (x : Fin L → B) :
    omittedIdx x = (finFunctionFinEquiv (omittedC x) : Fin (2 ^ L)) := by
  rw [finFunctionFinEquiv_apply_val, Fin.sum_univ_def, omittedIdx]
  refine congrArg List.sum (List.map_congr_left fun b _ => ?_)
  unfold omittedC
  split_ifs <;> simp

/-- The omitted lane's index is a valid lane index, below `2 ^ L`. -/
theorem omittedIdx_lt (x : Fin L → B) : omittedIdx x < 2 ^ L := by
  rw [omittedIdx_eq]
  exact Fin.isLt _

/-- The lane of `omittedIdx` is the omitted lane. -/
theorem laneAt_omittedIdx (x : Fin L → B) : laneAt L (omittedIdx x) = omittedC x := by
  rw [omittedIdx_eq, laneAt_val, Equiv.symm_apply_apply]

/-- The lanes without the omitted one are the list of lanes without its entry at
`omittedIdx`. -/
theorem erase_omittedC (x : Fin L → B) :
    (lanesC L).erase (omittedC x) = (lanesC L).eraseIdx (omittedIdx x) := by
  have h : omittedIdx x < (lanesC L).length := by
    rw [length_lanesC]
    exact omittedIdx_lt x
  rw [← (nodup_lanesC L).erase_getElem _ h, getElem_lanesC, laneAt_omittedIdx]

/-- The equality weight of the lane with flat index `i`, as a product over the bits. -/
def eqAt (x : Fin L → B) (i : ℕ) : B :=
  ((List.finRange L).map fun b => eqBit (x b) (laneAt L i b)).prod

omit [DecidableEq B] in
/-- `eqAt x i` is the equality weight `eqTable x` of the lane with flat index `i`. -/
theorem eqAt_eq (x : Fin L → B) (i : ℕ) : eqAt x i = eqTable x (laneAt L i) := by
  rw [eqAt, eqTable, Fin.prod_univ_def]

end Lanes

/-! ## The slices -/

section Slices

variable {B : Type} [Field B] [DecidableEq B] {G : Geometry}

/-- The number of later rows before the opened columns of level 0: the rounds of level 0 and
the binding evaluations at the switch. -/
def offset₀ (G : Geometry) : ℕ :=
  ((List.finRange G.lanes₀).map fun k => 2 * G.deep₀ k + 2).sum + G.switchPins

/-- The number of later rows before the final message. -/
def offsetFinal (G : Geometry) : ℕ :=
  offset₀ G + G.queries₀ * 2 ^ G.lanes₀ +
    ((List.finRange G.lanes₁).map fun k => 2 * G.deep₁ k + 2).sum

/-- The number of later rows before the opened columns of level 1. -/
def offset₁ (G : Geometry) : ℕ := offsetFinal G + G.finalWords

/-- Block `a` of the opened columns of level 0, from the values of the later rows. -/
def slice₀ (G : Geometry) (vals : List B) (a : Fin G.queries₀) : List B :=
  (vals.drop (offset₀ G + a * 2 ^ G.lanes₀)).take (2 ^ G.lanes₀)

/-- The final message, from the values of the later rows. -/
def sliceFinal (G : Geometry) (vals : List B) : Final B G :=
  fun i => ((vals.drop (offsetFinal G)).take G.finalWords).getD i 0

/-- Block `a` of the opened columns of level 1, from the values of the later rows: every lane but
the omitted one. -/
def slice₁ (G : Geometry) (vals : List B) (a : Fin G.queries₁) : List B :=
  (vals.drop (offset₁ G + a * (2 ^ G.lanes₁ - 1))).take (2 ^ G.lanes₁ - 1)

/-- The value of the lane with flat index `i` among the sent lanes `sl`, which lack the lane
with flat index `om`. -/
def sentAt (om : ℕ) (sl : List B) (i : ℕ) : B := sl.getD (if i < om then i else i - 1) 0

/-- Column `a` of level 1 on every lane, in the order of the flat index, from the final message
and the lanes `sl` that were sent. The omitted lane is solved from the value of the column on the
final message (`final_rows`, `pcs/beep/mod.rs:612-651`). -/
def fullColumn₁ (κ : Coins B G) (a : Fin G.queries₁) (final : Final B G) (sl : List B) : List B :=
  (List.range (2 ^ G.lanes₁)).map fun i =>
    if i = omittedIdx κ.level₁.x then
      (κ.column₁ a final - ((List.range (2 ^ G.lanes₁)).map fun i' =>
        if i' = omittedIdx κ.level₁.x then 0 else
          eqAt κ.level₁.x i' * sentAt (omittedIdx κ.level₁.x) sl i').sum) /
        eqAt κ.level₁.x (omittedIdx κ.level₁.x)
    else sentAt (omittedIdx κ.level₁.x) sl i

variable (κ : Coins B G) (ℓ' : Module.Dual B (Words B G)) (word : Words B G)

/-- The values of the later rows of a word, in the six parts of `laterRowsC`. -/
theorem ofFn_LmapC_parts :
    List.ofFn (LmapC κ ℓ' word) =
      (foldRows (level₀ κ) (weight₀ κ ℓ') ++ switchRows κ).map (fun φ => φ word) ++
        ((openColumns₀C κ).map (fun φ => φ word) ++
          (((foldRows κ.level₁ (weight₁ κ ℓ')).map (· ∘ₗ fold₀ κ)).map (fun φ => φ word) ++
            ((finalRows κ).map (fun φ => φ word) ++ (openColumns₁C κ).map fun φ => φ word))) := by
  rw [ofFn_LmapC, laterRowsC]
  simp only [List.map_append, List.append_assoc]

omit [DecidableEq B] in
/-- The rows before the opened columns of level 0, the rounds of level 0 and the binding
evaluations at the switch, are `offset₀ G` in number. The offset at which `slice₀_LmapC` cuts. -/
theorem length_pre₀ :
    ((foldRows (level₀ κ) (weight₀ κ ℓ') ++ switchRows κ).map fun φ => φ word).length =
      offset₀ G := by
  simp only [List.length_map, List.length_append, length_foldRows, switchRows,
    List.length_finRange, offset₀, Fin.sum_univ_def]

omit [DecidableEq B] in
/-- The values of the opened columns of level 0 on a word, query by query. -/
theorem openColumns₀C_map :
    (openColumns₀C κ).map (fun φ => φ word) = (List.finRange G.queries₀).flatMap fun a =>
      (lanesC G.lanes₀).map fun lam => evalPt (κ.column₀ a) (word lam) := by
  simp only [openColumns₀C, List.map_flatMap, List.map_map]
  rfl

/-- The values of the opened columns of level 1 on a word, query by query. -/
theorem openColumns₁C_map :
    (openColumns₁C κ).map (fun φ => φ word) = (List.finRange G.queries₁).flatMap fun a =>
      ((lanesC G.lanes₁).erase (omittedC κ.level₁.x)).map fun lam =>
        κ.column₁ a (fold₀ κ word lam) := by
  simp only [openColumns₁C, List.map_flatMap, List.map_map]
  rfl

/-- **Block `a` of the opened columns of level 0 is a slice of the later rows.** The slice
`slice₀` of the later rows of a word holds the column `column₀ a` on every lane of the word, in the
order of the flat index. -/
theorem slice₀_LmapC (a : Fin G.queries₀) :
    slice₀ G (List.ofFn (LmapC κ ℓ' word)) a =
      (lanesC G.lanes₀).map fun lam => evalPt (κ.column₀ a) (word lam) := by
  rw [slice₀, ofFn_LmapC_parts, ← List.drop_drop, List.drop_left' (length_pre₀ κ ℓ' word),
    openColumns₀C_map]
  exact drop_take_flatMap_finRange (2 ^ G.lanes₀) _
    (fun i => by rw [List.length_map, length_lanesC]) a _

/-- **The final message is a slice of the later rows.** -/
theorem sliceFinal_LmapC :
    sliceFinal G (List.ofFn (LmapC κ ℓ' word)) = fold₁ κ (fold₀ κ word) := by
  have hfin : (finalRows κ).map (fun φ => φ word) = List.ofFn (fold₁ κ (fold₀ κ word)) := by
    rw [finalRows, List.map_map, List.ofFn_eq_map]
    rfl
  have hpre : ((foldRows (level₀ κ) (weight₀ κ ℓ') ++ switchRows κ).map (fun φ => φ word) ++
      ((openColumns₀C κ).map (fun φ => φ word) ++
        ((foldRows κ.level₁ (weight₁ κ ℓ')).map (· ∘ₗ fold₀ κ)).map fun φ => φ word)).length =
      offsetFinal G := by
    simp only [List.length_append, List.length_map, length_foldRows, openColumns₀C, switchRows,
      List.length_flatMap, length_lanesC, List.map_const', List.sum_replicate,
      List.length_finRange, smul_eq_mul, offsetFinal, offset₀, Fin.sum_univ_def, Nat.add_assoc]
  funext i
  rw [sliceFinal, ofFn_LmapC_parts, ← List.append_assoc _ _ (_ ++ _),
    ← List.append_assoc _ _ (_ ++ _), List.append_assoc ((List.map _ _)) (List.map _ _),
    take_drop_block hpre (by rw [List.length_map, finalRows, List.length_map,
      List.length_finRange]), hfin]
  exact getD_ofFn _ _ i.isLt

/-- **Block `a` of the opened columns of level 1 is a slice of the later rows.** The slice
`slice₁` of the later rows of a word holds the column `column₁ a` on every lane of the fold of the
word but the omitted one, in the order of the flat index. -/
theorem slice₁_LmapC (a : Fin G.queries₁) :
    slice₁ G (List.ofFn (LmapC κ ℓ' word)) a =
      ((lanesC G.lanes₁).erase (omittedC κ.level₁.x)).map fun lam =>
        κ.column₁ a (fold₀ κ word lam) := by
  have hpre : ((foldRows (level₀ κ) (weight₀ κ ℓ') ++ switchRows κ).map (fun φ => φ word) ++
      ((openColumns₀C κ).map (fun φ => φ word) ++
        (((foldRows κ.level₁ (weight₁ κ ℓ')).map (· ∘ₗ fold₀ κ)).map (fun φ => φ word) ++
          (finalRows κ).map fun φ => φ word))).length = offset₁ G := by
    simp only [List.length_append, List.length_map, length_foldRows, openColumns₀C, switchRows,
      List.length_flatMap, length_lanesC, List.map_const', List.sum_replicate,
      List.length_finRange, smul_eq_mul, offset₁, offsetFinal, offset₀, finalRows,
      Fin.sum_univ_def, Nat.add_assoc]
  have hsplit : List.ofFn (LmapC κ ℓ' word) =
      ((foldRows (level₀ κ) (weight₀ κ ℓ') ++ switchRows κ).map (fun φ => φ word) ++
        ((openColumns₀C κ).map (fun φ => φ word) ++
          (((foldRows κ.level₁ (weight₁ κ ℓ')).map (· ∘ₗ fold₀ κ)).map (fun φ => φ word) ++
            (finalRows κ).map fun φ => φ word))) ++
        ((openColumns₁C κ).map (fun φ => φ word) ++ []) := by
    rw [ofFn_LmapC_parts]
    simp only [List.append_assoc, List.append_nil]
  rw [slice₁, hsplit, ← List.drop_drop, List.drop_left' hpre, openColumns₁C_map]
  exact drop_take_flatMap_finRange (2 ^ G.lanes₁ - 1) _
    (fun i => by rw [List.length_map, length_erase_lanesC]) a _

/-- **The omitted lane is recovered.** From the final message of a message `mid` of level 1 and
the values of the column `column₁ a` on the lanes of `mid` other than the omitted one,
`fullColumn₁` gives the values of the column on every lane, in the order of the flat index. The
omitted lane has a nonzero equality weight (`eqTable_omitted_ne_zero`), which needs
characteristic two. -/
theorem fullColumn₁_eq [CharP B 2] (a : Fin G.queries₁) (mid : Mid B G) :
    fullColumn₁ κ a (fold₁ κ mid)
        (((lanesC G.lanes₁).erase (omittedC κ.level₁.x)).map fun lam => κ.column₁ a (mid lam)) =
      (lanesC G.lanes₁).map fun lam => κ.column₁ a (mid lam) := by
  have hv : ∀ i, i < 2 ^ G.lanes₁ → i ≠ omittedIdx κ.level₁.x →
      sentAt (omittedIdx κ.level₁.x)
        (((lanesC G.lanes₁).erase (omittedC κ.level₁.x)).map fun lam => κ.column₁ a (mid lam)) i =
        κ.column₁ a (mid (laneAt G.lanes₁ i)) := fun i hi hne => by
    have hi' : i < (lanesC G.lanes₁).length := by rwa [length_lanesC]
    rw [sentAt, erase_omittedC, getD_map_eraseIdx _ _ _ hi' hne, getElem_lanesC]
  have h0 : eqAt κ.level₁.x (omittedIdx κ.level₁.x) ≠ 0 := by
    rw [eqAt_eq, laneAt_omittedIdx, omittedC_eq]
    exact eqTable_omitted_ne_zero _
  have hsum : κ.column₁ a (fold₁ κ mid) =
      eqAt κ.level₁.x (omittedIdx κ.level₁.x) * κ.column₁ a (mid (omittedC κ.level₁.x)) +
        ((List.range (2 ^ G.lanes₁)).map fun i => if i = omittedIdx κ.level₁.x then 0 else
          eqAt κ.level₁.x i * κ.column₁ a (mid (laneAt G.lanes₁ i))).sum := by
    rw [fold₁, foldN_apply, map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [sum_lanes_eq, sum_map_range_split _ _ _ (omittedIdx_lt κ.level₁.x), laneAt_omittedIdx]
    simp only [eqAt_eq, laneAt_omittedIdx]
  have hR : ((lanesC G.lanes₁).map fun lam => κ.column₁ a (mid lam)) =
      (List.range (2 ^ G.lanes₁)).map fun i => κ.column₁ a (mid (laneAt G.lanes₁ i)) := by
    rw [lanesC_eq_map_range, List.map_map]
    rfl
  rw [hR, fullColumn₁]
  refine List.map_congr_left fun i hi => ?_
  have hi' : i < 2 ^ G.lanes₁ := List.mem_range.mp hi
  by_cases hom : i = omittedIdx κ.level₁.x
  · have hrest : ((List.range (2 ^ G.lanes₁)).map fun i' =>
        if i' = omittedIdx κ.level₁.x then 0 else eqAt κ.level₁.x i' *
          sentAt (omittedIdx κ.level₁.x) (((lanesC G.lanes₁).erase (omittedC κ.level₁.x)).map
            fun lam => κ.column₁ a (mid lam)) i') =
        (List.range (2 ^ G.lanes₁)).map fun i' => if i' = omittedIdx κ.level₁.x then 0 else
          eqAt κ.level₁.x i' * κ.column₁ a (mid (laneAt G.lanes₁ i')) :=
      List.map_congr_left fun i' hi' => by
        by_cases h : i' = omittedIdx κ.level₁.x
        · rw [ite_eq_left h, ite_eq_left h]
        · rw [ite_eq_right h, ite_eq_right h, hv i' (List.mem_range.mp hi') h]
    rw [ite_eq_left hom, hrest, hsum, add_sub_cancel_right, mul_div_cancel_left₀ _ h0, hom,
      laneAt_omittedIdx]
  · rw [ite_eq_right hom, hv i hi' hom]

end Slices

/-! ## The reader -/

section Reader

variable {B : Type} [Field B] [DecidableEq B] {G : Geometry} {Hd OC Pub : Type*} {m₁ m₂ : ℕ}

/-- The column at a position, from the values of the later rows: the slice of the first query
that opens the position, with the omitted lane put back at level 1, and `[]` at a position
that no query opens. It reads the coins `κ` through `column₁` and `level₁.x`. -/
def sliceColumn (K : ColumnCode B G Hd OC m₁ m₂) (κ : Hd → OC → Coins B G) (hd : Hd) (oc : OC)
    (vals : List B) (j : Fin (m₁ + m₂)) : List B :=
  if (j : ℕ) < m₁ then
    (((List.finRange G.queries₀).find? fun a => decide ((K.pos₀ hd oc a : ℕ) = j)).map
      fun a => slice₀ G vals a).getD []
  else
    (((List.finRange G.queries₁).find? fun a => decide ((K.pos₁ hd oc a : ℕ) = j - m₁)).map
      fun a => fullColumn₁ (κ hd oc) a (sliceFinal G vals) (slice₁ G vals a)).getD []

/-- **The reader by slices.** For every code that the frame reads, in characteristic two,
`sliceColumn` at the coins of the frame and the list of the later rows is a reader of the opened
columns: at a queried position it returns the committed column. It is a plain definition: no
word is chosen, and the final public state is not read. Two queries at one position give the same
column, because `hK` makes each of them the functional of the position, so there is no hypothesis
on the positions. -/
def ColumnReader.ofSlices [CharP B 2] (K : ColumnCode B G Hd OC m₁ m₂) (F : Frame B G Hd OC)
    (ext : Pub → Module.Dual B (Words B G)) (hK : K.Reads F) : ColumnReader K F ext where
  columnOf hd _ oc rest j := sliceColumn K F.coins hd oc (List.ofFn rest) j
  columnOf₀ hd pub oc word a := by
    obtain ⟨a', hfind, ha'⟩ := exists_find?_finRange
      (fun b => decide ((K.pos₀ hd oc b : ℕ) =
        (Fin.castAdd m₂ (K.pos₀ hd oc a) : Fin (m₁ + m₂)))) a (decide_eq_true rfl)
    have hpos : K.pos₀ hd oc a' = K.pos₀ hd oc a := Fin.ext (of_decide_eq_true ha')
    have hlt : ((Fin.castAdd m₂ (K.pos₀ hd oc a) : Fin (m₁ + m₂)) : ℕ) < m₁ :=
      (K.pos₀ hd oc a).isLt
    rw [sliceColumn, ite_eq_left hlt, hfind, Option.map_some, Option.getD_some,
      slice₀_LmapC, hK.1 hd oc a', hpos]
    rfl
  columnOf₁ hd pub oc word a := by
    have hsub : ((Fin.natAdd m₁ (K.pos₁ hd oc a) : Fin (m₁ + m₂)) : ℕ) - m₁ =
        K.pos₁ hd oc a := by
      rw [Fin.val_natAdd, Nat.add_sub_cancel_left]
    obtain ⟨a', hfind, ha'⟩ := exists_find?_finRange
      (fun b => decide ((K.pos₁ hd oc b : ℕ) =
        ((Fin.natAdd m₁ (K.pos₁ hd oc a) : Fin (m₁ + m₂)) : ℕ) - m₁)) a
      (decide_eq_true hsub.symm)
    have hpos : K.pos₁ hd oc a' = K.pos₁ hd oc a :=
      Fin.ext ((of_decide_eq_true ha').trans hsub)
    have hnot : ¬ ((Fin.natAdd m₁ (K.pos₁ hd oc a) : Fin (m₁ + m₂)) : ℕ) < m₁ := by
      rw [Fin.val_natAdd]
      omega
    rw [sliceColumn, ite_eq_right hnot, hfind, Option.map_some, Option.getD_some,
      sliceFinal_LmapC, slice₁_LmapC, fullColumn₁_eq, hK.2 hd oc a', hpos]
    rfl

end Reader

end PQZcash.Hinoki.ZK.CompactS
