module

public import Mathlib.Data.List.GetD
public import PQZcash.Hinoki.ZK.Checks

@[expose] public section

/-!
# The clear opening sumcheck on tables

The opening sumcheck of `pcs/ring_switch/mod.rs` proves a claim `∑ i, A i * B i = c` about two
tables: `A` holds the public weight of each committed bit and `B` the bits. This file has the
algebra of its clear run, without masks. The source is `zakura-core/common` at `aebabca8`.

## The objects

* A table is a function `ℕ → K`. Only its entries below a power of two are summed.
* `foldLow x A` binds the lowest index bit to `x`: entry `i` becomes
  `A (2 i) + x (A (2 i) + A (2 i + 1))`. It is `bind` of `ring_switch/mod.rs:452-457`.
* `foldAll point A` binds the bits from the lowest up, one for each coordinate.
* `cubeSum m A B` is `∑ i < 2 ^ m, A i * B i`.
* `roundCoeffs m A B` are the two coefficients that a round sends for tables with `2 ^ (m + 1)`
  entries (`round`, `ring_switch/mod.rs:428-446`).
* `eqAt point i` is the weight of entry `i` at `point`: the product over the bits of `i` of the
  coordinate or of one plus the coordinate.

## What is proved

* `binaryUpdate_cubeSum`: in characteristic two, `Mask.binaryUpdate` of the sum and the round
  coefficients is the sum of the two folded tables. So an honest round keeps the claim true.
* `foldAll_zero`: after all coordinates, entry zero is `∑ i, eqAt point i * A i`.
* `eqTable_getD`: `eqAt` is the entry of `eqTable`, the table that the Rust builds
  (`binary_field.rs:334-345`).
* `eqAt_append`: the weight at a point of two parts is the product of the weights of the low and
  the high index bits.

Nothing here mentions a prover or a schedule. `ClaimLocal.lean` uses these lemmas for the opening
rounds of the Recovery replay.
-/

namespace PQZcash.Hinoki.ZK.Checks

open Finset

section Tables

variable {K : Type} [CommRing K]

/-- Bind the lowest index bit of the table `A` to `x` (`bind`, `ring_switch/mod.rs:452-457`). -/
def foldLow (x : K) (A : ℕ → K) : ℕ → K :=
  fun i => A (2 * i) + x * (A (2 * i) + A (2 * i + 1))

/-- Bind the index bits from the lowest up to the coordinates of `point`. -/
def foldAll (point : List K) (A : ℕ → K) : ℕ → K :=
  point.foldl (fun A x => foldLow x A) A

/-- The sum of the products of the first `2 ^ m` entries. -/
def cubeSum (m : ℕ) (A B : ℕ → K) : K :=
  ∑ i ∈ range (2 ^ m), A i * B i

/-- The two coefficients of a round on tables with `2 ^ (m + 1)` entries: the value at zero and
the quadratic coefficient of the round polynomial (`round`, `ring_switch/mod.rs:428-446`). -/
def roundCoeffs (m : ℕ) (A B : ℕ → K) : Fin 2 → K :=
  ![∑ i ∈ range (2 ^ m), A (2 * i) * B (2 * i),
    ∑ i ∈ range (2 ^ m), (A (2 * i) + A (2 * i + 1)) * (B (2 * i) + B (2 * i + 1))]

/-- The weight of entry `i` at `point`. The first coordinate belongs to the lowest bit of `i`. An
index with a bit beyond the coordinates has weight zero. -/
def eqAt : List K → ℕ → K
  | [], i => if i = 0 then 1 else 0
  | x :: xs, i => (if i % 2 = 0 then 1 + x else x) * eqAt xs (i / 2)

/-- One more coordinate folds once more. -/
theorem foldAll_concat (point : List K) (x : K) (A : ℕ → K) :
    foldAll (point ++ [x]) A = foldLow x (foldAll point A) := by
  simp [foldAll]

/-- A sum over `2 * N` entries is the sum over the `N` pairs of neighbours. -/
theorem sum_range_two_mul {M : Type} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ i ∈ range (2 * N), f i = ∑ i ∈ range N, (f (2 * i) + f (2 * i + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 from by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

/-- **An honest round keeps the sum.** In characteristic two, `Mask.binaryUpdate` at the
challenge `x`, of the sum of `2 ^ (m + 1)` products and the two round coefficients, is the sum of
the `2 ^ m` products of the folded tables. -/
theorem binaryUpdate_cubeSum [CharP K 2] (m : ℕ) (x : K) (A B : ℕ → K) :
    Mask.binaryUpdate x (cubeSum (m + 1) A B) (roundCoeffs m A B 0) (roundCoeffs m A B 1) =
      cubeSum m (foldLow x A) (foldLow x B) := by
  simp only [cubeSum, roundCoeffs, Matrix.cons_val_zero, Matrix.cons_val_one, pow_succ,
    mul_comm (2 ^ m) 2, sum_range_two_mul, Mask.binaryUpdate, foldLow, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  linear_combination (x * A (2 * i + 1) * B (2 * i + 1)) * CharTwo.two_eq_zero (R := K)

/-- An index beyond the coordinates has weight zero. -/
theorem eqAt_of_le (point : List K) {i : ℕ} (h : 2 ^ point.length ≤ i) : eqAt point i = 0 := by
  induction point generalizing i with
  | nil =>
    have : i ≠ 0 := by simp at h; omega
    simp [eqAt, this]
  | cons x xs ih =>
    rw [eqAt, ih (by rw [List.length_cons, pow_succ] at h; omega), mul_zero]

/-- **Entry zero after all folds.** It is the sum of the entries with the weights `eqAt`. -/
theorem foldAll_zero (point : List K) (A : ℕ → K) :
    foldAll point A 0 = ∑ i ∈ range (2 ^ point.length), eqAt point i * A i := by
  induction point generalizing A with
  | nil => simp [foldAll, eqAt]
  | cons x xs ih =>
    have h := ih (foldLow x A)
    simp only [foldAll, List.foldl_cons] at h ⊢
    rw [h, List.length_cons, pow_succ, mul_comm, sum_range_two_mul]
    refine sum_congr rfl fun i _ => ?_
    have h1 : (2 * i + 1) % 2 = 1 := by omega
    have h2 : (2 * i + 1) / 2 = i := by omega
    simp only [eqAt, foldLow, Nat.mul_mod_right, ↓reduceIte, h1, h2, Nat.one_ne_zero,
      Nat.mul_div_cancel_left i Nat.two_pos]
    ring

/-- **The weight at a point of two parts.** The low index bits take the coordinates `lo` and the
high bits the coordinates `hi`. -/
theorem eqAt_append (lo hi : List K) (i : ℕ) :
    eqAt (lo ++ hi) i = eqAt lo (i % 2 ^ lo.length) * eqAt hi (i / 2 ^ lo.length) := by
  induction lo generalizing i with
  | nil => simp [eqAt, Nat.mod_one]
  | cons x lo ih =>
    rw [List.cons_append, eqAt, ih, eqAt, List.length_cons, pow_succ, mul_comm (2 ^ lo.length) 2,
      Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl),
      mul_assoc]

/-- The weight at a point of two parts, for an index given by its high and its low part. -/
theorem eqAt_append_add (lo hi : List K) (j k : ℕ) (hk : k < 2 ^ lo.length) :
    eqAt (lo ++ hi) (j * 2 ^ lo.length + k) = eqAt lo k * eqAt hi j := by
  rw [eqAt_append, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hk, Nat.zero_add]

/-! ### The table of the Rust -/

/-- The equality table with one more coordinate: the table times one plus the coordinate, then
the table times the coordinate. -/
theorem eqTable_concat (point : List K) (x : K) :
    eqTable (point ++ [x]) =
      (eqTable point).map (fun a => a + a * x) ++ (eqTable point).map fun a => a * x := by
  simp [eqTable]

/-- The equality table has one entry for each index. -/
theorem eqTable_length (point : List K) : (eqTable point).length = 2 ^ point.length := by
  induction point using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [eqTable_concat, List.length_append, List.length_map, List.length_map, ih,
      List.length_append, List.length_singleton, pow_succ]
    omega

/-- The weights at a point with one coordinate. -/
theorem eqAt_singleton (x : K) (j : ℕ) :
    eqAt [x] j = if j = 0 then 1 + x else if j = 1 then x else 0 := by
  rcases j with _ | _ | j
  · simp [eqAt]
  · simp [eqAt]
  · have h : (j + 1 + 1) / 2 ≠ 0 := by omega
    simp [eqAt, h]

/-- An entry of a mapped list, for a map that keeps zero. -/
theorem getD_map_zero {α β : Type} [Zero α] [Zero β] (f : α → β) (hf : f 0 = 0) (l : List α)
    (i : ℕ) : (l.map f).getD i 0 = f (l.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp [hf]

/-- **`eqAt` is the entry of the equality table of the Rust**, and zero beyond its end. -/
theorem eqTable_getD (point : List K) (i : ℕ) : (eqTable point).getD i 0 = eqAt point i := by
  induction point using List.reverseRecOn generalizing i with
  | nil => rcases i with _ | i <;> simp [eqTable, eqAt]
  | append_singleton xs x ih =>
    have hl := eqTable_length xs
    have hf : (fun a : K => a + a * x) 0 = 0 := by simp
    have hg : (fun a : K => a * x) 0 = 0 := by simp
    rw [eqTable_concat, eqAt_append, eqAt_singleton]
    rcases Nat.lt_or_ge i (2 ^ xs.length) with hi | hi
    · rw [List.getD_append _ _ _ _ (by rw [List.length_map, hl]; exact hi), getD_map_zero _ hf, ih,
        Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi]
      simp only [↓reduceIte]
      ring
    · rw [List.getD_append_right _ _ _ _ (by rw [List.length_map, hl]; exact hi), List.length_map,
        hl, getD_map_zero _ hg, ih]
      rcases Nat.lt_or_ge i (2 * 2 ^ xs.length) with hi2 | hi2
      · have hd : i / 2 ^ xs.length = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [hd, Nat.mod_eq_sub_mod hi, Nat.mod_eq_of_lt (by omega)]
        simp
      · have hd : 2 ≤ i / 2 ^ xs.length :=
          (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr hi2
        have h0 : i / 2 ^ xs.length ≠ 0 := by omega
        have h1 : i / 2 ^ xs.length ≠ 1 := by omega
        rw [eqAt_of_le xs (by omega), zero_mul]
        simp [h0, h1]

/-! ### Sums by position -/

/-- A sum over `J * N` entries is the sum over `J` blocks of `N` entries. -/
theorem sum_range_mul_add {M : Type} [AddCommMonoid M] (J N : ℕ) (f : ℕ → M) :
    ∑ i ∈ range (J * N), f i = ∑ j ∈ range J, ∑ k ∈ range N, f (j * N + k) := by
  induction J with
  | zero => simp
  | succ J ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- Two initial sums of a function agree when it vanishes from the end of each on. -/
theorem sum_range_eq_of_vanish {M : Type} [AddCommMonoid M] {N N' : ℕ} {f : ℕ → M}
    (h : ∀ i, N ≤ i → f i = 0) (h' : ∀ i, N' ≤ i → f i = 0) :
    ∑ i ∈ range N, f i = ∑ i ∈ range N', f i := by
  have key : ∀ {a b : ℕ}, a ≤ b → (∀ i, a ≤ i → f i = 0) →
      ∑ i ∈ range a, f i = ∑ i ∈ range b, f i := fun hab ha =>
    sum_subset (range_subset_range.mpr hab) fun i _ hi => ha i (by simpa using hi)
  rcases Nat.le_total N N' with hle | hle
  · exact key hle h
  · exact (key hle h').symm

/-- The sum of the products of two lists of length `N`, entry by entry. -/
theorem sum_zipWith_mul (a b : List K) (N : ℕ) (ha : a.length = N) (hb : b.length = N) :
    (List.zipWith (· * ·) a b).sum = ∑ i : Fin N, a.getD i 0 * b.getD i 0 := by
  induction a generalizing b N with
  | nil =>
    subst ha
    simp
  | cons x a ih =>
    cases b with
    | nil =>
      subst hb
      cases ha
    | cons y b =>
      subst ha
      rw [List.zipWith_cons_cons, List.sum_cons, ih b a.length rfl (Nat.succ.inj hb),
        List.length_cons, Fin.sum_univ_succ]
      rfl

/-- The pads of the opening rounds have two weights for each round. -/
theorem openingWeights_length (point : List K) :
    (openingWeights point).length = 2 * point.length := by
  induction point with
  | nil => rfl
  | cons x xs ih =>
    simp only [openingWeights, Mask.maskWeights, List.flatMap_cons, List.length_append,
      List.length_cons, List.length_nil] at ih ⊢
    omega

end Tables

end PQZcash.Hinoki.ZK.Checks
