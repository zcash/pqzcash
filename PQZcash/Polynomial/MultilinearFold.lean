import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

/-!
# The multilinear extension of a table, by folding

`multilinear entries point` evaluates the multilinear extension of a table of `2 ^ n` entries at a
point of `n` coordinates, over a ring of characteristic two. It folds one coordinate at a time,
the lowest bit of an index first, which is how Hinoki's `equality_table` orders its entries
(`halo2_proofs/src/plonk/hinoki/binary_field.rs`).

This is CompPoly's `CMlPolynomialEval.evalMleValues` on lists. CompPoly evaluates a vector of
exactly `2 ^ n` entries. A capture holds its tables as lists, whose lengths its checks test as they
run, so the checks compute with the list form. `multilinear_eq_eval` in
`PQZcash/Hinoki/Capture/Fingerprint.lean` shows that the two agree on a table of `2 ^ n` entries.

The lemmas here are about the fold alone, over any commutative ring.

* `foldLow_eq_ofFn` gives one fold entry by entry.
* `multilinear_grid` and `multilinear_zipWith_add` are the two facts behind evaluating a sum of
  products of tables term by term: the extension of a grid of products `rows[i] * columns[j]` is
  the product of the two tables' extensions, and the extension is additive in the table.
-/

namespace PQZcash.Polynomial

variable {F : Type*}

/-- Fold the lowest coordinate of a multilinear extension at `r`: entries `2 i` and `2 i + 1`
become `(1 + r) * entries[2 i] + r * entries[2 i + 1]`. In characteristic two `1 + r` is `1 - r`,
the weight of the entry whose lowest bit is clear. -/
def foldLow [Add F] [Mul F] [One F] (r : F) : List F → List F
  | a :: b :: rest => ((1 + r) * a + r * b) :: foldLow r rest
  | _ => []

/-- The multilinear extension of `entries` at `point`, in characteristic two: the sum over `i` of
`entries[i]` times the product, over the coordinates `j`, of `point[j]` if bit `j` of `i` is set
and `1 + point[j]` if not. It folds the lowest bit first. -/
def multilinear [Add F] [Mul F] [One F] [Zero F] : List F → List F → F
  | entries, [] => entries.headD 0
  | entries, r :: point => multilinear (foldLow r entries) point

/-- The weights that one term of a sum gives the cells of a grid. The cell in row `i` and column
`j` is at index `i + rows.length * j`, and has the weight `rows[i] * columns[j]`. -/
def grid [Mul F] (rows columns : List F) : List F := columns.flatMap fun c => rows.map (· * c)

variable [CommRing F]

/-- One fold of the lowest variable, entry by entry: entry `j` of the result is
`(1 + r) * entries[2 j] + r * entries[2 j + 1]`. -/
theorem foldLow_eq_ofFn (r : F) :
    ∀ (m : ℕ) (entries : List F) (h : entries.length = 2 * m),
      foldLow r entries = List.ofFn fun j : Fin m =>
        (1 + r) * entries[2 * j.val]'(by omega) + r * entries[2 * j.val + 1]'(by omega)
  | 0, [], _ => by simp [foldLow]
  | 0, _ :: _, h => by rw [List.length_cons] at h; omega
  | m + 1, [], h => by rw [List.length_nil] at h; omega
  | m + 1, [_], h => by rw [List.length_cons, List.length_nil] at h; omega
  | m + 1, a :: b :: rest, h => by
    have h' : rest.length = 2 * m := by rw [List.length_cons, List.length_cons] at h; omega
    rw [foldLow, foldLow_eq_ofFn r m rest h', List.ofFn_succ]
    simp [Nat.mul_succ]

/-- A fold halves the number of entries. -/
theorem length_foldLow (r : F) (m : ℕ) (entries : List F) (h : entries.length = 2 * m) :
    (foldLow r entries).length = m := by
  rw [foldLow_eq_ofFn r m entries h, List.length_ofFn]

/-- A fold halves the number of entries, and drops an odd one out. -/
theorem length_foldLow_div (r : F) :
    ∀ entries : List F, (foldLow r entries).length = entries.length / 2
  | [] => by simp [foldLow]
  | [_] => by simp [foldLow]
  | _ :: _ :: rest => by
    rw [foldLow, List.length_cons, length_foldLow_div r rest, List.length_cons, List.length_cons]
    omega

/-- Folding commutes with scaling every entry. -/
theorem foldLow_map_mul (r c : F) : ∀ entries : List F,
    foldLow r (entries.map (· * c)) = (foldLow r entries).map (· * c)
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [List.map_cons, foldLow, foldLow_map_mul r c rest, List.cons.injEq, and_true]
    ring

/-- Folding one block after another folds each block, if the first has an even number of
entries. -/
theorem foldLow_append (r : F) : ∀ (m : ℕ) (first second : List F),
    first.length = 2 * m → foldLow r (first ++ second) = foldLow r first ++ foldLow r second
  | 0, [], second, _ => by simp [foldLow]
  | 0, _ :: _, _, h => by rw [List.length_cons] at h; omega
  | m + 1, [], _, h => by rw [List.length_nil] at h; omega
  | m + 1, [_], _, h => by rw [List.length_cons, List.length_nil] at h; omega
  | m + 1, a :: b :: rest, second, h => by
    have h' : rest.length = 2 * m := by rw [List.length_cons, List.length_cons] at h; omega
    simp [foldLow, foldLow_append r m rest second h']

/-- Folding commutes with adding two tables entry by entry. -/
theorem foldLow_zipWith_add (r : F) : ∀ a b : List F,
    foldLow r (List.zipWith (· + ·) a b) = List.zipWith (· + ·) (foldLow r a) (foldLow r b)
  | [], _ => by simp [foldLow]
  | [_], [] => by simp [foldLow]
  | [_], [_] => by simp [foldLow]
  | [_], _ :: _ :: _ => by simp [foldLow]
  | _ :: _ :: _, [] => by simp [foldLow]
  | _ :: _ :: _, [_] => by simp [foldLow]
  | a :: a' :: as, b :: b' :: bs => by
    simp only [List.zipWith_cons_cons, foldLow, foldLow_zipWith_add r as bs, List.cons.injEq,
      and_true]
    ring

/-- Folding a row coordinate of a grid folds its row table. -/
theorem foldLow_grid (r : F) (m : ℕ) (rows : List F) (h : rows.length = 2 * m) :
    ∀ columns : List F, foldLow r (grid rows columns) = grid (foldLow r rows) columns
  | [] => by simp [grid, foldLow]
  | c :: columns => by
    have hmap : (rows.map (· * c)).length = 2 * m := by rw [List.length_map]; exact h
    have ih := foldLow_grid r m rows h columns
    unfold grid at ih ⊢
    rw [List.flatMap_cons, List.flatMap_cons, foldLow_append r m _ _ hmap, foldLow_map_mul, ih]

/-- A grid with one row is its column table, scaled. -/
theorem grid_singleton (a : F) (columns : List F) :
    grid [a] columns = columns.map (· * a) := by
  induction columns with
  | nil => rfl
  | cons c columns ih =>
    unfold grid at ih ⊢
    rw [List.flatMap_cons, ih]
    simp [mul_comm]

/-- The extension is linear in the table: scaling every entry scales it. -/
theorem multilinear_map_mul (c : F) : ∀ (point entries : List F),
    multilinear (entries.map (· * c)) point = multilinear entries point * c
  | [], entries => by cases entries <;> simp [multilinear]
  | r :: point, entries => by
    rw [multilinear, multilinear, foldLow_map_mul, multilinear_map_mul c point]

/-- **The extension of a grid of products is the product of the extensions**: of the row table at
the coordinates of the rows, and of the column table at the coordinates after them. -/
theorem multilinear_grid (columns y : List F) : ∀ (x rows : List F),
    rows.length = 2 ^ x.length →
      multilinear (grid rows columns) (x ++ y) = multilinear rows x * multilinear columns y
  | [], rows, h => by
    match rows, h with
    | [a], _ =>
      rw [grid_singleton, List.nil_append, multilinear_map_mul]
      simp [multilinear, mul_comm]
  | r :: x, rows, h => by
    have h2 : rows.length = 2 * 2 ^ x.length := by
      rw [h, List.length_cons, Nat.pow_succ, Nat.mul_comm]
    rw [List.cons_append, multilinear, foldLow_grid r _ rows h2,
      multilinear_grid columns y x (foldLow r rows) (length_foldLow r _ rows h2)]
    rfl

/-- **The extension is additive in the table**: the extension of the sum of two tables of one
length is the sum of their extensions. -/
theorem multilinear_zipWith_add : ∀ (point a b : List F), a.length = b.length →
    multilinear (List.zipWith (· + ·) a b) point = multilinear a point + multilinear b point
  | [], a, b, h => by
    match a, b, h with
    | [], [], _ => simp [multilinear]
    | _ :: _, _ :: _, _ => simp [multilinear]
  | r :: point, a, b, h => by
    have hlength : (foldLow r a).length = (foldLow r b).length := by
      rw [length_foldLow_div, length_foldLow_div, h]
    rw [multilinear, multilinear, multilinear, foldLow_zipWith_add,
      multilinear_zipWith_add point _ _ hlength]

end PQZcash.Polynomial
