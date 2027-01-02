module

public import Mathlib.Data.Finset.Sort
public import PQZcash.Hinoki.ZK.Level

@[expose] public section

/-!
# The disclosure map of the opening

What a BEEP opening discloses about the physical words, as linear functionals, for a geometry
with two levels (`prove_or_verify`, zakura-core `common/crates/hinoki/src/pcs/beep/mod.rs:740-995`,
cited below as `pcs/beep/mod.rs`; notes/coverage.md, section 1.2).

## Columns, not rows

We follow "How Hinoki Works" (`crates/hinoki/docs/writeup.typ` of zakura-core/common#1420, at
`133038b9`). It draws the first
codeword f₀ with one row per lane, so a Merkle leaf and a query are a column: the 16 words of
level 0 at one evaluation point, and at level 1 the lanes of f₁ at one point. The Rust calls a
column a row (`closed_row_reserve`, `final_rows`), and so do the identifiers of the tree layer
(`Row`, `rows₁`, `rows₂`, `OpenedRow`). The rows of the disclosure map (`laterRows`) are rows of
a matrix: functionals of the words.

## Objects

A `Geometry` holds the lane logarithms of the two levels, the number of final words, and the
numbers of DEEP points, queries and binding points. The physical words are a table on the lane
bits of level 0 of tables on the lane bits of level 1 of final vectors (`Words`): the word of
the note's index `j + 16 j' + 128 B` is the entry `j`, `j'`, `B`. `Coins` holds the public
coins, with every evaluation vector given as a tensor point. `pinRow` gives the binding
evaluations, and `laterRows` lists everything else in transcript order: the rounds of level 0,
the binding evaluations at the switch, the opened columns of level 0, the rounds of level 1, the
final message and the opened columns of level 1 without the omitted lane. `J` and `Lmap` are
the two parts of the disclosure map.

## What is proved

The evaluation vectors are abstract tensor points here. Their values for the novel basis are
the table "Batched vectors" of the note. That instance is not built in this file. `NovelRows.lean`
has the tensor points of the binding points and of the opened columns.
-/

namespace PQZcash.Hinoki.ZK.Disclosures

open LinearMap Module Submodule Fold Peel Level

/-- The shape of an opening with two levels: the lane logarithms, the length of the final
message, the DEEP points of each round, the queries of each level, and the binding points
before the opening and at the switch. -/
structure Geometry where
  /-- The logarithm of the number of lanes of level 0. -/
  lanes₀ : ℕ
  /-- The logarithm of the number of lanes of level 1. -/
  lanes₁ : ℕ
  /-- The length of the final message: the number of final words that the opening sends. Under
  the zero-suffix layout this is the number of occupied blocks of 128 words,
  `message_end / 128`, not the domain `2 ^ final_log` of the final polynomial, whose other
  words are zero (`KeyOpening.lean`). -/
  finalWords : ℕ
  /-- The number of DEEP points of each round of level 0. -/
  deep₀ : Fin lanes₀ → ℕ
  /-- The number of DEEP points of each round of level 1. -/
  deep₁ : Fin lanes₁ → ℕ
  /-- The number of opened columns of level 0. -/
  queries₀ : ℕ
  /-- The number of opened columns of level 1. -/
  queries₁ : ℕ
  /-- The number of binding points before the opening. -/
  pins : ℕ
  /-- The number of binding points at the switch. -/
  switchPins : ℕ

namespace Geometry

/-- The number of values disclosed after the pins. -/
def laterCount (G : Geometry) : ℕ :=
  ∑ k, (2 * G.deep₀ k + 2) + G.switchPins + G.queries₀ * 2 ^ G.lanes₀ +
    ∑ k, (2 * G.deep₁ k + 2) + G.finalWords + G.queries₁ * (2 ^ G.lanes₁ - 1)

/-- The Recovery geometry `Policy::new(15, [6, 8], 18, 3, _, Some([14, 10]))`: 16 and 8 lanes,
256 final words, DEEP counts `6, 6, 5, 5` and `5, 5, 5`, 37 and 28 queries
(`pcs/beep/mod.rs:1131-1141`). -/
def recovery : Geometry where
  lanes₀ := 4
  lanes₁ := 3
  finalWords := 256
  deep₀ := ![6, 6, 5, 5]
  deep₁ := ![5, 5, 5]
  queries₀ := 37
  queries₁ := 28
  pins := 2
  switchPins := 2

end Geometry

/-- The final message. -/
abbrev Final (B : Type*) (G : Geometry) := Fin G.finalWords → B

/-- The message of level 1: a table on its lane bits of final vectors. -/
abbrev Mid (B : Type*) (G : Geometry) := Tab G.lanes₁ (Final B G)

/-- The words of the model: a table on the lane bits of level 0 of messages of level 1, so
`128 * finalWords` words with 16 and 8 lanes. Under the zero-suffix layout these are the
occupied prefix of the physical message (`KeyOpening.lean`). -/
abbrev Words (B : Type*) (G : Geometry) := Tab G.lanes₀ (Mid B G)

/-- The lanes on `L` bits, as a list. -/
noncomputable def lanes (L : ℕ) : List (Fin L → Fin 2) := (Finset.univ : Finset _).toList

/-- The lanes other than `p`. -/
noncomputable def lanesBut {L : ℕ} (p : Fin L → Fin 2) : List (Fin L → Fin 2) :=
  ((Finset.univ : Finset _).erase p).toList

/-- There are `2 ^ L` lanes on `L` bits. Counts the disclosures in `length_laterRows`. -/
theorem length_lanes (L : ℕ) : (lanes L).length = 2 ^ L := by
  simp [lanes]

/-- Leaving out one lane leaves `2 ^ L - 1`. Counts the disclosures in `length_laterRows`. -/
theorem length_lanesBut {L : ℕ} (p : Fin L → Fin 2) : (lanesBut p).length = 2 ^ L - 1 := by
  simp [lanesBut]

/-- Every lane is in `lanes L`. Used in `CompactS.lean`. -/
theorem mem_lanes {L : ℕ} (lam : Fin L → Fin 2) : lam ∈ lanes L := by
  simp [lanes]

section Field

variable {B : Type*} [Field B] {G : Geometry}

open Classical in
/-- The lane that `final_rows` omits: the first lane, in the order of the flat index, whose
equality weight is nonzero (`pcs/beep/mod.rs:621`). Its bit `b` is `1` exactly when the fold
challenge of that bit is `1`. -/
noncomputable def omitted {L : ℕ} (x : Fin L → B) : Fin L → Fin 2 :=
  fun b => if x b = 1 then 1 else 0

/-- The equality weight of the omitted lane is nonzero: at a bit where the challenge is `1` the
factor is `1`, and elsewhere it is `1 + x b`, which in characteristic two is `0` only at
`x b = 1`. This is what lets `ColumnSlices.fullColumn₁_eq` recover the omitted lane. -/
theorem eqTable_omitted_ne_zero [CharP B 2] {L : ℕ} (x : Fin L → B) :
    eqTable x (omitted x) ≠ 0 := by
  classical
  rw [eqTable, Finset.prod_ne_zero_iff]
  intro b _
  by_cases h : x b = 1
  · simp [omitted, h]
  · simp only [omitted, h, ite_false, eqBit_zero]
    intro h0
    exact h (CharTwo.add_eq_zero.mp h0).symm

/-- The public coins of an opening. Every evaluation vector is a tensor point: `pinDir`,
`pinMid` for the binding points (`pcs/beep/mod.rs:768-782`), `dir₀`, `mid₀` for the DEEP points
of level 0, `switchPin` and `column₀` for the binding points at the switch and the opened
positions of level 0 (`pcs/beep/mod.rs:880-893`, `:950-965`), `level₁` and `column₁` for level 1. -/
structure Coins (B : Type*) [Field B] (G : Geometry) where
  /-- The scalar of the claim in the first batch. -/
  pinScale : B
  /-- The scalars of the binding points in the first batch. -/
  pinCoeff : Fin G.pins → B
  /-- The directions of each binding point on the lane bits of level 0. -/
  pinDir : Fin G.pins → Fin G.lanes₀ → B
  /-- Each binding point on the message of level 1. -/
  pinMid : Fin G.pins → Point B (Final B G) G.lanes₁
  /-- The fold challenges of level 0. -/
  x₀ : Fin G.lanes₀ → B
  /-- The scalars of the weights after each round of level 0. -/
  scale₀ : Fin G.lanes₀ → B
  /-- The scalars of the DEEP points of level 0. -/
  coeff₀ : (k : Fin G.lanes₀) → Fin (G.deep₀ k) → B
  /-- The directions of the DEEP points of level 0 on its lane bits. -/
  dir₀ : (k : Fin G.lanes₀) → Fin (G.deep₀ k) → Fin G.lanes₀ → B
  /-- The DEEP points of level 0 on the message of level 1. -/
  mid₀ : (k : Fin G.lanes₀) → Fin (G.deep₀ k) → Point B (Final B G) G.lanes₁
  /-- The scalar of the claim in the batch at the switch. -/
  switchScale : B
  /-- The scalars of the binding points at the switch. -/
  switchCoeff : Fin G.switchPins → B
  /-- The binding points at the switch. -/
  switchPin : Fin G.switchPins → Point B (Final B G) G.lanes₁
  /-- The scalars of the opened columns of level 0 in the batch at the switch. -/
  columnCoeff : Fin G.queries₀ → B
  /-- The opened positions of level 0. -/
  column₀ : Fin G.queries₀ → Point B (Final B G) G.lanes₁
  /-- The coins of level 1. -/
  level₁ : Level.Coins B (Final B G) G.lanes₁ G.deep₁
  /-- The opened positions of level 1, as functionals of a lane. -/
  column₁ : Fin G.queries₁ → Dual B (Final B G)

variable (κ : Coins B G) (ℓ' : Dual B (Words B G))

/-- The coins of level 0, as a level on the messages of level 1. -/
def level₀ : Level.Coins B (Mid B G) G.lanes₀ G.deep₀ where
  x := κ.x₀
  scale := κ.scale₀
  coeff := κ.coeff₀
  dir := κ.dir₀
  base := fun k m => evalPt (κ.mid₀ k m)

/-- The folds of level 0: from the words to the message of level 1. -/
def fold₀ : Words B G →ₗ[B] Mid B G := foldN κ.x₀

/-- The folds of level 1: from the message of level 1 to the final message. -/
def fold₁ : Mid B G →ₗ[B] Final B G := foldN κ.level₁.x

/-- The value at binding point `i`: the note's row 1. -/
def pinRow (i : Fin G.pins) : Dual B (Words B G) := tens (κ.pinDir i) (evalPt (κ.pinMid i))

/-- The weights before the first round: the extended query weights `ℓ'` and the binding points,
batched (`pcs/beep/mod.rs:773-782`). -/
def weight₀ : Dual B (Words B G) := κ.pinScale • ℓ' + ∑ i, κ.pinCoeff i • pinRow κ i

/-- The weights before the first round of level 1: the weights after level 0, the binding
points at the switch and the opened positions of level 0, batched
(`pcs/beep/mod.rs:950-965`). -/
def weight₁ : Dual B (Mid B G) :=
  κ.switchScale • endWeight (level₀ κ) (weight₀ κ ℓ') +
    ∑ i, κ.switchCoeff i • evalPt (κ.switchPin i) + ∑ a, κ.columnCoeff a • evalPt (κ.column₀ a)

/-- The values at the binding points of the switch: the note's row 6. -/
def switchRows : List (Dual B (Words B G)) :=
  (List.finRange G.switchPins).map fun i => evalPt (κ.switchPin i) ∘ₗ fold₀ κ

/-- The opened columns of level 0, every lane: the note's row 7. -/
noncomputable def openColumns₀ : List (Dual B (Words B G)) :=
  (List.finRange G.queries₀).flatMap fun a =>
    (lanes G.lanes₀).map fun lam => openColumn (evalPt (κ.column₀ a)) lam

/-- The final message: the note's row 10. -/
def finalRows : List (Dual B (Words B G)) :=
  (List.finRange G.finalWords).map fun i =>
    (LinearMap.proj i : Final B G →ₗ[B] B) ∘ₗ fold₁ κ ∘ₗ fold₀ κ

/-- The opened columns of level 1 without the omitted lane: the note's row 11. -/
noncomputable def openColumns₁ : List (Dual B (Words B G)) :=
  (List.finRange G.queries₁).flatMap fun a =>
    (lanesBut (omitted κ.level₁.x)).map fun lam => openColumn (κ.column₁ a) lam ∘ₗ fold₀ κ

/-- Everything the opening discloses after the pins, in transcript order, as functionals of the
physical words. The sumcheck coefficients depend on the extended weights `ℓ'`. -/
noncomputable def laterRows : List (Dual B (Words B G)) :=
  foldRows (level₀ κ) (weight₀ κ ℓ') ++ switchRows κ ++ openColumns₀ κ ++
    (foldRows κ.level₁ (weight₁ κ ℓ')).map (· ∘ₗ fold₀ κ) ++ finalRows κ ++ openColumns₁ κ

/-- A later disclosure is a row of one of the six parts of `laterRows`. Lets `GoodS.lean` and
`CompactS.lean` treat the disclosures part by part. -/
theorem mem_laterRows {φ : Dual B (Words B G)} :
    φ ∈ laterRows κ ℓ' ↔ φ ∈ foldRows (level₀ κ) (weight₀ κ ℓ') ∨ φ ∈ switchRows κ ∨
      φ ∈ openColumns₀ κ ∨ φ ∈ (foldRows κ.level₁ (weight₁ κ ℓ')).map (· ∘ₗ fold₀ κ) ∨
      φ ∈ finalRows κ ∨ φ ∈ openColumns₁ κ := by
  simp only [laterRows, List.mem_append, or_assoc]

/-- The list of later disclosures has `Geometry.laterCount` entries. -/
theorem length_laterRows : (laterRows κ ℓ').length = G.laterCount := by
  simp only [laterRows, switchRows, openColumns₀, finalRows, openColumns₁, length_foldRows,
    length_lanes, length_lanesBut, List.length_flatMap, Geometry.laterCount, List.length_append,
    List.length_map, List.length_finRange, List.map_const', List.sum_replicate, smul_eq_mul]

/-- The pins, as a linear map of the words. -/
def J : Words B G →ₗ[B] (Fin G.pins → B) := LinearMap.pi (pinRow κ)

/-- The later disclosures, as a linear map of the words. -/
noncomputable def Lmap : Words B G →ₗ[B] (Fin G.laterCount → B) :=
  LinearMap.pi fun i => (laterRows κ ℓ').get (i.cast (length_laterRows κ ℓ').symm)

/-- The span of all disclosed functionals. -/
def rowSpace : Submodule B (Dual B (Words B G)) :=
  span B (Set.range (pinRow κ) ∪ {φ | φ ∈ laterRows κ ℓ'})

/-- Every functional read through the pins is in `rowSpace`. One of the two inclusions that
`PruneGood.lean` passes to `covers_prod_of_peeling`. -/
theorem range_dualMap_J_le : range (J κ).dualMap ≤ rowSpace κ ℓ' := by
  rw [J, range_dualMap_pi]
  exact span_mono Set.subset_union_left

/-- Every functional read through the later disclosures is in `rowSpace`. The other inclusion
that `PruneGood.lean` passes to `covers_prod_of_peeling`. -/
theorem range_dualMap_Lmap_le : range (Lmap κ ℓ').dualMap ≤ rowSpace κ ℓ' := by
  rw [Lmap, range_dualMap_pi]
  refine span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact Or.inr (List.get_mem _ _)

/-- The singles of level 1 before its first round: the binding points at the switch, the opened
positions of level 0, and the DEEP points of the last round of level 0. -/
def singles₁ : Set (Point B (Final B G) G.lanes₁) :=
  Set.range κ.switchPin ∪ Set.range κ.column₀ ∪
    {p | ∃ (k : Fin G.lanes₀) (m : Fin (G.deep₀ k)), (k : ℕ) + 1 = G.lanes₀ ∧ p = κ.mid₀ k m}

/-- The singles of level 1 are finitely many, as the peeling of level 1 in `PruneGood.lean`
(`level_peel_prune`) requires. -/
theorem singles₁_finite : (singles₁ κ).Finite := by
  refine ((Set.finite_range _).union (Set.finite_range _)).union ?_
  refine (Set.finite_range fun km : Σ k, Fin (G.deep₀ k) => κ.mid₀ km.1 km.2).subset ?_
  rintro _ ⟨k, m, _, rfl⟩
  exact ⟨⟨k, m⟩, rfl⟩

end Field

end PQZcash.Hinoki.ZK.Disclosures
