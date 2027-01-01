module

public import PQZcash.Hinoki.ZK.PallasCompute
public import PQZcash.Hinoki.ZK.ReadPair
public import PQZcash.Hinoki.ZK.RelationExtraEval
public import PQZcash.Hinoki.Spec.Prover.PallasSumcheck

@[expose] public section

/-!
# The folds of the specification's gate sumcheck are the binds of the model

The specification keeps the tables of the gate sumcheck as groups of rows of integers below
its modulus (`PallasRun.Group`) and halves them at each challenge with `PallasRun.fold`. The
model prover keeps a table per group and factor, as a function of the row index into a field,
and binds its low variable with `Checks.bindLow`. This file relates the two for every ring in
which the modulus of the specification is zero, with nothing about a relation or a key.

* `fold_cast`: an entry of a folded group, cast, is `bindLow` of the casts of the entries.
* `foldAll`: the groups after the challenges read so far, as a function of the challenges.
  The specification has `fold` as a function and iterates it only inside the program
  `PallasRun.rounds`; `foldAll` is that iteration, written here.
* `entry_foldAll`: an entry after the challenges is `Checks.bindAll` of the casts.
* `entry_foldAll_zero`: row 0 after the challenges, which `PallasRun.rounds` sends as the
  factors at the end, is `Checks.tableAt`.

## Hypotheses

`GroupOk`: the rows of a group have the length of its degree and entries below the modulus.
`fold` keeps as many entries of a pair of rows as the first row has, and the subtraction of
the specification (`PallasRun.minus`) is the subtraction of the ring only for a subtrahend at
most the modulus; without `GroupOk` the statement is false.

## What is not claimed

* That `PallasRun.rounds` computes `foldAll`: no theorem is about the program `rounds`. That
  its loop variable is `foldAll` of the challenges so far is by reading.
* Nothing about bytes, frames, masks or the Rust prover.

## How

`forIn_id_inv` and `range_id_inv` are invariants for the loops of `Id` that the `do` blocks of
the specification unfold to, and `forIn_id_push` is a loop that pushes a function of its
index. `fold_eq` writes `fold` as a list of rows with these; it is a `rfl` between the
unfolded `do` block and the named loops after `simp only` has rewritten the ranges.
-/

namespace PQZcash.Hinoki.ZK.PallasSpec

open PQZcash.Hinoki.Spec.FieldRelation (modulus)
open PQZcash.Hinoki.ZK.RelationModel Checks Finset

/-! ## Loops of `Id` -/

section Loops

variable {ι σ α : Type}

/-- A loop of `Id` over a list keeps an invariant indexed by the number of steps, when no
step leaves the loop. -/
theorem forIn_id_inv (Inv : ℕ → σ → Prop) (f : ι → σ → Id (ForInStep σ)) :
    ∀ (l : List ι) (k : ℕ) (s : σ), Inv k s →
      (∀ (j : ℕ) (hj : j < l.length) (s : σ), Inv (k + j) s →
        ∃ s', f l[j] s = ForInStep.yield s' ∧ Inv (k + j + 1) s') →
      Inv (k + l.length) (forIn l s f : Id σ)
  | [], _, _, h, _ => h
  | a :: l, k, s, h, step => by
    obtain ⟨s', hs, h'⟩ := step 0 (Nat.zero_lt_succ _) s h
    have hs' : f a s = ForInStep.yield s' := hs
    have hcons : (forIn (a :: l) s f : Id σ) = forIn l s' f := by
      rw [List.forIn_cons, hs']
      rfl
    have e : k + (a :: l).length = k + 1 + l.length := by
      rw [List.length_cons]
      omega
    rw [hcons, e]
    refine forIn_id_inv Inv f l (k + 1) s' h' fun j hj t hI => ?_
    have e2 : k + 1 + j = k + (j + 1) := by omega
    rw [e2] at hI ⊢
    exact step (j + 1) (Nat.succ_lt_succ hj) t hI

/-- The same for a loop over a range. -/
theorem range_id_inv (Inv : ℕ → σ → Prop) (f : ℕ → σ → Id (ForInStep σ)) (a n st : ℕ) (s : σ)
    (h0 : Inv 0 s)
    (step : ∀ j, j < n → ∀ s, Inv j s → ∃ s', f (a + st * j) s = ForInStep.yield s' ∧
      Inv (j + 1) s') :
    Inv n (forIn (List.range' a n st) s f : Id σ) := by
  have key := forIn_id_inv Inv f (List.range' a n st) 0 s h0 (fun j hj t hI => by
    rw [Nat.zero_add] at hI ⊢
    rw [List.getElem_range']
    exact step j (by rwa [List.length_range'] at hj) t hI)
  rwa [Nat.zero_add, List.length_range'] at key

/-- A loop that pushes one value a step returns the values in order. -/
theorem forIn_id_push (f : ι → Array α → Id (ForInStep (Array α))) (F : ι → α)
    (hf : ∀ i s, f i s = ForInStep.yield (s.push (F i))) (l : List ι) (acc : Array α) :
    (forIn l acc f : Id (Array α)) = acc ++ (l.map F).toArray := by
  induction l generalizing acc with
  | nil => exact Array.append_empty.symm
  | cons a l ih =>
    have hcons : (forIn (a :: l) acc f : Id (Array α)) = forIn l (acc.push (F a)) f := by
      rw [List.forIn_cons, hf]
      rfl
    rw [hcons, ih]
    simp

/-- A conditional whose test holds. -/
theorem ifPos {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp only [h, ↓reduceIte]

/-- A conditional whose test fails. -/
theorem ifNeg {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by
  simp only [h, ↓reduceIte]

/-- The number of steps of a range with step two. -/
theorem range2_size (n : ℕ) : [:n:2].size = (n + 1) / 2 := by
  simp [Std.Legacy.Range.size]

/-- The number of steps of a range from one. -/
theorem range1_size (n : ℕ) : [1:n].size = n - 1 := by
  simp [Std.Legacy.Range.size]

end Loops

/-! ## The arithmetic of the specification, cast -/

section Arith

variable {K : Type} [CommRing K] (hp : ((modulus : ℕ) : K) = 0)
include hp

/-- The product of the specification, cast. -/
theorem mul_cast' (a b : ℕ) : ((Spec.PallasRun.mul a b : ℕ) : K) = (a : K) * (b : K) := by
  unfold Spec.PallasRun.mul Spec.PallasRun.q
  rw [cast_mod hp, Nat.cast_mul]

/-- The difference of the specification, cast, for a subtrahend at most the modulus. -/
theorem minus_cast (a : ℕ) {b : ℕ} (hb : b ≤ modulus) :
    ((Spec.PallasRun.minus a b : ℕ) : K) = (a : K) - (b : K) := by
  unfold Spec.PallasRun.minus Spec.PallasRun.q
  rw [cast_mod hp, cast_add_sub hp _ hb]

/-- The interpolation of the specification, cast. -/
theorem interp_cast {a : ℕ} (ha : a ≤ modulus) (b r : ℕ) :
    ((Spec.PallasRun.interp a b r : ℕ) : K) = (a : K) + (r : K) * ((b : K) - (a : K)) := by
  unfold Spec.PallasRun.interp
  unfold Spec.PallasRun.q
  rw [cast_mod hp, Nat.cast_add, mul_cast' hp, minus_cast hp _ ha, mul_comm]

end Arith

/-! ## A fold of a group -/

/-- The row that a fold makes of the pair of rows `a`, `b`. -/
def foldRow (a b : Array ℕ) (r : ℕ) : Array ℕ :=
  ((List.range' 0 a.size).map fun i => Spec.PallasRun.interp a[i]! (b.getD i 0) r).toArray

/-- `PallasRun.fold` without its loops. -/
theorem fold_eq (G : Spec.PallasRun.Group) (r : ℕ) :
    Spec.PallasRun.fold G r = ⟨G.degree, ((List.range' 0 ((G.rows.size + 1) / 2) 2).map fun j =>
      foldRow G.rows[j]! (G.rows.getD (j + 1) #[]) r).toArray⟩ := by
  unfold Spec.PallasRun.fold
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', range2_size, ReadPair.range_size]
  refine congrArg (Spec.PallasRun.Group.mk G.degree) ?_
  refine (forIn_id_push _ (fun j => foldRow G.rows[j]! (G.rows.getD (j + 1) #[]) r)
    (fun j rows => ?_) _ _).trans Array.empty_append
  refine congrArg (fun row => ForInStep.yield (rows.push row)) ?_
  exact (forIn_id_push _ _ (fun _ _ => rfl) _ _).trans Array.empty_append

/-- An entry read with `!` is the entry read with the default zero. -/
theorem getBang (a : Array ℕ) (i : ℕ) : a[i]! = a.getD i 0 := Array.getElem!_eq_getD

/-- A row read with `!` is the row read with the default empty row. -/
theorem rowBang (rows : Array (Array ℕ)) (i : ℕ) : rows[i]! = rows.getD i #[] :=
  Array.getElem!_eq_getD

/-- An entry past the end of a row is zero. -/
theorem getD_of_le {a : Array ℕ} {j : ℕ} (h : a.size ≤ j) : a.getD j 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h, Option.getD_none]

/-- The row of a fold has the length of the first row of the pair. -/
theorem foldRow_size (a b : Array ℕ) (r : ℕ) : (foldRow a b r).size = a.size := by
  unfold foldRow
  rw [List.size_toArray, List.length_map, List.length_range']

/-- An entry of the row of a fold. -/
theorem foldRow_getD (a b : Array ℕ) (r j : ℕ) :
    (foldRow a b r).getD j 0 =
      if j < a.size then Spec.PallasRun.interp (a.getD j 0) (b.getD j 0) r else 0 := by
  unfold foldRow
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
  by_cases h : j < a.size
  · rw [List.getElem?_range' h, ifPos h, Nat.zero_add, Nat.one_mul, Option.map_some,
      Option.getD_some, getBang]
  · rw [List.getElem?_eq_none (by rw [List.length_range']; exact Nat.le_of_not_lt h), ifNeg h]
    rfl

/-- The number of rows after a fold. -/
theorem fold_size (G : Spec.PallasRun.Group) (r : ℕ) :
    (Spec.PallasRun.fold G r).rows.size = (G.rows.size + 1) / 2 := by
  rw [fold_eq, List.size_toArray, List.length_map, List.length_range']

/-- The degree after a fold. -/
theorem fold_degree (G : Spec.PallasRun.Group) (r : ℕ) :
    (Spec.PallasRun.fold G r).degree = G.degree := by
  rw [fold_eq]

/-- A row after a fold. -/
theorem fold_row (G : Spec.PallasRun.Group) (r i : ℕ) :
    (Spec.PallasRun.fold G r).rows.getD i #[] =
      if 2 * i < G.rows.size then
        foldRow (G.rows.getD (2 * i) #[]) (G.rows.getD (2 * i + 1) #[]) r
      else #[] := by
  rw [fold_eq, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
  by_cases h : 2 * i < G.rows.size
  · have h' : i < (G.rows.size + 1) / 2 := by omega
    rw [List.getElem?_range' h', ifPos h]
    simp only [Option.map_some, Option.getD_some, Nat.zero_add, rowBang]
  · have h' : (G.rows.size + 1) / 2 ≤ i := by omega
    rw [List.getElem?_eq_none (by rw [List.length_range']; exact h'), ifNeg h]
    rfl

/-- What the folds need of a group: its rows have one length, the degree, and its entries
are below the modulus. The rows that `PallasRun.readGates` builds are of this kind. -/
structure GroupOk (G : Spec.PallasRun.Group) : Prop where
  /-- Every row has as many entries as the degree. -/
  size : ∀ i, i < G.rows.size → (G.rows.getD i #[]).size = G.degree
  /-- Every entry is below the modulus. -/
  lt : ∀ i j, (G.rows.getD i #[]).getD j 0 < modulus

/-- A row that does not exist has no entry. -/
theorem row_of_le {G : Spec.PallasRun.Group} {i : ℕ} (h : G.rows.size ≤ i) :
    G.rows.getD i #[] = #[] := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h, Option.getD_none]

/-- A fold keeps `GroupOk`. -/
theorem GroupOk.fold {G : Spec.PallasRun.Group} (hG : GroupOk G) (r : ℕ) :
    GroupOk (Spec.PallasRun.fold G r) := by
  refine ⟨fun i hi => ?_, fun i j => ?_⟩
  · rw [fold_size] at hi
    have h : 2 * i < G.rows.size := by omega
    rw [fold_row, ifPos h, foldRow_size, fold_degree, hG.size _ h]
  · rw [fold_row]
    by_cases h : 2 * i < G.rows.size
    · rw [ifPos h, foldRow_getD]
      by_cases hj : j < (G.rows.getD (2 * i) #[]).size
      · rw [ifPos hj]
        unfold Spec.PallasRun.interp Spec.PallasRun.q
        exact Nat.mod_lt _ modulus_pos
      · rw [ifNeg hj]
        exact modulus_pos
    · rw [ifNeg h, getD_of_le (Nat.zero_le _)]
      exact modulus_pos

section Cast

variable {K : Type} [CommRing K] (hp : ((modulus : ℕ) : K) = 0)
include hp

/-- **A fold binds the lowest index bit.** The entries of the rows of a folded group, cast
to a ring in which the modulus is zero, are `bindLow` at the cast of the challenge of the
entries of the group. -/
theorem fold_cast {G : Spec.PallasRun.Group} (hG : GroupOk G) (r i j : ℕ) :
    ((((Spec.PallasRun.fold G r).rows.getD i #[]).getD j 0 : ℕ) : K) =
      bindLow (r : K) (fun i => (((G.rows.getD i #[]).getD j 0 : ℕ) : K)) i := by
  show _ = (((G.rows.getD (2 * i) #[]).getD j 0 : ℕ) : K) + (r : K) *
    ((((G.rows.getD (2 * i + 1) #[]).getD j 0 : ℕ) : K) -
      (((G.rows.getD (2 * i) #[]).getD j 0 : ℕ) : K))
  rw [fold_row]
  by_cases h : 2 * i < G.rows.size
  · rw [ifPos h, foldRow_getD]
    by_cases hj : j < (G.rows.getD (2 * i) #[]).size
    · rw [ifPos hj, interp_cast hp (Nat.le_of_lt (hG.lt _ _))]
    · rw [ifNeg hj]
      have ha : (G.rows.getD (2 * i) #[]).getD j 0 = 0 := getD_of_le (Nat.le_of_not_lt hj)
      have hb : (G.rows.getD (2 * i + 1) #[]).getD j 0 = 0 := by
        by_cases h1 : 2 * i + 1 < G.rows.size
        · refine getD_of_le ?_
          rw [hG.size _ h1, ← hG.size _ h]
          exact Nat.le_of_not_lt hj
        · rw [row_of_le (Nat.le_of_not_lt h1)]
          exact getD_of_le (Nat.zero_le _)
      rw [ha, hb, Nat.cast_zero, sub_zero, mul_zero, add_zero]
  · rw [ifNeg h, row_of_le (Nat.le_of_not_lt h), row_of_le (by omega : G.rows.size ≤ 2 * i + 1),
      getD_of_le (Nat.zero_le _), Nat.cast_zero, sub_zero, mul_zero, add_zero]

end Cast

/-! ## The groups after the challenges so far -/

/-- Entry `j` of row `i` of group `g`, and zero where there is none. -/
def entry (groups : Array Spec.PallasRun.Group) (g j i : ℕ) : ℕ :=
  ((groups.getD g default).rows.getD i #[]).getD j 0

/-- **The groups of the loop of `PallasRun.rounds` as a function of the challenges.** The
loop folds every group at each challenge, in the order of the challenges. The specification
has `PallasRun.fold` as a function and this iteration only inside the program `rounds`. -/
def foldAll (groups : Array Spec.PallasRun.Group) (point : List ℕ) :
    Array Spec.PallasRun.Group :=
  point.foldl (fun gs r => gs.map (Spec.PallasRun.fold · r)) groups

/-- The degrees of the groups do not change along the folds. -/
theorem foldAll_degrees (groups : Array Spec.PallasRun.Group) (point : List ℕ) :
    (foldAll groups point).toList.map (·.degree) = groups.toList.map (·.degree) := by
  induction point generalizing groups with
  | nil => rfl
  | cons r pt ih =>
    have h : foldAll groups (r :: pt) = foldAll (groups.map (Spec.PallasRun.fold · r)) pt := rfl
    rw [h, ih, Array.toList_map, List.map_map]
    exact List.map_congr_left fun G _ => fold_degree G r

/-- The folds keep `GroupOk`. -/
theorem foldAll_ok {groups : Array Spec.PallasRun.Group}
    (hG : ∀ G ∈ groups.toList, GroupOk G) (point : List ℕ) :
    ∀ G ∈ (foldAll groups point).toList, GroupOk G := by
  induction point generalizing groups with
  | nil => exact hG
  | cons r pt ih =>
    refine ih fun G hmem => ?_
    rw [Array.toList_map, List.mem_map] at hmem
    obtain ⟨G', hG', rfl⟩ := hmem
    exact (hG G' hG').fold r

/-- A group after the folds has the degree of a group before them. -/
theorem foldAll_degree_mem {groups : Array Spec.PallasRun.Group} (point : List ℕ)
    {G : Spec.PallasRun.Group} (hG : G ∈ (foldAll groups point).toList) :
    ∃ G' ∈ groups.toList, G'.degree = G.degree := by
  have h : G.degree ∈ (foldAll groups point).toList.map (·.degree) :=
    List.mem_map.mpr ⟨G, hG, rfl⟩
  rw [foldAll_degrees] at h
  exact List.mem_map.mp h

/-- **The number of rows halves at each fold.** Groups of at most `2 ^ n` rows have at most
`2 ^ (n - t)` rows after `t ≤ n` folds. -/
theorem foldAll_rows {groups : Array Spec.PallasRun.Group} {n : ℕ}
    (hG : ∀ G ∈ groups.toList, G.rows.size ≤ 2 ^ n) (point : List ℕ) (hlen : point.length ≤ n) :
    ∀ G ∈ (foldAll groups point).toList, G.rows.size ≤ 2 ^ (n - point.length) := by
  induction point generalizing groups n with
  | nil => exact hG
  | cons r pt ih =>
    rw [List.length_cons] at hlen ⊢
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hlen' : pt.length ≤ n' := by omega
    have e : n' + 1 - (pt.length + 1) = n' - pt.length := by omega
    rw [e]
    refine ih (groups := groups.map (Spec.PallasRun.fold · r)) (fun G hmem => ?_) hlen'
    rw [Array.toList_map, List.mem_map] at hmem
    obtain ⟨G', hG', rfl⟩ := hmem
    have := hG G' hG'
    rw [fold_size]
    rw [pow_succ] at this
    omega

section Cast

variable {K : Type} [CommRing K] (hp : ((modulus : ℕ) : K) = 0)
include hp

/-- One fold of every group, on the entries. -/
theorem entry_map_fold {groups : Array Spec.PallasRun.Group}
    (hG : ∀ G ∈ groups.toList, GroupOk G) (r g j i : ℕ) :
    ((entry (groups.map (Spec.PallasRun.fold · r)) g j i : ℕ) : K) =
      bindLow (r : K) (fun i => ((entry groups g j i : ℕ) : K)) i := by
  have h0 : ∀ i, ((default : Spec.PallasRun.Group).rows.getD i #[]).getD j 0 = 0 := fun i => by
    have hrow : (#[] : Array (Array ℕ)).getD i #[] = #[] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_empty, Option.getD_none]
    show ((#[] : Array (Array ℕ)).getD i #[]).getD j 0 = 0
    rw [hrow]
    exact getD_of_le (Nat.zero_le _)
  have hmap : (groups.map (Spec.PallasRun.fold · r)).getD g default =
      ((groups[g]?).map (Spec.PallasRun.fold · r)).getD default := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  have hget : groups.getD g default = (groups[g]?).getD default :=
    Array.getD_eq_getD_getElem? ..
  unfold entry
  rw [hmap, hget]
  cases h : groups[g]? with
  | none =>
    show _ = ((((default : Spec.PallasRun.Group).rows.getD (2 * i) #[]).getD j 0 : ℕ) : K) +
      (r : K) * (((((default : Spec.PallasRun.Group).rows.getD (2 * i + 1) #[]).getD j 0 : ℕ) : K) -
        ((((default : Spec.PallasRun.Group).rows.getD (2 * i) #[]).getD j 0 : ℕ) : K))
    simp only [Option.map_none, Option.getD_none, h0, Nat.cast_zero, sub_zero, mul_zero,
      add_zero]
  | some G =>
    simp only [Option.map_some, Option.getD_some]
    exact fold_cast hp (hG G (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h))) r i j

/-- **The entries of the groups after the challenges are `bindAll` of the entries of the
groups.** -/
theorem entry_foldAll {groups : Array Spec.PallasRun.Group}
    (hG : ∀ G ∈ groups.toList, GroupOk G) (point : List ℕ) (g j i : ℕ) :
    ((entry (foldAll groups point) g j i : ℕ) : K) =
      bindAll (point.map fun r => ((r : ℕ) : K)) (fun i => ((entry groups g j i : ℕ) : K)) i := by
  induction point generalizing groups with
  | nil => rfl
  | cons r pt ih =>
    have h : foldAll groups (r :: pt) = foldAll (groups.map (Spec.PallasRun.fold · r)) pt := rfl
    have hmap : ∀ G ∈ (groups.map (Spec.PallasRun.fold · r)).toList, GroupOk G := fun G hmem => by
      rw [Array.toList_map, List.mem_map] at hmem
      obtain ⟨G', hG', rfl⟩ := hmem
      exact (hG G' hG').fold r
    rw [h, ih hmap]
    have hfun : (fun i => ((entry (groups.map (Spec.PallasRun.fold · r)) g j i : ℕ) : K)) =
        bindLow (r : K) (fun i => ((entry groups g j i : ℕ) : K)) :=
      funext fun i => entry_map_fold hp hG r g j i
    rw [hfun]
    rfl

/-- **The terminal factor of the specification is the table at the point.** -/
theorem entry_foldAll_zero {groups : Array Spec.PallasRun.Group}
    (hG : ∀ G ∈ groups.toList, GroupOk G) (point : List ℕ) (g j : ℕ) :
    ((entry (foldAll groups point) g j 0 : ℕ) : K) =
      tableAt (point.map fun r => ((r : ℕ) : K)) (fun i => ((entry groups g j i : ℕ) : K)) := by
  rw [entry_foldAll hp hG, bindAll_zero]

end Cast

end PQZcash.Hinoki.ZK.PallasSpec
