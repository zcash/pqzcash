module

public import Mathlib.Data.List.Dedup
public import PQZcash.Hinoki.ZK.GoodS
public import PQZcash.Hinoki.ZK.RankCheck

@[expose] public section

/-!
# The tests of the public check of the placement S, as computable tests

`Prune.GoodSPruned` is the public predicate under which the pads of the placement S cover the
data (`Prune.coversSPruned`). It is a `Prop` with parts that ask for linear independence. This
file gives a `Bool`-valued test of each part and proves that a passing test implies its part.
`PruneCheck.lean` assembles the tests into the public check `Prune.goodCheckPruned`. The
statements are exact and algebraic. They do not say how often a test passes, and they are not
zero-knowledge statements.

## The tests

`goodCheck S κ ℓ'` is the conjunction of six tests of the coins `κ` and the extended weights
`ℓ'`. It reads the functionals of `κ` and `ℓ'` only through their values on unit vectors.

* `nonzeroCheck` and `κ.switchScale ≠ 0`: hypothesis H0 of `notes/coverage.md` for level 0, as
  `GoodS.H0'`.
* `deltaCheck`: `Fold.delta ≠ 0` for every batched vector at every round, `GoodS.H1`.
* `indepLevelCheck`: `GoodS.H2`. At each round of level 0 the values on the cube of the upper
  functionals of the opened lanes and of the DEEP points, and of every batched vector, pass
  `RankCheck.indepCheck`. Opened lanes and DEEP points that are equal on the whole table are
  one row. Batched vectors are never grouped.
* `rigidCheck`: `Level0.LinkDet` from the second round on, which implies `GoodS.H3`
  (`Level0.rigid_of_linkDet`). `H3` itself is weaker, so this part of the test can fail where
  `H3` holds.
* `goodLevelCheck`: `Level.Good` for level 1. At each round the fold challenge and the batching
  scalar are nonzero, and the values off the block-pad blocks of the upper functionals of the
  opened lanes, the DEEP points and the singles, and of the two halves of the weights, pass
  `RankCheck.indepCheck`. Upper functionals that are equal on the whole table are one row, and
  a single is carried as `Level.Carries` says.

Two functionals are grouped when their values on all unit vectors of the table are equal, that
is, when they are equal. Grouping by the values on the slice alone would not be sound for
`Level.Good`.

## `goodCheck` is the check without pruning

`goodCheck` runs `goodLevelCheck` on all the singles of level 1 (`singlesList`). It is not the
check of the prover. The public check `Prune.goodCheckPruned` has the same first five tests
and runs `goodLevelCheck` on fewer singles: it drops those whose value functional is an opened
column of level 1. It passes whenever `goodCheck` does (`Prune.goodCheckPruned_of_goodCheck`).
`goodCheck` is kept for that comparison: the bound on the failure of the check at the
miniatures is proved for `goodCheck` (`NovelCheckMini.lean`).

## What is proved

Each test implies its predicate: `nonzero_of_nonzeroCheck`, `deltaNonzero_of_deltaCheck`,
`indep_of_indepLevelCheck`, `rigid_of_rigidCheck`, `good_of_goodLevelCheck`. Where a test
fails, its predicate may still hold: `rigidCheck` is sufficient only.
-/

namespace PQZcash.Hinoki.ZK.GoodCheck

open LinearMap Module Submodule Fold Peel Level Disclosures LayoutS RankCheck

/-! ## Unit vectors of tables -/

section Units

variable {B M : Type*} [Field B] [AddCommGroup M] [Module B M]

/-- All lanes on `L` bits. The lane on no bits is the `default` that `Level.tab0` reads, and a
longer lane is a `Fin.cons` as `Fold.unconsTable` builds it. With these forms the kernel can
evaluate a functional on a unit table: the cast in `Pi.single` then reduces. -/
def lanesList : (L : ℕ) → List (Fin L → Fin 2)
  | 0 => [(inferInstance : Unique (Fin 0 → Fin 2)).default]
  | L + 1 => (lanesList L).flatMap fun mu => [Fin.cons 0 mu, Fin.cons 1 mu]

/-- `lanesList L` lists every lane, so a test that runs over it misses no lane. Used for
`mem_tabUnits` and `mem_pairUpperList`. -/
theorem mem_lanesList : ∀ {L : ℕ} (lam : Fin L → Fin 2), lam ∈ lanesList L
  | 0, lam => List.mem_singleton.mpr (Subsingleton.elim _ _)
  | L + 1, lam => by
    rw [lanesList, List.mem_flatMap]
    refine ⟨Fin.tail lam, mem_lanesList _, ?_⟩
    obtain h0 | h0 : lam 0 = 0 ∨ lam 0 = 1 := by
      generalize lam 0 = c
      fin_cases c <;> simp
    · have h : lam = Fin.cons 0 (Fin.tail lam) := by rw [← h0, Fin.cons_self_tail]
      exact List.mem_cons.mpr (Or.inl h)
    · have h : lam = Fin.cons 1 (Fin.tail lam) := by rw [← h0, Fin.cons_self_tail]
      exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr h))

/-- The tables with one of the vectors `us` at one lane and `0` elsewhere. -/
def tabUnits (L : ℕ) (us : List M) : List (Tab L M) :=
  (lanesList L).flatMap fun lam => us.map fun u => Pi.single lam u

/-- The unit table with `u` at lane `lam` is in `tabUnits L us` for every lane and every `u ∈ us`.
Gives `sep_tabUnits`, and `GoodProbH2.lean` uses it for spans. -/
theorem mem_tabUnits {L : ℕ} {us : List M} (lam : Fin L → Fin 2) {u : M} (hu : u ∈ us) :
    Pi.single lam u ∈ tabUnits L us :=
  List.mem_flatMap.mpr ⟨lam, mem_lanesList lam, List.mem_map.mpr ⟨u, hu, rfl⟩⟩

/-- The unit tables of vectors of `N` are tables with entries in `N`. -/
theorem tabUnits_mem_cube (N : Submodule B M) {L : ℕ} {us : List M} (hus : ∀ u ∈ us, u ∈ N) :
    ∀ T ∈ tabUnits L us, T ∈ cube N L := by
  intro T hT
  obtain ⟨lam, -, hT⟩ := List.mem_flatMap.mp hT
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hT
  refine Submodule.mem_pi.mpr fun mu _ => ?_
  by_cases h : mu = lam
  · rw [h, Pi.single_eq_same]
    exact hus u hu
  · rw [Pi.single_eq_of_ne h]
    exact N.zero_mem

variable (B) in
/-- The vectors `us` separate the functionals: two functionals that agree on `us` are equal. -/
def Sep {V : Type*} [AddCommGroup V] [Module B V] (us : List V) : Prop :=
  ∀ ψ ψ' : Dual B V, (∀ u ∈ us, ψ u = ψ' u) → ψ = ψ'

/-- The unit tables of separating vectors separate the functionals of the tables. -/
theorem sep_tabUnits {L : ℕ} {us : List M} (h : Sep B us) : Sep B (tabUnits L us) := by
  intro ψ ψ' hag
  refine LinearMap.pi_ext' fun lam => ?_
  exact h _ _ fun u hu => hag _ (mem_tabUnits lam hu)

/-- The unit vectors of `Fin n → B`. -/
def finalUnits (n : ℕ) : List (Fin n → B) := (List.finRange n).map fun i => Pi.single i 1

/-- The unit vectors of `Fin n → B` separate the functionals. This is the hypothesis `Sep B all`
under which `goodCheck` and `Prune.goodCheckPruned` imply their predicates (`PruneCheck.lean`,
`GoodProbLevel.lean`). -/
theorem sep_finalUnits (n : ℕ) : Sep B (finalUnits (B := B) n) := by
  intro ψ ψ' hag
  refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
  exact hag _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

end Units

/-! ## Independence of grouped functionals -/

section Keyed

variable {B : Type*} [Field B] [DecidableEq B]

/-- The values of the functionals `gens` on the vectors `us`, one row for each class of
functionals with equal values on `all`. -/
def keyed {V : Type*} [AddCommGroup V] [Module B V] (all us : List V)
    (gens : List (Dual B V)) : List (List B × List B) :=
  (gens.map fun ψ => (rowOn all ψ, rowOn us ψ)).dedup

/-- **Independence of a set of functionals and a family, from the test.** Let `all` separate
the functionals, let `us` be vectors of `U`, let every functional of the set `T` be in the list
`gens`, and let `en` list the indices of the family `f`. If the grouped rows of `gens` and the
rows of `f` pass the test, then the functionals of `T`, each once, and the `f j` are linearly
independent on `U`. -/
theorem indep_of_check {V J : Type*} [AddCommGroup V] [Module B V] (U : Submodule B V)
    {all us : List V} (hall : Sep B all) (hus : ∀ u ∈ us, u ∈ U) (T : Set (Dual B V))
    (gens : List (Dual B V)) (hT : ∀ ψ ∈ T, ψ ∈ gens) (f : J → Dual B V) (en : List J)
    (hen : ∀ j, j ∈ en)
    (h : indepCheck ((keyed all us gens).map Prod.snd ++ en.map fun j => rowOn us (f j)) = true) :
    LinearIndependent B fun i : ↥T ⊕ J =>
      (Sum.elim (fun ψ : ↥T => (ψ : Dual B V)) f i).domRestrict U := by
  refine linearIndependent_domRestrict_of_keyed U us hus _
    (Sum.elim (fun ψ : ↥T => Sum.inl (rowOn all (ψ : Dual B V))) Sum.inr : ↥T ⊕ J → List B ⊕ J) ?_
    ((keyed all us gens).map (fun kr => (Sum.inl kr.1, kr.2)) ++
      en.map fun j => (Sum.inr j, rowOn us (f j))) ?_ ?_
  · rintro (ψ | j) (ψ' | j') e
    · simp only [Sum.elim_inl, Sum.inl.injEq, rowOn] at e
      exact congrArg Sum.inl (Subtype.ext (hall _ _ (List.map_inj_left.mp e)))
    · simp at e
    · simp at e
    · simpa using e
  · rintro (ψ | j)
    · refine List.mem_append_left _
        (List.mem_map.mpr ⟨(rowOn all (ψ : Dual B V), rowOn us (ψ : Dual B V)), ?_, rfl⟩)
      exact List.mem_dedup.mpr (List.mem_map.mpr ⟨ψ, hT _ ψ.2, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨j, hen j, rfl⟩)
  · simpa [List.map_append, List.map_map, Function.comp_def] using h

end Keyed

/-! ## The rounds of a level -/

section Level

variable {B M : Type*} [Field B] [DecidableEq B] [AddCommGroup M] [Module B M] {q : ℕ}

/-- The upper functionals of a round that come in pairs, as a list: of every opened lane of
every column, and of every DEEP point. -/
def pairUpperList (ρ : Fin q → Dual B M) {L : ℕ} {deep : Fin (L + 1) → ℕ}
    (c : Coins B M (L + 1) deep) : List (Dual B (Tab L M)) :=
  ((List.finRange q).flatMap fun a => (lanesList L).map fun lam => openColumn (ρ a) lam) ++
    (List.finRange (deep 0)).map fun m => evalPt (deepPt c m)

omit [DecidableEq B] in
/-- Every upper functional of `pairUppers ρ c` is in the list `pairUpperList ρ c` that the rank
tests read. Used by `good_of_goodLevelCheck` and `indep_of_indepLevelCheck`. -/
theorem mem_pairUpperList (ρ : Fin q → Dual B M) {L : ℕ} {deep : Fin (L + 1) → ℕ}
    (c : Coins B M (L + 1) deep) {ψ : Dual B (Tab L M)} (hψ : ψ ∈ pairUppers ρ c) :
    ψ ∈ pairUpperList ρ c := by
  rcases hψ with ⟨⟨a, lam⟩, rfl⟩ | ⟨m, rfl⟩
  · exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨lam, mem_lanesList lam, rfl⟩⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩)

/-- The test of `Level.Carries` for a single `p` among the singles `sl`. Upper functionals are
compared by their values on `allT`. -/
def carries {L : ℕ} (allT : List (Tab L M)) (x : B) (sl : List (Point B M (L + 1)))
    (p : Point B M (L + 1)) : Bool :=
  decide (skew x ![1, p.1 0] = 0) || sl.any fun p' =>
    decide (rowOn allT (evalPt (tailPt p')) = rowOn allT (evalPt (tailPt p))) &&
      decide (p'.1 0 ≠ p.1 0)

/-- The singles of the next round, as a list: the DEEP points of this round and the carried
singles. -/
def nextList (all : List M) {L : ℕ} {deep : Fin (L + 1) → ℕ} (c : Coins B M (L + 1) deep)
    (sl : List (Point B M (L + 1))) : List (Point B M L) :=
  (List.finRange (deep 0)).map (deepPt c) ++
    (sl.filter (carries (tabUnits L all) (c.x 0) sl)).map tailPt

/-- The test of `Level.Good`: `all` are the unit vectors of the values, `ns` those that the
pads reach, `ρ` the opened columns, `h` the weights and `sl` the singles. -/
def goodLevelCheck (all ns : List M) (ρ : Fin q → Dual B M) : {L : ℕ} → {deep : Fin L → ℕ} →
    Coins B M L deep → Dual B (Tab L M) → List (Point B M L) → Bool
  | 0, _, _, _, _ => true
  | L + 1, _, c, h, sl =>
      decide (c.x 0 ≠ 0) && decide (c.scale 0 ≠ 0) &&
        indepCheck ((keyed (tabUnits L all) (tabUnits L ns)
            (pairUpperList ρ c ++ sl.map fun p => evalPt (tailPt p))).map Prod.snd ++
          ([0, 1] : List (Fin 2)).map fun b => rowOn (tabUnits L ns) (halves h b)) &&
        goodLevelCheck all ns ρ c.tail (stepWeight c h) (nextList all c sl)

/-- **The test of a level implies `Level.Good`.** Let `all` separate the functionals of the
values and let `ns` be vectors of `N`. If `goodLevelCheck` passes for a list `sl` that contains
the singles `S`, then `Good N ρ c h S` holds. -/
theorem good_of_goodLevelCheck (N : Submodule B M) {all ns : List M} (hall : Sep B all)
    (hns : ∀ u ∈ ns, u ∈ N) (ρ : Fin q → Dual B M) :
    ∀ {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep) (h : Dual B (Tab L M))
      (sl : List (Point B M L)) (S : Set (Point B M L)), (∀ p ∈ S, p ∈ sl) →
      goodLevelCheck all ns ρ c h sl = true → Good N ρ c h S
  | 0, _, _, _, _, _, _, _ => trivial
  | L + 1, _, c, h, sl, S, hS, hc => by
    simp only [goodLevelCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hx, hs⟩, hind⟩, hrec⟩ := hc
    rw [Good]
    refine ⟨hx, hs, ?_, good_of_goodLevelCheck N hall hns ρ c.tail _ _ _ ?_ hrec⟩
    · refine indep_of_check (cube N L) (sep_tabUnits hall) (tabUnits_mem_cube N hns)
        (uppers ρ c S) _ (fun ψ hψ => ?_) (halves h) [0, 1]
        (fun j => by fin_cases j <;> simp) hind
      rcases hψ with hψ | ⟨p, hp, rfl⟩
      · exact List.mem_append_left _ (mem_pairUpperList ρ c hψ)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨p, hS p hp, rfl⟩)
    · rintro p (⟨m, rfl⟩ | ⟨p₀, ⟨hp₀, hcar⟩, rfl⟩)
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩)
      · refine List.mem_append_right _
          (List.mem_map.mpr ⟨p₀, List.mem_filter.mpr ⟨hS _ hp₀, ?_⟩, rfl⟩)
        simp only [carries, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
          decide_eq_true_eq]
        rcases hcar with h0 | ⟨p', hp', he, hne⟩
        · exact Or.inl h0
        · exact Or.inr ⟨p', hS _ hp', by rw [he], hne⟩

end Level

/-! ## The rounds of level 0 -/

section Level0

variable {B M : Type*} [Field B] [DecidableEq B] [AddCommGroup M] [Module B M] {q : ℕ}

/-- The test of `Level0.Nonzero`. -/
def nonzeroCheck {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep) : Bool :=
  (List.finRange L).all fun k => decide (c.x k ≠ 0) && decide (c.scale k ≠ 0)

/-- A passing `nonzeroCheck` gives `Level0.Nonzero`: every fold challenge and batching scalar of
level 0 is nonzero. Part of the soundness of the check in `PruneCheck.lean`. -/
theorem nonzero_of_nonzeroCheck {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep)
    (h : nonzeroCheck c = true) : Level0.Nonzero c := by
  intro k
  have hk := List.all_eq_true.mp h k (List.mem_finRange k)
  simpa using hk

/-- The indices of the batched vectors after a round, from a list `en` of those before it. -/
def nextEnum {L : ℕ} {deep : Fin (L + 1) → ℕ} (c : Coins B M (L + 1) deep)
    (st : Level0.Batch B M (L + 1)) (en : List st.Q) : List (st.next c).Q :=
  (en.map Sum.inl ++ (List.finRange (deep 0)).map Sum.inr : List (st.Q ⊕ Fin (deep 0)))

omit [DecidableEq B] in
/-- If `en` lists every batched vector before a round, `nextEnum` lists every one after it: the old
ones and the DEEP points of the round. Carries the hypothesis `∀ q, q ∈ en` through the recursions
of the level-0 tests here and in `GoodProbScalar.lean`. -/
theorem mem_nextEnum {L : ℕ} {deep : Fin (L + 1) → ℕ} (c : Coins B M (L + 1) deep)
    (st : Level0.Batch B M (L + 1)) {en : List st.Q} (hen : ∀ q, q ∈ en) :
    ∀ q, q ∈ nextEnum c st en := by
  intro (q : st.Q ⊕ Fin (deep 0))
  rcases q with q | m
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨q, hen q, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩)

/-- The test of `Level0.DeltaNonzero`, for a list `en` of the indices of the batched
vectors. -/
def deltaCheck : {L : ℕ} → {deep : Fin L → ℕ} → (c : Coins B M L deep) →
    (st : Level0.Batch B M L) → List st.Q → Bool
  | 0, _, _, _, _ => true
  | _ + 1, _, c, st, en =>
      (en.all fun q => decide (delta (c.x 0) ((st.pt q).1 0) ≠ 0)) &&
        deltaCheck c.tail (st.next c) (nextEnum c st en)

/-- A passing `deltaCheck` on a list of every batched vector gives `Level0.DeltaNonzero`:
`Fold.delta ≠ 0` for every batched vector at every round: `GoodS.H1` in `PruneCheck.lean`. -/
theorem deltaNonzero_of_deltaCheck : ∀ {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep)
    (st : Level0.Batch B M L) (en : List st.Q), (∀ q, q ∈ en) → deltaCheck c st en = true →
    Level0.DeltaNonzero c st
  | 0, _, _, _, _, _, _ => trivial
  | L + 1, _, c, st, en, hen, h => by
    simp only [deltaCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    rw [Level0.DeltaNonzero]
    exact ⟨fun q => h.1 q (hen q),
      deltaNonzero_of_deltaCheck c.tail (st.next c) _ (mem_nextEnum c st hen) h.2⟩

/-- The test of `Level0.Indep`: `all` are the unit vectors of the values, `ns` those of the
cube, `ρ` the opened columns and `en` lists the indices of the batched vectors. -/
def indepLevelCheck (all ns : List M) (ρ : Fin q → Dual B M) : {L : ℕ} → {deep : Fin L → ℕ} →
    (c : Coins B M L deep) → (st : Level0.Batch B M L) → List st.Q → Bool
  | 0, _, _, _, _ => true
  | L + 1, _, c, st, en =>
      indepCheck ((keyed (tabUnits L all) (tabUnits L ns) (pairUpperList ρ c)).map Prod.snd ++
          en.map fun q => rowOn (tabUnits L ns) (evalPt (tailPt (st.pt q)))) &&
        indepLevelCheck all ns ρ c.tail (st.next c) (nextEnum c st en)

/-- **The test of the rounds of level 0 implies `Level0.Indep`.** Let `all` separate the
functionals of the values, let `ns` be vectors of `N`, and let `en` list every index of the
batched vectors. -/
theorem indep_of_indepLevelCheck (N : Submodule B M) {all ns : List M} (hall : Sep B all)
    (hns : ∀ u ∈ ns, u ∈ N) (ρ : Fin q → Dual B M) :
    ∀ {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep) (st : Level0.Batch B M L)
      (en : List st.Q), (∀ q, q ∈ en) → indepLevelCheck all ns ρ c st en = true →
      Level0.Indep N ρ c st
  | 0, _, _, _, _, _, _ => trivial
  | L + 1, _, c, st, en, hen, h => by
    simp only [indepLevelCheck, Bool.and_eq_true] at h
    rw [Level0.Indep]
    exact ⟨indep_of_check (cube N L) (sep_tabUnits hall) (tabUnits_mem_cube N hns)
        (pairUppers ρ c) _ (fun ψ hψ => mem_pairUpperList ρ c hψ)
        (fun q => evalPt (tailPt (st.pt q))) en hen h.1,
      indep_of_indepLevelCheck N hall hns ρ c.tail (st.next c) _ (mem_nextEnum c st hen) h.2⟩

/-- The test of `Level0.LinkDet`: `nf q` says that the batched vector `q` is not fresh. -/
def linkDetCheck : {L : ℕ} → {deep : Fin L → ℕ} → (c : Coins B M L deep) →
    (st : Level0.Batch B M L) → List st.Q → (st.Q → Bool) → Bool
  | 0, _, _, _, _, _ => false
  | 1, _, c, st, en, nf => en.any fun q₁ => en.any fun q₂ => en.any fun q₃ =>
      nf q₁ && nf q₂ && nf q₃ && decide (
      st.link q₁ * delta (c.x 0) ((st.pt q₁).1 0) *
          (st.wt q₂ * delta (c.x 0) ((st.pt q₂).1 0) * (st.wt q₃ * (1 + (st.pt q₃).1 0)) -
            st.wt q₃ * delta (c.x 0) ((st.pt q₃).1 0) * (st.wt q₂ * (1 + (st.pt q₂).1 0))) -
        st.wt q₁ * delta (c.x 0) ((st.pt q₁).1 0) *
          (st.link q₂ * delta (c.x 0) ((st.pt q₂).1 0) * (st.wt q₃ * (1 + (st.pt q₃).1 0)) -
            st.link q₃ * delta (c.x 0) ((st.pt q₃).1 0) * (st.wt q₂ * (1 + (st.pt q₂).1 0))) +
        st.wt q₁ * (1 + (st.pt q₁).1 0) *
          (st.link q₂ * delta (c.x 0) ((st.pt q₂).1 0) *
              (st.wt q₃ * delta (c.x 0) ((st.pt q₃).1 0)) -
            st.link q₃ * delta (c.x 0) ((st.pt q₃).1 0) *
              (st.wt q₂ * delta (c.x 0) ((st.pt q₂).1 0))) ≠ 0)
  | _ + 2, _, c, st, en, nf => (en.any fun q₁ => en.any fun q₂ =>
      nf q₁ && nf q₂ && decide (
      st.link q₁ * delta (c.x 0) ((st.pt q₁).1 0) * (st.wt q₂ * delta (c.x 0) ((st.pt q₂).1 0)) -
        st.wt q₁ * delta (c.x 0) ((st.pt q₁).1 0) *
          (st.link q₂ * delta (c.x 0) ((st.pt q₂).1 0)) ≠ 0)) &&
      linkDetCheck c.tail (st.next c) (nextEnum c st en) (Sum.elim (fun _ => true) fun _ => false)

/-- A passing `linkDetCheck` gives `Level0.LinkDet`, provided `nf` marks only batched vectors that
are not fresh: the batched vectors that the test finds in `en` witness the determinants. Used
by `rigid_of_rigidCheck`. -/
theorem linkDet_of_linkDetCheck : ∀ {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep)
    (st : Level0.Batch B M L) (en : List st.Q) (nf : st.Q → Bool),
    (∀ q, nf q = true → ¬ st.fresh q) → linkDetCheck c st en nf = true → Level0.LinkDet c st
  | 0, _, _, _, _, _, _, h => by simp [linkDetCheck] at h
  | 1, _, c, st, en, nf, hnf, h => by
    simp only [linkDetCheck, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨q₁, -, q₂, -, q₃, -, ⟨⟨⟨h1, h2⟩, h3⟩, hdet⟩⟩ := h
    exact ⟨q₁, q₂, q₃, hnf _ h1, hnf _ h2, hnf _ h3, hdet⟩
  | L + 2, _, c, st, en, nf, hnf, h => by
    simp only [linkDetCheck, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨q₁, -, q₂, -, ⟨⟨h1, h2⟩, hdet⟩⟩, hrec⟩ := h
    refine ⟨⟨q₁, q₂, hnf _ h1, hnf _ h2, hdet⟩,
      linkDet_of_linkDetCheck c.tail (st.next c) _ _ ?_ hrec⟩
    intro (q : st.Q ⊕ Fin _) hq
    rcases q with q | m
    · exact fun hf => hf
    · simp at hq

/-- The test of the rank condition of the note's Lemma L: `linkDetCheck` from the second
round on. It fails when the level has no round. -/
def rigidCheck : {L : ℕ} → {deep : Fin L → ℕ} → (c : Coins B M L deep) →
    (st : Level0.Batch B M L) → List st.Q → Bool
  | 0, _, _, _, _ => false
  | _ + 1, _, c, st, en =>
      linkDetCheck c.tail (st.next c) (nextEnum c st en) (Sum.elim (fun _ => true) fun _ => false)

/-- A passing `rigidCheck` gives a level with at least one round and `Level0.Rigid`, through
`Level0.rigid_of_linkDet`. This is `GoodS.H3` in `PruneCheck.lean`; the test can fail where `H3`
holds. -/
theorem rigid_of_rigidCheck : ∀ {L : ℕ} {deep : Fin L → ℕ} (c : Coins B M L deep)
    (st : Level0.Batch B M L) (en : List st.Q), rigidCheck c st en = true →
    0 < L ∧ Level0.Rigid c st
  | 0, _, _, _, _, h => by simp [rigidCheck] at h
  | L + 1, _, c, st, en, h => by
    refine ⟨Nat.succ_pos L, Level0.rigid_of_linkDet c st
      (linkDet_of_linkDetCheck c.tail (st.next c) _ _ ?_ h)⟩
    intro (q : st.Q ⊕ Fin _) hq
    rcases q with q | m
    · exact fun hf => hf
    · simp at hq

end Level0

/-! ## The test of the placement S -/

section Placement

variable {B : Type*} [Field B] [DecidableEq B] {G : Geometry}

/-- The unit vectors of the final message on the cube blocks. -/
def cubeFinalUnits (S : Placement G) : List (Final B G) :=
  (List.finRange S.cubeBlocks).map fun i => Pi.single (S.blk (.inl i)) 1

/-- The unit vectors of the final message off the block-pad blocks. -/
def lowFinalUnits (S : Placement G) : List (Final B G) :=
  cubeFinalUnits S ++
    ((List.finRange S.homeBlocks).map fun i => Pi.single (S.blk (.inr (.inl i))) 1) ++
    (List.finRange S.laneBlocks).map fun i => Pi.single (S.blk (.inr (.inr (.inl i)))) 1

omit [DecidableEq B] in
/-- The unit vectors on the cube blocks lie in `cubeFinal S`. They are the vectors `ns` of the
level-0 rank test, which must lie in the subspace the test is about (`PruneCheck.lean`,
`GoodProbH2Novel.lean`). -/
theorem cubeFinalUnits_mem (S : Placement G) :
    ∀ u ∈ cubeFinalUnits (B := B) S, u ∈ cubeFinal S := by
  intro u hu
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hu
  intro s
  exact Pi.single_eq_of_ne (fun e => by simpa using S.blk.injective e) _

omit [DecidableEq B] in
/-- The unit vectors off the block-pad blocks lie in `lowFinal S`. They are the vectors `ns` of the
level-1 test `goodLevelCheck` (`PruneCheck.lean`, `GoodProbLevel.lean`). -/
theorem lowFinalUnits_mem (S : Placement G) :
    ∀ u ∈ lowFinalUnits (B := B) S, u ∈ lowFinal S := by
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hu
      intro s
      exact Pi.single_eq_of_ne (fun e => by simpa using S.blk.injective e) _
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hu
      intro s
      exact Pi.single_eq_of_ne (fun e => by simpa using S.blk.injective e) _
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hu
    intro s
    exact Pi.single_eq_of_ne (fun e => by simpa using S.blk.injective e) _

/-- The singles of level 1, as a list: the binding points at the switch, the opened positions
of level 0 and the DEEP points of the last round of level 0. -/
def singlesList (κ : Coins B G) : List (Point B (Final B G) G.lanes₁) :=
  (List.finRange G.switchPins).map κ.switchPin ++ (List.finRange G.queries₀).map κ.column₀ ++
    (List.finRange G.lanes₀).flatMap fun k : Fin G.lanes₀ =>
      if (k : ℕ) + 1 = G.lanes₀ then (List.finRange (G.deep₀ k)).map (κ.mid₀ k) else []

omit [DecidableEq B] in
/-- Every single of level 1 is in `singlesList κ`, the list that `goodCheck` tests.
`good_of_goodLevelCheck` needs this to conclude `Level.Good` for all of `singles₁ κ`
(`PruneCheck.lean`). -/
theorem mem_singlesList (κ : Coins B G) : ∀ p ∈ singles₁ κ, p ∈ singlesList κ := by
  rintro p ((⟨i, rfl⟩ | ⟨a, rfl⟩) | ⟨k, m, hk, rfl⟩)
  · exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩))
  · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, ?_⟩)
    simp only [hk, ↓reduceIte]
    exact List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩

/-- The check of the placement S without pruning, for the coins `κ` and the extended weights
`ℓ'`: the tests of `H0'`, `H1`, `H2` and `H3` at level 0 and of `Level.Good` at level 1 on all
the singles. The module docstring lists what each test computes. The check of the prover is
`Prune.goodCheckPruned`, which passes whenever this one does. -/
def goodCheck (S : Placement G) (κ : Coins B G) (ℓ' : Dual B (Words B G)) : Bool :=
  nonzeroCheck (level₀ κ) && decide (κ.switchScale ≠ 0) &&
    deltaCheck (level₀ κ) (pinBatch κ) (List.finRange G.pins) &&
    indepLevelCheck (tabUnits G.lanes₁ (finalUnits G.finalWords))
      (tabUnits G.lanes₁ (cubeFinalUnits S)) (rho₀ κ) (level₀ κ) (pinBatch κ)
      (List.finRange G.pins) &&
    rigidCheck (level₀ κ) (pinBatch κ) (List.finRange G.pins) &&
    goodLevelCheck (finalUnits G.finalWords) (lowFinalUnits S) κ.column₁ κ.level₁ (weight₁ κ ℓ')
      (singlesList κ)

/-- The part of the public check that tests scalars only, with or without pruning: the fold
challenges and batching scalars of level 0 and the scalar at the switch are nonzero,
`Fold.delta ≠ 0` for every batched vector at every round, and the determinants of
`Level0.LinkDet` from the second round on. It has no elimination. -/
def scalarCheck (κ : Coins B G) : Bool :=
  nonzeroCheck (level₀ κ) && decide (κ.switchScale ≠ 0) &&
    deltaCheck (level₀ κ) (pinBatch κ) (List.finRange G.pins) &&
    rigidCheck (level₀ κ) (pinBatch κ) (List.finRange G.pins)

end Placement

end PQZcash.Hinoki.ZK.GoodCheck
