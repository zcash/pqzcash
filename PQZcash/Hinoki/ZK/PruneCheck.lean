module

public import PQZcash.Hinoki.ZK.GoodProbLevel
public import PQZcash.Hinoki.ZK.PruneGood

@[expose] public section

/-!
# The public check with pruned singles, as a computable test

`goodCheckPruned` is the public check of the prover: `Recovery.Decoder.good` is this test with
the reject of a zero coin (`CompactS.checkOf`, `GoodCheckCompact.lean`). It is a `Bool`-valued
test of the coins of an opening and the extended weights of the query. This file proves that
a passing `goodCheckPruned` implies the public predicate `Prune.GoodSPruned`, under which the
pads cover the data (`Prune.coversSPruned`).

`goodCheckPruned` is `GoodCheck.goodCheck` with one change: at level 1 the singles whose value
functional is an opened column of level 1 are dropped from the list before the rank test.
`goodCheck`, the test without pruning, is not the check of the prover. This file proves that
`goodCheckPruned` passes whenever `goodCheck` does.

The statements are exact and algebraic. They do not say how often either test passes
(`PruneComplete.lean` and `PruneStruct.lean` do), and they are not zero-knowledge statements.

## The test

`pruneList all ρ sl` keeps the singles `p` of the list `sl` for which no column `ρ a` has the
values of `p.2` on all the vectors `all`. With `all` the unit vectors of the final message
this is `p.2 ≠ ρ a` for every `a`: the comparison is on all the coordinates, never on the
coordinates that the pads reach, and never by positions. `level₁CheckPruned` is
`GoodCheck.goodLevelCheck` on the pruned list of `GoodCheck.singlesList`, and
`goodCheckPruned` is `goodCheck` with `level₁CheckPruned` as its last factor. The other five
factors are those of `goodCheck`.

## Results

* `mem_pruneList_iff`: the list `pruneList` is `Prune.prune` of the list.
* `goodSPruned_of_goodCheckPruned`: `goodCheckPruned S κ ℓ' = true → GoodSPruned S κ ℓ'`.
* `goodCheckPruned_of_goodCheck`: `goodCheck S κ ℓ' = true → goodCheckPruned S κ ℓ' = true`.
  The pruned test accepts at least as often. The proof goes through `Level.Good`: the test of
  a level is exact (`GoodProb.goodLevelCheck_of_good`), and `Level.Good` passes to fewer
  singles.
* `level₁CheckPruned_of_good`: the pruned test of level 1 passes when `Level.Good` holds for a
  set that contains the pruned singles of the list.
-/

namespace PQZcash.Hinoki.ZK.Prune

open LinearMap Module Submodule Fold Peel Level Disclosures LayoutS GoodCheck RankCheck GoodProb

/-! ## The pruned list -/

section List

variable {B M : Type*} [Field B] [DecidableEq B] [AddCommGroup M] [Module B M] {q : ℕ}

/-- The singles of the list `sl` whose value functional has the values of no column `ρ a` on all
the vectors `all`. -/
def pruneList (all : List M) (ρ : Fin q → Dual B M) {L : ℕ} (sl : List (Point B M L)) :
    List (Point B M L) :=
  sl.filter fun p => !(List.finRange q).any fun a => decide (rowOn all p.2 = rowOn all (ρ a))

/-- When `all` separates the functionals, the pruned list holds the singles of the list whose
value functional is not a column: it is `Prune.prune` of the list. -/
theorem mem_pruneList_iff {all : List M} (hall : Sep B all) (ρ : Fin q → Dual B M) {L : ℕ}
    (sl : List (Point B M L)) (p : Point B M L) :
    p ∈ pruneList all ρ sl ↔ p ∈ prune ρ {p | p ∈ sl} := by
  rw [pruneList, List.mem_filter]
  refine and_congr Iff.rfl ?_
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, List.mem_finRange,
    decide_eq_true_eq, forall_const, Set.mem_range, not_exists]
  refine forall_congr' fun a => not_congr ⟨fun h => ?_, fun h => by rw [h]⟩
  simp only [rowOn] at h
  exact (hall _ _ (List.map_inj_left.mp h)).symm

end List

/-! ## The test of the placement S -/

section Placement

variable {B : Type*} [Field B] [DecidableEq B] {G : Geometry}

/-- The test of `Level.Good` at level 1 for the pruned singles: `GoodCheck.goodLevelCheck` on
the singles of `GoodCheck.singlesList` whose value functional is not an opened column of
level 1. The value functionals are compared on all the unit vectors of the final message. -/
def level₁CheckPruned (S : Placement G) (κ : Coins B G) (ℓ' : Dual B (Words B G)) : Bool :=
  goodLevelCheck (finalUnits G.finalWords) (lowFinalUnits S) κ.column₁ κ.level₁ (weight₁ κ ℓ')
    (pruneList (finalUnits G.finalWords) κ.column₁ (singlesList κ))

/-- The public check with pruned singles, for the placement `S`, the coins `κ` and the
extended weights `ℓ'`: the tests of `H0'`, `H1`, `H2` and `H3` at level 0, as in
`GoodCheck.goodCheck`, and `level₁CheckPruned` at level 1. -/
def goodCheckPruned (S : Placement G) (κ : Coins B G) (ℓ' : Dual B (Words B G)) : Bool :=
  nonzeroCheck (level₀ κ) && decide (κ.switchScale ≠ 0) &&
    deltaCheck (level₀ κ) (pinBatch κ) (List.finRange G.pins) &&
    indepLevelCheck (tabUnits G.lanes₁ (finalUnits G.finalWords))
      (tabUnits G.lanes₁ (cubeFinalUnits S)) (rho₀ κ) (level₀ κ) (pinBatch κ)
      (List.finRange G.pins) &&
    rigidCheck (level₀ κ) (pinBatch κ) (List.finRange G.pins) &&
    level₁CheckPruned S κ ℓ'

/-- The pruned check is the scalar part `scalarCheck`, the test of `H2`, and the pruned test of
level 1. -/
theorem goodCheckPruned_eq (S : Placement G) (κ : Coins B G) (ℓ' : Dual B (Words B G)) :
    goodCheckPruned S κ ℓ' = (scalarCheck κ && (h2Check S κ && level₁CheckPruned S κ ℓ')) :=
  and_rearrange _ _ _ _ _ _

/-- The check without pruning is the scalar part, the test of `H2` and the test of level 1 on
all the singles. -/
theorem goodCheck_eq_and (S : Placement G) (κ : Coins B G) (ℓ' : Dual B (Words B G)) :
    goodCheck S κ ℓ' = (scalarCheck κ && (h2Check S κ && level₁Check S κ ℓ')) :=
  goodCheck_eq S κ ℓ'

/-- **Soundness of the pruned check.** If `goodCheckPruned S κ ℓ' = true`, the public
predicate with pruned singles `GoodSPruned` holds for the coins `κ` and the weights `ℓ'`. This
is an exact algebraic statement. It says nothing about how often the check passes. -/
theorem goodSPruned_of_goodCheckPruned (S : Placement G) (κ : Coins B G)
    (ℓ' : Dual B (Words B G)) (h : goodCheckPruned S κ ℓ' = true) : GoodSPruned S κ ℓ' := by
  simp only [goodCheckPruned, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, hs⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have h1' : H1 κ := deltaNonzero_of_deltaCheck _ (pinBatch κ) _ List.mem_finRange h1
  have h2' : H2 S κ :=
    indep_of_indepLevelCheck (cubeMid (B := B) S) (sep_tabUnits (sep_finalUnits _))
      (tabUnits_mem_cube _ (cubeFinalUnits_mem S)) _ _ (pinBatch κ) _ List.mem_finRange h2
  have h3' : H3 κ := rigid_of_rigidCheck _ (pinBatch κ) _ h3
  exact ⟨⟨nonzero_of_nonzeroCheck _ h0, hs⟩, h1', h2', h3',
    good_of_goodLevelCheck (lowFinal S) (sep_finalUnits _) (lowFinalUnits_mem S) _ _ _ _ _
      (fun p hp => (mem_pruneList_iff (sep_finalUnits _) _ _ p).mpr
        ⟨mem_singlesList κ p hp.1, hp.2⟩) h4⟩

/-- **The pruned test of level 1 passes when `Level.Good` holds for the pruned singles.** For
the values `lowFinal S`, the opened columns, the coins and the weights of level 1, and a set `T`
that contains the singles of the list `singlesList` whose value functional is not an opened
column. -/
theorem level₁CheckPruned_of_good (S : Placement G) (κ : Coins B G) (ℓ' : Dual B (Words B G))
    (T : Set (Point B (Final B G) G.lanes₁))
    (hT : ∀ p ∈ singlesList κ, p.2 ∉ Set.range κ.column₁ → p ∈ T)
    (h : Good (lowFinal S) κ.column₁ κ.level₁ (weight₁ κ ℓ') T) :
    level₁CheckPruned S κ ℓ' = true :=
  goodLevelCheck_of_good (lowFinal S) (sep_finalUnits _) (lowFinalUnits_mem S)
    (lowFinal_le_span S) κ.column₁ κ.level₁ _ _ (Good.mono _ _ _ _ (fun p hp => by
      obtain ⟨h1, h2⟩ := (mem_pruneList_iff (sep_finalUnits _) _ _ p).mp hp
      exact hT p h1 h2) h)

/-- The pruned test of level 1 passes whenever the test of level 1 on all the singles does. -/
theorem level₁CheckPruned_of_level₁Check (S : Placement G) (κ : Coins B G)
    (ℓ' : Dual B (Words B G)) (h : level₁Check S κ ℓ' = true) :
    level₁CheckPruned S κ ℓ' = true :=
  level₁CheckPruned_of_good S κ ℓ' {p | p ∈ singlesList κ} (fun _ hp _ => hp)
    (good_of_goodLevelCheck (lowFinal S) (sep_finalUnits _) (lowFinalUnits_mem S) _ _ _ _ _
      (fun _ hp => hp) h)

/-- **The pruned check passes whenever the check without pruning does.** So the pruned check
rejects an attempt at most as often as `GoodCheck.goodCheck`, for every law of the coins. -/
theorem goodCheckPruned_of_goodCheck (S : Placement G) (κ : Coins B G)
    (ℓ' : Dual B (Words B G)) (h : goodCheck S κ ℓ' = true) : goodCheckPruned S κ ℓ' = true := by
  rw [goodCheck_eq_and] at h
  rw [goodCheckPruned_eq]
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.1, level₁CheckPruned_of_level₁Check S κ ℓ' h.2.2⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end Placement

end PQZcash.Hinoki.ZK.Prune
