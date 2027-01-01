module

public import PQZcash.Hinoki.Soundness.Beep.Analysis.DeepTest
public import PQZcash.Hinoki.Soundness.Beep.Count

@[expose] public section

/-!
# The tests of the sets of a fold's points and of its challenge

The set of a fold's points (`Setting.pointsSet`) holds the points at which some evaluations have
more challenges with a pretender than the positions outside the threshold, plus one; the set of a
fold's challenge (`Setting.challengeSet`) adds to the sumcheck's the challenges with a pretender,
if they are few. This file decides both, by counting the challenges with a pretender over the
whole field (`Beep.countF128`), and for the points by a search through the evaluations: the
evaluations matter only through their fold, so those of twice as many entries as the points are
enough (`exists_pointsSet_iff`). These are searches through everything twice over: programs, not
tests that one could run at a policy's sizes.
-/

namespace PQZcash.Hinoki.Beep.Analysis

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Coding

/-- The fold of the first `2 * k` entries of a list is the first `k` entries of its fold. -/
theorem bindLow_take (α : F128) :
    ∀ (k : ℕ) (list : List F128),
      bindLow (· * ·) α (list.take (2 * k)) = (bindLow (· * ·) α list).take k
  | 0, list => by simp [bindLow]
  | k + 1, [] => by simp [bindLow]
  | k + 1, [_] => by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.take_succ_cons, List.take_nil]
    rfl
  | k + 1, lo :: hi :: rest => by
    have h : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [h, List.take_succ_cons, List.take_succ_cons, bindLow, bindLow, List.take_succ_cons,
      bindLow_take α k rest]

namespace Setting

variable (s : Setting)

/-- **The evaluations of `2 * m` entries are enough.** A list of evaluations whose challenges with
a pretender are some has as many folded entries as there are rows, and its first `2 * m` entries
give the same challenges. -/
theorem deepSet_take {K : ℕ} {u : s.Word} {rows : List (List F128)} {evaluations : List F128}
    (hne : (s.deepSet K u rows evaluations).Nonempty) :
    s.deepSet K u rows (evaluations.take (2 * rows.length)) = s.deepSet K u rows evaluations := by
  obtain ⟨β, w, -, hβ⟩ := hne
  have hlength : evaluations.length / 2 = rows.length := by
    have h := congrArg List.length hβ
    rw [List.length_map, length_bindLow_div] at h
    exact h.symm
  ext α
  simp only [deepSet, Set.mem_ofPred_eq]
  have hfold : bindLow (· * ·) α (evaluations.take (2 * rows.length))
      = bindLow (· * ·) α evaluations := by
    rw [bindLow_take, List.take_of_length_le]
    rw [length_bindLow_div, hlength]
  rw [hfold]

/-- **The points of a fold need only evaluations of `2 * m` entries**: some evaluations have
more challenges with a pretender than the positions outside the threshold, plus one, exactly if
some of `2 * rows.length` entries have. -/
theorem exists_pointsSet_iff (K : ℕ) (u : s.Word) (rows : List (List F128)) :
    (∃ evaluations : List F128,
        ((s.outside + 2 : ℕ) : ℕ∞) ≤ (s.deepSet K u rows evaluations).encard)
      ↔ ∃ evaluations : List F128, evaluations.length = 2 * rows.length
        ∧ ((s.outside + 2 : ℕ) : ℕ∞) ≤ (s.deepSet K u rows evaluations).encard := by
  constructor
  · rintro ⟨evaluations, h⟩
    have hne : (s.deepSet K u rows evaluations).Nonempty := by
      rw [← Set.encard_pos]
      exact lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos (s.outside + 1)) h
    obtain ⟨β, w, hw, hβ⟩ := hne
    have hlength : evaluations.length / 2 = rows.length := by
      have h := congrArg List.length hβ
      rw [List.length_map, length_bindLow_div] at h
      exact h.symm
    refine ⟨evaluations.take (2 * rows.length), ?_, ?_⟩
    · rw [List.length_take]
      omega
    · rw [s.deepSet_take ⟨β, w, hw, hβ⟩]
      exact h
  · rintro ⟨evaluations, -, h⟩
    exact ⟨evaluations, h⟩

/-- **Whether points are in the set of a fold's points**, computed: there are `m` of them, and a
search through the evaluations of `2 * m` entries finds some at which the challenges with a
pretender, counted over the whole field, are more than the positions outside the threshold, plus
one. A search through everything twice over. -/
def pointsSetTest (K : ℕ) (u : s.Word) (row : F128 → List F128) (m : ℕ) (z : List F128) : Bool :=
  decide (z.length = m)
    && (findMessage (fun evaluations => decide (s.outside + 2
      ≤ countF128 (s.deepSetTest K u (z.map row) evaluations))) (2 * m)).isSome

/-- **The computed test of a fold's points is membership in `pointsSet`.** -/
theorem pointsSetTest_iff (K : ℕ) (u : s.Word) (row : F128 → List F128) (m : ℕ)
    (z : List F128) : s.pointsSetTest K u row m z = true ↔ z ∈ s.pointsSet K u row m := by
  have hcount : ∀ evaluations, (countF128 (s.deepSetTest K u (z.map row) evaluations) : ℕ∞)
      = (s.deepSet K u (z.map row) evaluations).encard := fun evaluations =>
    countF128_eq_encard fun α => s.deepSetTest_iff K u _ _ α
  unfold pointsSetTest pointsSet
  simp only [Bool.and_eq_true, decide_eq_true_eq, Set.mem_ofPred_eq]
  refine and_congr_right fun hz => ?_
  rw [s.exists_pointsSet_iff, List.length_map, hz]
  constructor
  · intro h
    obtain ⟨evaluations, he⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hlength, hle⟩ := findMessage_spec he
    refine ⟨evaluations, hlength, ?_⟩
    rw [← hcount]
    exact_mod_cast of_decide_eq_true hle
  · rintro ⟨evaluations, hlength, hle⟩
    refine isSome_findMessage hlength (decide_eq_true ?_)
    rw [← hcount] at hle
    exact_mod_cast hle

/-- **Whether a challenge is in the set of a fold's challenge**, computed: it is in the set of the
sumcheck, or it has a pretender and the challenges with one, counted over the whole field, are no
more than the positions outside the threshold, plus one. -/
def challengeSetTest (K : ℕ) (u : s.Word) (weights : List F128) (claim : F128)
    (rows : List (List F128)) (fold : Fold) (α : F128) : Bool :=
  s.sumcheckSetTest (2 * K) u weights claim fold.constant fold.leading α
    || (s.deepSetTest K u rows fold.evaluations α
      && decide (countF128 (s.deepSetTest K u rows fold.evaluations) ≤ s.outside + 1))

/-- **The computed test of a fold's challenge is membership in `challengeSet`.** -/
theorem challengeSetTest_iff (K : ℕ) (u : s.Word) (weights : List F128) (claim : F128)
    (rows : List (List F128)) (fold : Fold) (α : F128) :
    s.challengeSetTest K u weights claim rows fold α = true
      ↔ α ∈ s.challengeSet K u weights claim rows fold := by
  have hcount : (countF128 (s.deepSetTest K u rows fold.evaluations) : ℕ∞)
      = (s.deepSet K u rows fold.evaluations).encard :=
    countF128_eq_encard fun β => s.deepSetTest_iff K u _ _ β
  unfold challengeSetTest challengeSet
  rw [Bool.or_eq_true, Bool.and_eq_true, s.sumcheckSetTest_iff, s.deepSetTest_iff,
    decide_eq_true_eq, Set.mem_union, Set.mem_ofPred_eq, ← hcount]
  exact or_congr Iff.rfl (and_congr Iff.rfl (by exact_mod_cast Iff.rfl))

end Setting

/-- **Whether challenges are in the set of the batch between the levels**, computed: the lengths
that the set asks for, and the set of a batch over the second word's list
(`Setting.listBatchTest`), a search through every message. -/
def joinSetTest (p : Policy) (word : Fin (Johnson.firstCode p).positions → List F128)
    (claim : RingSwitch.PackedClaim) (extended bindingPoints : List F128)
    (second : Fin (Johnson.secondCode p).positions → List F128) (f : Folded) (z : List F128) :
    Bool :=
  decide ((firstEnd p word claim extended bindingPoints f.batch f.first).weights.length
        = 2 ^ p.secondLog
      ∧ f.pinPoints.length = pinSamples p ∧ f.pinClaims.length = f.pinPoints.length
      ∧ f.opening.rows.length = Tier.first.queries p)
    && (setting p .second).listBatchTest (2 ^ p.second.lanesLog) (Setting.lanesOf second)
      (firstEnd p word claim extended bindingPoints f.batch f.first).weights
      (firstEnd p word claim extended bindingPoints f.batch f.first).claim
      (Setting.joinRows (setting p .second).basis p.secondLog f.pinPoints
        (f.opening.rows.map (·.position)))
      (f.pinClaims ++ foldedQueries (· * ·) f.first (f.opening.rows.map (·.row))) z

/-- **The computed test of the batch between the levels is membership in `joinSet`.** -/
theorem joinSetTest_iff (p : Policy) (word : Fin (Johnson.firstCode p).positions → List F128)
    (claim : RingSwitch.PackedClaim) (extended bindingPoints : List F128)
    (second : Fin (Johnson.secondCode p).positions → List F128) (f : Folded) (z : List F128) :
    joinSetTest p word claim extended bindingPoints second f z = true
      ↔ z ∈ joinSet p word claim extended bindingPoints second f := by
  unfold joinSetTest joinSet joinSetFor
  rw [Bool.and_eq_true, decide_eq_true_eq, Setting.listBatchTest_iff]
  simp only [Set.mem_ofPred_eq, and_assoc, pinSamples, Tier.queries, Tier.security]

end PQZcash.Hinoki.Beep.Analysis
