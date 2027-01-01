module

public import PQZcash.Hinoki.Soundness.Beep.Analysis
public import PQZcash.Hinoki.Soundness.Beep.Analysis.Computed
public import PQZcash.Hinoki.Soundness.Beep.Tests

@[expose] public section

/-!
# Tests that are computed for the sets of the analysis that read a level's list

The sets of the opening's folds, of its pin and of its queries read the list of a word of a level
(`Setting.list`), which `Setting.nearTest` decides. This file decides membership in them, each
by a search through every message of the list's length (`Beep.findMessage`): programs, not
decoders that one could run at a policy's sizes.

* `Setting.listBatchTest`: the set of a batch over a level's list (`Beep.batchSet`), which is
  that of a fold's batch (`Setting.foldBatch`) and the last part of the set between the levels.
* `Setting.pinSetTest`: the set of the second level's binding points (`Setting.pinSet`), by a
  double search.
* `Setting.sumcheckSetTest`: the set of a fold's sumcheck (`Setting.sumcheckSet`).
* `Setting.farSetTest`: the set of a level's queries (`Setting.farSet`), for candidates given by
  a test; it meets the same candidate as `farSet` does.
-/

namespace PQZcash.Hinoki.Beep.Analysis

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Coding

namespace Setting

variable (s : Setting)

/-- A message of a level's list has `2 ^ rank * K` words. -/
theorem length_of_mem_list {K : ℕ} {u : s.Word} {w : List F128} (h : w ∈ s.list K u) :
    w.length = 2 ^ s.rank * K :=
  h.1

/-- **Whether challenges are in the set of a batch over a level's list**, computed: a search
through the messages of `2 ^ rank * K` words (`Beep.batchSetTest`). -/
def listBatchTest (K : ℕ) (u : s.Word) (weights : List F128) (target : F128)
    (rows : List (List F128)) (claims gamma : List F128) : Bool :=
  batchSetTest (s.nearTest K u) (2 ^ s.rank * K) weights target rows claims gamma

/-- The computed test of a batch over a level's list is membership in its set. -/
theorem listBatchTest_iff (K : ℕ) (u : s.Word) (weights : List F128) (target : F128)
    (rows : List (List F128)) (claims gamma : List F128) :
    s.listBatchTest K u weights target rows claims gamma = true
      ↔ gamma ∈ batchSet (s.list K u) weights target rows claims :=
  batchSetTest_iff (fun w => s.nearTest_iff K u w) (fun _ h => s.length_of_mem_list h)
    weights target rows claims gamma

/-- **Whether points are in the set of the second level's binding points**, computed: there are
`m` of them, and a search through the messages of `2 ^ rank * K` words finds one of the list for
which a second search finds another of the list with the same sums with their rows. -/
def pinSetTest (K : ℕ) (u : s.Word) (row : F128 → List F128) (m : ℕ) (z : List F128) : Bool :=
  decide (z.length = m)
    && (findMessage (fun w => s.nearTest K u w
      && (findMessage (fun w' => s.nearTest K u w' && decide (w ≠ w')
        && decide ((z.map row).map (dot (· * ·) · w) = (z.map row).map (dot (· * ·) · w')))
        (2 ^ s.rank * K)).isSome) (2 ^ s.rank * K)).isSome

/-- **The computed test of the pin's set is membership in it.** -/
theorem pinSetTest_iff (K : ℕ) (u : s.Word) (row : F128 → List F128) (m : ℕ) (z : List F128) :
    s.pinSetTest K u row m z = true ↔ z ∈ s.pinSet K u row m := by
  unfold pinSetTest pinSet
  simp only [Bool.and_eq_true, decide_eq_true_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hlength, hfound⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hfound
    have h := (findMessage_spec hw).2
    simp only [Bool.and_eq_true] at h
    obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp h.2
    have h' := (findMessage_spec hw').2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    exact ⟨hlength, w, (s.nearTest_iff K u w).mp h.1, w', (s.nearTest_iff K u w').mp h'.1.1,
      h'.1.2, h'.2⟩
  · rintro ⟨hlength, w, hw, w', hw', hne, heq⟩
    refine ⟨hlength, isSome_findMessage (s.length_of_mem_list hw) ?_⟩
    simp only [Bool.and_eq_true]
    refine ⟨(s.nearTest_iff K u w).mpr hw, isSome_findMessage (s.length_of_mem_list hw') ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨(s.nearTest_iff K u w').mpr hw', hne⟩, heq⟩

/-- **Whether a challenge is in the set of a fold's sumcheck**, computed: a search through the
messages of `2 ^ rank * K` words finds one of the list that does not have the claim and whose
folded sum agrees with the fold's polynomial at the challenge. -/
def sumcheckSetTest (K : ℕ) (u : s.Word) (weights : List F128) (claim constant leading : F128)
    (α : F128) : Bool :=
  (findMessage (fun w => s.nearTest K u w && decide (dot (· * ·) weights w ≠ claim
    ∧ dot (· * ·) (bindLow (· * ·) α weights) (bindLow (· * ·) α w)
      = quadratic constant leading claim α)) (2 ^ s.rank * K)).isSome

/-- **The computed test of a fold's sumcheck set is membership in it.** -/
theorem sumcheckSetTest_iff (K : ℕ) (u : s.Word) (weights : List F128)
    (claim constant leading α : F128) :
    s.sumcheckSetTest K u weights claim constant leading α = true
      ↔ α ∈ s.sumcheckSet K u weights claim constant leading := by
  unfold sumcheckSetTest sumcheckSet
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hfound
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hfound
    have h := (findMessage_spec hw).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨w, (s.nearTest_iff K u w).mp h.1, h.2⟩
  · rintro ⟨w, hw, hset⟩
    refine isSome_findMessage (s.length_of_mem_list hw) ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(s.nearTest_iff K u w).mpr hw, hset⟩

/-- **Whether a position is one at which a message's codeword has a word's symbol**, computed, in
the first lane. -/
def agreeingTest (u : s.Word) (w : List F128) (x : ℕ) : Bool :=
  if hx : x < s.code.positions then decide (s.encOf 1 w ⟨x, hx⟩ 0 = u ⟨x, hx⟩ 0) else false

/-- The computed test of an agreeing position is membership in `agreeing`. -/
theorem agreeingTest_iff (u : s.Word) (w : List F128) (x : ℕ) :
    s.agreeingTest u w x = true ↔ x ∈ s.agreeing u w := by
  classical
  unfold agreeingTest agreeing
  rw [Finset.mem_image]
  constructor
  · intro h
    split at h
    · rename_i hx
      refine ⟨⟨x, hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [← encOf_eq]
      exact of_decide_eq_true h
    · cases h
  · rintro ⟨⟨y, hy⟩, hmem, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hy), decide_eq_true_eq, encOf_eq]
    exact (Finset.mem_filter.mp hmem).2

/-- **Whether a position is in the set of a level's queries**, computed, for candidates given by
a test: the first message of `2 ^ rank` words that the test takes and that is not near the word,
which a search meets, has the word's symbol at the position. It meets the candidate that
`farSet` meets. -/
def farSetTest (u : s.Word) (candidates : List F128 → Bool) (x : ℕ) : Bool :=
  match findMessage (fun w => candidates w && !s.nearTest 1 u w) (2 ^ s.rank) with
  | some w => s.agreeingTest u w x
  | none => false

/-- **The computed test of a level's queries is membership in `farSet`**, for a test that takes
exactly the candidates. -/
theorem farSetTest_iff (u : s.Word) {candidates : Set (List F128)} {test : List F128 → Bool}
    (htest : ∀ w, test w = true ↔ w ∈ candidates) (x : ℕ) :
    s.farSetTest u test x = true ↔ x ∈ s.farSet u candidates := by
  classical
  have hfg : ∀ f : List F128 → Bool, (∀ w, f w = true ↔ (w ∈ candidates ∧ ¬s.Near 1 u w)) →
      f = fun w => test w && !s.nearTest 1 u w := by
    intro f hf
    funext w
    rw [Bool.eq_iff_iff, hf, Bool.and_eq_true, Bool.not_eq_true', htest, ← s.nearTest_iff,
      Bool.not_eq_true]
  unfold farSetTest farSet
  rw [hfg _ fun w => decide_eq_true_iff]
  cases findMessage (fun w => test w && !s.nearTest 1 u w) (2 ^ s.rank) with
  | some w => exact s.agreeingTest_iff u w x
  | none => simp

end Setting

/-- **Whether a message is among those of the second word's list with the evaluations that the
prover sent at the second level's binding points**, computed: the candidates of the first level's
queries (`pinned`). -/
def pinnedTest (p : Policy) (second : Fin (Johnson.secondCode p).positions → List F128)
    (f : Folded) (w : List F128) : Bool :=
  (setting p .second).nearTest (2 ^ p.second.lanesLog) (Setting.lanesOf second) w
    && decide ((f.pinPoints.map ((setting p .second).basis.weights (· * ·) p.secondLog)).map
      (dot (· * ·) · w) = f.pinClaims)

/-- The computed test of the pinned messages is membership in `pinned`. -/
theorem pinnedTest_iff (p : Policy) (second : Fin (Johnson.secondCode p).positions → List F128)
    (f : Folded) (w : List F128) : pinnedTest p second f w = true ↔ w ∈ pinned p second f := by
  rw [pinnedTest, Bool.and_eq_true, Setting.nearTest_iff, decide_eq_true_eq]
  rfl

end PQZcash.Hinoki.Beep.Analysis
