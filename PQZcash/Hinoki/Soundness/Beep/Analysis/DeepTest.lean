module

public import PQZcash.Hinoki.Soundness.Beep.Analysis.Tests

@[expose] public section

/-!
# The test of a pretender, and of the set of the challenges with one

A pretender (`Setting.Pretender`) is a message whose codeword agrees with the folded word on a set
of positions on which the word before the fold agrees with no codeword (`Setting.Correlated`).
This file decides it, and the set of the challenges with a pretender (`Setting.deepSet`), by
functions that are computed.

* `Setting.correlatedTest K u S`: a search through the messages of `2 ^ rank * K` words for one
  whose codeword agrees with the word on the positions of the list `S` (`correlatedTest_iff`).
* `Setting.pretenderTest K u α w`: a search through the sublists of the positions, each a set of
  positions, for one with as many positions as the threshold asks for, on which the message agrees
  with the folded word and the word agrees with no codeword (`pretenderTest_iff`).
* `Setting.deepSetTest K u rows evaluations α`: a search for a pretender with the folded
  evaluations (`deepSetTest_iff`).

These are searches through every message and every set of positions: programs, not tests that
one could run at a policy's sizes.
-/

namespace PQZcash.Hinoki.Beep.Analysis

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Coding

namespace Setting

variable (s : Setting)

/-- **Whether a word agrees with a codeword on a list of positions**, computed: a search through
the messages of `2 ^ rank * K` words for one whose first `K` lanes agree with the word there. -/
def correlatedTest (K : ℕ) (u : s.Word) (S : List (Fin s.code.positions)) : Bool :=
  (findMessage (fun w => S.all fun x => (List.range K).all fun l =>
    decide (s.encOf K w x l = u x l)) (2 ^ s.rank * K)).isSome

/-- The computed test of a correlation on a list of positions is `Correlated` of their set. -/
theorem correlatedTest_iff (K : ℕ) (u : s.Word) (S : List (Fin s.code.positions)) :
    s.correlatedTest K u S = true ↔ s.Correlated K u S.toFinset := by
  have hpred : ∀ w : List F128, (S.all fun x => (List.range K).all fun l =>
      decide (s.encOf K w x l = u x l)) = true
      ↔ ∀ x ∈ S.toFinset, ∀ l < K, s.enc K w x l = u x l := by
    intro w
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, List.mem_toFinset, encOf_eq]
  unfold correlatedTest Correlated
  constructor
  · intro h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hlength, hall⟩ := findMessage_spec hw
    exact ⟨w, hlength, (hpred w).mp hall⟩
  · rintro ⟨w, hlength, hall⟩
    exact isSome_findMessage hlength ((hpred w).mpr hall)

/-- **Whether a message is a pretender at a challenge**, computed: it has `2 ^ rank * K` words,
and a search through the sublists of the positions finds one with as many positions as the
threshold asks for, on which the message's codeword agrees with the folded word and on which the
word agrees with no codeword in rows of `2 * K` lanes. -/
def pretenderTest (K : ℕ) (u : s.Word) (α : F128) (w : List F128) : Bool :=
  decide (w.length = 2 ^ s.rank * K)
    && (List.finRange s.code.positions).sublists.any fun S =>
      decide (s.agreement ≤ S.length)
        && (S.all fun x => (List.range K).all fun l =>
          decide (s.encOf K w x l = foldWord α u x l))
        && !s.correlatedTest (2 * K) u S

/-- **The computed test of a pretender is `Pretender`.** -/
theorem pretenderTest_iff (K : ℕ) (u : s.Word) (α : F128) (w : List F128) :
    s.pretenderTest K u α w = true ↔ s.Pretender K u α w := by
  classical
  unfold pretenderTest Pretender
  rw [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨S, hS, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
      List.mem_range] at h
    obtain ⟨⟨hcard, hagree⟩, hcorr⟩ := h
    have hnodup : S.Nodup := (List.mem_sublists.mp hS).nodup (List.nodup_finRange _)
    refine ⟨S.toFinset, ?_, fun x hx l hl => ?_, fun hc => ?_⟩
    · rw [List.toFinset_card_of_nodup hnodup]
      exact hcard
    · rw [← encOf_eq]
      exact hagree x (List.mem_toFinset.mp hx) l hl
    · rw [← s.correlatedTest_iff] at hc
      rw [hc] at hcorr
      cases hcorr
  · rintro ⟨T, hcard, hagree, hcorr⟩
    have htoFinset : ((List.finRange s.code.positions).filter (· ∈ T)).toFinset = T := by
      ext x
      simp
    have hnodup : ((List.finRange s.code.positions).filter (· ∈ T)).Nodup :=
      (List.nodup_finRange _).filter _
    refine ⟨(List.finRange s.code.positions).filter (· ∈ T),
      List.mem_sublists.mpr List.filter_sublist, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
      List.mem_range]
    refine ⟨⟨?_, fun x hx l hl => ?_⟩, ?_⟩
    · rw [← List.toFinset_card_of_nodup hnodup, htoFinset]
      exact hcard
    · rw [encOf_eq]
      exact hagree x (by simpa using (List.mem_filter.mp hx).2) l hl
    · cases hc : s.correlatedTest (2 * K) u ((List.finRange s.code.positions).filter (· ∈ T))
      · rfl
      · rw [s.correlatedTest_iff, htoFinset] at hc
        exact absurd hc hcorr

/-- **Whether a challenge has a pretender with the folded evaluations**, computed: a search
through the messages of `2 ^ rank * K` words finds a pretender whose sums with the rows are the
evaluations folded at the challenge. -/
def deepSetTest (K : ℕ) (u : s.Word) (rows : List (List F128)) (evaluations : List F128)
    (α : F128) : Bool :=
  (findMessage (fun w => s.pretenderTest K u α w
    && decide (rows.map (dot (· * ·) · w) = bindLow (· * ·) α evaluations))
    (2 ^ s.rank * K)).isSome

/-- **The computed test of the challenges with a pretender is membership in `deepSet`.** -/
theorem deepSetTest_iff (K : ℕ) (u : s.Word) (rows : List (List F128)) (evaluations : List F128)
    (α : F128) :
    s.deepSetTest K u rows evaluations α = true ↔ α ∈ s.deepSet K u rows evaluations := by
  unfold deepSetTest deepSet
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
    have hf := (findMessage_spec hw).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    exact ⟨w, (s.pretenderTest_iff K u α w).mp hf.1, hf.2⟩
  · rintro ⟨w, hpretender, hrows⟩
    refine isSome_findMessage hpretender.1 ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(s.pretenderTest_iff K u α w).mpr hpretender, hrows⟩

end Setting

end PQZcash.Hinoki.Beep.Analysis
