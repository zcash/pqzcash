module

public import Mathlib.Data.List.GetD
public import PQZcash.Coding.Pretenders
public import PQZcash.Hinoki.Soundness.Beep.Analysis.Fold
public import PQZcash.Hinoki.Soundness.RingSwitch.Packing

@[expose] public section

/-!
# The points of a fold: for most of them, few challenges have a pretender

A fold of the opening samples points before its challenge, and the prover sends the evaluations
of the two halves of its message there. `PQZcash/Hinoki/Soundness/Beep/Analysis/Fold.lean`
leaves one bound open: on `Setting.pointsSet`, the lists of points for which some evaluations
leave more challenges with a pretender than the positions outside the threshold, plus one.
This file proves it, from the count of `PQZcash/Coding/Pretenders.lean` (the BEEP paper's
Theorem 3.4): the set has at most `(F L)³ (2 ^ log - 1) ^ m / (b + 1)²` lists of `m` points, for
`F = 2 ^ 128`, the level's list bound `L`, its `b` positions outside the threshold, and
weights that are a zero evader on the folded messages of `2 ^ log` words. That is the paper's
`κ₁` of Theorem 4.3.

## The argument

The count is about a linear encoder on a module of messages, and takes a list bound and a zero
evader. Here the messages are the sequences of field elements that are zero from the length of
a folded message on (`sequences`), the encoder is the level's, on coefficients
(`Setting.encLinear`), and the map of a list of points takes a sequence to its sums with the
rows of the points (`samples`). The two words are the even and the odd lanes of the word
before the fold (`Setting.evenLanes`, `Setting.oddLanes`), whose line is the folded word.

* A pretender of `Fold.lean` gives a pretender of the count, with the same challenge
  (`Setting.pretender_wordOf`): two messages that agree with the two halves on a set of positions
  interleave to a message that agrees with the word there (`Setting.correlated_of_halves`).
* The pretenders of a challenge are in the list of the folded word, so they are at most the
  level's list bound (`Valid.encard_pretenders_le`).
* A sequence that is not zero has all its sums zero for at most `(2 ^ log - 1) ^ m` lists of
  `m` points (`encard_samples_eq_zero_le`).

## What is proved, and what is not

Proved: `Valid.encard_pointsSet_le`, with no hypothesis about the code but the ranges of
`Setting.Valid`. In particular no correlated agreement of the code is assumed, here or in
`PQZcash/Coding/Pretenders.lean`. Nothing is about chance.
-/

namespace PQZcash.Hinoki.Beep.Analysis

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Coding
open RingSwitch.Packing (wordOf)

/-! ## Messages as sequences -/

/-- **The sequences that are zero from `N` on**: the messages of `N` words, as a module. -/
def sequences (N : ℕ) : Submodule F128 (ℕ → F128) where
  carrier := {c | ∀ i, N ≤ i → c i = 0}
  add_mem' := fun {a b} ha hb i hi => by
    rw [Pi.add_apply, ha i hi, hb i hi, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun a c hc i hi => by
    rw [Pi.smul_apply, hc i hi, smul_zero]

/-- The message of `N` words that a sequence starts with. -/
def ofFn (N : ℕ) (c : ℕ → F128) : List F128 := (List.range N).map c

/-- The message that a sequence starts with has `N` words. -/
theorem length_ofFn (N : ℕ) (c : ℕ → F128) : (ofFn N c).length = N := by
  rw [ofFn, List.length_map, List.length_range]

/-- The sequence of a message of `N` words is zero from `N` on. -/
theorem wordOf_mem {w : List F128} {N : ℕ} (h : w.length = N) : wordOf w ∈ sequences N := by
  intro i hi
  exact List.getD_eq_default _ _ (by rw [h]; exact hi)

/-- A sequence that is zero from `N` on is the sequence of the message that it starts with. -/
theorem wordOf_ofFn {N : ℕ} {c : ℕ → F128} (hc : c ∈ sequences N) : wordOf (ofFn N c) = c := by
  funext i
  by_cases hi : i < N
  · rw [wordOf, ofFn,
      List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hi)]
    simp
  · rw [wordOf, List.getD_eq_default _ _ (by rw [length_ofFn]; exact not_lt.mp hi),
      hc i (not_lt.mp hi)]

/-- **The sums of a sequence with the rows of sampled points**, as a linear map: the entry `k`
is the sum of the first `N` entries of the sequence with the row of the point `k`. -/
def samples (row : F128 → List F128) (N : ℕ) (z : List F128) :
    (ℕ → F128) →ₗ[F128] ℕ → F128 where
  toFun c := fun k =>
    if k < z.length then ∑ i ∈ Finset.range N, (row (z.getD k 0)).getD i 0 * c i else 0
  map_add' c c' := by
    funext k
    by_cases hk : k < z.length
    · simp only [hk, ↓reduceIte, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    · simp [hk]
  map_smul' a c := by
    funext k
    by_cases hk : k < z.length
    · simp only [hk, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp [hk]

/-- The sums of the sequence of a message with the rows of sampled points are the sums of the
message with them. -/
theorem samples_wordOf (row : F128 → List F128) {N : ℕ} {w : List F128} (hw : w.length = N)
    (z : List F128) {k : ℕ} (hk : k < z.length) :
    samples row N z (wordOf w) k = dot (· * ·) (row (z.getD k 0)) w := by
  rw [Johnson.dot_eq_sum_range _ _ N (by rw [hw]; exact min_le_right _ _)]
  simp [samples, hk, wordOf]

/-- **A sequence that is not zero has all its sums zero for few lists of points.** With the
weights of a zero evader on messages of `2 ^ log` words, the lists of `m` points at which a
sequence of `2 ^ log` words that is not zero has every sum zero are `(2 ^ log - 1) ^ m` at
most. -/
theorem encard_samples_eq_zero_le {row : F128 → List F128} {log : ℕ}
    (hevader : ZeroEvader row log) {c : ℕ → F128} (hc : c ∈ sequences (2 ^ log))
    (hne : c ≠ 0) (m : ℕ) :
    {z : List F128 | z.length = m ∧ samples row (2 ^ log) z c = 0}.encard
      ≤ (((2 ^ log - 1) ^ m : ℕ) : ℕ∞) := by
  have hentry : ∃ word ∈ ofFn (2 ^ log) c, word ≠ 0 := by
    by_contra hnone
    refine hne (funext fun i => ?_)
    by_cases hi : i < 2 ^ log
    · by_contra hzero
      exact hnone ⟨c i, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hzero⟩
    · exact hc i (not_lt.mp hi)
  refine (Set.encard_le_encard ?_).trans
    (encard_samples_le hevader (length_ofFn _ c) hentry m)
  rintro z ⟨hz, hzero⟩
  refine ⟨hz, fun y hy => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  have hsum := congrFun hzero k
  rw [← wordOf_ofFn hc, samples_wordOf row (length_ofFn _ c) z hk,
    List.getD_eq_getElem _ _ hk] at hsum
  exact hsum

namespace Setting

variable (s : Setting)

/-! ## The encoder, as a linear map -/

/-- The word of a lane is additive in the coefficients. -/
theorem lane_add (c c' : ℕ → F128) : s.lane (c + c') = s.lane c + s.lane c' := by
  funext x
  simp only [lane_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- The word of a lane is homogeneous in the coefficients. -/
theorem lane_smul (a : F128) (c : ℕ → F128) : s.lane (a • c) = a • s.lane c := by
  funext x
  simp only [lane_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The encoder of coefficients in rows of `K` lanes, as a linear map.** -/
noncomputable def encLinear (K : ℕ) : (ℕ → F128) →ₗ[F128] s.Word where
  toFun := s.encFn K
  map_add' c c' := by
    funext x l
    by_cases hl : l < K
    · simp only [encFn, hl, ↓reduceIte, Pi.add_apply]
      exact congrFun (s.lane_add (fun j => c (j * K + l)) fun j => c' (j * K + l)) x
    · simp [encFn, hl]
  map_smul' a c := by
    funext x l
    by_cases hl : l < K
    · simp only [encFn, hl, ↓reduceIte, Pi.smul_apply, RingHom.id_apply]
      exact congrFun (s.lane_smul a fun j => c (j * K + l)) x
    · simp [encFn, hl]

/-- The even lanes of a word, of which a fold takes the first `K`. -/
def evenLanes (K : ℕ) (u : s.Word) : s.Word := fun x l => if l < K then u x (2 * l) else 0

/-- The odd lanes of a word, of which a fold takes the first `K`. -/
def oddLanes (K : ℕ) (u : s.Word) : s.Word := fun x l => if l < K then u x (2 * l + 1) else 0

/-- **The line through the even and the odd lanes of a word is the folded word**, in the first
`K` lanes, and zero in the others. -/
theorem line_lanes (K : ℕ) (u : s.Word) (α : F128) (x : Fin s.code.positions) (l : ℕ) :
    line (s.evenLanes K u x) (s.oddLanes K u x) α l
      = if l < K then foldWord α u x l else 0 := by
  by_cases hl : l < K
  · simp only [line, evenLanes, oddLanes, hl, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, foldWord, foldLanes, interpolate, CharTwo.sub_eq_add]
  · simp [line, evenLanes, oddLanes, hl]

/-! ## Pretenders -/

/-- **Two messages that agree with the two halves of a word interleave to one that agrees with
the word.** If the even and the odd lanes of a word agree on a set of positions with the
codewords of two sequences in rows of `K` lanes, the word agrees there with the codeword of a
message in rows of `2 K` lanes. -/
theorem correlated_of_halves {K : ℕ} {u : s.Word} {S : Finset (Fin s.code.positions)}
    (h : Coding.Correlated (s.encLinear K) (sequences (2 ^ s.rank * K)) (s.evenLanes K u)
      (s.oddLanes K u) S) : s.Correlated (2 * K) u S := by
  obtain ⟨c₁, hc₁, c₂, hc₂, h₁, h₂⟩ := h
  set N := 2 ^ s.rank * K with hN
  set c : ℕ → F128 := fun i => if i % 2 = 0 then c₁ (i / 2) else c₂ (i / 2) with hc
  have hcV : c ∈ sequences (2 ^ s.rank * (2 * K)) := by
    intro i hi
    have hhalf : N ≤ i / 2 := by
      rw [Nat.le_div_iff_mul_le (by decide), hN]
      calc 2 ^ s.rank * K * 2 = 2 ^ s.rank * (2 * K) := by ring
        _ ≤ i := hi
    simp only [hc]
    split
    · exact hc₁ _ hhalf
    · exact hc₂ _ hhalf
  refine ⟨ofFn (2 ^ s.rank * (2 * K)) c, length_ofFn _ c, fun x hx l hl => ?_⟩
  have henc : s.enc (2 * K) (ofFn (2 ^ s.rank * (2 * K)) c) = s.encFn (2 * K) c := by
    show s.encFn (2 * K) (wordOf (ofFn (2 ^ s.rank * (2 * K)) c)) = _
    rw [wordOf_ofFn hcV]
  rw [henc]
  simp only [encFn, hl, ↓reduceIte]
  rcases Nat.even_or_odd' l with ⟨l', rfl | rfl⟩
  · have hl' : l' < K := by omega
    have hlane : (fun j => c (j * (2 * K) + 2 * l')) = fun j => c₁ (j * K + l') := by
      funext j
      have hindex : j * (2 * K) + 2 * l' = 2 * (j * K + l') := by ring
      have hmod : (j * (2 * K) + 2 * l') % 2 = 0 := by rw [hindex]; omega
      have hdiv : (j * (2 * K) + 2 * l') / 2 = j * K + l' := by rw [hindex]; omega
      simp only [hc, hmod, ↓reduceIte, hdiv]
    have hx₁ := congrFun (h₁ x hx) l'
    simp only [encLinear, LinearMap.coe_mk, AddHom.coe_mk, encFn, hl', ↓reduceIte, evenLanes]
      at hx₁
    rw [hlane, hx₁]
  · have hl' : l' < K := by omega
    have hlane : (fun j => c (j * (2 * K) + (2 * l' + 1))) = fun j => c₂ (j * K + l') := by
      funext j
      have hindex : j * (2 * K) + (2 * l' + 1) = 2 * (j * K + l') + 1 := by ring
      have hmod : (j * (2 * K) + (2 * l' + 1)) % 2 ≠ 0 := by rw [hindex]; omega
      have hdiv : (j * (2 * K) + (2 * l' + 1)) / 2 = j * K + l' := by rw [hindex]; omega
      simp only [hc, hmod, ↓reduceIte, hdiv]
    have hx₂ := congrFun (h₂ x hx) l'
    simp only [encLinear, LinearMap.coe_mk, AddHom.coe_mk, encFn, hl', ↓reduceIte, oddLanes]
      at hx₂
    rw [hlane, hx₂]

/-- **A pretender of a fold is a pretender of the count**, with the same challenge: its
sequence is one for the even and the odd lanes of the word. -/
theorem pretender_wordOf {K : ℕ} {u : s.Word} {α : F128} {w : List F128}
    (h : s.Pretender K u α w) :
    Coding.Pretender (s.encLinear K) (sequences (2 ^ s.rank * K)) (s.evenLanes K u)
      (s.oddLanes K u) s.agreement α (wordOf w) := by
  obtain ⟨hlength, S, hS, hagree, hnot⟩ := h
  refine ⟨wordOf_mem hlength, S, hS, fun x hx => ?_, fun hcorrelated =>
    hnot (s.correlated_of_halves hcorrelated)⟩
  funext l
  rw [line_lanes]
  by_cases hl : l < K
  · rw [ite_eq_left hl]
    exact hagree x hx l hl
  · rw [ite_eq_right hl]
    simp [encLinear, encFn, hl]

variable {s}

/-- **A challenge has at most as many pretenders as the level's list bound**: the message that
a pretender starts with is in the list of the folded word. -/
theorem Valid.encard_pretenders_le (h : s.Valid) (K : ℕ) (u : s.Word) (α : F128) :
    {c | Coding.Pretender (s.encLinear K) (sequences (2 ^ s.rank * K)) (s.evenLanes K u)
        (s.oddLanes K u) s.agreement α c}.encard ≤ s.bound := by
  set P := {c | Coding.Pretender (s.encLinear K) (sequences (2 ^ s.rank * K))
    (s.evenLanes K u) (s.oddLanes K u) s.agreement α c} with hP
  have hinjective : Set.InjOn (ofFn (2 ^ s.rank * K)) P := by
    intro c hc c' hc' heq
    rw [← wordOf_ofFn hc.1, ← wordOf_ofFn hc'.1, heq]
  have hsub : ofFn (2 ^ s.rank * K) '' P ⊆ s.list K (foldWord α u) := by
    rintro _ ⟨c, ⟨hcV, S, hS, hagree, -⟩, rfl⟩
    refine ⟨length_ofFn _ c, S, hS, fun x hx l hl => ?_⟩
    have henc : s.enc K (ofFn (2 ^ s.rank * K) c) = s.encFn K c := by
      show s.encFn K (wordOf (ofFn (2 ^ s.rank * K) c)) = _
      rw [wordOf_ofFn hcV]
    have hx := congrFun (hagree x hx) l
    rw [s.line_lanes, ite_eq_left hl] at hx
    rw [henc]
    exact hx
  rw [← hinjective.encard_image]
  exact (Set.encard_le_encard hsub).trans (h.encard_list_le K _)

variable (s)

/-- The first of the two evaluations that a fold reads for each of its points, as a sequence,
and zero where the folded evaluations have no entry. -/
def evenEvaluations (evaluations : List F128) : ℕ → F128 :=
  fun k => if 2 * k + 1 < evaluations.length then evaluations.getD (2 * k) 0 else 0

/-- The second of the two evaluations that a fold reads for each of its points. -/
def oddEvaluations (evaluations : List F128) : ℕ → F128 :=
  fun k => if 2 * k + 1 < evaluations.length then evaluations.getD (2 * k + 1) 0 else 0

end Setting

/-- A folded list has half as many entries, rounded down. -/
theorem length_bindLow_div (α : F128) :
    ∀ list : List F128, (bindLow (· * ·) α list).length = list.length / 2
  | [] => rfl
  | [_] => by simp [bindLow]
  | lo :: hi :: rest => by
    rw [bindLow, List.length_cons, length_bindLow_div α rest, List.length_cons,
      List.length_cons]
    omega

/-- An entry of a folded list is the value at the challenge of the line through two entries of
the list, where the list has both. -/
theorem getD_bindLow_of_lt (α : F128) :
    ∀ (list : List F128) (k : ℕ), 2 * k + 1 < list.length →
      (bindLow (· * ·) α list).getD k 0
        = interpolate (· * ·) (list.getD (2 * k) 0) (list.getD (2 * k + 1) 0) α
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | [_], _, h => by simp at h
  | lo :: hi :: rest, 0, _ => by simp [bindLow]
  | lo :: hi :: rest, k + 1, h => by
    rw [bindLow, List.getD_cons_succ,
      getD_bindLow_of_lt α rest k (by simp only [List.length_cons] at h; omega)]
    simp [Nat.mul_succ]

namespace Setting

variable (s : Setting)

/-- **The challenges with a pretender that has the fold's evaluations are challenges of the
count**: those with a pretender whose sums are on the line through the two evaluations of each
point. -/
theorem deepSet_subset (K : ℕ) (u : s.Word) (row : F128 → List F128)
    (z evaluations : List F128) :
    s.deepSet K u (z.map row) evaluations
      ⊆ consistent (s.encLinear K) (sequences (2 ^ s.rank * K)) (s.evenLanes K u)
        (s.oddLanes K u) s.agreement (samples row (2 ^ s.rank * K) z)
        (evenEvaluations evaluations) (oddEvaluations evaluations) := by
  rintro α ⟨w, hpretender, hsums⟩
  refine ⟨wordOf w, s.pretender_wordOf hpretender, funext fun k => ?_⟩
  have hlength : z.length = evaluations.length / 2 := by
    have h := congrArg List.length hsums
    rw [List.length_map, List.length_map, length_bindLow_div] at h
    exact h
  by_cases hk : k < z.length
  · have hboth : 2 * k + 1 < evaluations.length := by omega
    have hentry : ((z.map row).map (dot (· * ·) · w)).getD k 0
        = (bindLow (· * ·) α evaluations).getD k 0 := by rw [hsums]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_map]; exact hk),
      List.getElem_map, List.getElem_map, getD_bindLow_of_lt α _ k hboth] at hentry
    rw [samples_wordOf row hpretender.1 z hk, List.getD_eq_getElem _ _ hk, hentry]
    simp only [line, evenEvaluations, oddEvaluations, hboth, ↓reduceIte, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, interpolate, CharTwo.sub_eq_add]
  · have hnone : ¬2 * k + 1 < evaluations.length := by omega
    simp [samples, hk, line, evenEvaluations, oddEvaluations, hnone]

variable {s}

/-- The bound with a separate count of the challenges that can have
a pretender. This isolates the coding assumption from the zero evader. -/
theorem Valid.encard_pointsSet_le_of_support (h : s.Valid) {K log : ℕ} (u : s.Word)
    {row : F128 → List F128} (hevader : ZeroEvader row log)
    (hK : 2 ^ s.rank * K = 2 ^ log) (m : ℕ) {N : ℕ}
    (hsupport : {α | ∃ c, PQZcash.Coding.Pretender (s.encLinear K) (sequences (2 ^ s.rank * K))
      (s.evenLanes K u) (s.oddLanes K u) s.agreement α c}.encard ≤ N) :
    (s.pointsSet K u row m).encard
      ≤ (((N * s.bound) ^ 3 * (2 ^ log - 1) ^ m / (s.outside + 1) ^ 2 : ℕ) : ℕ∞) := by
  classical
  refine encard_le_of_forall_finset fun Zt hZt => ?_
  have hcount := card_mul_le_of_support (s.encLinear K) (sequences (2 ^ s.rank * K))
    (s.evenLanes K u) (s.oddLanes K u) s.agreement (h.encard_pretenders_le K u) hsupport
    (fun z => samples row (2 ^ s.rank * K) z) {z : List F128 | z.length = m}
    (E := (2 ^ log - 1) ^ m)
    (fun c hc hne => by
      rw [hK] at hc ⊢
      exact encard_samples_eq_zero_le hevader hc hne m)
    (T := s.outside + 2)
    (by
      rw [Fintype.card_fin]
      have : s.agreement = s.code.positions - s.outside := rfl
      omega)
    Zt
    (fun z hz => by
      obtain ⟨hlength, evaluations, hlarge⟩ := hZt hz
      exact ⟨hlength, evenEvaluations evaluations, oddEvaluations evaluations,
        hlarge.trans (Set.encard_le_encard (s.deepSet_subset K u row z evaluations))⟩)
  rw [Fintype.card_fin] at hcount
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have hsub : s.code.positions - s.agreement + 1 ≤ s.outside + 1 := by
    have : s.agreement = s.code.positions - s.outside := rfl
    omega
  have hfactor : (s.outside + 1) ^ 2
      ≤ ((s.outside + 2) * (s.outside + 2) - (s.outside + 2))
        * (s.outside + 2 - (s.code.positions - s.agreement + 1)) := by
    have hone : 1 ≤ s.outside + 2 - (s.code.positions - s.agreement + 1) := by omega
    have hsq : (s.outside + 2) * (s.outside + 2) - (s.outside + 2)
        = (s.outside + 1) * (s.outside + 2) := by
      have : (s.outside + 2) * (s.outside + 2)
          = (s.outside + 1) * (s.outside + 2) + (s.outside + 2) := by ring
      omega
    rw [hsq]
    calc (s.outside + 1) ^ 2 = (s.outside + 1) * (s.outside + 1) * 1 := by ring
      _ ≤ (s.outside + 1) * (s.outside + 2)
          * (s.outside + 2 - (s.code.positions - s.agreement + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hone
  exact (Nat.mul_le_mul_left _ hfactor).trans hcount

/-- **The set of a fold's points is small** (the paper's `κ₁`). With rows that are a zero
evader on the folded messages of `2 ^ log` words, at most
`(2 ^ 128 L)³ (2 ^ log - 1) ^ m / (b + 1)²` lists of `m` points leave, for some evaluations, more
than `b + 1` challenges with a pretender that has the evaluations: `L` is the level's list
bound and `b` its positions outside the threshold. -/
theorem Valid.encard_pointsSet_le (h : s.Valid) {K log : ℕ} (u : s.Word)
    {row : F128 → List F128} (hevader : ZeroEvader row log)
    (hK : 2 ^ s.rank * K = 2 ^ log) (m : ℕ) :
    (s.pointsSet K u row m).encard
      ≤ (((2 ^ 128 * s.bound) ^ 3 * (2 ^ log - 1) ^ m / (s.outside + 1) ^ 2 : ℕ) : ℕ∞) := by
  refine h.encard_pointsSet_le_of_support u hevader hK m ?_
  exact (Set.encard_le_encard (Set.subset_univ _)).trans (by simp [F128.card])

end Setting

end PQZcash.Hinoki.Beep.Analysis
