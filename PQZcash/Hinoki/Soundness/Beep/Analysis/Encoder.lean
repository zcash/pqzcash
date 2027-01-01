module

public import Mathlib.Data.List.GetD
public import PQZcash.Hinoki.Soundness.Beep.Analysis.Evader

@[expose] public section

/-!
# The code of a level of the BEEP opening, through its folds

A level of the opening commits to a word in rows of lanes, and each of its folds halves the
lanes: the folded word has, in each lane, the line through two lanes of the word, at the fold's
challenge. This file has the code that the word is near at each point of the level: the
encoder of a message in rows of `K` lanes, for every `K`, with what the round lemmas of the
opening take of it.

## The encoder

A word is a symbol for each position and each lane, with the lanes numbered by the natural
numbers (`Setting.Word`). The codeword of a message in rows of `K` lanes has, in the lane
`l < K`, the Reed–Solomon word whose coefficients in the verifier's basis are the lane's words
of the message, and zero in every other lane (`Setting.enc`). With the lanes of the level it
is the codeword of `PQZcash/Hinoki/Soundness/Johnson.lean` (`getD_codeword`), and with one
lane its symbol at a position is the sum of the message with the weights of the position's
point, which is what the verifier computes for a queried position (`enc_one_eq_dot`).

A message is near a word if its codeword agrees with the word, in the first `K` lanes, at as
many positions as the level's threshold asks for (`Setting.Near`). The messages near a word are
its list (`Setting.list`).

## What is proved

For a level within the ranges of `Setting.Valid`, which every level of a key's policy is:

* `Valid.encard_list_le`: the list of a word has at most as many messages as the level's list
  bound, for every number of lanes. This is the Johnson bound of
  `PQZcash/Hinoki/Soundness/Johnson.lean`, which does not depend on the lanes.
* `Valid.eq_of_agree`: two messages whose codewords agree at as many positions as the
  threshold asks for are the same message. The threshold is above the overlap of the code
  (`Valid.rank_lt_agreement`), which is the paper's condition that the proximity parameter is
  below the relative distance.
* `enc_bindLow`: the codeword of a folded message is the fold of the codeword.

Nothing here is about a round of the opening.
-/

namespace PQZcash.Hinoki.Beep.Analysis

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Coding

/-! ## Agreement on a set of positions -/

/-- Two words agree at `t` positions or more exactly if they agree on a set of `t` positions or
more. -/
theorem le_agreement_iff {ι α : Type*} [Fintype ι] [DecidableEq α] {c u : ι → α} {t : ℕ} :
    t ≤ agreement c u ↔ ∃ S : Finset ι, t ≤ S.card ∧ ∀ i ∈ S, c i = u i := by
  constructor
  · intro h
    exact ⟨Finset.univ.filter fun i => c i = u i, h, fun i hi => (Finset.mem_filter.mp hi).2⟩
  · rintro ⟨S, hS, hagree⟩
    refine hS.trans (Finset.card_le_card fun i hi => ?_)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hagree i hi⟩

/-! ## A level -/

/-- **A level of the opening, as far as its code goes**: the number of coordinates of the
verifier's basis, the level's code, and its explicit Johnson slack if the key gives one. -/
structure Setting where
  /-- The number of coordinates of the basis: the base-two logarithm of the number of words of
  the committed message. -/
  size : ℕ
  /-- The code of the level. -/
  code : Code
  /-- The explicit Johnson slack of the level, if the key gives one. -/
  slack : Option ℕ

namespace Setting

variable (s : Setting)

/-- The verifier's basis. -/
def basis : NovelBasis := NovelBasis.new (· * ·) s.size

/-- The base-two logarithm of the number of words of a lane. -/
def rank : ℕ := s.code.messageLog - s.code.lanesLog

/-- The number of positions outside the level's agreement threshold. -/
def outside : ℕ := (Johnson.threshold s.code s.slack).outside

/-- The level's list bound. -/
def bound : ℕ := (Johnson.threshold s.code s.slack).list

/-- The number of positions at which a word of a list agrees with its codeword, at least. -/
def agreement : ℕ := s.code.positions - s.outside

/-- A word of the level: a symbol for each position and each lane. The lanes are numbered by
the natural numbers, so that a fold, which halves the lanes, gives a word of the same kind. -/
abbrev Word : Type := Fin s.code.positions → ℕ → F128

/-- **The ranges of a level** within which its code has the list bound and its basis is a
basis: the ranges of `Johnson.InRange`, a basis of 128 coordinates at most that has the
coordinates of the level's message, and rows that are no longer than the message. Every level
of a key's policy is within them. -/
structure Valid : Prop where
  /-- The code is within the ranges of the Johnson analysis. -/
  range : Johnson.InRange s.code s.slack
  /-- The basis has 128 coordinates at most. -/
  size_le : s.size ≤ 128
  /-- The basis has the coordinates of the level's message. -/
  log_le : s.code.messageLog ≤ s.size
  /-- A row is no longer than the message. -/
  lanes_le : s.code.lanesLog ≤ s.code.messageLog

variable {s}

/-- The basis has the coordinates of a lane. -/
theorem Valid.rank_le (h : s.Valid) : s.rank ≤ s.size := (Nat.sub_le _ _).trans h.log_le

/-- The square of the agreement count is above the positions times the overlap of the code:
the hypothesis of the Johnson bound, at the level's threshold. -/
theorem Valid.overlap_lt (h : s.Valid) :
    s.code.positions * (Johnson.dimension s.code - 1) < s.agreement * s.agreement := by
  obtain ⟨size, code, slack⟩ := s
  cases slack with
  | none =>
    have ha : 2 ^ code.logInvRate * (Johnson.dimension code - 1) ≤ code.positions := by
      calc 2 ^ code.logInvRate * (Johnson.dimension code - 1)
          ≤ 2 ^ code.logInvRate * Johnson.dimension code :=
            Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ ≤ code.positions := by
          rw [Johnson.dimension, Nat.shiftRight_eq_div_pow]
          exact Nat.mul_div_le _ _
    exact (Johnson.default_bound (Johnson.positions_pos code)
      (le_trans (by decide) h.range.two_le_rate) h.range.rate_le ha).1
  | some log =>
    have hle := Johnson.agreementAt_le_positions h.range.two_le_rate
      (h.range.one_le_slack log rfl)
    have hsub : code.positions - (johnson code log).outside
        = Johnson.agreementAt code log := by
      rw [Johnson.johnson_eq]
      exact Nat.sub_sub_self hle
    show code.positions * (Johnson.dimension code - 1)
      < (code.positions - (johnson code log).outside)
        * (code.positions - (johnson code log).outside)
    rw [hsub]
    exact Johnson.positions_mul_overlap_lt code log

/-- **The agreement count is above the overlap of the code.** Two different codewords agree at
fewer positions than a lane has words, so two codewords that agree at as many positions as the
threshold asks for are the same. This is the paper's condition that the proximity parameter is
below the relative distance of the code. -/
theorem Valid.rank_lt_agreement (h : s.Valid) : 2 ^ s.rank - 1 < s.agreement := by
  have hlt := h.overlap_lt
  rw [Johnson.dimension_eq] at hlt
  have hle : s.agreement ≤ s.code.positions := Nat.sub_le _ _
  by_contra hnot
  rw [not_lt] at hnot
  exact absurd hlt (not_lt.mpr (Nat.mul_le_mul hle hnot))

variable (s)

/-! ## A lane -/

/-- **The word of a lane**: the Reed–Solomon word whose coefficients in the basis are the first
`2 ^ rank` entries of `c`. -/
noncomputable def lane (c : ℕ → F128) : Fin s.code.positions → F128 :=
  encode (Johnson.basisPolynomial s.basis s.rank)
    (fun x : Fin s.code.positions => fieldOfNat x) (fun j : Fin (2 ^ s.rank) => c j)

/-- A symbol of a lane's word is the sum of the coefficients with the values of the basis
polynomials at the position's point. -/
theorem lane_apply (c : ℕ → F128) (x : Fin s.code.positions) :
    s.lane c x = ∑ j : Fin (2 ^ s.rank),
      c j * (Johnson.basisPolynomial s.basis s.rank j).eval (fieldOfNat x) :=
  encode_apply ..

/-- The word of a lane whose coefficients are on the line through two lists of coefficients is
on the line through their words. -/
theorem lane_interpolate (c₀ c₁ : ℕ → F128) (α : F128) (x : Fin s.code.positions) :
    s.lane (fun j => interpolate (· * ·) (c₀ j) (c₁ j) α) x
      = interpolate (· * ·) (s.lane c₀ x) (s.lane c₁ x) α := by
  simp only [lane_apply, interpolate]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The word of a lane is a word of the level's lane code. -/
theorem lane_mem (c : ℕ → F128) : s.lane c ∈ Johnson.laneCode s.code := by
  have h := encode_mem_reedSolomon (Johnson.degree_basisPolynomial_lt s.basis s.rank)
    (fun x : Fin s.code.positions => fieldOfNat x) (fun j : Fin (2 ^ s.rank) => c j)
  rw [Johnson.laneCode, Johnson.dimension_eq]
  exact h

/-- The word of a lane with no coefficients is zero. -/
theorem lane_zero : s.lane (fun _ => 0) = fun _ => 0 := by
  funext x
  simp [lane_apply]

variable {s}

/-- **The word of a lane fixes its coefficients**: two lists of coefficients with the same word
have the same first `2 ^ rank` entries. -/
theorem Valid.lane_injective (h : s.Valid) {c c' : ℕ → F128} (heq : s.lane c = s.lane c') :
    ∀ j < 2 ^ s.rank, c j = c' j := by
  have hinj := encode_injective
    (Johnson.linearIndependent_basisPolynomial h.size_le h.rank_le)
    (Johnson.degree_basisPolynomial_lt _ _)
    (Johnson.fieldOfNat_injective h.range.positions_le)
    (by
      rw [Fintype.card_fin, Code.positions]
      exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  intro j hj
  exact congrFun (hinj heq) ⟨j, hj⟩

variable (s)

/-- **A symbol of a lane's word is the sum of the coefficients with the weights of the
position's point**, which the verifier computes. -/
theorem lane_eq_dot (c : ℕ → F128) (x : Fin s.code.positions) :
    s.lane c x
      = dot (· * ·) ((List.range (2 ^ s.rank)).map c)
        (s.basis.weights (· * ·) s.rank (fieldOfNat x)) := by
  rw [lane_apply, Johnson.weights_eq_map_eval,
    Johnson.dot_eq_sum_range _ _ (2 ^ s.rank) (by simp), Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hword : ((List.range (2 ^ s.rank)).map c).getD j 0 = c j := by
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  have hvalue : ((Johnson.polynomials s.basis s.rank).map
      (·.eval (fieldOfNat x))).getD j 0
      = (Johnson.basisPolynomial s.basis s.rank j).eval (fieldOfNat x) := by
    have hzero : (0 : F128) = (fun p : Polynomial F128 => p.eval (fieldOfNat x)) 0 :=
      Polynomial.eval_zero.symm
    conv_lhs => rw [hzero]
    exact List.getD_map ..
  rw [hword, hvalue]

/-! ## The encoder -/

/-- **The codeword of coefficients in rows of `K` lanes**: in the lane `l < K`, the word of the
lane whose coefficients are the entries `j * K + l`, and zero in every other lane. -/
noncomputable def encFn (K : ℕ) (c : ℕ → F128) : s.Word :=
  fun x l => if l < K then s.lane (fun j => c (j * K + l)) x else 0

/-- **The codeword of a message in rows of `K` lanes.** -/
noncomputable def enc (K : ℕ) (w : List F128) : s.Word := s.encFn K fun i => w.getD i 0

/-- A codeword is a word of the level's code, interleaved over the lanes. -/
theorem encFn_mem (K : ℕ) (c : ℕ → F128) :
    s.encFn K c ∈ interleaved (Johnson.laneCode s.code) ℕ := by
  intro l
  by_cases hl : l < K
  · have h : (fun x => s.encFn K c x l) = s.lane (fun j => c (j * K + l)) := by
      funext x
      simp [encFn, hl]
    rw [h]
    exact s.lane_mem _
  · have h : (fun x => s.encFn K c x l) = s.lane (fun _ => 0) := by
      funext x
      simp [encFn, hl, lane_zero]
    rw [h]
    exact s.lane_mem _

variable {s}

/-- **The encoder is injective on the messages of its length.** -/
theorem Valid.enc_injOn (h : s.Valid) (K : ℕ) :
    Set.InjOn (s.enc K) {w | w.length = 2 ^ s.rank * K} := by
  intro w hw w' hw' heq
  have hlength : w.length = 2 ^ s.rank * K := hw
  have hlength' : w'.length = 2 ^ s.rank * K := hw'
  refine List.ext_getElem (by rw [hlength, hlength']) fun i hi hi' => ?_
  have hK : 0 < K := by
    by_contra hzero
    rw [Nat.eq_zero_of_not_pos hzero, Nat.mul_zero] at hlength
    omega
  have hmod : i % K < K := Nat.mod_lt _ hK
  have hrow : i / K < 2 ^ s.rank := by
    rw [Nat.div_lt_iff_lt_mul hK, ← hlength]
    exact hi
  have hlane := h.lane_injective (c := fun j => w.getD (j * K + i % K) 0)
    (c' := fun j => w'.getD (j * K + i % K) 0)
    (by
      funext x
      have hx := congrFun (congrFun heq x) (i % K)
      simpa [enc, encFn, hmod] using hx)
    (i / K) hrow
  rw [Nat.div_add_mod' i K, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at hlane
  exact hlane

variable (s)

/-! ## The messages near a word -/

/-- **A message in rows of `K` lanes is near a word**: it has the length of such a message, and
its codeword agrees with the word in the first `K` lanes at as many positions as the level's
threshold asks for. -/
def Near (K : ℕ) (u : s.Word) (w : List F128) : Prop :=
  w.length = 2 ^ s.rank * K ∧ ∃ S : Finset (Fin s.code.positions),
    s.agreement ≤ S.card ∧ ∀ x ∈ S, ∀ l < K, s.enc K w x l = u x l

/-- **The list of a word**: the messages in rows of `K` lanes that are near it. -/
def list (K : ℕ) (u : s.Word) : Set (List F128) := {w | s.Near K u w}

variable {s}

/-- **The list of a word has at most as many messages as the level's list bound**, for every
number of lanes. -/
theorem Valid.encard_list_le (h : s.Valid) (K : ℕ) (u : s.Word) :
    (s.list K u).encard ≤ s.bound := by
  classical
  have hdec : ListDecodable (Set.range (s.enc K)) s.agreement s.bound :=
    (Johnson.listDecodable_level h.range ℕ).mono
      (by
        rintro _ ⟨w, rfl⟩
        exact s.encFn_mem K _) le_rfl le_rfl
  have hle := hdec.encard_messages_le (h.enc_injOn K)
    (fun x l => if l < K then u x l else 0)
  refine (Set.encard_le_encard ?_).trans hle
  rintro w ⟨hlength, S, hS, hagree⟩
  refine ⟨hlength, le_agreement_iff.mpr ⟨S, hS, fun x hx => ?_⟩⟩
  funext l
  by_cases hl : l < K
  · simp [hl, hagree x hx l hl]
  · simp [enc, encFn, hl]

/-- **Two messages whose codewords agree at as many positions as the threshold asks for are the
same message.** -/
theorem Valid.eq_of_agree (h : s.Valid) {K : ℕ} {w w' : List F128}
    (hw : w.length = 2 ^ s.rank * K) (hw' : w'.length = 2 ^ s.rank * K)
    {S : Finset (Fin s.code.positions)} (hS : s.agreement ≤ S.card)
    (hagree : ∀ x ∈ S, ∀ l < K, s.enc K w x l = s.enc K w' x l) : w = w' := by
  classical
  by_contra hne
  have hne' : s.enc K w ≠ s.enc K w' := fun heq => hne (h.enc_injOn K hw hw' heq)
  have hoverlap : Overlap (interleaved (Johnson.laneCode s.code) ℕ)
      (Johnson.dimension s.code - 1) :=
    (overlap_reedSolomon (Johnson.fieldOfNat_injective h.range.positions_le) _).interleaved
  have hle : Coding.agreement (s.enc K w) (s.enc K w') ≤ Johnson.dimension s.code - 1 :=
    hoverlap _ (s.encFn_mem K _) _ (s.encFn_mem K _) hne'
  have hge : S.card ≤ Coding.agreement (s.enc K w) (s.enc K w') :=
    le_agreement_iff.mpr ⟨S, le_rfl, fun x hx => by
      funext l
      by_cases hl : l < K
      · exact hagree x hx l hl
      · simp [enc, encFn, hl]⟩
  have hlt := h.rank_lt_agreement
  rw [Johnson.dimension_eq] at hle
  have hrank : s.code.messageLog - s.code.lanesLog = s.rank := rfl
  rw [hrank] at hle
  omega

variable (s)

/-! ## A fold -/

/-- **The fold of the lanes of a symbol** at a challenge: in each lane, the value at the
challenge of the line through two lanes of the symbol. -/
def foldLanes (α : F128) (f : ℕ → F128) : ℕ → F128 :=
  fun l => interpolate (· * ·) (f (2 * l)) (f (2 * l + 1)) α

/-- **The fold of a word** at a challenge: the fold of the lanes of each of its symbols. -/
def foldWord {n : ℕ} (α : F128) (u : Fin n → ℕ → F128) : Fin n → ℕ → F128 :=
  fun x => foldLanes α (u x)

/-- An entry of a folded list is the value at the challenge of the line through two entries of
the list. -/
theorem getD_bindLow (α : F128) {half : ℕ} {w : List F128} (h : w.length = 2 * half)
    (i : ℕ) :
    (bindLow (· * ·) α w).getD i 0
      = interpolate (· * ·) (w.getD (2 * i) 0) (w.getD (2 * i + 1) 0) α := by
  induction half generalizing w i with
  | zero =>
    rw [List.length_eq_zero_iff.mp (by omega : w.length = 0)]
    simp [bindLow, interpolate]
  | succ half ih =>
    match w, h with
    | lo :: hi :: rest, h =>
      cases i with
      | zero => simp [bindLow]
      | succ i =>
        rw [bindLow, List.getD_cons_succ, ih (by simp at h; omega)]
        simp [Nat.mul_succ]

/-- **The codeword of a folded message is the fold of the codeword**, in the lanes of the
folded message. -/
theorem enc_bindLow (K : ℕ) (α : F128) {half : ℕ} {w : List F128} (h : w.length = 2 * half)
    (x : Fin s.code.positions) {l : ℕ} (hl : l < K) :
    s.enc K (bindLow (· * ·) α w) x l = foldWord α (s.enc (2 * K) w) x l := by
  have hlo : 2 * l < 2 * K := by omega
  have hhi : 2 * l + 1 < 2 * K := by omega
  simp only [enc, encFn, foldWord, foldLanes, hl, hlo, hhi, ↓reduceIte]
  rw [← lane_interpolate]
  congr 1
  funext j
  rw [getD_bindLow α h]
  congr 2 <;> ring_nf

/-! ## The encoder and the verifier's sums -/

/-- A list is its entries, in order. -/
theorem map_getD_range (w : List F128) :
    (List.range w.length).map (fun i => w.getD i 0) = w := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h₂]

/-- **With one lane, a symbol of a codeword is the sum of the message with the weights of the
position's point**: the value at the position that the verifier computes for a message. -/
theorem enc_one_eq_dot {w : List F128} (hw : w.length = 2 ^ s.rank)
    (x : Fin s.code.positions) :
    s.enc 1 w x 0 = dot (· * ·) w (s.basis.weights (· * ·) s.rank (fieldOfNat x)) := by
  have h := s.lane_eq_dot (fun i => w.getD i 0) x
  rw [← hw, map_getD_range] at h
  simpa [enc, encFn] using h

/-- **With the lanes of the level, the codeword is the codeword of the Johnson analysis**: a
row of that one holds the symbols of the first lanes. -/
theorem getD_codeword (w : List F128) (x : Fin s.code.positions) {l : ℕ}
    (hl : l < s.code.lanes) :
    (Johnson.codeword s.basis s.code w x).getD l 0 = s.enc s.code.lanes w x l := by
  rw [Johnson.codeword, Johnson.getD_row _ _ _ _ hl, Johnson.laneValue_eq_encode]
  simp only [enc, encFn, hl, ↓reduceIte]
  rfl

/-- **The word of a commitment**: the symbols of its rows, and zero where a row has no lane. -/
def lanesOf {n : ℕ} (word : Fin n → List F128) : Fin n → ℕ → F128 :=
  fun x l => (word x).getD l 0

variable {s}

/-- **A message near the word of a commitment is in the word's list, as the Johnson analysis
counts it**: its codeword agrees with the rows at as many positions as the threshold asks
for. -/
theorem Near.le_agreement {word : Fin s.code.positions → List F128}
    (hword : ∀ x, (word x).length = s.code.lanes) {w : List F128}
    (h : s.Near s.code.lanes (lanesOf word) w) :
    s.agreement ≤ Coding.agreement (Johnson.codeword s.basis s.code w) word := by
  obtain ⟨-, S, hS, hagree⟩ := h
  refine le_agreement_iff.mpr ⟨S, hS, fun x hx => ?_⟩
  have hlength : (Johnson.codeword s.basis s.code w x).length = s.code.lanes := by
    simp [Johnson.codeword, Johnson.row]
  refine List.ext_getElem (by rw [hlength, hword]) fun l h₁ h₂ => ?_
  have hl : l < s.code.lanes := by rwa [hlength] at h₁
  have hentry := hagree x hx l hl
  rw [← s.getD_codeword w x hl, lanesOf, List.getD_eq_getElem _ _ h₁,
    List.getD_eq_getElem _ _ h₂] at hentry
  exact hentry

end Setting

end PQZcash.Hinoki.Beep.Analysis
