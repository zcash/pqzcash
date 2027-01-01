module

public import PQZcash.Hinoki.Soundness.Beep.Analysis.Deep

@[expose] public section

/-!
# The folds of a level of the BEEP opening, one after another

A level of the opening folds its word once for each bit of a lane's index. This file puts the
folds of a level together: the state in front of each fold, the sets of each fold's three
challenges as functions of that state, their bounds, and the lemma of the level.

## The states

`State` is what a level holds in front of a fold: the word that the commitment has been folded
to, the verifier's weights, and its claim. `Setting.stateAt` is the state in front of the fold
`i`, from the state that the level starts with and the folds before `i`: each fold folds the
word at its challenge (`Setting.foldWord`) and leaves the weights and the claim that the
verifier computes (`Fold.weights`, `Fold.claim`). The state after all the folds has the
verifier's own weights and claim (`weights_stateAt`, `claim_stateAt`), and the word that a
queried row folds to (`word_stateAt`).

The fold `i` of a level with `2 ^ lanesLog` lanes folds to `Setting.widthAt i` lanes and to a
message of `2 ^ Setting.logAt i` words, and samples points whose weights are
`Setting.deepRow`: those of one evaluation of a message in rows of lanes for the very first
fold of the opening, and those of a point in the basis otherwise.

## What is proved

* `Valid.alive_of_stateAt`: if the state in front of the fold `i` is alive, then the state
  that the level starts with is alive, or one of the folds before `i` has its points, its
  challenge or its batch in its set (`Setting.foldPoints`, `Setting.foldChallenge`,
  `Setting.foldBatch`). A set is a function of the state in front of its fold and of what the
  fold read and sampled before its challenge.
* `Valid.encard_foldPoints_le`, `Valid.encard_foldChallenge_le`, `Valid.encard_foldBatch_le`:
  the three sets have the sizes of the paper's Theorem 4.3: `(F L)³ (2 ^ h - 1) ^ m / (b + 1)²`
  lists of `m` points, `b + 1 + 2 L` challenges, and `L F ^ m` batches of `m + 1` challenges.

Nothing here is about chance.
-/

namespace PQZcash.Hinoki.Beep.Analysis

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Coding

/-- **What a level holds in front of a fold**: the word that its commitment has been folded to,
the verifier's weights, and its claim. -/
structure State (s : Setting) where
  /-- The word. -/
  word : s.Word
  /-- The weights. -/
  weights : List F128
  /-- The claim. -/
  claim : F128

/-- The lanes of the message whose evaluation the fold `i` samples points for, if the fold is
the very first of the opening and the level says so. -/
def lanesAt (interleaved : Option ℕ) (i : ℕ) : Option ℕ := if i = 0 then interleaved else none

namespace Setting

variable (s : Setting)

/-- **A state is alive**, in rows of `K` lanes: a message near its word has its claim for the
sum with its weights. -/
def AliveAt (K : ℕ) (st : State s) : Prop := s.Alive K st.word st.weights st.claim

/-! ## The numbers of a fold -/

/-- The base-two logarithm of the number of words that the fold `i` folds to. -/
def logAt (i : ℕ) : ℕ := s.code.messageLog - 1 - i

/-- The number of lanes that the fold `i` folds to. -/
def widthAt (i : ℕ) : ℕ := 2 ^ (s.code.lanesLog - (i + 1))

/-- **The weights of a point that a fold samples** (`Fold.deepWeights`): those of one
evaluation of a message in rows of lanes, or those of the point in the basis. -/
def deepRow (interleaved : Option ℕ) (log : ℕ) (z : F128) : List F128 :=
  match interleaved with
  | some lanesLog => interleavedWeights (· * ·) s.basis log lanesLog z
  | none => s.basis.weights (· * ·) log z

/-- The weights of a fold's points are the rows of its points. -/
theorem deepWeights_eq (fold : Fold) (log : ℕ) (interleaved : Option ℕ) :
    fold.deepWeights (· * ·) s.basis log interleaved
      = fold.points.map (s.deepRow interleaved log) := by
  cases interleaved <;> rfl

variable {s}

/-- The weights of a sampled point are as many as the words of the folded message. -/
theorem length_deepRow {interleaved : Option ℕ} {log : ℕ}
    (hlanes : ∀ lanesLog ∈ interleaved, lanesLog ≤ log) (hlog : log ≤ s.size) (z : F128) :
    (s.deepRow interleaved log z).length = 2 ^ log := by
  cases interleaved with
  | none => exact NovelBasis.length_weights (· * ·) hlog z
  | some lanesLog => exact length_interleavedWeights (hlanes lanesLog rfl) hlog z

/-- **The weights of a sampled point are a zero evader** on the folded messages. -/
theorem Valid.zeroEvader_deepRow (h : s.Valid) {interleaved : Option ℕ} {log : ℕ}
    (hlanes : ∀ lanesLog ∈ interleaved, lanesLog ≤ log) (hlog : log ≤ s.size) :
    ZeroEvader (s.deepRow interleaved log) log := by
  cases interleaved with
  | none => exact zeroEvader_weights h.size_le hlog
  | some lanesLog => exact zeroEvader_interleavedWeights h.size_le hlog (hlanes lanesLog rfl)

/-- The lanes of the first fold's evaluation are no more than the words that it folds to, and
no other fold has any. -/
theorem lanesAt_le {interleaved : Option ℕ}
    (hlanes : ∀ lanesLog ∈ interleaved, lanesLog ≤ s.code.messageLog - 1) (i : ℕ) :
    ∀ lanesLog ∈ lanesAt interleaved i, lanesLog ≤ s.logAt i := by
  intro lanesLog hmem
  unfold lanesAt at hmem
  split at hmem
  · rename_i hi
    rw [hi, logAt, Nat.sub_zero]
    exact hlanes lanesLog hmem
  · cases hmem

/-- The fold `i` folds to a message that the basis has the coordinates of. -/
theorem Valid.logAt_le (h : s.Valid) (i : ℕ) : s.logAt i ≤ s.size :=
  (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans h.log_le)

/-- The fold `i` halves the lanes. -/
theorem two_mul_widthAt {i : ℕ} (hi : i < s.code.lanesLog) :
    2 * s.widthAt i = 2 ^ (s.code.lanesLog - i) := by
  rw [widthAt, ← pow_succ']
  congr 1
  omega

/-- The fold `i` folds to a message of `2 ^ logAt i` words, in rows of `widthAt i` lanes. -/
theorem Valid.rank_mul_widthAt (h : s.Valid) {i : ℕ} (hi : i < s.code.lanesLog) :
    2 ^ s.rank * s.widthAt i = 2 ^ s.logAt i := by
  have hlanes := h.lanes_le
  rw [widthAt, rank, logAt, ← pow_add]
  congr 1
  omega

/-- The fold `i` folds a message of twice as many words. -/
theorem Valid.two_mul_logAt (h : s.Valid) {i : ℕ} (hi : i < s.code.lanesLog) :
    2 ^ (s.code.messageLog - i) = 2 * 2 ^ s.logAt i := by
  have hlanes := h.lanes_le
  rw [logAt, ← pow_succ']
  congr 1
  omega

variable (s)

/-! ## The states of a level -/

/-- **The state after a fold**, from the state in front of it: the word folded at the fold's
challenge, with the weights and the claim that the verifier computes. -/
def step (interleaved : Option ℕ) (i : ℕ) (st : State s) (fold : Fold) : State s where
  word := foldWord fold.challenge st.word
  weights := fold.weights (· * ·) s.basis (s.logAt i) (lanesAt interleaved i) st.weights
  claim := fold.claim (· * ·) st.claim

/-- **The state in front of the fold `i`**, from the state that the level starts with and the
folds before `i`. -/
def stateAt (interleaved : Option ℕ) (start : State s) (folds : List Fold) : ℕ → State s
  | 0 => start
  | i + 1 =>
    match folds[i]? with
    | some fold => s.step interleaved i (stateAt interleaved start folds i) fold
    | none => stateAt interleaved start folds i

/-- The state in front of a fold is fixed by the folds before it. -/
theorem stateAt_congr (interleaved : Option ℕ) (start : State s) {folds folds' : List Fold} :
    ∀ {i : ℕ}, (∀ j < i, folds[j]? = folds'[j]?) →
      s.stateAt interleaved start folds i = s.stateAt interleaved start folds' i
  | 0, _ => rfl
  | i + 1, h => by
    rw [stateAt, stateAt, h i (Nat.lt_succ_self i),
      stateAt_congr interleaved start fun j hj => h j (Nat.lt_succ_of_lt hj)]

/-- The state after a list of folds and one more is the state after the list, and then the
fold. -/
theorem stateAt_concat (interleaved : Option ℕ) (start : State s) (folds : List Fold)
    (fold : Fold) :
    s.stateAt interleaved start (folds ++ [fold]) (folds.length + 1)
      = s.step interleaved folds.length
        (s.stateAt interleaved start folds folds.length) fold := by
  rw [stateAt, List.getElem?_append_right (le_refl _), Nat.sub_self]
  simp only [List.getElem?_cons_zero]
  rw [stateAt_congr s interleaved start fun j hj => List.getElem?_append_left hj]

/-- The weights after a list of folds and one more are the weights after the list, and then
the fold's. -/
theorem foldsWeights_concat (basis : NovelBasis) (fold : Fold) :
    ∀ (folds : List Fold) (log : ℕ) (interleaved : Option ℕ) (weights : List F128),
      foldsWeights (· * ·) basis log interleaved weights (folds ++ [fold])
        = fold.weights (· * ·) basis (log - 1 - folds.length)
          (if folds.length = 0 then interleaved else none)
          (foldsWeights (· * ·) basis log interleaved weights folds)
  | [], log, interleaved, weights => by simp [foldsWeights]
  | head :: folds, log, interleaved, weights => by
    rw [List.cons_append, foldsWeights, foldsWeights_concat basis fold folds, foldsWeights,
      List.length_cons]
    simp only [Nat.succ_ne_zero, ↓reduceIte, ite_self]
    congr 1
    omega

/-- **The weights after the folds of a level are the verifier's** (`foldsWeights`). -/
theorem weights_stateAt (interleaved : Option ℕ) (start : State s) (folds : List Fold) :
    (s.stateAt interleaved start folds folds.length).weights
      = foldsWeights (· * ·) s.basis s.code.messageLog interleaved start.weights folds := by
  induction folds using List.reverseRecOn with
  | nil => rfl
  | append_singleton folds fold ih =>
    rw [List.length_append, List.length_singleton, stateAt_concat, foldsWeights_concat, ← ih]
    rfl

/-- **The claim after the folds of a level is the verifier's.** -/
theorem claim_stateAt (interleaved : Option ℕ) (start : State s) (folds : List Fold) :
    (s.stateAt interleaved start folds folds.length).claim
      = folds.foldl (Fold.claim (· * ·)) start.claim := by
  induction folds using List.reverseRecOn with
  | nil => rfl
  | append_singleton folds fold ih =>
    rw [List.length_append, List.length_singleton, stateAt_concat, List.foldl_append, ← ih]
    rfl

/-- **The word after the folds of a level** has, at each position, the symbol of the word that
the level starts with, folded at the challenges of the folds. -/
theorem word_stateAt (interleaved : Option ℕ) (start : State s) (folds : List Fold)
    (x : Fin s.code.positions) :
    (s.stateAt interleaved start folds folds.length).word x
      = (foldPoint folds).foldl (fun f α => foldLanes α f) (start.word x) := by
  induction folds using List.reverseRecOn with
  | nil => rfl
  | append_singleton folds fold ih =>
    rw [List.length_append, List.length_singleton, stateAt_concat, foldPoint, List.map_append,
      List.foldl_append, ← foldPoint, ← ih]
    rfl

variable {s}

/-- **The weights in front of the fold `i` are as many as the words of the message there**, for
a level that starts with a weight for each word of its message. -/
theorem Valid.length_weights_stateAt (h : s.Valid) {interleaved : Option ℕ}
    (hlanes : ∀ lanesLog ∈ interleaved, lanesLog ≤ s.code.messageLog - 1) {start : State s}
    (hstart : start.weights.length = 2 ^ s.code.messageLog) (folds : List Fold) :
    ∀ i, i ≤ folds.length → i ≤ s.code.lanesLog →
      (s.stateAt interleaved start folds i).weights.length = 2 ^ (s.code.messageLog - i)
  | 0, _, _ => hstart
  | i + 1, hi, hi' => by
    have hbefore := h.length_weights_stateAt hlanes hstart folds i (by omega) (by omega)
    obtain ⟨fold, hfold⟩ : ∃ fold, folds[i]? = some fold :=
      ⟨folds[i], List.getElem?_eq_getElem (by omega)⟩
    rw [h.two_mul_logAt (by omega : i < s.code.lanesLog)] at hbefore
    have hfolded := length_bindLow (· * ·) fold.challenge hbefore
    rw [stateAt, hfold]
    simp only [step, Fold.weights]
    rw [length_batchWeights _ _ (by
      intro row hrow
      rw [s.deepWeights_eq] at hrow
      obtain ⟨z, -, rfl⟩ := List.mem_map.mp hrow
      rw [hfolded]
      exact length_deepRow (lanesAt_le hlanes i) (h.logAt_le i) z), hfolded, logAt]
    congr 1
    omega

variable (s)

/-! ## The sets of a fold -/

/-- **The set of the points of the fold `i`**, from the state in front of the fold: the lists
of `m` points for which some evaluations leave too many challenges with a pretender. -/
def foldPoints (interleaved : Option ℕ) (i : ℕ) (st : State s) (m : ℕ) : Set (List F128) :=
  s.pointsSet (s.widthAt i) st.word (s.deepRow (lanesAt interleaved i) (s.logAt i)) m

/-- **The set of the challenge of the fold `i`**, from the state in front of the fold and what
the fold read before its challenge: the set of the sumcheck, and the challenges with a
pretender that has the fold's evaluations, if they are few. -/
def foldChallenge (interleaved : Option ℕ) (i : ℕ) (st : State s) (fold : Fold) : Set F128 :=
  s.challengeSet (s.widthAt i) st.word st.weights st.claim
    (fold.points.map (s.deepRow (lanesAt interleaved i) (s.logAt i))) fold

/-- **The set of the batch of the fold `i`**, from the state in front of the fold and what the
fold read and sampled before its batch: the set of the list of the folded word. -/
def foldBatch (interleaved : Option ℕ) (i : ℕ) (st : State s) (fold : Fold) :
    Set (List F128) :=
  batchSet (s.list (s.widthAt i) (foldWord fold.challenge st.word))
    (bindLow (· * ·) fold.challenge st.weights)
    (quadratic fold.constant fold.leading st.claim fold.challenge)
    (fold.points.map (s.deepRow (lanesAt interleaved i) (s.logAt i)))
    (bindLow (· * ·) fold.challenge fold.evaluations)

variable {s}

/-- **The set of a fold's points is small**: the paper's `κ₁`. -/
theorem Valid.encard_foldPoints_le (h : s.Valid) {interleaved : Option ℕ}
    (hlanes : ∀ lanesLog ∈ interleaved, lanesLog ≤ s.code.messageLog - 1) {i : ℕ}
    (hi : i < s.code.lanesLog) (st : State s) (m : ℕ) :
    (s.foldPoints interleaved i st m).encard
      ≤ (((2 ^ 128 * s.bound) ^ 3 * (2 ^ s.logAt i - 1) ^ m / (s.outside + 1) ^ 2 : ℕ) : ℕ∞) :=
  h.encard_pointsSet_le st.word
    (h.zeroEvader_deepRow (lanesAt_le hlanes i) (h.logAt_le i)) (h.rank_mul_widthAt hi) m

/-- **The set of a fold's challenge is small**: the paper's `κ₂`. -/
theorem Valid.encard_foldChallenge_le (h : s.Valid) (interleaved : Option ℕ) {i : ℕ}
    (hi : i < s.code.lanesLog) {st : State s}
    (hweights : st.weights.length = 2 ^ (s.code.messageLog - i)) (fold : Fold) :
    (s.foldChallenge interleaved i st fold).encard
      ≤ ((s.outside + 1 + 2 * s.bound : ℕ) : ℕ∞) :=
  h.encard_challengeSet_le st.word (hweights.trans (h.two_mul_logAt hi))
    (by rw [← h.rank_mul_widthAt hi]; ring) st.claim _ fold

/-- **The set of a fold's batch is small**: the paper's `κ₃`, for a fold that read two
evaluations for each of its points. -/
theorem Valid.encard_foldBatch_le (h : s.Valid) {interleaved : Option ℕ}
    (hlanes : ∀ lanesLog ∈ interleaved, lanesLog ≤ s.code.messageLog - 1) {i : ℕ}
    (hi : i < s.code.lanesLog) {st : State s}
    (hweights : st.weights.length = 2 ^ (s.code.messageLog - i)) {fold : Fold}
    (hevaluations : fold.evaluations.length = 2 * fold.points.length) :
    (s.foldBatch interleaved i st fold).encard
      ≤ ((s.bound * (2 ^ 128) ^ fold.points.length : ℕ) : ℕ∞) := by
  have hfolded := length_bindLow (· * ·) fold.challenge
    (hweights.trans (h.two_mul_logAt hi))
  have hbound := encard_batchSet_le (h.encard_list_le (s.widthAt i)
      (foldWord fold.challenge st.word))
    (weights := bindLow (· * ·) fold.challenge st.weights)
    (quadratic fold.constant fold.leading st.claim fold.challenge)
    (rows := fold.points.map (s.deepRow (lanesAt interleaved i) (s.logAt i)))
    (claims := bindLow (· * ·) fold.challenge fold.evaluations)
    (by
      intro row hrow
      obtain ⟨z, -, rfl⟩ := List.mem_map.mp hrow
      rw [hfolded]
      exact length_deepRow (lanesAt_le hlanes i) (h.logAt_le i) z)
    (by rw [length_bindLow _ _ hevaluations, List.length_map])
  rw [List.length_map] at hbound
  exact hbound

/-! ## The level -/

/-- **A fold of a level, round by round.** If the state after the fold `i` is alive, then
*either* the state in front of it is alive, *or* the fold's points, its challenge or its batch
is in its set. -/
theorem Valid.alive_step (h : s.Valid) (interleaved : Option ℕ) {i : ℕ}
    (hi : i < s.code.lanesLog) {st : State s} {fold : Fold}
    (hbatch : fold.batch.length = fold.points.length + 1)
    (halive : s.AliveAt (2 ^ (s.code.lanesLog - (i + 1))) (s.step interleaved i st fold)) :
    s.AliveAt (2 ^ (s.code.lanesLog - i)) st
      ∨ fold.points ∈ s.foldPoints interleaved i st fold.points.length
      ∨ fold.challenge ∈ s.foldChallenge interleaved i st fold
      ∨ fold.batch ∈ s.foldBatch interleaved i st fold := by
  have hstep : s.Alive (s.widthAt i) (foldWord fold.challenge st.word)
      (batchWeights (· * ·) (bindLow (· * ·) fold.challenge st.weights) fold.batch
        (fold.points.map (s.deepRow (lanesAt interleaved i) (s.logAt i))))
      (fold.claim (· * ·) st.claim) := by
    rw [← s.deepWeights_eq]
    exact halive
  have hfold := h.fold_step hbatch hstep
  rw [two_mul_widthAt hi] at hfold
  exact hfold

/-- **The folds of a level, round by round.** If the state in front of the fold `i` is alive,
then *either* the state that the level starts with is alive, *or* one of the folds before `i`
has its points, its challenge or its batch in its set. Each fold has a challenge of its batch
for its claim and one for each of its points. -/
theorem Valid.alive_of_stateAt (h : s.Valid) (interleaved : Option ℕ) (start : State s)
    {folds : List Fold}
    (hshape : ∀ (j : ℕ) (fold : Fold), folds[j]? = some fold →
      fold.batch.length = fold.points.length + 1) :
    ∀ i, i ≤ folds.length → i ≤ s.code.lanesLog →
      s.AliveAt (2 ^ (s.code.lanesLog - i)) (s.stateAt interleaved start folds i) →
        s.AliveAt (2 ^ s.code.lanesLog) start
          ∨ ∃ j < i, ∃ fold, folds[j]? = some fold
            ∧ (fold.points ∈ s.foldPoints interleaved j
                  (s.stateAt interleaved start folds j) fold.points.length
              ∨ fold.challenge ∈ s.foldChallenge interleaved j
                  (s.stateAt interleaved start folds j) fold
              ∨ fold.batch ∈ s.foldBatch interleaved j
                  (s.stateAt interleaved start folds j) fold)
  | 0, _, _, halive => Or.inl halive
  | i + 1, hi, hi', halive => by
    obtain ⟨fold, hfold⟩ : ∃ fold, folds[i]? = some fold :=
      ⟨folds[i], List.getElem?_eq_getElem (by omega)⟩
    rw [stateAt, hfold] at halive
    rcases h.alive_step interleaved (by omega : i < s.code.lanesLog) (hshape i fold hfold)
      halive with hbefore | hhit
    · rcases h.alive_of_stateAt interleaved start hshape i (by omega) (by omega) hbefore with
        hstart | ⟨j, hj, found, hfound, hhit⟩
      · exact Or.inl hstart
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, found, hfound, hhit⟩
    · exact Or.inr ⟨i, Nat.lt_succ_self i, fold, hfold, hhit⟩

end Setting

end PQZcash.Hinoki.Beep.Analysis
