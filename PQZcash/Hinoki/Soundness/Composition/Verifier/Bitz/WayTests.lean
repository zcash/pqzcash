module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.TreeParse
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Ways
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

/-!
# The tests of the classes of the product tree

The classes of the product tree's challenges (`rootWay`, `roundWay`, `tauWay`, `joinWay`,
`batchWay`) are blocks of challenges behind a proof of work, each with a set for a coordinate
(`rootTargets`, `roundTargets`, `tauTargets`, `joinTargets`, `batchTargets`), and the `Bool`
argument of their constructor (`blockWay`) is a `decide` under `open Classical`. This file gives,
beside each, a function that is computed and decides it, for any reading that is computed:

* the tests of the sets that the classes are built from: `pointBadTest` (`pointBad`),
  `roundSetAtTest` (`roundSetAt`), `sacrificeSetTest` (`RingSwitch.Gates.sacrificeSet`, a set of
  the binary gates' sumcheck, tested here because the sacrifice challenges of the product tree
  use it), `joinSetAtTest` (`joinSetAt`) and `batchBadTest` (`batchBad`);
* the tests of the five sets of a state, `rootTargetsTest`, …, `batchTargetsTest`, which read the
  data of the state from its history (`dataSetTest`);
* `hitsTest`, which decides `Hits`, and `blockAccept`, the computed twin of the argument of
  `blockWay`, with `blockAccept_eq`.

A polynomial of degree at most two is compared with another by its values at three points
(`0`, `1` and the generator `X`): that is how the set of a round, written with Mathlib
polynomials, is tested without them.
-/

namespace PQZcash.Hinoki.Composition.BitzTie

open PQZcash.Fields
open PQZcash.Fields.F128 (generator)
open PQZcash.Oracle
open PQZcash.Hinoki.Bitz.ProductTree
open _root_.Polynomial

/-! ## Hits and the argument of a class of blocks -/

/-- **The test of `Hits`**: whether a coordinate of the block passes the test of its set, for
the coordinates before it. -/
def hitsTest : (List F128 → F128 → Bool) → List F128 → Bool
  | _, [] => false
  | T, a :: block => T [] a || hitsTest (fun earlier => T (a :: earlier)) block

/-- **`hitsTest` decides `Hits`**, for sets that the test decides. -/
theorem hitsTest_iff : ∀ {T : List F128 → F128 → Bool} {S : List F128 → Set F128}
    (_ : ∀ earlier c, T earlier c = true ↔ c ∈ S earlier) (block : List F128),
    hitsTest T block = true ↔ Hits S block
  | _, _, _, [] => by simp [hitsTest, Hits]
  | T, S, h, a :: block => by
    rw [hitsTest, Bool.or_eq_true, h, Hits,
      hitsTest_iff (S := fun earlier => S (a :: earlier)) (fun earlier c => h (a :: earlier) c)]

/-- **The computed twin of the argument of `blockWay`**, for a test of its sets: the state is in
the context of the fp64 reduction, and a coordinate of the block passes its test. -/
def blockAccept (test : blake3.Log → Transcript → List F128 → F128 → Bool) (before : blake3.Log)
    (s : Transcript) (block : List F128) : Bool :=
  s.context == .fp64Reduction && hitsTest (test before s) block

open Classical in
/-- **`blockAccept` is the argument of `blockWay`** at every argument, for sets that the test
decides. -/
theorem blockAccept_eq {test : blake3.Log → Transcript → List F128 → F128 → Bool}
    {sets : blake3.Log → Transcript → List F128 → Set F128}
    (htest : ∀ before s earlier c, test before s earlier c = true ↔ c ∈ sets before s earlier)
    (before : blake3.Log) (s : Transcript) (block : List F128) :
    blockAccept test before s block
      = decide (s.context = .fp64Reduction ∧ Hits (sets before s) block) := by
  rw [Bool.eq_iff_iff, blockAccept, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    hitsTest_iff (htest before s)]

/-! ## The sets of the product tree -/

/-- **The test of `pointBad`**: some entry of the slice is not zero, and every entry of the slice
with the coordinate added is. -/
def pointBadTest (table : ℕ → F128) (n : ℕ) (earlier : List F128) (z : F128) : Bool :=
  (List.range (2 ^ (n - earlier.length))).any (fun u => slice table earlier u != 0)
    && (List.range (2 ^ (n - earlier.length - 1))).all (fun u => slice table (earlier ++ [z]) u == 0)

/-- **`pointBadTest` decides `pointBad`.** -/
theorem pointBadTest_iff (table : ℕ → F128) (n : ℕ) (earlier : List F128) (z : F128) :
    pointBadTest table n earlier z = true ↔ z ∈ pointBad table n earlier := by
  simp only [pointBadTest, pointBad, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    List.mem_range, bne_iff_ne, ne_eq, beq_iff_eq, Set.mem_ofPred_eq]

/-- **The test of `joinBad`**: a child is not its true value, and the line through the masked
children agrees with the true one at the challenge. -/
def joinBadTest (left right trueLeft trueRight j : F128) : Bool :=
  (left != trueLeft || right != trueRight)
    && ((1 + j) * left + j * right == (1 + j) * trueLeft + j * trueRight)

/-- **`joinBadTest` decides `joinBad`.** -/
theorem joinBadTest_iff (left right trueLeft trueRight j : F128) :
    joinBadTest left right trueLeft trueRight j = true ↔ j ∈ joinBad left right trueLeft trueRight := by
  simp only [joinBadTest, joinBad, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq, Set.mem_ofPred_eq]

/-- **The test of `batchBad`**: the values from the coordinate's on are one that is not zero and
then zeros, and the challenge cancels the gap with that value. -/
def batchBadTest (gap : F128) (values earlier : List F128) (w : F128) : Bool :=
  match values.drop earlier.length with
  | value :: rest =>
    value != 0 && rest.all (· == 0) && (gap + batchSum earlier values + w * value == 0)
  | [] => false

/-- **`batchBadTest` decides `batchBad`.** -/
theorem batchBadTest_iff (gap : F128) (values earlier : List F128) (w : F128) :
    batchBadTest gap values earlier w = true ↔ w ∈ batchBad gap values earlier := by
  unfold batchBadTest batchBad
  rw [Set.mem_ofPred_eq]
  cases hdrop : values.drop earlier.length with
  | nil => simp
  | cons value rest =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, beq_iff_eq,
      List.cons.injEq]
    constructor
    · rintro ⟨⟨hne, hall⟩, hsum⟩
      exact ⟨value, rest, ⟨rfl, rfl⟩, hne, hall, hsum⟩
    · rintro ⟨v, r, ⟨rfl, rfl⟩, hne, hall, hsum⟩
      exact ⟨⟨hne, hall⟩, hsum⟩

/-- **The test of the binary gates' sacrifice set** (`RingSwitch.Gates.sacrificeSet`): the first
triple is not a product, and its error is the challenge times the error of the second. -/
def sacrificeSetTest (masks : ℕ → F128) (start : ℕ) (tau : F128) : Bool :=
  masks (start + 2) + masks start * masks (start + 1) != 0
    && (masks (start + 2) + masks start * masks (start + 1)
        + tau * (masks (start + 5) + masks (start + 3) * masks (start + 4)) == 0)

/-- **`sacrificeSetTest` decides the binary gates' sacrifice set.** -/
theorem sacrificeSetTest_iff (masks : ℕ → F128) (start : ℕ) (tau : F128) :
    sacrificeSetTest masks start tau = true
      ↔ tau ∈ (RingSwitch.Gates.sacrificeSet masks start : Set F128) := by
  rw [Finset.mem_coe, RingSwitch.Gates.sacrificeSet, Finset.mem_filter]
  simp only [sacrificeSetTest, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    Finset.mem_univ, true_and]

/-! ## The set of a round -/

/-- The generator is not `0`. -/
theorem generator_ne_zero : generator ≠ 0 := by decide +kernel

/-- The generator is not `1`. -/
theorem generator_ne_one : generator ≠ 1 := by decide +kernel

/-- The value at `t` of the polynomial that a round's messages give (`roundPolynomial`). -/
def roundValue (before y endpoint high t : F128) : F128 :=
  if y = 0 then high * t ^ 2 + (before + endpoint + high) * t + before
  else high * t ^ 2 + ((before + endpoint) * y⁻¹ + high) * t + endpoint

/-- `roundValue` is the value of `roundPolynomial`. -/
theorem eval_roundPolynomial (before y endpoint high t : F128) :
    (roundPolynomial before y endpoint high).eval t = roundValue before y endpoint high t := by
  unfold roundPolynomial roundValue
  split <;> simp

/-- **Two polynomials of degree at most two are equal if they agree at `0`, `1` and the
generator.** -/
theorem eq_of_three_points {p q : F128[X]} (hp : p.natDegree ≤ 2) (hq : q.natDegree ≤ 2)
    (h0 : p.eval 0 = q.eval 0) (h1 : p.eval 1 = q.eval 1)
    (hg : p.eval generator = q.eval generator) : p = q := by
  classical
  refine eq_of_degree_sub_lt_of_eval_finset_eq ({0, 1, generator} : Finset F128) ?_ ?_
  · have hcard : ({0, 1, generator} : Finset F128).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (generator_ne_one).symm]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨zero_ne_one, generator_ne_zero.symm⟩
    rw [hcard]
    refine (degree_sub_le p q).trans_lt ?_
    refine max_lt ((degree_le_natDegree).trans_lt ?_) ((degree_le_natDegree).trans_lt ?_)
    · exact_mod_cast Nat.lt_succ_of_le hp
    · exact_mod_cast Nat.lt_succ_of_le hq
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact hg

/-- **The test of the set of a round's challenge** (`roundSetAt`): the round's polynomial is not
the true one, which is seen at one of the points `0`, `1` and the generator, and agrees with it
at the challenge. The true polynomial is taken by its values (`eval_roundSum`). -/
def roundSetAtTest (masks : ℕ → F128) (st : RoundState) (endpoint high x : F128) : Bool :=
  match st.ys with
  | [] => false
  | y :: ys =>
    let sent := roundValue (st.claim.eval masks) y (endpoint + masks st.word)
      (high + masks (st.word + 1))
    let truth := fun t => weighted (bindTop t ys.length st.left) (bindTop t ys.length st.right) ys
    (sent 0 != truth 0 || sent 1 != truth 1 || sent generator != truth generator)
      && sent x == truth x

/-- **`roundSetAtTest` decides `roundSetAt`.** -/
theorem roundSetAtTest_iff (masks : ℕ → F128) (st : RoundState) (endpoint high x : F128) :
    roundSetAtTest masks st endpoint high x = true ↔ x ∈ roundSetAt masks st endpoint high := by
  obtain ⟨claim, left, right, ys, word⟩ := st
  cases ys with
  | nil => simp [roundSetAtTest, roundSetAt]
  | cons y ys =>
    simp only [roundSetAtTest, roundSetAt, roundBad, Set.mem_ofPred_eq, Bool.and_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, eval_roundPolynomial, eval_roundSum]
    refine and_congr_left fun _ => ?_
    constructor
    · rintro ((h | h) | h) heq
      · exact h (by rw [← eval_roundPolynomial, ← eval_roundSum, heq])
      · exact h (by rw [← eval_roundPolynomial, ← eval_roundSum, heq])
      · exact h (by rw [← eval_roundPolynomial, ← eval_roundSum, heq])
    · intro hne
      by_contra hall
      simp only [not_or, not_not] at hall
      obtain ⟨⟨h0, h1⟩, hg⟩ := hall
      refine hne (eq_of_three_points (natDegree_roundPolynomial_le _ _ _ _)
        (natDegree_roundSum_le _ _ _) ?_ ?_ ?_)
      · rw [eval_roundPolynomial, eval_roundSum]
        exact h0
      · rw [eval_roundPolynomial, eval_roundSum]
        exact h1
      · rw [eval_roundPolynomial, eval_roundSum]
        exact hg

/-- **The test of the set of the challenge that joins the children of a layer** (`joinSetAt`). -/
def joinSetAtTest (masks leaves : ℕ → F128) (st : LayerState) (after : ℕ)
    (challenges : List F128) (left right j : F128) : Bool :=
  joinBadTest (left + masks st.start) (right + masks (st.start + 1))
    (extension (tableBelow leaves st after) challenges)
    (extension (fun i => tableBelow leaves st after (i + 2 ^ st.ys.length)) challenges) j

/-- **`joinSetAtTest` decides `joinSetAt`.** -/
theorem joinSetAtTest_iff (masks leaves : ℕ → F128) (st : LayerState) (after : ℕ)
    (challenges : List F128) (left right j : F128) :
    joinSetAtTest masks leaves st after challenges left right j = true
      ↔ j ∈ joinSetAt masks leaves st after challenges left right :=
  joinBadTest_iff _ _ _ _ _

/-! ## The sets of a state -/

variable (compact : Bool) (layout : BitzLayout) (reading : blake3.Log → Transcript → Reading)

/-- **The test of the set of a coordinate of the root point** (`rootTargets`). -/
def rootTargetsTest (before : blake3.Log) (s : Transcript) (earlier : List F128) (c : F128) :
    Bool :=
  pointBadTest (rootTable layout (firstOf compact layout s.history.dropLast)
      (leavesOf layout (firstOf compact layout s.history.dropLast) (reading before s)))
    (layout.grid.logColumns + 2) earlier c

/-- **`rootTargetsTest` decides `rootTargets`.** -/
theorem rootTargetsTest_iff (before : blake3.Log) (s : Transcript) (earlier : List F128)
    (c : F128) :
    rootTargetsTest compact layout reading before s earlier c = true
      ↔ c ∈ rootTargets compact layout reading before s earlier :=
  pointBadTest_iff _ _ _ _

/-- **The test of the set of the challenge of round `round` of layer `layer`**
(`roundTargets`), by the data of the state. -/
def roundTargetsTest (layer round : ℕ) (before : blake3.Log) (s : Transcript)
    (_ : List F128) (c : F128) : Bool :=
  dataSetTest (layout.grid.logColumns + 2) ((Bitz.layerRounds layout.grid).take layer) round 2
    (fun d => d.placedTest compact layout)
    (fun d => roundSetAtTest (clip (maskWords layout.grid) (reading before s).masks)
      ((d.rounds.map RawRound.round).foldl roundStep
        (roundStart (d.leaves compact layout (reading before s)) (d.state compact layout)
          (layout.grid.logRows - layer)))
      (d.payload 0) (d.payload 1)) s c

/-- **`roundTargetsTest` decides `roundTargets`.** -/
theorem roundTargetsTest_iff (layer round : ℕ) (before : blake3.Log) (s : Transcript)
    (earlier : List F128) (c : F128) :
    roundTargetsTest compact layout reading layer round before s earlier c = true
      ↔ c ∈ roundTargets compact layout reading layer round before s earlier := by
  unfold roundTargetsTest roundTargets
  refine dataSetTest_iff ?_ ?_ s c
  · exact fun d => and_congr_right fun _ => (d.placedTest_iff compact layout).symm
  · exact fun d c => roundSetAtTest_iff _ _ _ _ c

/-- **The test of the set of the sacrifice challenge of layer `layer`** (`tauTargets`). -/
def tauTargetsTest (layer : ℕ) (before : blake3.Log) (s : Transcript) (_ : List F128)
    (c : F128) : Bool :=
  sacrificeSetTest (clip (maskWords layout.grid) (reading before s).masks)
    (2 * (Bitz.layerRounds layout.grid).sum + 6 * layer) c

/-- **`tauTargetsTest` decides `tauTargets`.** -/
theorem tauTargetsTest_iff (layer : ℕ) (before : blake3.Log) (s : Transcript)
    (earlier : List F128) (c : F128) :
    tauTargetsTest layout reading layer before s earlier c = true
      ↔ c ∈ tauTargets layout reading layer before s earlier :=
  sacrificeSetTest_iff _ _ _

/-- **The test of the set of the challenge that joins the children of layer `layer`**
(`joinTargets`), by the data of the state. -/
def joinTargetsTest (layer : ℕ) (before : blake3.Log) (s : Transcript) (_ : List F128)
    (c : F128) : Bool :=
  dataSetTest (layout.grid.logColumns + 2) ((Bitz.layerRounds layout.grid).take layer)
    ((Bitz.layerRounds layout.grid).getD layer 0) 6 (fun d => d.placedTest compact layout)
    (fun d => joinSetAtTest (clip (maskWords layout.grid) (reading before s).masks)
      (d.leaves compact layout (reading before s)) (d.state compact layout)
      (layout.grid.logRows - layer) ((d.rounds.map RawRound.round).map (·.challenge))
      (d.payload 0) (d.payload 1)) s c

/-- **`joinTargetsTest` decides `joinTargets`.** -/
theorem joinTargetsTest_iff (layer : ℕ) (before : blake3.Log) (s : Transcript)
    (earlier : List F128) (c : F128) :
    joinTargetsTest compact layout reading layer before s earlier c = true
      ↔ c ∈ joinTargets compact layout reading layer before s earlier := by
  unfold joinTargetsTest joinTargets
  refine dataSetTest_iff ?_ ?_ s c
  · exact fun d => and_congr_right fun _ => (d.placedTest_iff compact layout).symm
  · exact fun d c => joinSetAtTest_iff _ _ _ _ _ _ _ c

/-- **The test of the set of a coordinate of the last block** (`batchTargets`), by the data of
the state. -/
def batchTargetsTest (before : blake3.Log) (s : Transcript) (earlier : List F128) (c : F128) :
    Bool :=
  dataSetTest (layout.grid.logColumns + 2) (Bitz.layerRounds layout.grid) 0 0
    (fun d => d.placedTest compact layout)
    (fun d => batchBadTest
      (batchGap layout (d.first compact layout) (reading before s).masks
        (d.leaves compact layout (reading before s)) d.fields d.done)
      (batchValues layout (d.first compact layout) (reading before s).masks d.fields d.done)
      earlier) s c

/-- **`batchTargetsTest` decides `batchTargets`.** -/
theorem batchTargetsTest_iff (before : blake3.Log) (s : Transcript) (earlier : List F128)
    (c : F128) :
    batchTargetsTest compact layout reading before s earlier c = true
      ↔ c ∈ batchTargets compact layout reading before s earlier := by
  unfold batchTargetsTest batchTargets
  refine dataSetTest_iff ?_ ?_ s c
  · exact fun d => and_congr_right fun _ => (d.placedTest_iff compact layout).symm
  · exact fun d c => batchBadTest_iff _ _ _ c

end PQZcash.Hinoki.Composition.BitzTie
