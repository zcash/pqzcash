module

public import Mathlib.Data.List.GetD
public import Mathlib.Logic.Function.Iterate
public import PQZcash.Hinoki.Loops
public import PQZcash.Hinoki.Soundness.ProductTree.Layers

@[expose] public section

/-!
# The product tree: the verifier's replay of it

`Bitz.tree` replays the product tree with loops over the layers and over the rounds of each,
and keeps the point in an array whose coordinates the rounds replace. This file proves what
those loops compute, for messages that have the shape of an accepted exchange: the point has a
coordinate for each coordinate of a lane, and the layers have a round for each coordinate of
their point (`Shaped`).

* `tree_eq`: the loops are folds (`layersState`, `batched`).
* `layersState_spec`: the claim after the layers is `lastClaim`, the forms that have to be zero
  are `layersChecks`, and the point that the tree leaves, read with its last coordinate first
  (`treePoint`), is `lastPoint`. So the layers of `Bitz.tree` are those of
  `PQZcash/Hinoki/Soundness/ProductTree/Layers.lean`.
* `tree_value`: what the tree leaves, its target and the weights of the masks, has the value of
  the claim after the layers plus the forms that have to be zero, each times its challenge of
  the last block. The words of the masks past the tree's own count as zero (`clip`), which is
  what the tree's table of weights does with them.
-/

namespace PQZcash.Hinoki.Bitz.ProductTree

open PQZcash.Fields

/-! ## The replay as folds -/

/-- A round for the coordinate before `index` of the replay's point, which the round's
challenge replaces: the body of the loop over the rounds of the first layer. -/
def firstStep (st : Replay × ℕ) (head : Round) : Replay × ℕ :=
  ({ st.1.round (· * ·) st.1.point (st.2 - 1) head with
      point := st.1.point.set! (st.2 - 1) head.challenge }, st.2 - 1)

/-- **The state of the loop over the coordinates of a row**: the replay, the rounds that are
left of the layer, and the coordinate after the one of the next round. -/
structure RowState where
  /-- The replay. -/
  replay : Replay
  /-- The rounds that are left of the layer. -/
  rounds : List Round
  /-- The coordinate of the replay's point after the one of the next round. -/
  index : ℕ

/-- The body of the loop over the coordinates of a row: a round for the next coordinate, if a
round is left. -/
def rowStep (st : RowState) : RowState :=
  match st.rounds with
  | head :: rest =>
    { replay :=
        { st.replay.round (· * ·) st.replay.point (st.index - 1) head with
          point := st.replay.point.set! (st.index - 1) head.challenge },
      rounds := rest, index := st.index - 1 }
  | [] => { replay := st.replay, rounds := [], index := st.index - 1 }

/-- **The state of the loop over the coordinate between the blocks and the coordinates of a
lane**: the replay, the rounds that are left of the layer, the lanes' point, and the coordinate
after the one of the next round. -/
structure LaneState where
  /-- The replay. -/
  replay : Replay
  /-- The rounds that are left of the layer. -/
  rounds : List Round
  /-- The lanes' point: the coordinates of a lane, and the coordinate between the blocks. -/
  point : Array F128
  /-- The coordinate of the lanes' point after the one of the next round. -/
  index : ℕ

/-- The body of the loop over the coordinate between the blocks and the coordinates of a lane:
a round for the next coordinate, if a round is left. -/
def laneStep (st : LaneState) : LaneState :=
  match st.rounds with
  | head :: rest =>
    { replay := st.replay.round (· * ·) st.point (st.index - 1) head, rounds := rest,
      point := st.point.set! (st.index - 1) head.challenge, index := st.index - 1 }
  | [] => { replay := st.replay, rounds := [], point := st.point, index := st.index - 1 }

/-- **The state of the loop over the layers after the first**: the replay, the coordinate
between the blocks, and the number of layers after the first so far. -/
structure LayersState where
  /-- The replay. -/
  replay : Replay
  /-- The coordinate between the blocks. -/
  branch : F128
  /-- The number of layers after the first so far. -/
  depth : ℕ

/-- The body of the loop over the layers after the first, on the replay, the coordinate between
the blocks, and the number of layers after the first so far. -/
def layerStep (grid : Grid) (st : LayersState) (layer : Layer) : LayersState :=
  let lanes := grid.logColumns + 2
  let rows := rowStep^[st.depth]
    { replay := st.replay, rounds := layer.rounds, index := st.replay.point.size }
  let bound := laneStep^[lanes + 1]
    { replay := rows.replay, rounds := rows.rounds,
      point := (rows.replay.point.extract 0 lanes).push st.branch, index := lanes + 1 }
  let point := (List.range' 0 lanes).foldl
    (fun point coordinate => point.set! coordinate (bound.point.getD coordinate 0))
    bound.replay.point
  { replay :=
      { bound.replay.endLayer (· * ·) (2 * (layerRounds grid).sum + 6 * (1 + st.depth)) layer with
        point := point.push layer.join },
    branch := bound.point.getD lanes 0, depth := st.depth + 1 }

/-- The replay after the layers, with the coordinate between the blocks and the number of
layers after the first. -/
def layersState (grid : Grid) (root : F128) (m : Messages) : LayersState :=
  let first := m.layers.headD
    { rounds := [], left := 0, right := 0, tau := 0, first := 0, second := 0, join := 0 }
  (m.layers.drop 1).foldl (layerStep grid)
    { replay :=
        (first.rounds.foldl firstStep
          ({ claim := { announced := root, terms := #[] }, point := m.point.toArray, rounds := 0,
              checks := #[] }, grid.logColumns + 2)).1.endLayer (· * ·)
          (2 * (layerRounds grid).sum) first,
      branch := first.join, depth := 0 }

/-- The claim of a replay plus its forms that have to be zero, each times its challenge of the
last block. -/
def batched (s : Replay) (batch : List F128) : Affine :=
  (s.checks.toList.zip batch).foldl
    (fun claim (check : Affine × F128) => claim.addScaled (· * ·) check.1 check.2) s.claim

/-- **The loops of `Bitz.tree` are folds.** -/
theorem tree_eq (grid : Grid) (root : F128) (m : Messages) :
    tree (· * ·) grid root m
      = { point := (layersState grid root m).replay.point
          branch := (layersState grid root m).branch
          target := (batched (layersState grid root m).replay m.batch).announced
          maskWeights := (batched (layersState grid root m).replay m.batch).terms.foldl
            (fun weights term => weights.modify term.word (· + term.weight))
            (Array.replicate (2 * (layerRounds grid).sum + 6 * (grid.logRows + 1)) 0) } := by
  unfold tree
  simp only [Id.run]
  rw [forIn_eq_foldl (g := firstStep)]
  · simp only [pure_bind]
    rw [forIn_image_eq_foldl (fun st : LayersState => (st.replay, st.branch, st.depth)) _
      ⟨_, _, _⟩ _ (layerStep grid)]
    · simp only [pure_bind]
      rw [forIn_eq_foldl
        (g := fun claim (check : Affine × F128) => claim.addScaled (· * ·) check.1 check.2)]
      · simp only [pure_bind]
        rw [← Array.forIn_toList, forIn_eq_foldl
          (g := fun weights (term : MaskTerm) => weights.modify term.word (· + term.weight))]
        · simp only [pure_bind, Array.foldl_toList]
          rfl
        · intro _ _; rfl
      · intro _ _; rfl
    · intro layer st
      rw [forIn_range_image_eq_iterate (fun st : RowState => (st.replay, st.rounds, st.index)) _
        ⟨_, _, _⟩ _ rowStep]
      · simp only [pure_bind]
        rw [forIn_range_image_eq_iterate
          (fun st : LaneState => (st.replay, st.rounds, st.point, st.index)) _ ⟨_, _, _, _⟩ _
          laneStep]
        · simp only [pure_bind]
          rw [forIn_range_eq_foldl
            (g := fun (point : Array F128) coordinate => point.set! coordinate
              ((laneStep^[grid.logColumns + 2 + 1]
                { replay := (rowStep^[st.depth]
                    { replay := st.replay, rounds := layer.rounds,
                      index := st.replay.point.size }).replay,
                  rounds := (rowStep^[st.depth]
                    { replay := st.replay, rounds := layer.rounds,
                      index := st.replay.point.size }).rounds,
                  point := ((rowStep^[st.depth]
                    { replay := st.replay, rounds := layer.rounds,
                      index := st.replay.point.size }).replay.point.extract 0
                    (grid.logColumns + 2)).push st.branch,
                  index := grid.logColumns + 2 + 1 }).point.getD coordinate 0))]
          · rfl
          · intro _ _; rfl
        · rintro _ ⟨s, rounds, point, index⟩
          cases rounds <;> rfl
      · rintro _ ⟨s, rounds, index⟩
        cases rounds <;> rfl
  · intro _ _; rfl

/-! ## The rounds of the replay -/

/-- With no round the claim stays. -/
theorem roundsClaim_nil (claim : Affine) (ys : List F128) (word : ℕ) :
    roundsClaim claim ys [] word = claim := by
  cases ys <;> rfl

/-- The rounds take a coordinate each, so the claim after them is of the first coordinates. -/
theorem roundsClaim_take (rounds : List Round) :
    ∀ (claim : Affine) (ys : List F128) (word : ℕ),
      roundsClaim claim ys rounds word = roundsClaim claim (ys.take rounds.length) rounds word := by
  induction rounds with
  | nil => intro claim ys word; rw [roundsClaim_nil, roundsClaim_nil]
  | cons head rest ih =>
    intro claim ys word
    cases ys with
    | nil => rfl
    | cons y ys => rw [List.length_cons, List.take_succ_cons, roundsClaim, roundsClaim, ih]

/-- The rounds for a point in two parts: those for the first part, and then those for the
second. -/
theorem roundsClaim_append (ys₂ : List F128) :
    ∀ (ys₁ : List F128) (claim : Affine) (rounds : List Round) (word : ℕ),
      ys₁.length ≤ rounds.length →
      roundsClaim claim (ys₁ ++ ys₂) rounds word
        = roundsClaim (roundsClaim claim ys₁ (rounds.take ys₁.length) word) ys₂
          (rounds.drop ys₁.length) (word + 2 * ys₁.length)
  | [], claim, rounds, word, _ => by
    rw [List.nil_append, List.length_nil, List.take_zero, roundsClaim_nil, List.drop_zero]
    rfl
  | y :: ys₁, claim, [], word, h => by simp at h
  | y :: ys₁, claim, head :: rest, word, h => by
    rw [List.cons_append, roundsClaim, roundsClaim_append ys₂ ys₁ _ rest _ (by simpa using h),
      List.length_cons, List.take_succ_cons, List.drop_succ_cons, roundsClaim]
    congr 1
    omega

/-- The first `n` entries of a list, the last one first. -/
theorem reverse_take_pred {l : List F128} {n : ℕ} (hpos : 0 < n) (hn : n ≤ l.length) :
    (l.take n).reverse = l.getD (n - 1) 0 :: (l.take (n - 1)).reverse := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [List.take_succ_eq_append_getElem (by omega), List.reverse_append, List.reverse_singleton,
    Nat.add_sub_cancel, List.getD_eq_getElem _ _ (by omega)]
  rfl

/-- A list from the entry before `n` on, with that entry replaced. -/
theorem drop_set_pred {l : List F128} {n : ℕ} (hpos : 0 < n) (hn : n ≤ l.length) (c : F128) :
    (l.set (n - 1) c).drop (n - 1) = c :: l.drop n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, List.drop_set]
  simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]
  rw [List.drop_eq_getElem_cons (by omega), List.set_cons_zero]

/-- **The rounds of the first layer's loop.** Rounds for the coordinates before `n` of the
replay's point, from the last one down, take the claim as `roundsClaim` does, for those
coordinates with the last one first, and replace the coordinates by their challenges. -/
theorem foldl_firstStep :
    ∀ (rounds : List Round) (s : Replay) (n : ℕ), n ≤ s.point.size → rounds.length ≤ n →
      rounds.foldl firstStep (s, n)
        = ({ claim := roundsClaim s.claim (s.point.toList.take n).reverse rounds (2 * s.rounds)
             point := (s.point.toList.take (n - rounds.length)
               ++ (rounds.map (·.challenge)).reverse ++ s.point.toList.drop n).toArray
             rounds := s.rounds + rounds.length
             checks := s.checks }, n - rounds.length)
  | [], s, n, _, _ => by
    simp [roundsClaim_nil]
  | head :: rest, s, n, hn, hlength => by
    have hpos : 0 < n := by
      rw [List.length_cons] at hlength
      omega
    have hsize : n ≤ s.point.toList.length := by simpa using hn
    rw [List.foldl_cons]
    have hstep : firstStep (s, n) head
        = ({ claim := roundClaim (· * ·) s.claim (s.point.getD (n - 1) 0) head (2 * s.rounds)
             point := s.point.set! (n - 1) head.challenge
             rounds := s.rounds + 1
             checks := s.checks }, n - 1) := rfl
    rw [hstep, foldl_firstStep rest _ (n - 1) (by simp; omega)
      (by rw [List.length_cons] at hlength; omega)]
    simp only [Prod.mk.injEq, Replay.mk.injEq, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · have hy : s.point.getD (n - 1) 0 = s.point.toList.getD (n - 1) 0 := by simp
      have hword : 2 * (s.rounds + 1) = 2 * s.rounds + 2 := by omega
      rw [reverse_take_pred hpos hsize, roundsClaim, hy, hword]
      simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds,
        List.take_set_of_le (le_refl (n - 1))]
    · simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
      simp only [List.length_cons] at hlength ⊢
      rw [List.take_set_of_le (by omega), drop_set_pred hpos hsize, List.map_cons,
        List.reverse_cons]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [show n - 1 - rest.length = n - (rest.length + 1) by omega]
    · simp only [List.length_cons]
      omega
    · simp only [List.length_cons]
      omega

/-- The loop over the coordinates of a row is the first layer's loop over the first rounds. -/
theorem iterate_rowStep :
    ∀ (k : ℕ) (s : Replay) (rounds : List Round) (n : ℕ), k ≤ rounds.length →
      rowStep^[k] { replay := s, rounds := rounds, index := n }
        = { replay := ((rounds.take k).foldl firstStep (s, n)).1, rounds := rounds.drop k,
            index := ((rounds.take k).foldl firstStep (s, n)).2 }
  | 0, s, rounds, n, _ => rfl
  | k + 1, s, [], n, h => by simp at h
  | k + 1, s, head :: rest, n, h => by
    rw [Function.iterate_succ_apply]
    have hstep : rowStep { replay := s, rounds := head :: rest, index := n }
        = { replay := (firstStep (s, n) head).1, rounds := rest,
            index := (firstStep (s, n) head).2 } := rfl
    rw [hstep, iterate_rowStep k _ rest _ (by simpa using h)]
    rfl

/-- The loop over the coordinate between the blocks and the coordinates of a lane is the first
layer's loop, on a replay that has the lanes' point for its point. -/
theorem iterate_laneStep :
    ∀ (k : ℕ) (s : Replay) (rounds : List Round) (point : Array F128) (n : ℕ),
      k ≤ rounds.length →
      laneStep^[k] { replay := s, rounds := rounds, point := point, index := n }
        = { replay :=
              { ((rounds.take k).foldl firstStep ({ s with point := point }, n)).1 with
                point := s.point },
            rounds := rounds.drop k,
            point := ((rounds.take k).foldl firstStep ({ s with point := point }, n)).1.point,
            index := ((rounds.take k).foldl firstStep ({ s with point := point }, n)).2 }
  | 0, s, rounds, point, n, _ => rfl
  | k + 1, s, [], point, n, h => by simp at h
  | k + 1, s, head :: rest, point, n, h => by
    rw [Function.iterate_succ_apply]
    have hstep : laneStep { replay := s, rounds := head :: rest, point := point, index := n }
        = { replay := s.round (· * ·) point (n - 1) head, rounds := rest,
            point := point.set! (n - 1) head.challenge, index := n - 1 } := rfl
    rw [hstep, iterate_laneStep k _ rest _ _ (by simpa using h)]
    rfl

/-- The loop that copies the coordinates of a lane back: the first `n` entries are those of
`lanes`, and the others stay. -/
theorem toList_foldl_set (lanes : Array F128) :
    ∀ (n : ℕ) (point : Array F128), n ≤ lanes.size → n ≤ point.size →
      ((List.range' 0 n).foldl
        (fun point coordinate => point.set! coordinate (lanes.getD coordinate 0)) point).toList
        = lanes.toList.take n ++ point.toList.drop n
  | 0, point, _, _ => by simp
  | n + 1, point, hlanes, hpoint => by
    have hl : n < lanes.toList.length := by simpa using hlanes
    have hp : n < point.toList.length := by simpa using hpoint
    rw [List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add,
      Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds,
      toList_foldl_set lanes n point (by omega) (by omega),
      List.set_append_right _ _ (by rw [List.length_take]; omega), List.length_take,
      Nat.min_eq_left (by omega), Nat.sub_self, List.drop_eq_getElem_cons hp, List.set_cons_zero,
      List.take_succ_eq_append_getElem hl, List.append_assoc]
    have hn : n < lanes.size := by omega
    simp [hn]

/-! ## A layer of the replay -/

/-- **The point of a replay with its last coordinate first**, for the number of coordinates of
a lane and the coordinate between the blocks: the coordinates of a row from the last one down,
the coordinate between the blocks, and the coordinates of a lane from the last one down. -/
def revPoint (lanes : ℕ) (point : Array F128) (branch : F128) : List F128 :=
  (point.toList.drop lanes).reverse ++ branch :: (point.toList.take lanes).reverse

/-- **A layer after the first, as the replay's loops take it.** The layer has a round for each
coordinate of a row so far, which are `front`, then the round `head` for the coordinate between
the blocks, and a round for each coordinate of a lane, which are `tail`. Its claim before the
end is the one that `roundsClaim` gives for the replay's point with its last coordinate first,
and the challenges of the rounds are the new point. -/
theorem layerStep_append (grid : Grid) (s : Replay) (branch : F128) (layer : Layer)
    (front : List Round) (head : Round) (tail : List Round)
    (hlayer : layer.rounds = front ++ head :: tail)
    (hsize : s.point.size = grid.logColumns + 2 + front.length)
    (htail : tail.length = grid.logColumns + 2) :
    layerStep grid { replay := s, branch := branch, depth := front.length } layer
      = { replay :=
            { (({ s with
                claim := roundsClaim s.claim (revPoint (grid.logColumns + 2) s.point branch)
                  layer.rounds (2 * s.rounds)
                rounds := s.rounds + layer.rounds.length } : Replay).endLayer (· * ·)
                (2 * (layerRounds grid).sum + 6 * (1 + front.length)) layer) with
              point := ((tail.map (·.challenge)).reverse ++ (front.map (·.challenge)).reverse
                ++ [layer.join]).toArray },
          branch := head.challenge, depth := front.length + 1 } := by
  have hlist : s.point.toList.length = grid.logColumns + 2 + front.length := by simpa using hsize
  have htake : (s.point.toList.take (grid.logColumns + 2)).length = grid.logColumns + 2 := by
    rw [List.length_take, hlist]
    omega
  -- The rounds for the coordinates of a row.
  have hrows : rowStep^[front.length]
        { replay := s, rounds := layer.rounds, index := s.point.size }
      = { replay :=
            { claim := roundsClaim s.claim s.point.toList.reverse front (2 * s.rounds)
              point := (s.point.toList.take (grid.logColumns + 2)
                ++ (front.map (·.challenge)).reverse).toArray
              rounds := s.rounds + front.length
              checks := s.checks },
          rounds := head :: tail, index := grid.logColumns + 2 } := by
    rw [iterate_rowStep _ _ _ _ (by rw [hlayer, List.length_append]; omega), hlayer,
      List.take_left, List.drop_left, foldl_firstStep front s _ (le_refl _) (by omega),
      List.take_of_length_le (by simp), List.drop_of_length_le (by simp),
      show s.point.size - front.length = grid.logColumns + 2 by omega, List.append_nil]
  -- The rounds for the coordinate between the blocks and for the coordinates of a lane.
  have hbound : laneStep^[grid.logColumns + 2 + 1]
        { replay :=
            { claim := roundsClaim s.claim s.point.toList.reverse front (2 * s.rounds)
              point := (s.point.toList.take (grid.logColumns + 2)
                ++ (front.map (·.challenge)).reverse).toArray
              rounds := s.rounds + front.length
              checks := s.checks },
          rounds := head :: tail,
          point := ((s.point.toList.take (grid.logColumns + 2)
            ++ (front.map (·.challenge)).reverse).toArray.extract 0 (grid.logColumns + 2)).push
              branch,
          index := grid.logColumns + 2 + 1 }
      = { replay :=
            { claim := roundsClaim s.claim (revPoint (grid.logColumns + 2) s.point branch)
                layer.rounds (2 * s.rounds)
              point := (s.point.toList.take (grid.logColumns + 2)
                ++ (front.map (·.challenge)).reverse).toArray
              rounds := s.rounds + layer.rounds.length
              checks := s.checks },
          rounds := [],
          point := ((tail.map (·.challenge)).reverse ++ [head.challenge]).toArray,
          index := 0 } := by
    have hlanes : (((s.point.toList.take (grid.logColumns + 2)
        ++ (front.map (·.challenge)).reverse).toArray.extract 0 (grid.logColumns + 2)).push
          branch).toList = s.point.toList.take (grid.logColumns + 2) ++ [branch] := by
      simp [List.take_append_of_le_length (le_of_eq htake.symm), List.take_take]
    have hall : (head :: tail).take (grid.logColumns + 2 + 1) = head :: tail :=
      List.take_of_length_le (by rw [List.length_cons]; omega)
    have hnone : (head :: tail).drop (grid.logColumns + 2 + 1) = [] :=
      List.drop_of_length_le (by rw [List.length_cons]; omega)
    rw [iterate_laneStep _ _ _ _ _ (by rw [List.length_cons]; omega), hall, hnone,
      foldl_firstStep (head :: tail) _ _
        (by rw [← Array.length_toList, hlanes, List.length_append, htake]; simp)
        (by rw [List.length_cons]; omega)]
    simp only [hlanes, LaneState.mk.injEq, Replay.mk.injEq, and_true, true_and]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [List.take_of_length_le (by rw [List.length_append, htake]; simp), List.reverse_append,
        List.reverse_singleton, List.singleton_append, revPoint, hlayer,
        roundsClaim_append _ _ _ _ _ (by
          rw [List.length_reverse, List.length_drop, hlist, List.length_append]; omega),
        List.length_reverse, List.length_drop, hlist,
        show grid.logColumns + 2 + front.length - (grid.logColumns + 2) = front.length by omega,
        List.take_left, List.drop_left, roundsClaim_take front _ s.point.toList.reverse,
        List.take_reverse, hlist,
        show grid.logColumns + 2 + front.length - front.length = grid.logColumns + 2 by omega]
      congr 1
      omega
    · rw [hlayer, List.length_append, List.length_cons]
      omega
    · rw [List.length_cons, htail, Nat.sub_self, List.take_zero, List.nil_append,
        List.drop_of_length_le (by rw [List.length_append, htake]; simp), List.append_nil,
        List.map_cons, List.reverse_cons]
    · rw [List.length_cons, htail, Nat.sub_self]
  -- The coordinates of a lane are copied back, and the new coordinate of a row is added.
  have hcopy : ((List.range' 0 (grid.logColumns + 2)).foldl
      (fun point coordinate => point.set! coordinate
        (((tail.map (·.challenge)).reverse ++ [head.challenge]).toArray.getD coordinate 0))
      (s.point.toList.take (grid.logColumns + 2)
        ++ (front.map (·.challenge)).reverse).toArray).push layer.join
      = ((tail.map (·.challenge)).reverse ++ (front.map (·.challenge)).reverse
        ++ [layer.join]).toArray := by
    apply Array.ext'
    rw [Array.toList_push, toList_foldl_set _ _ _ (by simp [htail])
      (by simp [htake])]
    simp [htail, htake]
  have hbranch : ((tail.map (·.challenge)).reverse ++ [head.challenge]).toArray.getD
      (grid.logColumns + 2) 0 = head.challenge := by
    simp [htail]
  unfold layerStep
  simp only [hrows, hbound, hcopy, hbranch]
  rfl

/-- The point, with its last coordinate first, of an array in two parts, the first of which has
the coordinates of a lane. -/
theorem revPoint_toArray {lanes : ℕ} {low : List F128} (high : List F128) (branch : F128)
    (h : low.length = lanes) :
    revPoint lanes (low ++ high).toArray branch = high.reverse ++ branch :: low.reverse := by
  rw [revPoint, List.take_left' h, List.drop_left' h]

/-! ## The layers of the replay -/

/-- **The layers after the first, as the replay's loop takes them**: the claim after them, the
point with its last coordinate first, and the forms that have to be zero are those of
`lastClaim`, `lastPoint` and `layersChecks`. -/
theorem foldl_layerStep (grid : Grid) :
    ∀ (layers : List Layer) (s : Replay) (branch : F128) (depth : ℕ),
      s.point.size = grid.logColumns + 2 + depth →
      Shaped (grid.logColumns + 2 + depth + 1) layers →
      (layers.foldl (layerStep grid)
            { replay := s, branch := branch, depth := depth }).replay.claim
          = lastClaim s.claim (2 * (layerRounds grid).sum + 6 * (1 + depth)) layers
        ∧ revPoint (grid.logColumns + 2)
            (layers.foldl (layerStep grid)
              { replay := s, branch := branch, depth := depth }).replay.point
            (layers.foldl (layerStep grid)
              { replay := s, branch := branch, depth := depth }).branch
          = lastPoint (revPoint (grid.logColumns + 2) s.point branch) layers
        ∧ (layers.foldl (layerStep grid)
            { replay := s, branch := branch, depth := depth }).replay.checks.toList
          = s.checks.toList
            ++ layersChecks s.claim (revPoint (grid.logColumns + 2) s.point branch)
              (2 * s.rounds) (2 * (layerRounds grid).sum + 6 * (1 + depth)) layers
  | [], s, branch, depth, _, _ => ⟨rfl, rfl, by simp [layersChecks]⟩
  | layer :: rest, s, branch, depth, hsize, hshaped => by
    -- The rounds of the layer: those for the rows, the one between the blocks, and those for
    -- the lanes.
    obtain ⟨front, head, tail, hlayer, hfront, htail⟩ : ∃ front head tail,
        layer.rounds = front ++ head :: tail ∧ front.length = depth
          ∧ tail.length = grid.logColumns + 2 := by
      have hlength := hshaped.1
      match hdrop : layer.rounds.drop depth with
      | [] =>
        have h := congrArg List.length hdrop
        rw [List.length_drop, List.length_nil] at h
        omega
      | head :: tail =>
        refine ⟨layer.rounds.take depth, head, tail, ?_, ?_, ?_⟩
        · rw [← hdrop, List.take_append_drop]
        · rw [List.length_take]
          omega
        · have h := congrArg List.length hdrop
          rw [List.length_drop, List.length_cons] at h
          omega
    subst hfront
    have hrest : Shaped (grid.logColumns + 2 + (front.length + 1) + 1) rest := hshaped.2
    -- The replay after the layer, by its parts.
    obtain ⟨st, hst⟩ : ∃ st,
        st = layerStep grid { replay := s, branch := branch, depth := front.length } layer :=
      ⟨_, rfl⟩
    have hstep := layerStep_append grid s branch layer front head tail hlayer hsize htail
    rw [← hst] at hstep
    rw [List.foldl_cons, ← hst]
    obtain ⟨s', branch', depth'⟩ := st
    have hbranch : branch' = head.challenge := congrArg (·.branch) hstep
    have hdepth : depth' = front.length + 1 := congrArg (·.depth) hstep
    have hpoint' : s'.point = ((tail.map (·.challenge)).reverse
        ++ (front.map (·.challenge)).reverse ++ [layer.join]).toArray :=
      congrArg (·.replay.point) hstep
    have hclaim' : s'.claim
        = joinClaim (2 * (layerRounds grid).sum + 6 * (1 + front.length)) layer :=
      congrArg (·.replay.claim) hstep
    have hrounds' : s'.rounds = s.rounds + layer.rounds.length :=
      congrArg (·.replay.rounds) hstep
    have hchecks' : s'.checks.toList = s.checks.toList
        ++ [(layerChecks (· * ·) (roundsClaim s.claim (revPoint (grid.logColumns + 2) s.point
              branch) layer.rounds (2 * s.rounds))
              (2 * (layerRounds grid).sum + 6 * (1 + front.length)) layer).product,
            (layerChecks (· * ·) (roundsClaim s.claim (revPoint (grid.logColumns + 2) s.point
              branch) layer.rounds (2 * s.rounds))
              (2 * (layerRounds grid).sum + 6 * (1 + front.length)) layer).first,
            (layerChecks (· * ·) (roundsClaim s.claim (revPoint (grid.logColumns + 2) s.point
              branch) layer.rounds (2 * s.rounds))
              (2 * (layerRounds grid).sum + 6 * (1 + front.length)) layer).second,
            (layerChecks (· * ·) (roundsClaim s.claim (revPoint (grid.logColumns + 2) s.point
              branch) layer.rounds (2 * s.rounds))
              (2 * (layerRounds grid).sum + 6 * (1 + front.length)) layer).third] := by
      have h := congrArg (·.replay.checks.toList) hstep
      simpa [Replay.endLayer] using h
    subst hbranch hdepth
    have hnext : revPoint (grid.logColumns + 2) s'.point head.challenge = layerPoint layer := by
      rw [hpoint', List.append_assoc, revPoint_toArray _ _ (by simp [htail]), layerPoint, hlayer]
      simp
    obtain ⟨hclaim, hpoint, hchecks⟩ := foldl_layerStep grid rest s' head.challenge
      (front.length + 1) (by rw [hpoint']; simp [htail]) hrest
    rw [hnext] at hpoint hchecks
    refine ⟨?_, ?_, ?_⟩
    · rw [hclaim, hclaim', lastClaim,
        show 2 * (layerRounds grid).sum + 6 * (1 + (front.length + 1))
          = 2 * (layerRounds grid).sum + 6 * (1 + front.length) + 6 by omega]
    · rw [hpoint, lastPoint]
    · rw [hchecks, hchecks', hclaim', hrounds', layersChecks, List.append_assoc]
      simp only [List.cons_append, List.nil_append]
      congr 6
      omega

/-- **The layers of `Bitz.tree`**, for a point that has a coordinate for each coordinate of a
lane and layers that have a round for each coordinate of their point: the claim after them, the
point with its last coordinate first, and the forms that have to be zero are those of
`lastClaim`, `lastPoint` and `layersChecks`, from the root at the root point. -/
theorem layersState_spec (grid : Grid) (root : F128) (m : Messages)
    (hpoint : m.point.length = grid.logColumns + 2)
    (hshaped : Shaped (grid.logColumns + 2) m.layers) (hne : m.layers ≠ []) :
    (layersState grid root m).replay.claim
        = lastClaim { announced := root, terms := #[] } (2 * (layerRounds grid).sum) m.layers
      ∧ revPoint (grid.logColumns + 2) (layersState grid root m).replay.point
          (layersState grid root m).branch
        = lastPoint m.point.reverse m.layers
      ∧ (layersState grid root m).replay.checks.toList
        = layersChecks { announced := root, terms := #[] } m.point.reverse 0
          (2 * (layerRounds grid).sum) m.layers := by
  obtain ⟨first, rest, hlayers⟩ : ∃ first rest, m.layers = first :: rest := by
    cases hm : m.layers with
    | nil => exact absurd hm hne
    | cons first rest => exact ⟨first, rest, rfl⟩
  rw [hlayers] at hshaped
  have hfirst : first.rounds.length = grid.logColumns + 2 := hshaped.1
  have hrest : Shaped (grid.logColumns + 2 + 0 + 1) rest := hshaped.2
  simp only [layersState, hlayers, List.headD_cons, List.drop_succ_cons, List.drop_zero]
  rw [foldl_firstStep first.rounds _ _ (by simp [hpoint]) (le_of_eq hfirst)]
  simp only [hfirst, Nat.sub_self, List.take_zero, List.nil_append,
    List.drop_of_length_le (le_of_eq hpoint), List.take_of_length_le (le_of_eq hpoint),
    List.append_nil, Nat.zero_add, Nat.mul_zero]
  have hnext : revPoint (grid.logColumns + 2) (first.rounds.map (·.challenge)).reverse.toArray
      first.join = layerPoint first := by
    have h := revPoint_toArray (lanes := grid.logColumns + 2)
      (low := (first.rounds.map (·.challenge)).reverse) [] first.join (by simp [hfirst])
    rw [List.append_nil] at h
    rw [h, layerPoint]
    simp
  obtain ⟨hclaim, hpoint', hchecks⟩ := foldl_layerStep grid rest
    (Replay.endLayer (· * ·)
      { claim := roundsClaim { announced := root, terms := #[] } m.point.reverse first.rounds 0
        point := (first.rounds.map (·.challenge)).reverse.toArray
        rounds := grid.logColumns + 2
        checks := #[] } (2 * (layerRounds grid).sum) first) first.join 0
    (by simp [Replay.endLayer, hfirst]) hrest
  rw [show (Replay.endLayer (· * ·)
      { claim := roundsClaim { announced := root, terms := #[] } m.point.reverse first.rounds 0
        point := (first.rounds.map (·.challenge)).reverse.toArray
        rounds := grid.logColumns + 2
        checks := #[] } (2 * (layerRounds grid).sum) first).point
      = (first.rounds.map (·.challenge)).reverse.toArray from rfl, hnext] at hpoint' hchecks
  refine ⟨?_, ?_, ?_⟩
  · rw [hclaim, lastClaim]
    rfl
  · rw [hpoint', lastPoint]
  · rw [hchecks, layersChecks]
    simp only [Replay.endLayer, Array.toList_push, List.nil_append, List.cons_append, hfirst,
      Nat.zero_add]
    rfl

/-! ## What the tree leaves -/

/-- The masks, with zero for the words from `size` on. -/
def clip (size : ℕ) (masks : ℕ → F128) (word : ℕ) : F128 := if word < size then masks word else 0

/-- The number of words of the masks of the product tree, as `Bitz.tree` takes it: two for each
round, and six for the end of each layer. -/
def maskWords (grid : Grid) : ℕ := 2 * (layerRounds grid).sum + 6 * (grid.logRows + 1)

/-- The point that the product tree leaves, with its last coordinate first: the coordinates of
a row from the last one down, the coordinate between the blocks, and the coordinates of a lane
from the last one down. -/
def treePoint (grid : Grid) (t : TreeClaim) : List F128 :=
  revPoint (grid.logColumns + 2) t.point t.branch

/-- The value of a claim plus forms, each times a challenge: the value of the claim, plus the
values of the forms with the challenges for weights. -/
theorem eval_foldl_addScaled (masks : ℕ → F128) :
    ∀ (checks : List Affine) (batch : List F128) (claim : Affine),
      ((checks.zip batch).foldl
        (fun claim (check : Affine × F128) => claim.addScaled (· * ·) check.1 check.2)
        claim).eval masks
        = claim.eval masks + batchSum batch (checks.map (·.eval masks))
  | [], batch, claim => by simp [batchSum]
  | check :: checks, [], claim => by simp [batchSum]
  | check :: checks, weight :: batch, claim => by
    rw [List.zip_cons_cons, List.foldl_cons, eval_foldl_addScaled masks checks batch,
      Affine.eval_addScaled, List.map_cons]
    unfold batchSum
    rw [List.zipWith_cons_cons, List.sum_cons]
    ring

/-- A word past the end of a table of weights has no weight to add to. -/
theorem getD_modify_of_le (weights : Array F128) {word : ℕ} (h : weights.size ≤ word)
    (f : F128 → F128) (k : ℕ) : (weights.modify word f).getD k 0 = weights.getD k 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  split
  · rename_i hk
    subst hk
    rw [Array.getElem?_eq_none h]
    rfl
  · rfl

/-- **The weights of the masks that a form gives**: the words of the masks with those weights
sum to the terms of the form, for the masks with zero past the end of the table. -/
theorem sum_weights (masks : ℕ → F128) :
    ∀ (terms : List MaskTerm) (weights : Array F128),
      (terms.foldl (fun weights term => weights.modify term.word (· + term.weight))
          weights).size = weights.size
        ∧ ∑ k ∈ Finset.range weights.size,
            (terms.foldl (fun weights term => weights.modify term.word (· + term.weight))
              weights).getD k 0 * masks k
          = ∑ k ∈ Finset.range weights.size, weights.getD k 0 * masks k
            + (terms.map fun term => term.weight * clip weights.size masks term.word).sum
  | [], weights => by simp
  | head :: rest, weights => by
    obtain ⟨hsize, hsum⟩ := sum_weights masks rest
      (weights.modify head.word (· + head.weight))
    rw [Array.size_modify] at hsize hsum
    refine ⟨hsize, ?_⟩
    have hhead : ∑ k ∈ Finset.range weights.size,
        (weights.modify head.word (· + head.weight)).getD k 0 * masks k
        = ∑ k ∈ Finset.range weights.size, weights.getD k 0 * masks k
          + head.weight * clip weights.size masks head.word := by
      by_cases hword : head.word < weights.size
      · rw [RingSwitch.Gates.sum_modify weights hword, clip, ite_eq_left hword]
      · rw [clip, ite_eq_right hword, mul_zero, add_zero]
        exact Finset.sum_congr rfl fun k _ => by
          rw [getD_modify_of_le weights (Nat.le_of_not_lt hword)]
    rw [List.foldl_cons, hsum, hhead, List.map_cons, List.sum_cons, add_assoc]

/-- **What `Bitz.tree` leaves has the value of the claim after the layers, plus the forms that
have to be zero, each times its challenge of the last block.** The words of the masks past the
tree's own count as zero. -/
theorem tree_value (grid : Grid) (root : F128) (m : Messages) (masks : ℕ → F128) :
    (tree (· * ·) grid root m).maskWeights.size = maskWords grid
      ∧ (tree (· * ·) grid root m).target
          + ∑ word ∈ Finset.range (maskWords grid),
            (tree (· * ·) grid root m).maskWeights.getD word 0 * masks word
        = (layersState grid root m).replay.claim.eval (clip (maskWords grid) masks)
          + batchSum m.batch
            ((layersState grid root m).replay.checks.toList.map
              (·.eval (clip (maskWords grid) masks))) := by
  obtain ⟨hsize, hsum⟩ := sum_weights masks
    (batched (layersState grid root m).replay m.batch).terms.toList
    (Array.replicate (maskWords grid) 0)
  rw [Array.size_replicate] at hsize hsum
  rw [tree_eq]
  simp only
  rw [← Array.foldl_toList]
  refine ⟨hsize, ?_⟩
  rw [show 2 * (layerRounds grid).sum + 6 * (grid.logRows + 1) = maskWords grid from rfl, hsum,
    ← eval_foldl_addScaled, Finset.sum_eq_zero fun k _ => by
      rw [RingSwitch.Gates.getD_replicate_zero, zero_mul], zero_add]
  rfl

/-! ## The product tree -/

/-- **The challenges of the last block, each with its set**, in their order, for the values of
the forms that have to be zero and the gap between the claim and what it has to be. -/
def batchSets (gap : F128) (values weights : List F128) : List (F128 × Set F128) :=
  (List.range values.length).map fun k => (weights.getD k 0, batchBad gap values (weights.take k))

/-- **The challenges of the product tree after the root point, each with its set**, in the
order of the transcript, for the masks and a table of leaves: the challenges of the layers
(`layersSets`), and those of the last block (`batchSets`). The masks past the tree's own count
as zero. -/
def treeSets (grid : Grid) (root : F128) (m : Messages) (masks leaves : ℕ → F128) :
    List (F128 × Set F128) :=
  layersSets (clip (maskWords grid) masks) leaves { announced := root, terms := #[] }
      m.point.reverse 0 (2 * (layerRounds grid).sum) m.layers
    ++ batchSets
      ((lastClaim { announced := root, terms := #[] } (2 * (layerRounds grid).sum) m.layers).eval
          (clip (maskWords grid) masks)
        + extension leaves (lastPoint m.point.reverse m.layers))
      ((layersChecks { announced := root, terms := #[] } m.point.reverse 0
        (2 * (layerRounds grid).sum) m.layers).map (·.eval (clip (maskWords grid) masks)))
      m.batch

/-- **The product tree of `Bitz.tree`.** Take messages with the shape of an accepted exchange:
a root point of a coordinate for each coordinate of a lane, layers with a round for each
coordinate of their point, and a challenge of the last block for each form that has to be zero.
Let what the tree leaves, its target and the weights of the masks, have for value the extension
of a table of leaves at the point that the tree leaves. Then *either* the root that the tree
started from is the extension, at the root point, of the table of the products of the leaves
of each lane, *or* a challenge of a layer or of the last block is in its set. -/
theorem tree_sound {grid : Grid} {root : F128} {m : Messages} (masks leaves : ℕ → F128)
    (hpoint : m.point.length = grid.logColumns + 2)
    (hshaped : Shaped (grid.logColumns + 2) m.layers) (hne : m.layers ≠ [])
    (hbatch : 4 * m.layers.length ≤ m.batch.length)
    (hclaim : (tree (· * ·) grid root m).target
        + ∑ word ∈ Finset.range (maskWords grid),
          (tree (· * ·) grid root m).maskWeights.getD word 0 * masks word
      = extension leaves (treePoint grid (tree (· * ·) grid root m))) :
    root = extension (subtree leaves m.layers.length (grid.logColumns + 2)) m.point.reverse
      ∨ Hit (treeSets grid root m masks leaves) := by
  obtain ⟨hlast, hrev, hchecks⟩ := layersState_spec grid root m hpoint hshaped hne
  have htree : treePoint grid (tree (· * ·) grid root m) = lastPoint m.point.reverse m.layers := by
    rw [treePoint, tree_eq]
    exact hrev
  rw [(tree_value grid root m masks).2, htree, hlast, hchecks] at hclaim
  have hgap : (lastClaim { announced := root, terms := #[] } (2 * (layerRounds grid).sum)
        m.layers).eval (clip (maskWords grid) masks)
        + extension leaves (lastPoint m.point.reverse m.layers)
      + batchSum m.batch ((layersChecks { announced := root, terms := #[] } m.point.reverse 0
          (2 * (layerRounds grid).sum) m.layers).map (·.eval (clip (maskWords grid) masks)))
      = 0 := by
    have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
    linear_combination hclaim + extension leaves (lastPoint m.point.reverse m.layers) * h2
  unfold treeSets
  rw [hit_append]
  rcases batch_sound (by rw [List.length_map, length_layersChecks]; exact hbatch) hgap with
    ⟨hzero, hvalues⟩ | ⟨k, hk, hin⟩
  · rcases layers_sound (clip (maskWords grid) masks) leaves m.layers
        { announced := root, terms := #[] } m.point.reverse 0 (2 * (layerRounds grid).sum)
        (by rwa [List.length_reverse, hpoint]) (CharTwo.add_eq_zero.mp hzero)
        (fun check hmem => hvalues _ (List.mem_map_of_mem hmem)) with hroot | hhit
    · left
      rw [List.length_reverse, hpoint] at hroot
      simpa [Affine.eval] using hroot
    · exact Or.inr (Or.inl hhit)
  · exact Or.inr (Or.inr ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, hin⟩)

end PQZcash.Hinoki.Bitz.ProductTree
