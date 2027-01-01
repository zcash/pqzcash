module

public import PQZcash.Hinoki.Soundness.ProductTree

@[expose] public section

/-!
# The set of each challenge of the product tree, by what comes before it

`Bitz.ProductTree.forestSets` lists the challenges of the product tree with their sets, for the
whole of the messages. The composition needs the set of one challenge from what the transcript
holds when the challenge is sampled. This file writes each set by the messages before its
challenge.

* `LayerState` is what the sets of a layer take from the layers before it, `layerStep` is a
  layer's effect on it, and `treeStart` is the state before the first layer. `RoundState` and
  `roundStep` are the same for the rounds of a layer, and `roundStart` is the state before the
  first round.
* `roundSetAt` is the set of the challenge of a round, for the state before the round and the
  two masked fields of the round. `tauSetAt` and `joinSetAt` are the sets of the two challenges
  of the end of a layer. `rootTable` is the table of the root point, and `batchGap` and
  `batchValues` are what the sets of the last block take.
* `position_of_hit`: if a challenge of the product tree is in its set, for messages with the
  shape of an accepted exchange, then it is a coordinate of the root point, a round, a
  sacrifice challenge, a join, or a coordinate of the last block, and it is in the set that
  these definitions give for the layers and the rounds before it.

Proved: `position_of_hit`, and the sizes of the sets. Not proved here: anything about a
transcript.
-/

namespace PQZcash.Hinoki.Composition.BitzTie

open PQZcash.Fields
open PQZcash.Hinoki.Bitz.ProductTree

/-! ## The rounds of a layer -/

/-- What the set of a round takes from the rounds before it: the claim, the two tables with the
coordinates of those rounds bound, the coordinates that are left, and the word of the masks of
the round's first field. -/
structure RoundState where
  /-- The claim before the round. -/
  claim : Bitz.Affine
  /-- The first table. -/
  left : ℕ → F128
  /-- The second table. -/
  right : ℕ → F128
  /-- The coordinates of the point that are left, the last one first. -/
  ys : List F128
  /-- The word of the masks of the round's first field. -/
  word : ℕ

/-- A round's effect on the state. -/
def roundStep (st : RoundState) (head : Bitz.Round) : RoundState :=
  match st.ys with
  | [] => st
  | y :: ys =>
    { claim := Bitz.roundClaim (· * ·) st.claim y head st.word
      left := bindTop head.challenge ys.length st.left
      right := bindTop head.challenge ys.length st.right
      ys := ys
      word := st.word + 2 }

/-- **The set of the challenge of a round**, for the state before the round and the two masked
fields that the round sent. -/
def roundSetAt (masks : ℕ → F128) (st : RoundState) (endpoint high : F128) :
    Set F128 :=
  match st.ys with
  | [] => ∅
  | y :: ys =>
    roundBad (st.claim.eval masks) y (endpoint + masks st.word) (high + masks (st.word + 1))
      (roundSum st.left st.right ys)

/-- The set of the challenge of a round has at most two elements. -/
theorem ncard_roundSetAt_le (masks : ℕ → F128) (st : RoundState) (endpoint high : F128) :
    (roundSetAt masks st endpoint high).ncard ≤ 2 := by
  obtain ⟨claim, left, right, ys, word⟩ := st
  cases ys with
  | nil => simp [roundSetAt]
  | cons y ys => exact ncard_roundBad_le _ _ _ _ (natDegree_roundSum_le left right ys)

/-- **A round in its set, by the rounds before it.** If a challenge of the rounds of a layer is
in its set, the rounds split at that round, and its challenge is in the set of the state after
the rounds before it. -/
theorem round_of_hit (masks : ℕ → F128) : ∀ (rounds : List Bitz.Round) (st : RoundState),
    Hit (roundSets masks st.claim st.left st.right st.ys rounds st.word) →
    ∃ before round after, rounds = before ++ round :: after
      ∧ round.challenge ∈ roundSetAt masks (before.foldl roundStep st) round.endpoint round.high
  | [], st, h => by
    obtain ⟨claim, left, right, ys, word⟩ := st
    cases ys <;> simp [roundSets, Hit] at h
  | head :: rounds, st, h => by
    obtain ⟨claim, left, right, ys, word⟩ := st
    cases ys with
    | nil => simp [roundSets, Hit] at h
    | cons y ys =>
      rw [roundSets, hit_cons] at h
      rcases h with h | h
      · exact ⟨[], head, rounds, rfl, h⟩
      · obtain ⟨before, round, after, rfl, hmem⟩ := round_of_hit masks rounds
          (roundStep ⟨claim, left, right, y :: ys, word⟩ head) h
        exact ⟨head :: before, round, after, rfl, hmem⟩

/-! ## The layers -/

/-- What the sets of a layer take from the layers before it: the claim, the point with its last
coordinate first, the word of the masks of its first round, and the word of the masks of its
end. -/
structure LayerState where
  /-- The claim before the layer. -/
  claim : Bitz.Affine
  /-- The point before the layer, the last coordinate first. -/
  ys : List F128
  /-- The word of the masks of the layer's first round. -/
  word : ℕ
  /-- The word of the masks of the layer's end. -/
  start : ℕ

/-- A layer's effect on the state. -/
def layerStep (st : LayerState) (layer : Bitz.Layer) : LayerState where
  claim := joinClaim st.start layer
  ys := layerPoint layer
  word := st.word + 2 * layer.rounds.length
  start := st.start + 6

/-- The end of each layer has six words of the masks. -/
theorem start_foldl_layerStep (layers : List Bitz.Layer) (st : LayerState) :
    (layers.foldl layerStep st).start = st.start + 6 * layers.length := by
  induction layers generalizing st with
  | nil => rfl
  | cons layer layers ih =>
    rw [List.foldl_cons, ih, List.length_cons]
    change st.start + 6 + 6 * layers.length = _
    ring

/-- The table below a layer, for a table of leaves and the number of layers after it. -/
def tableBelow (leaves : ℕ → F128) (st : LayerState) (after : ℕ) : ℕ → F128 :=
  subtree leaves after (st.ys.length + 1)

/-- The state before the first round of a layer. -/
def roundStart (leaves : ℕ → F128) (st : LayerState) (after : ℕ) : RoundState where
  claim := st.claim
  left := tableBelow leaves st after
  right := fun i => tableBelow leaves st after (i + 2 ^ st.ys.length)
  ys := st.ys
  word := st.word

/-- **The set of the sacrifice challenge of a layer**, for the state before the layer. -/
def tauSetAt (masks : ℕ → F128) (st : LayerState) : Set F128 :=
  (RingSwitch.Gates.sacrificeSet masks st.start : Set F128)

/-- **The set of the challenge that joins the children of a layer**, for the state before the
layer, the number of layers after it, the challenges of its rounds and the two masked
children. -/
def joinSetAt (masks leaves : ℕ → F128) (st : LayerState) (after : ℕ)
    (challenges : List F128) (left right : F128) : Set F128 :=
  joinBad (left + masks st.start) (right + masks (st.start + 1))
    (extension (tableBelow leaves st after) challenges)
    (extension (fun i => tableBelow leaves st after (i + 2 ^ st.ys.length)) challenges)

/-- The set of a join has at most two elements. -/
theorem ncard_joinSetAt_le (masks leaves : ℕ → F128) (st : LayerState) (after : ℕ)
    (challenges : List F128) (left right : F128) :
    (joinSetAt masks leaves st after challenges left right).ncard ≤ 2 :=
  (ncard_joinBad_le _ _ _ _).trans (by norm_num)

/-- **A challenge of the layers in its set, by the layers before it.** If a challenge of the
layers is in its set, the layers split at its layer, and it is a round of that layer in its
set, the sacrifice challenge in its set, or the join in its set, for the state after the layers
before. -/
theorem layer_of_hit (masks leaves : ℕ → F128) : ∀ (layers : List Bitz.Layer)
    (st : LayerState), Hit (layersSets masks leaves st.claim st.ys st.word st.start layers) →
    ∃ before layer after, layers = before ++ layer :: after
      ∧ (Hit (roundSets masks (before.foldl layerStep st).claim
            (tableBelow leaves (before.foldl layerStep st) after.length)
            (fun i => tableBelow leaves (before.foldl layerStep st) after.length
              (i + 2 ^ (before.foldl layerStep st).ys.length))
            (before.foldl layerStep st).ys layer.rounds (before.foldl layerStep st).word)
        ∨ layer.tau ∈ tauSetAt masks (before.foldl layerStep st)
        ∨ layer.join ∈ joinSetAt masks leaves (before.foldl layerStep st) after.length
          (layer.rounds.map (·.challenge)) layer.left layer.right)
  | [], st, h => by simp [layersSets, Hit] at h
  | layer :: layers, st, h => by
    rw [layersSets, hit_append] at h
    rcases h with h | h
    · refine ⟨[], layer, layers, rfl, ?_⟩
      rw [layerSets, hit_append, hit_cons, hit_cons] at h
      rcases h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · simp [Hit] at h
    · obtain ⟨before, found, after, rfl, hfound⟩ := layer_of_hit masks leaves layers
        (layerStep st layer) h
      exact ⟨layer :: before, found, after, rfl, hfound⟩

/-! ## The product tree -/

/-- **The state before the first layer**, for the messages before the product tree and the root
point: the claim is the root that the verifier computes from the folds and the root point. -/
def treeStart (layout : BitzLayout) (first : Bitz.Messages) (point : List F128) : LayerState where
  claim :=
    { announced := Bitz.root (· * ·) (Bitz.Powers.new (· * ·)) layout
        { first with point := point }
      terms := #[] }
  ys := point.reverse
  word := 0
  start := 2 * (Bitz.layerRounds layout.grid).sum

/-- **The table of the root point**, for the messages before the product tree and a table of
leaves: for each lane, the product of its leaves plus the value that the verifier takes it to
be. -/
def rootTable (layout : BitzLayout) (first : Bitz.Messages) (leaves : ℕ → F128) (lane : ℕ) :
    F128 :=
  subtree leaves (layout.grid.logRows + 1) (layout.grid.logColumns + 2) lane
    + laneValue (Bitz.Powers.new (· * ·)) layout first lane

/-- The gap that the last block has to hide: the claim after the layers plus the value of the
leaves at the point after them. -/
def batchGap (layout : BitzLayout) (first : Bitz.Messages) (masks leaves : ℕ → F128)
    (point : List F128) (layers : List Bitz.Layer) : F128 :=
  (lastClaim (treeStart layout first point).claim (2 * (Bitz.layerRounds layout.grid).sum)
      layers).eval (clip (maskWords layout.grid) masks)
    + extension leaves (lastPoint point.reverse layers)

/-- The values of the forms that the layers say are zero, four for each layer. -/
def batchValues (layout : BitzLayout) (first : Bitz.Messages) (masks : ℕ → F128)
    (point : List F128) (layers : List Bitz.Layer) : List F128 :=
  (layersChecks (treeStart layout first point).claim point.reverse 0
    (2 * (Bitz.layerRounds layout.grid).sum) layers).map
      (·.eval (clip (maskWords layout.grid) masks))

/-- **A challenge of the product tree in its set, by what comes before it.** Take messages with
the shape of an accepted exchange. If a challenge of the product tree is in its set, then
*either* a coordinate of the root point is in its set, *or* the challenge of a round is, *or* a
sacrifice challenge is, *or* a join is, *or* a coordinate of the last block is. Each set is
written by the layers and the rounds before the challenge. -/
theorem position_of_hit {layout : BitzLayout} {m : Bitz.Messages} (masks leaves : ℕ → F128)
    (hshape : Shape layout.grid m)
    (h : Hit (forestSets (Bitz.Powers.new (· * ·)) layout m masks leaves)) :
    (∃ k < m.point.length, m.point.getD k 0
        ∈ pointBad (rootTable layout m leaves) (layout.grid.logColumns + 2) (m.point.take k))
      ∨ (∃ before layer after rb round ra, m.layers = before ++ layer :: after
        ∧ layer.rounds = rb ++ round :: ra
        ∧ round.challenge ∈ roundSetAt (clip (maskWords layout.grid) masks)
          (rb.foldl roundStep (roundStart leaves
            (before.foldl layerStep (treeStart layout m m.point)) after.length))
          round.endpoint round.high)
      ∨ (∃ before layer after, m.layers = before ++ layer :: after
        ∧ layer.tau ∈ tauSetAt (clip (maskWords layout.grid) masks)
          (before.foldl layerStep (treeStart layout m m.point)))
      ∨ (∃ before layer after, m.layers = before ++ layer :: after
        ∧ layer.join ∈ joinSetAt (clip (maskWords layout.grid) masks) leaves
          (before.foldl layerStep (treeStart layout m m.point)) after.length
          (layer.rounds.map (·.challenge)) layer.left layer.right)
      ∨ ∃ k < m.batch.length, m.batch.getD k 0
        ∈ batchBad (batchGap layout m masks leaves m.point m.layers)
          (batchValues layout m masks m.point m.layers) (m.batch.take k) := by
  rw [forestSets, hit_append] at h
  rcases h with h | h
  · left
    obtain ⟨pair, hmem, hin⟩ := h
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmem
    refine ⟨k, List.mem_range.mp hk, ?_⟩
    rw [hshape.length_layers, hshape.point] at hin
    exact hin
  · rw [treeSets, hit_append] at h
    rcases h with h | h
    · obtain ⟨before, layer, after, hlayers, hfound⟩ := layer_of_hit
        (clip (maskWords layout.grid) masks) leaves m.layers (treeStart layout m m.point) h
      rcases hfound with hround | htau | hjoin
      · obtain ⟨rb, round, ra, hrounds, hmem⟩ := round_of_hit
          (clip (maskWords layout.grid) masks) layer.rounds
          (roundStart leaves (before.foldl layerStep (treeStart layout m m.point))
            after.length) hround
        exact Or.inr (Or.inl ⟨before, layer, after, rb, round, ra, hlayers, hrounds, hmem⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨before, layer, after, hlayers, htau⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨before, layer, after, hlayers, hjoin⟩)))
    · right; right; right; right
      obtain ⟨pair, hmem, hin⟩ := h
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmem
      refine ⟨k, ?_, hin⟩
      have hk' := List.mem_range.mp hk
      rw [List.length_map, length_layersChecks, hshape.length_layers] at hk'
      rw [hshape.batch]
      exact hk'

end PQZcash.Hinoki.Composition.BitzTie
