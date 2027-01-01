module

public import PQZcash.Hinoki.Soundness.Composition.Place
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Data
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Density
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Terms

@[expose] public section

/-!
# The classes of the product tree's challenges

Every challenge of the product tree of the BitZ reduction is sampled in a block behind a proof
of work: the root point, each round, sacrifice challenge and join of a layer as a block of one,
and the last block. This file gives each its class, with the term that
`PQZcash/Hinoki/Soundness/Composition/Verifier/Terms.lean` has for it, and bounds its chance.

* `blockWay sets count n` is the class of the blocks of `count` challenges behind their proof
  of work that have a coordinate in the set that `sets` gives it, for the log before the block
  is touched, the state that the block is sampled from, and the coordinates before. A state
  outside the context of the fp64 reduction has no block in the class. With sets of at most
  `n` elements its term is `Term.block count (n * count)`, and `blockWay_stage` says that it
  charges a query of the fifth stage that term, and any other query nothing
  (`Way.OfStage`). `blockWay_place` is the same for sets that are empty unless the state is at
  one place of the transcript: the class charges only the queries at that place.
  `blockWay_bad` is the tie: a block of a run that was sampled behind its proof of work, with
  a coordinate in its set, makes the log bad, *or* a work in the log was asked before its
  digest, *or* two digests agree in their first 32 bytes.
* `rootTargets`, `roundTargets`, `tauTargets`, `joinTargets` and `batchTargets` are the sets of
  the five kinds of challenge, for a reading of the log and the state. The set of a state is
  written by the data that give the state (`TreeData`), so it is one set.
* `rootWay`, `roundWay`, `tauWay`, `joinWay` and `batchWay` are the classes, `treeWays` lists
  them in the order of the transcript, and `treeWays_stage` gives the charge of each.
* `placedWays` lists the classes whose sets are empty unless the state is at the place of
  their challenge: each round and the join of each layer, and the last block, with that place
  (`slotPlace`, `batchPlace`). No two of them have the same place (`placedWays_inj`), so a
  query of the stage is charged for one of them at most, and `treeWays_charged` is the charge
  of the classes of the product tree together: the terms of the root point and of the
  sacrifice challenge of each layer, and the larger of the term of a round or a join and the
  term of the last block.

Proved: the charges, for any reading and a grid that key generation takes. Not proved here:
that a run of the verifier is bad in a class when a challenge is in its set, which is in the
file of the ties.
-/

namespace PQZcash.Hinoki.Composition.BitzTie

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Bitz.ProductTree
open scoped ENNReal NNReal NNRat

/-! ## A class of blocks with a coordinate in its set -/

open Classical in
/-- **The class of the blocks of `count` challenges with a coordinate in its set**, behind
their proof of work. `sets before s earlier` is the set of the coordinate after the coordinates
`earlier`, for the log before the block is touched and the state that the block is sampled
from. A state outside the context of the fp64 reduction has no block in the class: the
challenges of the class are sampled in that context. With sets of at most `n` elements, the
term is `Term.block count (n * count)`. -/
noncomputable def blockWay (sets : blake3.Log → Transcript → List F128 → Set F128)
    (count n : ℕ) : Way :=
  Way.ofWorkBlocks
    (fun before s block => decide (s.context = .fp64Reduction ∧ Hits (sets before s) block))
    (arity (3 * count)) count (n * count)

open Classical in
/-- **A class of blocks charges the queries of the fifth stage at one place.** With sets of at
most `n` elements that are empty unless the state of the block is at the place `i`, the class
charges a query of the stage that touches a block at that place `Term.block count (n * count)`,
and any other query nothing: such a query touches no block that the class has. -/
theorem blockWay_place {ι : Type*} {sets : blake3.Log → Transcript → List F128 → Set F128}
    {count n : ℕ} (hcount : 3 * count ≤ 2 ^ 64)
    (hsets : ∀ before s earlier, (sets before s earlier).ncard ≤ n)
    {place : Transcript → ι} {i : ι}
    (hplace : ∀ before s earlier c, c ∈ sets before s earlier → place s = i) :
    Charged (blockWay sets count n).Bad
      (placeCharge place .fp64Reduction i (bound (blockWay sets count n).term.error)) := by
  refine Way.ofWorkBlocks_place ?_ (fun before s => ?_) (by decide)
    fun before t nonce block h => ?_
  · rw [arity, Nat.size_le]
    omega
  · simp only [decide_eq_true_eq]
    rw [Nat.mul_comm n count]
    exact (Nat.mul_le_mul_right _ (Set.ncard_le_ncard fun p hp => hp.2)).trans
      (ncard_hits_mul_le count (sets before s) (hsets before s))
  · obtain ⟨hcontext, hhits⟩ := of_decide_eq_true h
    obtain ⟨earlier, c, hc⟩ := exists_mem_of_hits hhits
    exact ⟨hcontext, hplace before _ earlier c hc⟩

/-- **A class of blocks charges the queries of the fifth stage.** With sets of at most `n`
elements, the class charges a query of the stage `Term.block count (n * count)`, and any other
query nothing: such a query touches no block that the class has. -/
theorem blockWay_stage {sets : blake3.Log → Transcript → List F128 → Set F128}
    {count n : ℕ} (hcount : 3 * count ≤ 2 ^ 64)
    (hsets : ∀ before s earlier, (sets before s earlier).ncard ≤ n) :
    (blockWay sets count n).OfStage .fp64Reduction :=
  (blockWay_place hcount hsets (place := fun _ => ()) (i := ()) fun _ _ _ _ _ => rfl).mono
    (fun _ h => h) fun log x _ _ => placeCharge_le_stageCharge _ _ _ _ log x

open Classical in
/-- **A block of a run with a coordinate in its set makes the log bad.** Suppose that a run
sampled a block behind its proof of work from the valid transcript `t`, which is in the context
of the fp64 reduction and not one of the proofs of work, and that the block has a coordinate
in its set for the log before any query that touches the block. Then the log is bad in the
class, *or* a work in it was asked before its digest came out, *or* two digests in it agree in
their first 32 bytes. -/
theorem blockWay_bad {α : Type} (G : Blake3Comp α) (O : blake3.Tables)
    {sets : blake3.Log → Transcript → List F128 → Set F128} {count n : ℕ} {t : Transcript}
    {nonce : UInt64} (ht : t.Valid) (hcontext : t.context ≠ .openingWork)
    (hapart : t.context = .fp64Reduction) (hcount : 0 < count)
    (hsampled : Sampled O (G.queries O) t nonce count)
    (hhit : ∀ after e before, G.logFrom O [] = after ++ e :: before →
      TouchesWork (arity (3 * count)) count before (t, nonce) e.1 →
      Hits (sets before (afterWork t nonce)) (blockOf O (afterWork t nonce) count)) :
    (blockWay sets count n).Bad (G.logFrom O []) ∨ WorkGuess (G.logFrom O [])
      ∨ (G.logFrom O []).HasProjCollision .transcript Transcript.half := by
  by_cases hcollision : (G.logFrom O []).HasProjCollision .transcript Transcript.half
  · exact Or.inr (Or.inr hcollision)
  rcases workHit_logFrom (accept := fun before s block =>
      decide (s.context = .fp64Reduction ∧ Hits (sets before s) block))
    G O ht hcontext hcount hsampled.digest hsampled.work hsampled.passes hsampled.block
    (fun after e before hlog htouch =>
      decide_eq_true ⟨hapart, hhit after e before hlog htouch⟩) with
    hhit | hguess
  · exact Or.inl ⟨hhit, hcollision⟩
  · exact Or.inr (Or.inl hguess)

/-! ## What the data of a state spell -/

/-- The messages before the product tree that the data hold. -/
def TreeData.first (d : TreeData) (compact : Bool) (layout : BitzLayout) : Bitz.Messages :=
  firstOf compact layout d.pre

/-- The root point that the data hold. -/
def TreeData.fields (d : TreeData) : List F128 := d.point.map Bitz.fieldOfBytes

/-- The layers before the challenge that the data hold. -/
def TreeData.done (d : TreeData) : List Bitz.Layer := d.layers.map RawLayer.layer

/-- The state of the layers after the layers that the data hold. -/
def TreeData.state (d : TreeData) (compact : Bool) (layout : BitzLayout) : LayerState :=
  d.done.foldl layerStep (treeStart layout (d.first compact layout) d.fields)

/-- The table of leaves for a reading, with the messages that the data hold. -/
def TreeData.leaves (d : TreeData) (compact : Bool) (layout : BitzLayout) (r : Reading) :
    ℕ → F128 :=
  leavesOf layout (d.first compact layout) r

/-- The field that step `k` after the rounds spells. -/
def TreeData.payload (d : TreeData) (k : ℕ) : F128 :=
  Bitz.fieldOfBytes (d.tail.getD k (.absorbed [])).payload

/-! ## The sets of the five kinds of challenge -/

variable (compact : Bool) (layout : BitzLayout) (reading : blake3.Log → Transcript → Reading)

/-- **The set of a coordinate of the root point**, for the log before the block is touched, the
state that the block is sampled from, and the coordinates before. The state ends with the nonce
of the block's proof of work, and what is before it is the history at the start of the product
tree, which holds the folds. -/
def rootTargets (before : blake3.Log) (s : Transcript) (earlier : List F128) : Set F128 :=
  pointBad (rootTable layout (firstOf compact layout s.history.dropLast)
      (leavesOf layout (firstOf compact layout s.history.dropLast) (reading before s)))
    (layout.grid.logColumns + 2) earlier

/-- **The set of the challenge of round `round` of layer `layer`**, for the log before the
challenge is touched and the state that it is sampled from: the set of `roundSetAt`, for the
layers and the rounds before that the state holds and the two masked fields of the round. It
is empty unless the state is at the place of that round, after the messages before the tree
that the layout counts. -/
def roundTargets (layer round : ℕ) (before : blake3.Log) (s : Transcript)
    (_ : List F128) : Set F128 :=
  dataSet (fun d => d.Shaped (layout.grid.logColumns + 2)
      ((Bitz.layerRounds layout.grid).take layer) round 2 ∧ d.Placed compact layout)
    (fun d => roundSetAt (clip (maskWords layout.grid) (reading before s).masks)
      ((d.rounds.map RawRound.round).foldl roundStep
        (roundStart (d.leaves compact layout (reading before s)) (d.state compact layout)
          (layout.grid.logRows - layer)))
      (d.payload 0) (d.payload 1)) s

/-- **The set of the sacrifice challenge of layer `layer`**, for the log before the challenge
is touched and the state that it is sampled from. It takes only the words of the masks. -/
def tauTargets (layer : ℕ) (before : blake3.Log) (s : Transcript)
    (_ : List F128) : Set F128 :=
  (RingSwitch.Gates.sacrificeSet (clip (maskWords layout.grid) (reading before s).masks)
    (2 * (Bitz.layerRounds layout.grid).sum + 6 * layer) : Set F128)

/-- **The set of the challenge that joins the children of layer `layer`**, for the log before
the challenge is touched and the state that it is sampled from: the set of `joinSetAt`, for the
layers before and the rounds of the layer that the state holds, and its two masked children.
It is empty unless the state is at the place of that join. -/
def joinTargets (layer : ℕ) (before : blake3.Log) (s : Transcript) (_ : List F128) :
    Set F128 :=
  dataSet (fun d => d.Shaped (layout.grid.logColumns + 2)
      ((Bitz.layerRounds layout.grid).take layer)
      ((Bitz.layerRounds layout.grid).getD layer 0) 6 ∧ d.Placed compact layout)
    (fun d => joinSetAt (clip (maskWords layout.grid) (reading before s).masks)
      (d.leaves compact layout (reading before s)) (d.state compact layout)
      (layout.grid.logRows - layer) ((d.rounds.map RawRound.round).map (·.challenge))
      (d.payload 0) (d.payload 1)) s

/-- **The set of a coordinate of the last block**, for the log before the block is touched, the
state that the block is sampled from, and the coordinates before: the set of the batch of the
forms, for the root point and the layers that the state holds. It is empty unless the state is
at the place of the last block. -/
def batchTargets (before : blake3.Log) (s : Transcript) (earlier : List F128) : Set F128 :=
  dataSet (fun d => d.Shaped (layout.grid.logColumns + 2) (Bitz.layerRounds layout.grid) 0 0
      ∧ d.Placed compact layout)
    (fun d => batchBad
      (batchGap layout (d.first compact layout) (reading before s).masks
        (d.leaves compact layout (reading before s)) d.fields d.done)
      (batchValues layout (d.first compact layout) (reading before s).masks d.fields d.done)
      earlier) s

/-- The set of a coordinate of the root point has at most two elements. -/
theorem ncard_rootTargets_le (before : blake3.Log) (s : Transcript) (earlier : List F128) :
    (rootTargets compact layout reading before s earlier).ncard ≤ 2 :=
  (ncard_pointBad_le _ _ _).trans (by norm_num)

/-- The set of the challenge of a round has at most two elements. -/
theorem ncard_roundTargets_le (layer round : ℕ) (before : blake3.Log) (s : Transcript)
    (earlier : List F128) :
    (roundTargets compact layout reading layer round before s earlier).ncard ≤ 2 :=
  ncard_dataSet_le (fun _ hd => hd.1) (fun _ => ncard_roundSetAt_le _ _ _ _) s

/-- The set of a sacrifice challenge has at most two elements. -/
theorem ncard_tauTargets_le (layer : ℕ) (before : blake3.Log) (s : Transcript)
    (earlier : List F128) : (tauTargets layout reading layer before s earlier).ncard ≤ 2 := by
  rw [tauTargets, Set.ncard_coe_finset]
  exact (RingSwitch.Gates.card_sacrificeSet_le _ _).trans (by norm_num)

/-- The set of a join has at most two elements. -/
theorem ncard_joinTargets_le (layer : ℕ) (before : blake3.Log) (s : Transcript)
    (earlier : List F128) :
    (joinTargets compact layout reading layer before s earlier).ncard ≤ 2 :=
  ncard_dataSet_le (fun _ hd => hd.1) (fun _ => ncard_joinSetAt_le _ _ _ _ _ _ _) s

/-- The set of a coordinate of the last block has at most two elements. -/
theorem ncard_batchTargets_le (before : blake3.Log) (s : Transcript) (earlier : List F128) :
    (batchTargets compact layout reading before s earlier).ncard ≤ 2 :=
  ncard_dataSet_le (fun _ hd => hd.1)
    (fun _ => (ncard_batchBad_le _ _ _).trans (by norm_num)) s

/-! ## The classes -/

/-- **The class of the root point**: a block of a coordinate for each bit of a column's index
and two more. -/
noncomputable def rootWay : Way :=
  blockWay (rootTargets compact layout reading) (layout.grid.logColumns + 2) 2

/-- **The class of the challenge of round `round` of layer `layer`**: a block of one. -/
noncomputable def roundWay (layer round : ℕ) : Way :=
  blockWay (roundTargets compact layout reading layer round) 1 2

/-- **The class of the sacrifice challenge of layer `layer`**: a block of one. -/
noncomputable def tauWay (layer : ℕ) : Way := blockWay (tauTargets layout reading layer) 1 2

/-- **The class of the challenge that joins the children of layer `layer`**: a block of one. -/
noncomputable def joinWay (layer : ℕ) : Way :=
  blockWay (joinTargets compact layout reading layer) 1 2

/-- **The class of the last block**: four challenges for each layer. -/
noncomputable def batchWay : Way :=
  blockWay (batchTargets compact layout reading) (4 * (layout.grid.logRows + 1)) 2

/-- **The classes of the product tree's challenges**, in the order of the transcript: the root
point, then for each layer its rounds, its sacrifice challenge and its join, then the last
block. -/
noncomputable def treeWays : List Way :=
  rootWay compact layout reading
    :: ((Bitz.layerRounds layout.grid).zipIdx.flatMap fun (count, layer) =>
        (List.range count).map (roundWay compact layout reading layer)
          ++ [tauWay layout reading layer, joinWay compact layout reading layer])
    ++ [batchWay compact layout reading]

/-- **Each class of the product tree charges the queries of the fifth stage.** For a grid that
key generation takes, a class charges a query of the stage its term, and any other query
nothing. -/
theorem treeWays_stage (hvalid : layout.grid.valid = true) :
    ∀ w ∈ treeWays compact layout reading, w.OfStage .fp64Reduction := by
  have hgrid : 7 ≤ layout.grid.logRows ∧ layout.grid.logRows + layout.grid.logColumns ≤ 25 := by
    unfold Grid.valid at hvalid
    rw [Bool.and_eq_true] at hvalid
    exact ⟨of_decide_eq_true hvalid.1, of_decide_eq_true hvalid.2⟩
  intro w hw
  rw [treeWays, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_singleton] at hw
  rcases hw with (rfl | ⟨⟨count, layer⟩, -, hw⟩) | rfl
  · exact blockWay_stage (by omega) (ncard_rootTargets_le compact layout reading)
  · simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨round, -, rfl⟩ | rfl | rfl
    · exact blockWay_stage (by norm_num) (ncard_roundTargets_le compact layout reading _ _)
    · exact blockWay_stage (by norm_num) (ncard_tauTargets_le layout reading _)
    · exact blockWay_stage (by norm_num) (ncard_joinTargets_le compact layout reading _)
  · exact blockWay_stage (by omega) (ncard_batchTargets_le compact layout reading)

/-! ## The places of the classes -/

/-- The number of entries that the layers before the layer `layer` add to the history, for the
numbers of rounds `counts` of the layers: four for each round and eight more for each layer. -/
def treeBase (counts : List ℕ) (layer : ℕ) : ℕ :=
  4 * (counts.take layer).sum + 8 * (counts.take layer).length

/-- A layer with `count` rounds adds `4 * count + 8` entries. -/
theorem treeBase_succ {counts : List ℕ} {layer count : ℕ} (h : counts[layer]? = some count) :
    treeBase counts (layer + 1) = treeBase counts layer + 4 * count + 8 := by
  simp only [treeBase, List.take_add_one, h, Option.toList_some, List.sum_append,
    List.length_append, List.sum_singleton, List.length_singleton]
  omega

/-- The layers before a later layer add no fewer entries. -/
theorem treeBase_le_succ (counts : List ℕ) (layer : ℕ) :
    treeBase counts layer ≤ treeBase counts (layer + 1) := by
  simp only [treeBase, List.take_add_one, List.sum_append, List.length_append]
  omega

/-- **The place of the states of a slot of a layer**: of the round `slot` of the layer `layer`,
and of its join, for `slot` one more than the number of the layer's rounds. The root point
has a coordinate for each bit of a column's index and two more, and a round, a sacrifice
challenge and a join each add four entries. -/
def slotPlace (grid : Grid) (layer slot : ℕ) : ℕ :=
  grid.logColumns + 2 + treeBase (Bitz.layerRounds grid) layer + 4 * slot + 4

/-- **The place of the states of the last block**, after every layer. -/
def batchPlace (grid : Grid) : ℕ :=
  grid.logColumns + 2 + treeBase (Bitz.layerRounds grid) (Bitz.layerRounds grid).length + 2

/-- A class of the product tree with the place of the states that its sets take. -/
structure PlacedWay where
  /-- The class. -/
  way : Way
  /-- The place of the states for which the class has a set. -/
  place : ℕ

/-- **The classes of the product tree that have a place**: each round and the join of each
layer, and the last block, with the place of their states (`treePlace`). The root point and
the sacrifice challenges are not among them: their sets ask nothing of the state. -/
noncomputable def placedWays : List PlacedWay :=
  ((Bitz.layerRounds layout.grid).zipIdx.flatMap fun (count, layer) =>
      (List.range count).map (fun round =>
          PlacedWay.mk (roundWay compact layout reading layer round)
            (slotPlace layout.grid layer round))
        ++ [PlacedWay.mk (joinWay compact layout reading layer)
          (slotPlace layout.grid layer (count + 1))])
    ++ [PlacedWay.mk (batchWay compact layout reading) (batchPlace layout.grid)]

/-- The classes that have a place are a round or the join of a layer, or the last block. -/
theorem mem_placedWays {a : PlacedWay} :
    a ∈ placedWays compact layout reading
      ↔ (∃ layer count, (Bitz.layerRounds layout.grid)[layer]? = some count
          ∧ ((∃ round < count, a = PlacedWay.mk (roundWay compact layout reading layer round)
              (slotPlace layout.grid layer round))
            ∨ a = PlacedWay.mk (joinWay compact layout reading layer)
              (slotPlace layout.grid layer (count + 1))))
        ∨ a = PlacedWay.mk (batchWay compact layout reading) (batchPlace layout.grid) := by
  rw [placedWays, List.mem_append, List.mem_flatMap, List.mem_singleton]
  constructor
  · rintro (⟨⟨count, layer⟩, hmem, ha⟩ | rfl)
    · refine Or.inl ⟨layer, count, List.mem_zipIdx_iff_getElem?.mp hmem, ?_⟩
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨round, hround, rfl⟩ := List.mem_map.mp ha
        exact Or.inl ⟨round, List.mem_range.mp hround, rfl⟩
      · exact Or.inr (List.mem_singleton.mp ha)
    · exact Or.inr rfl
  · rintro (⟨layer, count, hlayer, ⟨round, hround, rfl⟩ | rfl⟩ | rfl)
    · exact Or.inl ⟨(count, layer), List.mem_zipIdx_iff_getElem?.mpr hlayer,
        List.mem_append_left _ (List.mem_map.mpr ⟨round, List.mem_range.mpr hround, rfl⟩)⟩
    · exact Or.inl ⟨(count, layer), List.mem_zipIdx_iff_getElem?.mpr hlayer,
        List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
    · exact Or.inr rfl

/-- **Each class that has a place charges the queries of the fifth stage at its place.** For a
grid that key generation takes, the class charges a query of the stage that touches a block at
its place its term, and any other query nothing. -/
theorem placedWays_charged (hvalid : layout.grid.valid = true) :
    ∀ a ∈ placedWays compact layout reading,
      Charged a.way.Bad (placeCharge (treePlace compact layout) .fp64Reduction a.place
        (bound a.way.term.error)) := by
  have hgrid : 7 ≤ layout.grid.logRows ∧ layout.grid.logRows + layout.grid.logColumns ≤ 25 := by
    unfold Grid.valid at hvalid
    rw [Bool.and_eq_true] at hvalid
    exact ⟨of_decide_eq_true hvalid.1, of_decide_eq_true hvalid.2⟩
  intro a ha
  rcases (mem_placedWays compact layout reading).mp ha with
    ⟨layer, count, hlayer, ⟨round, -, rfl⟩ | rfl⟩ | rfl
  · refine blockWay_place (by norm_num)
      (ncard_roundTargets_le compact layout reading layer round)
      fun before s earlier c hc => ?_
    rw [treePlace_of_mem_dataSet (hc := hc) fun _ hd => hd]
    dsimp only [slotPlace, treeBase]
    omega
  · refine blockWay_place (by norm_num) (ncard_joinTargets_le compact layout reading layer)
      fun before s earlier c hc => ?_
    rw [treePlace_of_mem_dataSet (hc := hc) fun _ hd => hd, List.getD_eq_getElem?_getD,
      hlayer, Option.getD_some]
    dsimp only [slotPlace, treeBase]
    omega
  · refine blockWay_place (by omega) (ncard_batchTargets_le compact layout reading)
      fun before s earlier c hc => ?_
    rw [treePlace_of_mem_dataSet (hc := hc) fun _ hd => hd]
    dsimp only [batchPlace, treeBase]
    rw [List.take_length]
    omega

/-- **No two classes that have a place have the same place.** The places of a layer are after
those of the layers before it, and the last block is after every layer. -/
theorem placedWays_inj :
    ∀ a ∈ placedWays compact layout reading, ∀ b ∈ placedWays compact layout reading,
      a.place = b.place → a = b := by
  have hmono : Monotone (treeBase (Bitz.layerRounds layout.grid)) :=
    monotone_nat_of_le_succ (treeBase_le_succ _)
  -- A place of a layer is after the layers before it, and not after the layer.
  have hspan : ∀ {a : PlacedWay} {layer count : ℕ},
      (Bitz.layerRounds layout.grid)[layer]? = some count →
      ((∃ round < count, a = PlacedWay.mk (roundWay compact layout reading layer round)
          (slotPlace layout.grid layer round))
        ∨ a = PlacedWay.mk (joinWay compact layout reading layer)
          (slotPlace layout.grid layer (count + 1))) →
      layout.grid.logColumns + 2 + treeBase (Bitz.layerRounds layout.grid) layer < a.place
        ∧ a.place
          ≤ layout.grid.logColumns + 2 + treeBase (Bitz.layerRounds layout.grid) (layer + 1) := by
    intro a layer count hlayer ha
    have hsucc := treeBase_succ hlayer
    rcases ha with ⟨round, hround, rfl⟩ | rfl <;> dsimp only [slotPlace] <;> omega
  have hlast : ∀ {layer count : ℕ}, (Bitz.layerRounds layout.grid)[layer]? = some count →
      treeBase (Bitz.layerRounds layout.grid) (layer + 1)
        ≤ treeBase (Bitz.layerRounds layout.grid) (Bitz.layerRounds layout.grid).length := by
    intro layer count hlayer
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hlayer
    exact hmono (show layer + 1 ≤ _ from hlt)
  intro a ha b hb hplace
  rcases (mem_placedWays compact layout reading).mp ha with ⟨layer, count, hlayer, ha'⟩ | rfl <;>
    rcases (mem_placedWays compact layout reading).mp hb with
      ⟨layer', count', hlayer', hb'⟩ | rfl
  · have hA := hspan hlayer ha'
    have hB := hspan hlayer' hb'
    have hsame : layer = layer' := by
      rcases Nat.lt_trichotomy layer layer' with hlt | heq | hgt
      · have := hmono (show layer + 1 ≤ layer' from hlt)
        omega
      · exact heq
      · have := hmono (show layer' + 1 ≤ layer from hgt)
        omega
    subst hsame
    obtain rfl : count = count' := Option.some.inj (hlayer.symm.trans hlayer')
    rcases ha' with ⟨round, hround, rfl⟩ | rfl <;> rcases hb' with ⟨round', hround', rfl⟩ | rfl
    · have hround : round = round' := by
        dsimp only [slotPlace] at hplace
        omega
      rw [hround]
    · dsimp only [slotPlace] at hplace
      omega
    · dsimp only [slotPlace] at hplace
      omega
    · rfl
  · have hA := hspan hlayer ha'
    have := hlast hlayer
    dsimp only [batchPlace] at hplace
    omega
  · have hB := hspan hlayer' hb'
    have := hlast hlayer'
    dsimp only [batchPlace] at hplace
    omega
  · rfl

/-- **The classes of the product tree charge a query of the fifth stage one class with a place,
and the root point and the sacrifice challenges.** For a grid that key generation takes: the
root point and the sacrifice challenge of each layer charge a query of the stage their terms,
and the rounds, the joins and the last block, which are at different places, the larger of the
term of a round or a join and the term of the last block. Any other query is charged
nothing. -/
theorem treeWays_charged (hvalid : layout.grid.valid = true) :
    Charged (fun log => ∃ w ∈ treeWays compact layout reading, w.Bad log)
      (stageCharge .fp64Reduction (bound
        ((Term.block (layout.grid.logColumns + 2) (2 * (layout.grid.logColumns + 2))).error
          + (Bitz.layerRounds layout.grid).length * (Term.block 1 2).error
          + max (Term.block 1 2).error
            (Term.block (4 * (layout.grid.logRows + 1))
              (2 * (4 * (layout.grid.logRows + 1)))).error))) := by
  have hgrid : 7 ≤ layout.grid.logRows ∧ layout.grid.logRows + layout.grid.logColumns ≤ 25 := by
    unfold Grid.valid at hvalid
    rw [Bool.and_eq_true] at hvalid
    exact ⟨of_decide_eq_true hvalid.1, of_decide_eq_true hvalid.2⟩
  have hroot : (rootWay compact layout reading).OfStage .fp64Reduction :=
    blockWay_stage (by omega) (ncard_rootTargets_le compact layout reading)
  have htaus := Way.charged_of_ofStage (k := .fp64Reduction)
    (ways := (List.range (Bitz.layerRounds layout.grid).length).map (tauWay layout reading))
    fun w hw => by
      obtain ⟨layer, -, rfl⟩ := List.mem_map.mp hw
      exact blockWay_stage (by norm_num) (ncard_tauTargets_le layout reading layer)
  have hterms : (((List.range (Bitz.layerRounds layout.grid).length).map
        (tauWay layout reading)).map Way.term).map Term.error
      = List.replicate (Bitz.layerRounds layout.grid).length (Term.block 1 2).error := by
    refine List.eq_replicate_iff.mpr ⟨by simp, fun e he => ?_⟩
    simp only [List.map_map, List.mem_map, Function.comp_apply] at he
    obtain ⟨layer, -, rfl⟩ := he
    rfl
  have hplaced := charged_of_places (treePlace compact layout) .fp64Reduction
    (placedWays compact layout reading) (Bad := fun a => a.way.Bad) PlacedWay.place
    (fun a => bound a.way.term.error)
    (Δ := bound (max (Term.block 1 2).error
      (Term.block (4 * (layout.grid.logRows + 1)) (2 * (4 * (layout.grid.logRows + 1)))).error))
    (placedWays_charged compact layout reading hvalid) (placedWays_inj compact layout reading)
    fun a ha => by
      refine bound_mono ?_
      rcases (mem_placedWays compact layout reading).mp ha with
        ⟨layer, count, -, ⟨round, -, rfl⟩ | rfl⟩ | rfl
      · exact le_max_left _ _
      · exact le_max_left _ _
      · exact le_max_right _ _
  refine (hroot.or (htaus.or hplaced)).mono ?_ fun log x _ _ => le_of_eq ?_
  · rintro log ⟨w, hw, hbad⟩
    rw [treeWays, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_singleton] at hw
    rcases hw with (rfl | ⟨⟨count, layer⟩, hmem, hw⟩) | rfl
    · exact Or.inl hbad
    · have hlayer : (Bitz.layerRounds layout.grid)[layer]? = some count :=
        List.mem_zipIdx_iff_getElem?.mp hmem
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_range] at hw
      rcases hw with ⟨round, hround, rfl⟩ | rfl | rfl
      · exact Or.inr (Or.inr ⟨_, (mem_placedWays compact layout reading).mpr
          (Or.inl ⟨layer, count, hlayer, Or.inl ⟨round, hround, rfl⟩⟩), hbad⟩)
      · obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hlayer
        exact Or.inr (Or.inl ⟨_, List.mem_map.mpr ⟨layer, List.mem_range.mpr hlt, rfl⟩, hbad⟩)
      · exact Or.inr (Or.inr ⟨_, (mem_placedWays compact layout reading).mpr
          (Or.inl ⟨layer, count, hlayer, Or.inr rfl⟩), hbad⟩)
    · exact Or.inr (Or.inr ⟨_, (mem_placedWays compact layout reading).mpr (Or.inr rfl), hbad⟩)
  · show stageCharge _ _ log x + (stageCharge _ _ log x + stageCharge _ _ log x) = _
    rw [stageCharge_add, stageCharge_add, hterms, List.sum_replicate, nsmul_eq_mul,
      ← bound_add, ← bound_add, ← add_assoc]
    rfl

end PQZcash.Hinoki.Composition.BitzTie
