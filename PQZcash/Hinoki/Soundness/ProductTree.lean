module

public import PQZcash.Hinoki.Soundness.ProductTree.Pads

@[expose] public section

/-!
# The soundness of the GKR product tree

The BitZ reduction turns its integer folds and its congruences into products of field
elements, the leaves of a product tree, and the verifier replays a GKR protocol over the tree
(`Bitz.tree` and `Bitz.claim` in `PQZcash/Hinoki/Bitz/Claim.lean`). The claim that the replay
leaves is about the bits of the committed message. This file states what it shows about the
leaves of that message.

* `products_sound`: fix the committed message, its bits and the words of its masks. For
  messages with the shape of an accepted exchange (`Shape`) and a layout that the tree fits
  (`Fits`), if the claim that `Bitz.claim` leaves holds of the committed message (`Holds`), then
  *either* the products of the leaves are what the verifier takes them to be (`Products`),
  *or* a challenge is in its set (`forestSets`).
* `products_of_bitzReductionWithin`: the same for a BitZ reduction that accepts with the layout
  of a key. The shape and the fit are then proved, from the lengths of the weights in the
  claims that the two stages before it left (`Sized`).
* `products_of_gridSum`: the same from the claim as a sum over every bit of the witness grid,
  which is how the sixth stage leaves it, for a message whose bits after the pads are clear
  (`holds_of_sum`).
* `holds_iff_leaves`: the claim of `Bitz.claim` holds of the committed message exactly if what
  `Bitz.tree` leaves has the value of the extension of the message's leaves at the tree's
  point.

`forestSets` lists the challenges in the order of the transcript: the coordinates of the root
point, then for each layer the challenges of its rounds, its sacrifice challenge and the
challenge that joins its two children, then the challenges of the last block. Each has a set of
at most two elements (`ncard_pointBad_le`, `ncard_roundBad_le`, `ncard_joinBad_le`,
`ncard_batchBad_le`, `RingSwitch.Gates.card_sacrificeSet_le`), which is of the committed
message, of what the prover sent before the challenge, and of the challenges before it.

The steps are in the files of `PQZcash/Hinoki/Soundness/ProductTree/`: a round and the end of a
layer (`Round.lean`), the layers one after the other (`Layers.lean`), `Bitz.tree` as those
layers (`Replay.lean`), the roots of the lanes at the root point (`Root.lean`), the leaves in
their lanes (`Leaves.lean`), the weights of `Bitz.claim` (`Weights.lean`), those weights as the
claim about the leaves (`Linear.lean`), and the bits of the trees' leaves (`Pads.lean`).

The messages of an accepted exchange have the shape (`Shape.of_exchange`,
`shape_of_bitzReductionWithin`), and an accepted reduction with the layout of a key has the fit
(`Fits.of_bitzReductionWithin`). The fit takes one hypothesis, `Sized`: the claims that the
masked Pallas reduction and the bit sumcheck left have no more weights than the layout has pads
for. Claims as those stages make them are so (`Sized.of_claims`). `Bitz.Join.sized_of_runs` proves
that the claims which the stage is run on are so made
(`PQZcash/Hinoki/Soundness/Join/Bitz/Runs.lean`). What the products of the leaves say about the
integers of the reduction is not in this file, and no chance is bounded here.
-/

namespace PQZcash.Hinoki.Bitz.ProductTree

open PQZcash.Fields PQZcash.Oracle

/-- **The shape of the messages of the product tree**, as an accepted exchange reads them: the
root point has a coordinate for each coordinate of a lane, the layers have the numbers of
rounds that the grid gives, and the last block has a challenge for each of the four forms of a
layer. -/
structure Shape (grid : Grid) (m : Messages) : Prop where
  /-- The root point has a coordinate for each coordinate of a lane. -/
  point : m.point.length = grid.logColumns + 2
  /-- The layers have the numbers of rounds that the grid gives. -/
  layers : m.layers.map (·.rounds.length) = layerRounds grid
  /-- The last block has four challenges for each layer. -/
  batch : m.batch.length = 4 * (grid.logRows + 1)

/-- Layers with the numbers of rounds `n`, `n + 1` and so on have a round for each coordinate
of their point. -/
theorem shaped_of_map : ∀ (layers : List Layer) (n : ℕ),
    layers.map (·.rounds.length) = List.range' n layers.length → Shaped n layers
  | [], _, _ => trivial
  | layer :: layers, n, h => by
    rw [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at h
    exact ⟨h.1, shaped_of_map layers (n + 1) h.2⟩

/-- There is a layer for the two blocks of lanes, and one for each coordinate of a row. -/
theorem Shape.length_layers {grid : Grid} {m : Messages} (h : Shape grid m) :
    m.layers.length = grid.logRows + 1 := by
  have hlength := congrArg List.length h.layers
  simpa [layerRounds] using hlength

/-- Each layer has a round for each coordinate of its point. -/
theorem Shape.shaped {grid : Grid} {m : Messages} (h : Shape grid m) :
    Shaped (grid.logColumns + 2) m.layers := by
  refine shaped_of_map m.layers _ ?_
  rw [h.layers, h.length_layers, layerRounds, List.range'_succ, List.range'_eq_map_range]

/-! ## An accepted exchange -/

/-- A layer has as many rounds as were asked for. -/
theorem rounds_of_layer {O : blake3.Tables} {count : ℕ} {e last : Exchange} {out : Layer}
    (h : (layer count).result O e = .ok (out, last)) : out.rounds.length = count := by
  rw [layer] at h
  obtain ⟨rounds, state, hrounds, h⟩ := Step.of_result_bind h
  obtain ⟨left, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨right, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨tau, state, -, h⟩ := Step.of_result_bind h
  split at h
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)
  · obtain ⟨first, state, -, h⟩ := Step.of_result_bind h
    obtain ⟨second, state, -, h⟩ := Step.of_result_bind h
    obtain ⟨join, state, -, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact length_of_rounds hrounds

/-- The layers have the numbers of rounds that were asked for. -/
theorem rounds_of_layers {O : blake3.Tables} :
    ∀ {counts : List ℕ} {e last : Exchange} {out : List Layer},
      (layers counts).result O e = .ok (out, last) → out.map (·.rounds.length) = counts
  | [], e, last, out, h => by
    rw [layers, Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    rfl
  | count :: counts, e, last, out, h => by
    rw [layers] at h
    obtain ⟨first, state, hfirst, h⟩ := Step.of_result_bind h
    obtain ⟨rest, state, hrest, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1, List.map_cons, rounds_of_layer hfirst, rounds_of_layers hrest]

/-- **The messages of an accepted exchange have the shape of the product tree.** -/
theorem Shape.of_exchange {O : blake3.Tables} {attempts : ℕ} {layout : BitzLayout}
    {fits : List ℕ → Bool} {e last : Exchange} {m : Messages}
    (h : (exchange attempts layout fits).result O e = .ok (m, last)) : Shape layout.grid m := by
  unfold exchange at h
  obtain ⟨folds, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨bridge, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨found, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨quotients, state, -, h⟩ := Step.of_result_bind h
  split at h
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)
  · obtain ⟨point, state, hpoint, h⟩ := Step.of_result_bind h
    obtain ⟨layers, state, hlayers, h⟩ := Step.of_result_bind h
    obtain ⟨batch, state, hbatch, h⟩ := Step.of_result_bind h
    obtain ⟨current, state, -, h⟩ := Step.of_result_bind h
    split at h
    · rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact ⟨length_of_challenge hpoint, rounds_of_layers hlayers, length_of_challenge hbatch⟩
    · rw [Step.result_refuse] at h
      exact absurd h (by simp)

/-- The messages of an accepted exchange from the circuit transcript have the shape of the
product tree. -/
theorem Shape.of_runExchange {O : blake3.Tables} {attempts : ℕ} {layout : BitzLayout}
    {fits : List ℕ → Bool} {frame : Vector UInt8 6} {compactWork : Bool} {proof : Proof}
    {circuit : Transcript} {output : Output}
    (h : (runExchange attempts layout fits frame compactWork proof circuit).runTables O
      = .ok output) : Shape layout.grid output.messages := by
  rw [runTables_runExchange] at h
  generalize (circuit.sample 32).runTables O = first at h
  obtain ⟨context, sampled⟩ := first
  dsimp only at h
  split at h
  · rename_i messages last hresult
    rw [Except.ok.injEq] at h
    rw [← h]
    exact Shape.of_exchange hresult
  · exact absurd h (by simp)

/-- **The messages of an accepted BitZ reduction have the shape of the product tree**, for the
layout of the key. -/
theorem shape_of_bitzReductionWithin {O : blake3.Tables} {key : Key} {attempts : ℕ}
    {pallas : Pallas.Claim} {terminal : BitSumcheck.Terminal} {proof : Proof}
    {circuit : Transcript} {layout : BitzLayout} {reduction : Reduction}
    (hlayout : key.bitz? = some layout)
    (h : (key.bitzReductionWithin attempts pallas terminal proof circuit).runTables O
      = some (.ok reduction)) :
    Shape layout.grid reduction.exchange.messages := by
  rw [Key.runTables_bitzReductionWithin O hlayout] at h
  cases hexchange : (runExchange attempts layout
      (Bitz.fits layout (Inputs.of layout.grid pallas terminal proof.bits)) key.frame
      key.relation.compactWork proof circuit).runTables O with
  | error refusal =>
    rw [hexchange] at h
    exact absurd h (by simp [Except.map])
  | ok output =>
    rw [hexchange] at h
    simp only [Except.map, Option.some.injEq, Except.ok.injEq] at h
    rw [← h]
    exact Shape.of_runExchange hexchange

/-! ## The fit -/

/-- **What the product tree takes of the layout, of the folds and of the congruences.** The
folds are over columns of the grid, and there is a masked fold for each of those columns and
each of the two folds. The leaves of a fold's mask are no more than a lane has rows, there is a
lane for each congruence, and a congruence has no more leaves than two lanes have rows. The
pads lie in the grid, and a leaf of a tree that is linear in a bit is linear in a bit of the
pads. -/
structure Fits (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages) : Prop where
  /-- The folds are over columns of the grid. -/
  active : layout.activeColumns ≤ layout.grid.columns
  /-- There is a masked fold for each column that the folds are over and each of the two
  folds. -/
  folds : m.folds.length = layout.activeColumns * 2
  /-- A fold has no more bits than a lane has rows. -/
  foldBits : layout.foldBits ≤ layout.grid.rows
  /-- There is a lane for each congruence. -/
  lanes : (congruences p layout x m).size ≤ 2 * layout.grid.columns
  /-- A congruence has no more leaves than two lanes have rows. -/
  leaves : ∀ factors ∈ congruences p layout x m, factors.size ≤ 2 * layout.grid.rows
  /-- The witness and the pads lie in the grid. -/
  grid : layout.endWord * 128 ≤ layout.grid.rows * layout.grid.columns
  /-- A leaf of a tree that is linear in a bit is linear in a bit of the pads. -/
  pads : ∀ tree ∈ trees (· * ·) p layout x m, ∀ factor ∈ tree.factors, ∀ b,
    factor.bit = some b → layout.firstBit ≤ b ∧ b < layout.endWord * 128

/-- **The fit, with what an accepted exchange read.** An accepted exchange read a masked fold
for each column that the folds are over and each of the two folds, and three primes, so there
are five congruences, which have a lane each in a grid of three columns or more. -/
theorem Fits.of_read {p : Powers} {layout : BitzLayout} {x : Inputs} {m : Messages}
    {fits : List ℕ → Bool} (hread : Read layout fits m)
    (hactive : layout.activeColumns ≤ layout.grid.columns)
    (hbits : layout.foldBits ≤ layout.grid.rows) (hcolumns : 5 ≤ 2 * layout.grid.columns)
    (hleaves : ∀ factors ∈ congruences p layout x m, factors.size ≤ 2 * layout.grid.rows)
    (hgrid : layout.endWord * 128 ≤ layout.grid.rows * layout.grid.columns)
    (hpads : ∀ tree ∈ trees (· * ·) p layout x m, ∀ factor ∈ tree.factors, ∀ b,
      factor.bit = some b → layout.firstBit ≤ b ∧ b < layout.endWord * 128) :
    Fits p layout x m where
  active := hactive
  folds := hread.folds_length
  foldBits := hbits
  lanes := by
    have hsize : (congruences p layout x m).size = m.primes.length + 2 := by
      simp [congruences, fingerprints, fp64Congruences]
    rw [hsize, hread.primes_length]
    exact hcolumns
  leaves := hleaves
  grid := hgrid
  pads := hpads

/-- **The products of the leaves are what the verifier takes them to be.** In the lane of each
fold, the witness's leaves (`witnessFactors`) and the leaves of the fold's mask
(`Bitz.maskLeaves`) multiply to the image of the fold that the prover sent masked. And the
leaves of each of the congruences (`Bitz.fingerprints`, `Bitz.fp64Congruences`) multiply to
1. -/
structure Products (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages)
    (bit : ℕ → Bool) : Prop where
  /-- The lane of a fold: the witness's leaves, and the leaves of the fold's mask. -/
  folds : ∀ index < m.folds.length,
    ((witnessFactors p layout x index).toList.map (·.value bit)).prod
        * ((maskLeaves (· * ·) p 1 (layout.firstBit + 128 * index) layout.foldBits
          (m.folds.getD index 0)).toList.map (·.value bit)).prod
      = p.power (· * ·) (m.folds.getD index 0)
  /-- The lane of a congruence: its leaves. -/
  congruences : ∀ leaves ∈ fingerprints (· * ·) p layout x m
      ++ fp64Congruences (· * ·) p layout x m,
    (leaves.toList.map (·.value bit)).prod = 1

/-- **The product tree, for the leaves of a committed message.** Take messages with the shape
of an accepted exchange and a layout that the tree fits, and let what `Bitz.tree` leaves,
started from `Bitz.root`, have for value the extension of the committed message's leaves at the
point that the tree leaves. Then *either* the products of the leaves are what the verifier
takes them to be, *or* a challenge is in its set. -/
theorem products_of_tree {p : Powers} {layout : BitzLayout} {x : Inputs} {m : Messages}
    (bit : ℕ → Bool) (masks : ℕ → F128) (hshape : Shape layout.grid m)
    (hfits : Fits p layout x m)
    (hclaim : (tree (· * ·) layout.grid (root (· * ·) p layout m) m).target
        + ∑ word ∈ Finset.range (maskWords layout.grid),
          (tree (· * ·) layout.grid (root (· * ·) p layout m) m).maskWeights.getD word 0
            * masks word
      = extension (leafTable p layout x m bit)
        (treePoint layout.grid (tree (· * ·) layout.grid (root (· * ·) p layout m) m))) :
    Products p layout x m bit
      ∨ Hit (forestSets p layout m masks (leafTable p layout x m bit)) := by
  have hlayers := hshape.length_layers
  have hlanes : 2 ^ (layout.grid.logColumns + 2) = 4 * layout.grid.columns := by
    rw [Grid.columns, pow_add]
    omega
  have hrows : 2 ^ m.layers.length = 2 * layout.grid.rows := by
    rw [hlayers, Grid.rows, pow_succ]
    omega
  rcases forest_sound masks (leafTable p layout x m bit) hshape.point hshape.shaped
      (fun hnil => by rw [hnil] at hlayers; simp at hlayers)
      (by rw [hlayers, hshape.batch]) hclaim with hall | hhit
  · left
    rw [hlanes, hrows] at hall
    refine ⟨fun index hindex => ?_, fun factors hmem => ?_⟩
    · rw [hfits.folds] at hindex
      have hcolumn : index % layout.activeColumns < layout.activeColumns :=
        Nat.mod_lt _ (by omega)
      have hfold : index / layout.activeColumns < 2 := Nat.div_lt_of_lt_mul hindex
      have hsplit : index / layout.activeColumns * layout.activeColumns
          + index % layout.activeColumns = index := Nat.div_add_mod' index _
      have hlane := hall (index / layout.activeColumns * layout.grid.columns
          + index % layout.activeColumns) (by
        have hmul := Nat.mul_le_mul_right layout.grid.columns (Nat.le_of_lt_succ hfold)
        have hle := hfits.active
        omega)
      rw [prod_leafTable_fold p layout x m bit hfold hcolumn hfits.active hfits.foldBits,
        laneValue_fold p layout m hfold hcolumn hfits.active, hsplit] at hlane
      rw [prod_witnessFactors p layout x bit hcolumn]
      exact hlane
    · obtain ⟨index, hindex, rfl⟩ := Array.mem_iff_getElem.mp hmem
      have hlt : index < 2 * layout.grid.columns := lt_of_lt_of_le hindex hfits.lanes
      have hget : (congruences p layout x m).getD index #[]
          = (fingerprints (· * ·) p layout x m ++ fp64Congruences (· * ·) p layout x m)[index] := by
        simp only [congruences, Array.getD, hindex, ↓reduceDIte]
        rfl
      have hlane := hall (2 * layout.grid.columns + index) (by omega)
      rwa [prod_leafTable_congruence p layout x m bit hlt
          (by rw [hget]; exact hfits.leaves _ hmem), laneValue_congruence, hget] at hlane
  · exact Or.inr hhit

/-! ## The claim of `Bitz.claim` -/

/-- The point after layers that each have a round for each coordinate of their point has a
coordinate more for each layer. -/
theorem length_lastPoint : ∀ (layers : List Layer) (n : ℕ) (ys : List F128),
    Shaped n layers → ys.length = n → (lastPoint ys layers).length = n + layers.length
  | [], _, _, _, h => h
  | layer :: layers, n, _, hshaped, _ => by
    rw [lastPoint, length_lastPoint layers (n + 1) (layerPoint layer) hshaped.2
      (by rw [layerPoint, List.length_cons, List.length_map, hshaped.1]), List.length_cons]
    omega

/-- The point that `Bitz.tree` leaves has the coordinates of a lane and of a row. -/
theorem size_point_tree {grid : Grid} {m : Messages} (hshape : Shape grid m) (root : F128) :
    (tree (· * ·) grid root m).point.size = grid.logColumns + 2 + grid.logRows := by
  have hlayers := hshape.length_layers
  obtain ⟨-, hrev, -⟩ := layersState_spec grid root m hshape.point hshape.shaped
    (fun hnil => by rw [hnil] at hlayers; simp at hlayers)
  have hlength := congrArg List.length hrev
  rw [length_lastPoint m.layers _ _ hshape.shaped (by rw [List.length_reverse, hshape.point]),
    hlayers] at hlength
  simp only [revPoint, List.length_append, List.length_reverse, List.length_drop,
    List.length_cons, List.length_take, Array.length_toList] at hlength
  rw [tree_eq]
  show (layersState grid root m).replay.point.size = _
  omega

/-- **The claim of `Bitz.claim` is the claim about the leaves.** For messages with the shape of
an accepted exchange and a layout that the tree fits, the claim that the reduction leaves holds
of the committed message exactly if what `Bitz.tree` leaves, started from `Bitz.root`, has for
value the extension of the message's leaves at the point that the tree leaves. -/
theorem holds_iff_leaves {p : Powers} {layout : BitzLayout} {x : Inputs} {m : Messages}
    (bit : ℕ → Bool) (masks : ℕ → F128) (hshape : Shape layout.grid m)
    (hfits : Fits p layout x m) :
    Holds (claim (· * ·) p layout x m) layout.grid.rows (layout.endWord * 128) bit masks
      ↔ (tree (· * ·) layout.grid (root (· * ·) p layout m) m).target
          + ∑ word ∈ Finset.range (maskWords layout.grid),
            (tree (· * ·) layout.grid (root (· * ·) p layout m) m).maskWeights.getD word 0
              * masks word
        = extension (leafTable p layout x m bit)
          (treePoint layout.grid (tree (· * ·) layout.grid (root (· * ·) p layout m) m)) := by
  rw [holds_claim_iff p layout x m bit masks hfits.grid hfits.pads,
    (tree_value layout.grid _ m masks).1,
    extension_leafTable p layout x m _ bit (size_point_tree hshape _) hfits.folds hfits.active
      hfits.foldBits hfits.lanes hfits.leaves
      (le_trans (firstBit_le_endWord layout) hfits.grid)]

/-- **The soundness of the product tree.** Fix the committed message: its bits, and the words
of its masks of the product tree. Take messages with the shape of an accepted exchange and a
layout that the tree fits. If the claim that the reduction leaves (`Bitz.claim`) holds of the
committed message, then *either* the products of the leaves that the reduction computes for the
message are what the verifier takes them to be, *or* a challenge of the product tree is in its
set. -/
theorem products_sound {p : Powers} {layout : BitzLayout} {x : Inputs} {m : Messages}
    (bit : ℕ → Bool) (masks : ℕ → F128) (hshape : Shape layout.grid m)
    (hfits : Fits p layout x m)
    (hclaim : Holds (claim (· * ·) p layout x m) layout.grid.rows (layout.endWord * 128) bit
      masks) :
    Products p layout x m bit
      ∨ Hit (forestSets p layout m masks (leafTable p layout x m bit)) :=
  products_of_tree bit masks hshape hfits ((holds_iff_leaves bit masks hshape hfits).mp hclaim)

/-! ## An accepted reduction -/

/-- A layout that the widening of a grid gives fits its grid, the grid is one that key
generation takes if the first one is, and a column of the bridge has the bits that were
given. -/
theorem of_widen {witnessBits : ℕ} {pallas : PallasLayout} {columnBits : ℕ}
    {arithmeticBits : Option ℕ} :
    ∀ (fuel : ℕ) {grid : Grid} {layout : BitzLayout}, grid.valid = true →
      BitzLayout.widen witnessBits pallas columnBits arithmeticBits fuel grid = some layout →
      layout.grid.valid = true ∧ layout.fits = true ∧ layout.columnBits = columnBits
  | 0, _, _, _, h => by
    unfold BitzLayout.widen at h
    exact absurd h (by simp)
  | fuel + 1, grid, layout, hvalid, h => by
    unfold BitzLayout.widen at h
    dsimp only at h
    split at h
    · rename_i hfits
      rw [Option.some.injEq] at h
      rw [← h]
      exact ⟨hvalid, hfits, rfl⟩
    · split at h
      · rename_i hwider
        exact of_widen fuel hwider h
      · exact absurd h (by simp)

/-- **What the layout of a key has**, of what the product tree takes: a grid that key
generation takes, which the layout fits, folds over no more columns than the grid has, and at
most 63 bits for a column of the bridge. -/
theorem layout_of_bitz? {key : Key} {layout : BitzLayout} (h : key.bitz? = some layout) :
    layout.grid.valid = true ∧ layout.fits = true
      ∧ layout.activeColumns ≤ layout.grid.columns ∧ layout.columnBits ≤ 63 := by
  unfold Key.bitz? at h
  dsimp only at h
  split at h
  · obtain ⟨hbind, -⟩ := Option.filter_eq_some_iff.mp h
    obtain ⟨grid, hgrid, hnew⟩ := Option.bind_eq_some_iff.mp hbind
    unfold BitzLayout.new? at hnew
    obtain ⟨hwiden, hfilter⟩ := Option.filter_eq_some_iff.mp hnew
    have hvalid : grid.valid = true := by
      unfold Key.firstGrid? at hgrid
      dsimp only at hgrid
      split at hgrid
      · rename_i hfirst
        rw [Option.some.injEq] at hgrid
        rw [← hgrid]
        exact hfirst.2
      · exact absurd hgrid (by simp)
    obtain ⟨hlayout, hfits, hcolumn⟩ := of_widen 26 hvalid hwiden
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfilter
    exact ⟨hlayout, hfits, hfilter.1.1.1.1, hcolumn ▸ hfilter.1.1.2⟩
  · exact absurd h (by simp)

/-- **The claim of an accepted BitZ reduction is the claim of `Bitz.claim`**, with the product
of the field, for the layout of the key and the messages that the exchange read. -/
theorem claim_of_bitzReductionWithin {O : blake3.Tables} {key : Key} {attempts : ℕ}
    {pallas : Pallas.Claim} {terminal : BitSumcheck.Terminal} {proof : Proof}
    {circuit : Transcript} {layout : BitzLayout} {reduction : Reduction}
    (hlayout : key.bitz? = some layout)
    (h : (key.bitzReductionWithin attempts pallas terminal proof circuit).runTables O
      = some (.ok reduction)) :
    reduction.claim
      = claim (· * ·) (Powers.new (· * ·)) layout
        (Inputs.of layout.grid pallas terminal proof.bits) reduction.exchange.messages := by
  rw [Key.runTables_bitzReductionWithin O hlayout] at h
  cases hexchange : (runExchange attempts layout
      (Bitz.fits layout (Inputs.of layout.grid pallas terminal proof.bits)) key.frame
      key.relation.compactWork proof circuit).runTables O with
  | error refusal =>
    rw [hexchange] at h
    exact absurd h (by simp [Except.map])
  | ok output =>
    rw [hexchange] at h
    simp only [Except.map, Option.some.injEq, Except.ok.injEq] at h
    rw [← h]
    exact claimOf_eq _ _ _

/-- **What the stage takes of the claims that the two stages before it left.** The terminal of
the bit sumcheck has a weight for no more coefficients of rounds than the layout has words for,
which is two for each coordinate of a bit address. The Pallas claim has a weight for no more
pads than the layout has Pallas pads. Claims as the two stages make them have exactly as many
(`Sized.of_claims`). `Bitz.Join.sized_of_runs` proves that the claims which the stage is run on are
so made (`PQZcash/Hinoki/Soundness/Join/Bitz/Runs.lean`). -/
structure Sized (layout : BitzLayout) (pallas : Pallas.Claim) (terminal : BitSumcheck.Terminal) :
    Prop where
  /-- The weights of the coefficients of the rounds of the bit sumcheck. -/
  rounds : terminal.roundWeights.length ≤ layout.grid.logBits * 2
  /-- The weights of the Pallas pads. -/
  weights : pallas.weights.size ≤ layout.pallas.words

/-- The coefficients of the rounds have two weights for each challenge of the point. -/
theorem length_roundWeights :
    ∀ point, (BitSumcheck.roundWeights point).length = 2 * point.length
  | [] => rfl
  | _ :: point => by
    rw [BitSumcheck.roundWeights, List.length_cons, List.length_cons, List.length_cons,
      length_roundWeights point]
    omega

/-- Changing the entries of an array one after the other keeps its size. -/
theorem size_foldl_modify {α β : Type*} (index : β → ℕ) (f : β → α → α) :
    ∀ (terms : List β) (weights : Array α),
      (terms.foldl (fun weights term => weights.modify (index term) (f term)) weights).size
        = weights.size
  | [], _ => rfl
  | term :: terms, weights => by
    rw [List.foldl_cons, size_foldl_modify index f terms, Array.size_modify]

/-- A claim that a form of the masked Pallas reduction is has a weight for each of the pads. -/
theorem size_weights_of_claim? {form : Pallas.Affine} {words : ℕ} {claim : Pallas.Claim}
    (h : form.claim? words = some claim) : claim.weights.size = words := by
  unfold Pallas.Affine.claim? at h
  split at h
  · rw [Option.some.injEq] at h
    rw [← h, ← Array.foldl_toList,
      size_foldl_modify (fun term : Pallas.PadTerm => term.pad) (fun term x => x + term.weight),
      Array.size_replicate]
  · exact absurd h (by simp)

/-- **Claims as the two stages make them have no more weights than the layout has pads for**:
a Pallas claim that a form is for the Pallas pads of the layout, and the terminal of a bit
sumcheck with a challenge for each coordinate of a bit address. -/
theorem Sized.of_claims {layout : BitzLayout} {form : Pallas.Affine} {pallas : Pallas.Claim}
    (r : Relation) (words : Array CompElliptic.Fields.Pasta.PallasBaseField)
    (proof : BitSumcheckProof) {c : BitSumcheck.Challenges}
    (hclaim : form.claim? layout.pallas.words = some pallas)
    (hpoint : c.point.length = layout.grid.logBits) :
    Sized layout pallas (BitSumcheck.terminal r words proof c) where
  rounds := by
    show (BitSumcheck.roundWeights c.point).length ≤ _
    rw [length_roundWeights, hpoint]
    omega
  weights := le_of_eq (size_weights_of_claim? hclaim)

/-- **The product tree fits the layout of a key, for an accepted BitZ reduction** whose claims
of the stages before have no more weights than the layout has pads for (`Sized`). -/
theorem Fits.of_bitzReductionWithin {O : blake3.Tables} {key : Key} {attempts : ℕ}
    {pallas : Pallas.Claim} {terminal : BitSumcheck.Terminal} {proof : Proof}
    {circuit : Transcript} {layout : BitzLayout} {reduction : Reduction} (p : Powers)
    (hlayout : key.bitz? = some layout)
    (h : (key.bitzReductionWithin attempts pallas terminal proof circuit).runTables O
      = some (.ok reduction))
    (hsized : Sized layout pallas terminal) :
    Fits p layout (Inputs.of layout.grid pallas terminal proof.bits)
      reduction.exchange.messages := by
  obtain ⟨hvalid, hfits, hactive, hcolumnBits⟩ := layout_of_bitz? hlayout
  obtain ⟨hread, hleaves⟩ := Key.of_bitzReductionWithin hlayout h
  simp only [Grid.valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  simp only [BitzLayout.fits, Bool.and_eq_true, decide_eq_true_eq] at hfits
  obtain ⟨hrows, hbits⟩ := hvalid
  obtain ⟨hcolumns, hend⟩ := hfits
  have hlog : layout.grid.logRows + layout.grid.logColumns = layout.grid.logWords + 7 := by
    unfold Grid.logWords Grid.logBits
    omega
  have hfold : layout.foldBits ≤ layout.grid.rows := by
    have hsplit : 2 ^ layout.grid.logRows = 2 ^ (layout.grid.logRows - 7) * 2 ^ 7 := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hrows]
    have hlt := Nat.lt_two_pow_self (n := layout.grid.logRows - 7)
    unfold BitzLayout.foldBits Grid.rows
    omega
  have hgrid : layout.endWord * 128 ≤ layout.grid.rows * layout.grid.columns := by
    unfold Grid.rows Grid.columns
    rw [← Nat.pow_add, hlog, Nat.pow_add]
    exact Nat.mul_le_mul_right _ hend
  have hfoldBits : layout.foldBits ≤ 128 := by
    unfold Grid.logBits at hbits
    unfold BitzLayout.foldBits
    omega
  refine Fits.of_read hread hactive hfold (by omega) (hleaves (· * ·) p) hgrid
    (pads_of_padLeaves hread.folds_length hfoldBits
      (padLeaves_of_lengths p (le_of_eq hread.folds_length) hfoldBits (by omega)
        (le_of_eq hread.primes_length) ?_ ?_ ?_))
  · simp [Inputs.of]
  · simpa [Inputs.of] using hsized.rounds
  · simpa [Inputs.of] using hsized.weights

/-- **The soundness of the product tree, for an accepted BitZ reduction.** Fix the committed
message: its bits, and the words of its masks of the product tree. Suppose that the BitZ
reduction accepts, with the layout of the key, on claims of the stages before with no more
weights than the layout has pads for (`Sized`). If the claim that the reduction leaves holds of
the committed message, then *either* the products of the leaves that the reduction computes for
the message are what the verifier takes them to be, *or* a challenge of the product tree is in
its set. -/
theorem products_of_bitzReductionWithin {O : blake3.Tables} {key : Key} {attempts : ℕ}
    {pallas : Pallas.Claim} {terminal : BitSumcheck.Terminal} {proof : Proof}
    {circuit : Transcript} {layout : BitzLayout} {reduction : Reduction}
    (hlayout : key.bitz? = some layout)
    (h : (key.bitzReductionWithin attempts pallas terminal proof circuit).runTables O
      = some (.ok reduction))
    (bit : ℕ → Bool) (masks : ℕ → F128) (hsized : Sized layout pallas terminal)
    (hclaim : Holds reduction.claim layout.grid.rows (layout.endWord * 128) bit masks) :
    Products (Powers.new (· * ·)) layout (Inputs.of layout.grid pallas terminal proof.bits)
        reduction.exchange.messages bit
      ∨ Hit (forestSets (Powers.new (· * ·)) layout reduction.exchange.messages masks
        (leafTable (Powers.new (· * ·)) layout
          (Inputs.of layout.grid pallas terminal proof.bits) reduction.exchange.messages
          bit)) := by
  rw [claim_of_bitzReductionWithin hlayout h] at hclaim
  exact products_sound bit masks (shape_of_bitzReductionWithin hlayout h)
    (Fits.of_bitzReductionWithin _ hlayout h hsized) hclaim

/-! ## The claim as a sum over the grid -/

/-- **A claim holds of the committed message if its sum over the whole grid is its target**,
for a message whose bits after the pads are clear. The sum is over `total` bits, each as a
field element with the weight that the claim gives it. This is the form in which the sixth
stage leaves the claim of the reduction. -/
theorem holds_of_sum {claim : SumClaim} {rows bits total : ℕ} {bit : ℕ → Bool}
    {value masks : ℕ → F128} (hle : bits ≤ total)
    (hvalue : ∀ address < bits, value address = if bit address then 1 else 0)
    (hclear : ∀ address, bits ≤ address → address < total → value address = 0)
    (h : ∑ address ∈ Finset.range total, weight claim rows address * value address
        + ∑ word ∈ Finset.range claim.maskWeights.size, claim.maskWeights.getD word 0 * masks word
      = claim.target) :
    Holds claim rows bits bit masks := by
  have hsum : ∑ address ∈ Finset.range total, weight claim rows address * value address
      = ∑ address ∈ Finset.range bits, if bit address then weight claim rows address else 0 := by
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr hle) (fun address htotal hbits => by
      rw [hclear address (by simpa using hbits) (Finset.mem_range.mp htotal), mul_zero])]
    refine Finset.sum_congr rfl fun address haddress => ?_
    rw [hvalue address (Finset.mem_range.mp haddress)]
    split <;> simp
  rw [Holds, ← hsum]
  exact h

/-- **The soundness of the product tree, for an accepted BitZ reduction, from the sum over the
grid.** It is `products_of_bitzReductionWithin` with the claim of the reduction as a sum over
every bit of the witness grid, for a message whose bits after the pads are clear. -/
theorem products_of_gridSum {O : blake3.Tables} {key : Key} {attempts : ℕ}
    {pallas : Pallas.Claim} {terminal : BitSumcheck.Terminal} {proof : Proof}
    {circuit : Transcript} {layout : BitzLayout} {reduction : Reduction}
    (hlayout : key.bitz? = some layout)
    (h : (key.bitzReductionWithin attempts pallas terminal proof circuit).runTables O
      = some (.ok reduction))
    (bit : ℕ → Bool) (value masks : ℕ → F128) (hsized : Sized layout pallas terminal)
    (hvalue : ∀ address < layout.endWord * 128, value address = if bit address then 1 else 0)
    (hclear : ∀ address, layout.endWord * 128 ≤ address →
      address < 2 ^ layout.grid.logBits → value address = 0)
    (hsum : ∑ address ∈ Finset.range (2 ^ layout.grid.logBits),
          weight reduction.claim layout.grid.rows address * value address
        + ∑ word ∈ Finset.range reduction.claim.maskWeights.size,
          reduction.claim.maskWeights.getD word 0 * masks word
      = reduction.claim.target) :
    Products (Powers.new (· * ·)) layout (Inputs.of layout.grid pallas terminal proof.bits)
        reduction.exchange.messages bit
      ∨ Hit (forestSets (Powers.new (· * ·)) layout reduction.exchange.messages masks
        (leafTable (Powers.new (· * ·)) layout
          (Inputs.of layout.grid pallas terminal proof.bits) reduction.exchange.messages
          bit)) := by
  have hgrid := (Fits.of_bitzReductionWithin (Powers.new (· * ·)) hlayout h hsized).grid
  have hle : layout.endWord * 128 ≤ 2 ^ layout.grid.logBits := by
    rw [Grid.logBits, Nat.pow_add]
    exact hgrid
  exact products_of_bitzReductionWithin hlayout h bit masks hsized
    (holds_of_sum hle hvalue hclear hsum)

end PQZcash.Hinoki.Bitz.ProductTree
