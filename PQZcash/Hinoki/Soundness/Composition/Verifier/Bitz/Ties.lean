module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Ways

@[expose] public section

/-!
# The ties of the product tree's challenges

`Bitz.ProductTree.products_of_gridSum` says that the products of the leaves are what the
verifier takes them to be, or a challenge of the product tree is in its set. This file ties
that second case to the log of a run: the log is bad in the class of that challenge.

* `Traced` is an accepted exchange as the ties take it: the transcript at the start of the
  product tree, the root point, the layers and the last block as bytes, with each block
  sampled behind its proof of work in a run of a computation `G`, and a reading that gives the
  same `Reading` wherever one of those blocks is first touched. `traced_of_exchange` gives it
  for an accepted `Bitz.exchange`.
* `Traced.root_bad`, `Traced.round_bad`, `Traced.tau_bad`, `Traced.join_bad` and
  `Traced.batch_bad`: a challenge of each kind in its set makes the log bad in its class.
* `Traced.tree_bad`: if a challenge of the product tree is in its set
  (`Bitz.ProductTree.Hit` of `forestSets`), the log is bad in one of the classes of
  `treeWays`, *or* a work in the log was asked before its digest, *or* two digests in the log
  agree in their first 32 bytes.

Proved: the ties, for any computation `G` whose run has the queries of the exchange. Not proved
here: that a reading gives the committed message, which is the hypothesis `Traced.reading`.
`bitzReads` proves it for the reading `bitzReading`, or an event of two queries happened
(`PQZcash/Hinoki/Soundness/Composition/Verifier/Bitz/Reads.lean`).
-/

namespace PQZcash.Hinoki.Composition.BitzTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Bitz.ProductTree

variable {α : Type} {G : Blake3Comp α} {O : blake3.Tables} {compact : Bool}
  {layout : BitzLayout} {reading : blake3.Log → Transcript → Reading} {r : Reading}
  {m : Bitz.Messages} {t₀ : Transcript} {pointNonce : List UInt8} {point : List (List UInt8)}
  {raws : List RawLayer} {batchNonce : List UInt8} {batch : List (List UInt8)}

/-- The three ways for a tie to end: the log is bad in the class, a work in it was asked before
its digest came out, or two digests in it agree in their first 32 bytes. -/
def BadOr (w : Way) (log : blake3.Log) : Prop :=
  w.Bad log ∨ WorkGuess log ∨ log.HasProjCollision .transcript Transcript.half

/-- **An accepted exchange, as the ties take it**, in a run of `G` against `O`: the transcript
`t₀` at the start of the product tree, and the root point, the layers and the last block as
bytes. -/
structure Traced (G : Blake3Comp α) (O : blake3.Tables) (compact : Bool) (layout : BitzLayout)
    (reading : blake3.Log → Transcript → Reading) (r : Reading) (m : Bitz.Messages)
    (t₀ : Transcript) (pointNonce : List UInt8) (point : List (List UInt8))
    (raws : List RawLayer) (batchNonce : List UInt8) (batch : List (List UInt8)) : Prop where
  /-- The transcript at the start of the product tree is valid. -/
  valid : t₀.Valid
  /-- It is not the transcript of the proofs of work. -/
  context : t₀.context ≠ .openingWork
  /-- It is in the context of the fp64 reduction. -/
  apart : t₀.context = .fp64Reduction
  /-- Its history holds the messages before the product tree. -/
  first : firstOf compact layout t₀.history = { m with point := [], layers := [], batch := [] }
  /-- After the header, its history has absorbed the messages before the product tree: the
  folds, the quotient of the bridge, the three primes and the five quotients. -/
  start : (absorbedOf (t₀.history.drop (headerLength compact))).length = layout.folds + 9
  /-- The root point is what the bytes of its samples spell. -/
  point_eq : m.point = point.map Bitz.fieldOfBytes
  /-- The root point has a coordinate for each coordinate of a lane. -/
  point_length : point.length = layout.grid.logColumns + 2
  /-- The layers are what the bytes spell. -/
  layers_eq : m.layers = raws.map RawLayer.layer
  /-- The layers have the numbers of rounds that the grid gives. -/
  counts : raws.map (·.rounds.length) = Bitz.layerRounds layout.grid
  /-- The last block is what the bytes of its samples spell. -/
  batch_eq : m.batch = batch.map Bitz.fieldOfBytes
  /-- The last block has four challenges for each layer. -/
  batch_length : batch.length = 4 * (layout.grid.logRows + 1)
  /-- Each block of the product tree was sampled behind its proof of work in the run. -/
  items : ItemsRan O (G.queries O) t₀
    (.challenge pointNonce point :: (raws.flatMap RawLayer.items ++ [.challenge batchNonce batch]))
  /-- The reading gives `r` wherever a block that the run sampled after the start of the
  product tree is first touched. -/
  reading : ∀ (a : List Item) (k : UInt64) (count : ℕ),
    Sampled O (G.queries O) (after t₀ a) k count → ∀ later e before,
      G.logFrom O [] = later ++ e :: before →
      TouchesWork (arity (3 * count)) count before (after t₀ a, k) e.1 →
      reading before (afterWork (after t₀ a) k) = r

namespace Traced

variable (h : Traced G O compact layout reading r m t₀ pointNonce point raws batchNonce batch)
include h

/-- **From a block of the items to a bad log.** If the items split at a block, and the block
has a coordinate in the set of its state for the log before it is touched, the log is bad in
the class of the block. -/
theorem bad_of_split {sets : blake3.Log → Transcript → List F128 → Set F128} {n : ℕ}
    {a b : List Item} {nonce : List UInt8} {answers : List (List UInt8)}
    (hsplit : Item.challenge pointNonce point
        :: (raws.flatMap RawLayer.items ++ [.challenge batchNonce batch])
      = a ++ .challenge nonce answers :: b)
    (hanswers : answers ≠ [])
    (hhit : ∀ k : UInt64, ∀ before,
      reading before (afterWork (after t₀ a) k) = r →
      Hits (sets before (afterWork (after t₀ a) k)) (answers.map Bitz.fieldOfBytes)) :
    BadOr (blockWay sets answers.length n) (G.logFrom O []) := by
  have hitems := h.items
  rw [hsplit] at hitems
  obtain ⟨k, -, hsampled, hbytes⟩ := hitems.sampled_of_append
  have hvalid := valid_after h.valid ((itemsRan_append t₀ a _).mp hitems).1
  refine blockWay_bad G O hvalid h.context h.apart (List.length_pos_iff.mpr hanswers) hsampled
    fun later e before hlog htouch => ?_
  rw [blockOf_eq_map, ← hbytes]
  exact hhit k before (h.reading a k answers.length hsampled later e before hlog htouch)

/-- **A coordinate of the root point in its set makes the log bad** in the class of the root
point. -/
theorem root_bad {k₀ : ℕ} (hk₀ : k₀ < m.point.length)
    (hmem : m.point.getD k₀ 0 ∈ pointBad (rootTable layout m (leavesOf layout m r))
      (layout.grid.logColumns + 2) (m.point.take k₀)) :
    BadOr (rootWay compact layout reading) (G.logFrom O []) := by
  have hpoint : point ≠ [] := by
    intro hnil
    have := h.point_length
    rw [hnil] at this
    exact absurd this (by simp)
  have hbad := h.bad_of_split (sets := rootTargets compact layout reading) (n := 2)
    (a := []) (List.nil_append _).symm hpoint fun k before hreading => by
      rw [← h.point_eq]
      refine hits_of_getD _ m.point k₀ hk₀ ?_
      have hhistory : (afterWork (after t₀ []) k).history.dropLast = t₀.history := by
        rw [after_nil]
        exact List.dropLast_concat
      rw [rootTargets, hhistory, hreading, h.first, leavesOf_first, rootTable_first]
      exact hmem
  rw [h.point_length] at hbad
  exact hbad

/-- The layers of the messages split where the layers as bytes split. -/
theorem split_layers {before : List Bitz.Layer} {layer : Bitz.Layer} {after : List Bitz.Layer}
    (hsplit : m.layers = before ++ layer :: after) :
    ∃ lb raw la, raws = lb ++ raw :: la ∧ lb.map RawLayer.layer = before ∧ raw.layer = layer
      ∧ la.map RawLayer.layer = after := by
  rw [h.layers_eq] at hsplit
  obtain ⟨lb, rest, hraws, hlb, hrest⟩ := List.map_eq_append_iff.mp hsplit
  obtain ⟨raw, la, rfl, hraw, hla⟩ := List.map_eq_cons_iff.mp hrest
  exact ⟨lb, raw, la, hraws, hlb, hraw, hla⟩

/-- Where the layers split, the layers before have the numbers of rounds that the grid gives
them, the layer has its number, and there are as many layers after as the grid has left. -/
theorem shape_of_split {lb : List RawLayer} {raw : RawLayer} {la : List RawLayer}
    (hraws : raws = lb ++ raw :: la) :
    lb.map (·.rounds.length) = (Bitz.layerRounds layout.grid).take lb.length
      ∧ (Bitz.layerRounds layout.grid)[lb.length]? = some raw.rounds.length
      ∧ la.length = layout.grid.logRows - lb.length := by
  have hcounts := h.counts
  rw [hraws, List.map_append, List.map_cons] at hcounts
  have hlength : (Bitz.layerRounds layout.grid).length = layout.grid.logRows + 1 := by
    simp [Bitz.layerRounds]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hcounts, List.take_left' (List.length_map _)]
  · rw [← hcounts, List.getElem?_append_right (by simp)]
    simp
  · have := congrArg List.length hcounts
    rw [hlength] at this
    simp at this
    omega

/-- The class of a round of a layer is one of the classes of the product tree. -/
theorem roundWay_mem {lb : List RawLayer} {raw : RawLayer} {la : List RawLayer}
    (hraws : raws = lb ++ raw :: la) {round : ℕ} (hround : round < raw.rounds.length) :
    roundWay compact layout reading lb.length round ∈ treeWays compact layout reading := by
  refine List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨(raw.rounds.length, lb.length), ?_, ?_⟩))
  · exact List.mem_zipIdx_iff_getElem?.mpr (h.shape_of_split hraws).2.1
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨round, List.mem_range.mpr hround, rfl⟩)

/-- The classes of the end of a layer are classes of the product tree. -/
theorem endWays_mem {lb : List RawLayer} {raw : RawLayer} {la : List RawLayer}
    (hraws : raws = lb ++ raw :: la) :
    tauWay layout reading lb.length ∈ treeWays compact layout reading
      ∧ joinWay compact layout reading lb.length ∈ treeWays compact layout reading := by
  have hmem : ∀ w ∈ [tauWay layout reading lb.length, joinWay compact layout reading lb.length],
      w ∈ treeWays compact layout reading := fun w hw =>
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨(raw.rounds.length, lb.length),
        List.mem_zipIdx_iff_getElem?.mpr (h.shape_of_split hraws).2.1,
        List.mem_append_right _ hw⟩))
  exact ⟨hmem _ List.mem_cons_self, hmem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- **The challenge of a round in its set makes the log bad** in the class of that round. -/
theorem round_bad {before : List Bitz.Layer} {layer : Bitz.Layer} {after : List Bitz.Layer}
    {rb : List Bitz.Round} {round : Bitz.Round} {ra : List Bitz.Round}
    (hlayers : m.layers = before ++ layer :: after) (hrounds : layer.rounds = rb ++ round :: ra)
    (hmem : round.challenge ∈ roundSetAt (clip (maskWords layout.grid) r.masks)
      (rb.foldl roundStep (roundStart (leavesOf layout m r)
        (before.foldl layerStep (treeStart layout m m.point)) after.length))
      round.endpoint round.high) :
    ∃ w ∈ treeWays compact layout reading, BadOr w (G.logFrom O []) := by
  obtain ⟨lb, raw, la, hraws, rfl, rfl, rfl⟩ := h.split_layers hlayers
  have hrr : raw.rounds.map RawRound.round = rb ++ round :: ra := hrounds
  obtain ⟨rrb, rest, hraw, rfl, hrest⟩ := List.map_eq_append_iff.mp hrr
  obtain ⟨rr, rra, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hrest
  obtain ⟨hshape, -, hafter⟩ := h.shape_of_split hraws
  refine ⟨_, h.roundWay_mem hraws (round := rrb.length) (by rw [hraw]; simp), ?_⟩
  have hsplit : Item.challenge pointNonce point
        :: (raws.flatMap RawLayer.items ++ [.challenge batchNonce batch])
      = (.challenge pointNonce point :: (lb.flatMap RawLayer.items
          ++ (rrb.flatMap RawRound.items ++ [.message rr.endpoint, .message rr.high])))
        ++ .challenge rr.nonce [rr.challenge]
          :: (rra.flatMap RawRound.items ++ raw.ending
            ++ (la.flatMap RawLayer.items ++ [.challenge batchNonce batch])) := by
    rw [hraws]
    simp [RawLayer.items, hraw, RawRound.items, List.flatMap_append]
  refine h.bad_of_split (sets := roundTargets compact layout reading lb.length rrb.length)
    (n := 2) hsplit (by simp) fun k before hreading => ?_
  refine Or.inl ⟨⟨t₀.history, pointNonce, point, lb, rrb,
    [.absorbed rr.endpoint, .absorbed rr.high], encodeU64 k.toNat⟩,
    ⟨⟨⟨h.point_length, hshape, rfl, rfl⟩, h.start⟩, ?_⟩, ?_⟩
  · simp [TreeData.history, afterWork, after, Transcript.absorb, List.flatMap_append,
      flatMap_entries_layers, flatMap_entries_rounds, Item.entries]
  · rw [hreading]
    simp only [TreeData.leaves, TreeData.state, TreeData.first, TreeData.fields, TreeData.done,
      TreeData.payload]
    rw [h.first, leavesOf_first, ← h.point_eq, treeStart_first, ← hafter]
    rw [List.length_map] at hmem
    exact hmem

/-- **A sacrifice challenge in its set makes the log bad** in the class of that challenge. -/
theorem tau_bad {before : List Bitz.Layer} {layer : Bitz.Layer} {after : List Bitz.Layer}
    (hlayers : m.layers = before ++ layer :: after)
    (hmem : layer.tau ∈ tauSetAt (clip (maskWords layout.grid) r.masks)
      (before.foldl layerStep (treeStart layout m m.point))) :
    ∃ w ∈ treeWays compact layout reading, BadOr w (G.logFrom O []) := by
  obtain ⟨lb, raw, la, hraws, rfl, rfl, rfl⟩ := h.split_layers hlayers
  refine ⟨_, (h.endWays_mem hraws).1, ?_⟩
  have hsplit : Item.challenge pointNonce point
        :: (raws.flatMap RawLayer.items ++ [.challenge batchNonce batch])
      = (.challenge pointNonce point :: (lb.flatMap RawLayer.items
          ++ (raw.rounds.flatMap RawRound.items ++ [.message raw.left, .message raw.right])))
        ++ .challenge raw.tauNonce [raw.tau]
          :: ([.message raw.first, .message raw.second, .challenge raw.joinNonce [raw.join]]
            ++ (la.flatMap RawLayer.items ++ [.challenge batchNonce batch])) := by
    rw [hraws]
    simp [RawLayer.items, RawLayer.ending, List.flatMap_append]
  refine h.bad_of_split (sets := tauTargets layout reading lb.length) (n := 2) hsplit (by simp)
    fun k before hreading => ?_
  refine Or.inl ?_
  rw [tauTargets, hreading]
  rw [tauSetAt, start_foldl_layerStep, List.length_map] at hmem
  exact hmem

/-- **A join in its set makes the log bad** in the class of that join. -/
theorem join_bad {before : List Bitz.Layer} {layer : Bitz.Layer} {after : List Bitz.Layer}
    (hlayers : m.layers = before ++ layer :: after)
    (hmem : layer.join ∈ joinSetAt (clip (maskWords layout.grid) r.masks) (leavesOf layout m r)
      (before.foldl layerStep (treeStart layout m m.point)) after.length
      (layer.rounds.map (·.challenge)) layer.left layer.right) :
    ∃ w ∈ treeWays compact layout reading, BadOr w (G.logFrom O []) := by
  obtain ⟨lb, raw, la, hraws, rfl, rfl, rfl⟩ := h.split_layers hlayers
  obtain ⟨hshape, hcount, hafter⟩ := h.shape_of_split hraws
  refine ⟨_, (h.endWays_mem hraws).2, ?_⟩
  have hsplit : Item.challenge pointNonce point
        :: (raws.flatMap RawLayer.items ++ [.challenge batchNonce batch])
      = (.challenge pointNonce point :: (lb.flatMap RawLayer.items
          ++ (raw.rounds.flatMap RawRound.items ++ [.message raw.left, .message raw.right,
            .challenge raw.tauNonce [raw.tau], .message raw.first, .message raw.second])))
        ++ .challenge raw.joinNonce [raw.join]
          :: (la.flatMap RawLayer.items ++ [.challenge batchNonce batch]) := by
    rw [hraws]
    simp [RawLayer.items, RawLayer.ending, List.flatMap_append]
  refine h.bad_of_split (sets := joinTargets compact layout reading lb.length) (n := 2) hsplit
    (by simp) fun k before hreading => ?_
  refine Or.inl ⟨⟨t₀.history, pointNonce, point, lb, raw.rounds,
    [.absorbed raw.left, .absorbed raw.right, .absorbed raw.tauNonce, .sampled raw.tau,
      .absorbed raw.first, .absorbed raw.second], encodeU64 k.toNat⟩,
    ⟨⟨⟨h.point_length, hshape, ?_, rfl⟩, h.start⟩, ?_⟩, ?_⟩
  · rw [List.getD_eq_getElem?_getD, hcount]
    rfl
  · simp [TreeData.history, afterWork, after, Transcript.absorb, List.flatMap_append,
      flatMap_entries_layers, flatMap_entries_rounds, Item.entries]
  · rw [hreading]
    simp only [TreeData.leaves, TreeData.state, TreeData.first, TreeData.fields, TreeData.done,
      TreeData.payload]
    rw [h.first, leavesOf_first, ← h.point_eq, treeStart_first, ← hafter]
    rw [List.length_map] at hmem
    exact hmem

/-- **A coordinate of the last block in its set makes the log bad** in the class of the last
block. -/
theorem batch_bad {k₀ : ℕ} (hk₀ : k₀ < m.batch.length)
    (hmem : m.batch.getD k₀ 0
      ∈ batchBad (batchGap layout m r.masks (leavesOf layout m r) m.point m.layers)
        (batchValues layout m r.masks m.point m.layers) (m.batch.take k₀)) :
    BadOr (batchWay compact layout reading) (G.logFrom O []) := by
  have hbatch : batch ≠ [] := by
    intro hnil
    have := h.batch_length
    rw [hnil] at this
    simp at this
  have hsplit : Item.challenge pointNonce point
        :: (raws.flatMap RawLayer.items ++ [.challenge batchNonce batch])
      = (.challenge pointNonce point :: raws.flatMap RawLayer.items)
        ++ .challenge batchNonce batch :: [] := by simp
  have hbad := h.bad_of_split (sets := batchTargets compact layout reading) (n := 2) hsplit
    hbatch fun k before hreading => by
      rw [← h.batch_eq]
      refine hits_of_getD _ m.batch k₀ hk₀ ⟨⟨t₀.history, pointNonce, point, raws, [], [],
        encodeU64 k.toNat⟩, ⟨⟨⟨h.point_length, h.counts, rfl, rfl⟩, h.start⟩, ?_⟩, ?_⟩
      · simp [TreeData.history, afterWork, after, Transcript.absorb, flatMap_entries_layers,
          Item.entries]
      · rw [hreading]
        simp only [TreeData.leaves, TreeData.first, TreeData.fields, TreeData.done]
        rw [h.first, leavesOf_first, ← h.point_eq, ← h.layers_eq, batchGap_first,
          batchValues_first]
        exact hmem
  rw [h.batch_length] at hbad
  exact hbad

/-- **A challenge of the product tree in its set makes the log bad.** If a challenge of the
product tree is in its set, for the masks and the table of leaves of the reading, then the log
of the run is bad in one of the classes of the product tree, *or* a work in it was asked before
its digest came out, *or* two digests in it agree in their first 32 bytes. -/
theorem tree_bad (hshape : Shape layout.grid m)
    (hhit : Hit (forestSets (Bitz.Powers.new (· * ·)) layout m r.masks (leavesOf layout m r))) :
    ∃ w ∈ treeWays compact layout reading, BadOr w (G.logFrom O []) := by
  rcases position_of_hit r.masks (leavesOf layout m r) hshape hhit with
    ⟨k, hk, hmem⟩ | ⟨before, layer, after, rb, round, ra, hlayers, hrounds, hmem⟩
      | ⟨before, layer, after, hlayers, hmem⟩ | ⟨before, layer, after, hlayers, hmem⟩
      | ⟨k, hk, hmem⟩
  · exact ⟨_, List.mem_append_left _ List.mem_cons_self, h.root_bad hk hmem⟩
  · exact h.round_bad hlayers hrounds hmem
  · exact h.tau_bad hlayers hmem
  · exact h.join_bad hlayers hmem
  · exact ⟨_, List.mem_append_right _ List.mem_cons_self, h.batch_bad hk hmem⟩

end Traced

/-- **An accepted exchange is traced.** Suppose that `Bitz.exchange` runs, with its queries
among those of `G`, from a valid transcript that holds the header, in the context of the fp64
reduction, which is not that of the proofs of work, for a grid that key generation takes.
Suppose that the reading gives `r`
wherever a block that the run sampled from a later state of that transcript is first touched.
Then the exchange is traced, from the transcript at the start of its product tree. -/
theorem traced_of_exchange {attempts : ℕ} {fits : List ℕ → Bool} {e last : Bitz.Exchange}
    (hvalid : layout.grid.valid = true) (hstart : e.transcript.Valid)
    (hcontext : e.transcript.context ≠ .openingWork)
    (hapart : e.transcript.context = .fp64Reduction)
    (hheader : e.transcript.history.length = headerLength compact)
    (hruns : Runs (Bitz.exchange attempts layout fits) O (G.queries O) e m last)
    (hreading : ∀ (t : Transcript) (k : UInt64) (count : ℕ),
      t.context = e.transcript.context → e.transcript.history <+: t.history →
      Sampled O (G.queries O) t k count → ∀ later x before,
        G.logFrom O [] = later ++ x :: before →
        TouchesWork (arity (3 * count)) count before (t, k) x.1 →
        reading before (afterWork t k) = r) :
    ∃ t₀ pointNonce point raws batchNonce batch,
      Traced G O compact layout reading r m t₀ pointNonce point raws batchNonce batch := by
  obtain ⟨more, pointNonce, point, raws, batchNonce, batch, hmore, hshort, hpoint, hpointLength,
    hlayers, hcounts, hbatch, hbatchLength, hitems⟩ := ran_exchange hruns
  have hread := Bitz.of_exchange hruns.1
  have hrows : layout.grid.logRows ≤ 25 := by
    unfold Grid.valid at hvalid
    rw [Bool.and_eq_true] at hvalid
    have h2 : layout.grid.logRows + layout.grid.logColumns ≤ 25 := of_decide_eq_true hvalid.2
    omega
  have hwidth : max 8 (divCeil layout.foldBits 8) < 2 ^ 64 := by
    unfold divCeil BitzLayout.foldBits
    omega
  refine ⟨⟨e.transcript.context, e.transcript.history ++ more⟩, pointNonce, point, raws,
    batchNonce, batch, ?_, hcontext, hapart,
    firstOf_append hheader hmore hread.folds_length hread.primes_length, ?_, hpoint,
    hpointLength, hlayers, hcounts, hbatch, hbatchLength, hitems, ?_⟩
  · intro entry hentry
    rcases List.mem_append.mp hentry with hentry | hentry
    · exact hstart entry hentry
    · exact lt_of_le_of_lt (hshort entry hentry) hwidth
  · have hlength := congrArg List.length hmore
    rw [List.length_map] at hlength
    change (absorbedOf ((e.transcript.history ++ more).drop (headerLength compact))).length = _
    rw [← hheader, List.drop_left, hlength]
    simp [hread.folds_length, hread.primes_length, hread.quotients_length]
  · intro a k count hsampled later x before hlog htouch
    exact hreading (after ⟨e.transcript.context, e.transcript.history ++ more⟩ a) k count rfl
      ⟨more ++ a.flatMap Item.entries, by simp [after]⟩ hsampled later x before hlog htouch

end PQZcash.Hinoki.Composition.BitzTie
