module

public import PQZcash.Hinoki.Soundness.Bridge.Layout
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Ties

@[expose] public section

/-!
# The fifth stage of a key, as the ties take it

The ties of `PQZcash/Hinoki/Soundness/Composition/Verifier/Bitz/Ties.lean` are about a run of
`Bitz.exchange`. This file gives that run for the BitZ reduction of a key (`Key.bitzReduction`),
and states the tie of the product tree for it.

* `startOf key layout proof context` is the exchange that the reduction starts in: its
  transcript has absorbed the header, with the context that the circuit transcript sampled. It
  is valid, it is not the transcript of the proofs of work, and its history is the header
  (`valid_startOf`, `length_history_startOf`).
* `runs_of_bitzReduction`: an accepted reduction of a key ran `Bitz.exchange` from `startOf`,
  with the queries of the reduction, and left the messages of the exchange.
* `ReadsAt G O reading start r`: the reading gives `r` wherever a block that the run sampled
  from a later state of the transcript `start` is first touched. This is the hypothesis about
  the reading that the ties take.
* `tree_bad_of_bitzReduction`: for an accepted reduction of a key whose queries are queries of
  `G`, a challenge of the product tree in its set makes the log of `G` bad in a class of
  `treeWays`, *or* a work was asked before its digest, *or* two digests agree in 32 bytes.

Proved: the statements above, for a key with a layout. Not proved here: `ReadsAt` for a reading of
the log. `bitzReads` proves it for the reading `bitzReading`, or an event of two queries happened
(`PQZcash/Hinoki/Soundness/Composition/Verifier/Bitz/Reads.lean`).
-/

namespace PQZcash.Hinoki.Composition.BitzTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Bitz.ProductTree
open PQZcash.Hinoki.Step (asked)

variable {O : blake3.Tables}

/-- **The exchange that the BitZ reduction of a key starts in**, for the context that the
circuit transcript sampled: the reduction's transcript has absorbed its header, and the stream
is the proof's. -/
def startOf (key : Key) (layout : BitzLayout) (proof : Proof) (context : Vector UInt8 32) :
    Bitz.Exchange where
  transcript := (Transcript.new .fp64Reduction).absorbAll
    (Bitz.header context proof layout.grid key.frame key.relation.compactWork)
  bytes := proof.reduction
  compactWork := key.relation.compactWork

/-- The history at the start is the header. -/
theorem length_history_startOf (key : Key) (layout : BitzLayout) (proof : Proof)
    (context : Vector UInt8 32) :
    (startOf key layout proof context).transcript.history.length
      = headerLength key.relation.compactWork := by
  change (([] : List Transcript.Entry) ++ (Bitz.header context proof layout.grid key.frame
    key.relation.compactWork).map Transcript.Entry.absorbed).length = _
  rw [List.nil_append, List.length_map, length_header]

/-- A message of the header has at most 32 bytes. -/
theorem length_le_of_mem_header {context : Vector UInt8 32} {proof : Proof} {grid : Grid}
    {frame : Vector UInt8 6} {compact : Bool} {message : List UInt8}
    (h : message ∈ Bitz.header context proof grid frame compact) : message.length ≤ 32 := by
  have hlengths : ∀ l ∈ (Bitz.header context proof grid frame compact).map List.length,
      l ≤ 32 := by
    cases compact <;> simp [Bitz.header] <;> decide +kernel
  exact hlengths _ (List.mem_map_of_mem h)

/-- The transcript at the start is valid. -/
theorem valid_startOf (key : Key) (layout : BitzLayout) (proof : Proof)
    (context : Vector UInt8 32) : (startOf key layout proof context).transcript.Valid := by
  intro e he
  change e ∈ ([] : List Transcript.Entry) ++ (Bitz.header context proof layout.grid key.frame
    key.relation.compactWork).map Transcript.Entry.absorbed at he
  rw [List.nil_append] at he
  obtain ⟨message, hmessage, rfl⟩ := List.mem_map.mp he
  exact lt_of_le_of_lt (length_le_of_mem_header hmessage) (by norm_num)

/-- **An accepted reduction of a key ran the exchange from its start.** The exchange accepted
from `startOf`, with the context that the reduction leaves, its queries are queries of the
reduction, and it left the messages of the reduction. -/
theorem runs_of_bitzReduction {key : Key} {layout : BitzLayout} {pallas : Pallas.Claim}
    {terminal : BitSumcheck.Terminal} {proof : Proof} {circuit : Transcript}
    {reduction : Bitz.Reduction} (hlayout : key.bitz? = some layout)
    (h : (key.bitzReduction pallas terminal proof circuit).runTables O
      = some (.ok reduction)) :
    ∃ last : Bitz.Exchange,
      Runs (Bitz.exchange Bitz.primeAttempts layout
          (Bitz.fits layout (Bitz.Inputs.of layout.grid pallas terminal proof.bits)))
        O ((key.bitzReduction pallas terminal proof circuit).queries O)
        (startOf key layout proof reduction.exchange.context) reduction.exchange.messages
        last := by
  have hqueries : (key.bitzReduction pallas terminal proof circuit).queries O
      = (⟨.transcript, circuit.sampleQuery 32⟩ : blake3.Query)
        :: asked (Bitz.exchange Bitz.primeAttempts layout
          (Bitz.fits layout (Bitz.Inputs.of layout.grid pallas terminal proof.bits))) O
          (startOf key layout proof ((circuit.sample 32).runTables O).1) := by
    unfold Key.bitzReduction Key.bitzReductionWithin Key.bitzReductionUsing
    rw [hlayout]
    dsimp only
    rw [queries_bind, queries_pure, List.append_nil]
    unfold Bitz.runExchange
    rw [queries_bind]
    generalize (circuit.sample 32).runTables O = first
    obtain ⟨context, sampled⟩ := first
    dsimp only
    rw [queries_bind, queries_pure, List.append_nil]
    rfl
  rw [Key.bitzReduction, Key.runTables_bitzReductionWithin O hlayout,
    Bitz.runTables_runExchange] at h
  rw [hqueries]
  generalize (circuit.sample 32).runTables O = first at h ⊢
  obtain ⟨context, sampled⟩ := first
  dsimp only at h ⊢
  split at h
  · rename_i messages last hresult
    simp only [Except.map, Option.some.injEq, Except.ok.injEq] at h
    rw [← h]
    exact ⟨last, hresult, fun x hx => List.mem_cons_of_mem _ hx⟩
  · exact absurd h (by simp [Except.map])

/-- **The reading gives `r` wherever a block of the stage is first touched.** For every block
of challenges that the run of `G` sampled behind its proof of work from a later state of the
transcript `start`, at the log before the first query that touches the block, the reading of
that log and of the state that the block is sampled from is `r`. -/
def ReadsAt {α : Type} (G : Blake3Comp α) (O : blake3.Tables)
    (reading : blake3.Log → Transcript → Reading) (start : Transcript) (r : Reading) : Prop :=
  ∀ (t : Transcript) (k : UInt64) (count : ℕ), t.context = start.context →
    start.history <+: t.history → Sampled O (G.queries O) t k count →
    ∀ later x before, G.logFrom O [] = later ++ x :: before →
      TouchesWork (arity (3 * count)) count before (t, k) x.1 →
      reading before (afterWork t k) = r

/-- **A challenge of the product tree in its set makes the log bad**, for the BitZ reduction of
a key. Suppose that the reduction accepts for a key with a layout, that its queries are queries
of `G`, and that the reading gives `r` wherever a block of the stage is first touched. If a
challenge of the product tree is in its set, for the masks and the leaves of `r`, then the log
of `G` is bad in a class of `treeWays`, *or* a work in it was asked before its digest came out,
*or* two digests in it agree in their first 32 bytes. -/
theorem tree_bad_of_bitzReduction {key : Key} {layout : BitzLayout} {pallas : Pallas.Claim}
    {terminal : BitSumcheck.Terminal} {proof : Proof} {circuit : Transcript}
    {reduction : Bitz.Reduction} (hlayout : key.bitz? = some layout)
    (h : (key.bitzReduction pallas terminal proof circuit).runTables O
      = some (.ok reduction))
    {α : Type} (G : Blake3Comp α)
    (hqueries : ∀ x ∈ (key.bitzReduction pallas terminal proof circuit).queries O,
      x ∈ G.queries O)
    {reading : blake3.Log → Transcript → Reading} {r : Reading}
    (hreading : ReadsAt G O reading
      (startOf key layout proof reduction.exchange.context).transcript r)
    (hhit : Hit (forestSets (Bitz.Powers.new (· * ·)) layout reduction.exchange.messages
      r.masks (leavesOf layout reduction.exchange.messages r))) :
    ∃ w ∈ treeWays key.relation.compactWork layout reading, BadOr w (G.logFrom O []) := by
  obtain ⟨last, hruns⟩ := runs_of_bitzReduction hlayout h
  obtain ⟨t₀, pointNonce, point, raws, batchNonce, batch, htraced⟩ :=
    traced_of_exchange (Bitz.Bridge.keyLayout_of_bitz? hlayout).valid
      (valid_startOf key layout proof reduction.exchange.context)
      (show Context.fp64Reduction ≠ Context.openingWork by decide)
      rfl
      (length_history_startOf key layout proof reduction.exchange.context)
      (hruns.mono hqueries) hreading
  exact htraced.tree_bad (Shape.of_exchange hruns.1) hhit

end PQZcash.Hinoki.Composition.BitzTie
