module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Model
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.PrimesTie
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Run
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Queries

@[expose] public section

/-!
# The fifth stage, for a run

`Bitz.Join.bitSumcheckClaim_or_mem` is the lemma of the BitZ reduction for a fixed committed
message: if the claim that the reduction leaves holds of the message, then what it establishes
about the bit sumcheck holds, or a challenge of the product tree is in its set, or the three
primes are in theirs. This file has the classes of the stage for a run, and the tie of the
primes: in place of the primes in their set, the log of the run is bad in their class.

* `readingOf layout s bit masks` is what the classes of the stage take, for the stages of a run
  and a committed message: its bits, the words of its masks, and the inputs of the reduction,
  which are computed from the claims that the third and the fourth stage left.
* `bitzWays compact layout reading` lists the classes of the stage in the order of
  `Counts.bitz`: the three primes (`primesClass`), and then the classes of the product tree
  (`treeWays`). `bitzWays_stage`: each charges a query of the fifth stage its term, and any
  other query nothing (`Way.OfStage`). `bitzWays_le` is the chance of each, for a computation
  with a budget. `bitzWays_charged`: together they charge a query of the stage
  `Counts.bitzError`, which has the largest of the terms of the rounds, the joins and the last
  block and not their sum, since those are sampled at different places of the transcript.
* `primes_bad_of_bitzReduction` is the tie of the primes for a key. For an accepted reduction
  whose queries are queries of a computation `G`, and a reading that gives `readingOf` wherever
  the primes are first touched (`ReadsPrimesAt`): if each of the three primes is in the set of
  the residual of the bridge, the log of `G` is bad in `primesClass`.

## What is proved, and what is not

The statements hold for any computation `G` and any reading. That the reading gives the bits
and the masks of the committed message and the inputs of the reduction, at the log before the
primes are first touched (`ReadsPrimesAt`), is a hypothesis: the composition supplies the
reading and proves it. The tie of the product tree and the lemma of the stage for a run are
not in this file.
-/

namespace PQZcash.Hinoki.Composition.BitzTie

open CompElliptic.Fields.Pasta (PallasBaseField)
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Bitz.ProductTree

variable {M : StageModel} {prover : Adversary}

/-- **What the classes of the fifth stage take, for the stages of a run and a committed
message**: the bits of the message, the words of the masks of the product tree, and the inputs
of the reduction, from the claim of the masked Pallas reduction, the terminal of the bit
sumcheck and the announced columns. -/
def readingOf (layout : BitzLayout) (s : Stages) (bit : ℕ → Bool) (masks : ℕ → F128) :
    Reading where
  bit := bit
  masks := masks
  inputs := Bitz.Inputs.of layout.grid s.pallas.claim s.bits.terminal s.proof.bits

/-- The queries of the fifth stage of an accepted verifier are queries of the verifier. -/
theorem mem_queries_verify_of_bitz {O : blake3.Tables} {key : Key}
    {publicInputs : List (List PallasBaseField)} {bytes : List UInt8} {s : Stages}
    (hrun : s.Checked O key M prover publicInputs bytes) {x : blake3.Query}
    (hx : x ∈ (key.bitzReduction s.pallas.claim s.bits.terminal s.proof
      s.bits.transcript).queries O) :
    x ∈ (M.verify key publicInputs bytes).queries O := by
  rw [hrun.queries_verify]
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inr hx))

/-! ## The primes -/

/-- **The reading gives `r` wherever the primes of the stage are first touched.** For every
state of the transcript `start` that the primes can start from, and that the run of `G` took
its first candidate from, at the log before the first query after that state, the reading of
that log and of the state is `r`. -/
def ReadsPrimesAt {α : Type} (G : Blake3Comp α) (O : blake3.Tables)
    (reading : blake3.Log → Transcript → Reading) (start : Transcript) (r : Reading) : Prop :=
  ∀ t : Transcript, t.context = start.context → start.history <+: t.history →
    StartsPrimes t → (⟨.transcript, t.sampleQuery 8⟩ : blake3.Query) ∈ G.queries O →
    ∀ later x before, G.logFrom O [] = later ++ x :: before → Later t x.1 →
      (∀ e' ∈ before, ¬Later t e'.1) → reading before t = r

/-- Locate the three samples of a reduction and their masked quotient.
The predicate on moduli can count primes or all passing divisors. -/
theorem samples_bad_of_bitzReduction {O : blake3.Tables} {key : Key} {layout : BitzLayout}
    {pallas : Pallas.Claim} {terminal : BitSumcheck.Terminal} {proof : Proof}
    {circuit : Transcript} {reduction : Bitz.Reduction} (hlayout : key.bitz? = some layout)
    (h : (key.bitzReduction pallas terminal proof circuit).runTables O
      = some (.ok reduction))
    {α : Type} (G : Blake3Comp α)
    (hqueries : ∀ x ∈ (key.bitzReduction pallas terminal proof circuit).queries O,
      x ∈ G.queries O)
    {reading : blake3.Log → Transcript → Reading} {r : Reading}
    (hreading : ReadsPrimesAt G O reading
      (startOf key layout proof reduction.exchange.context).transcript r)
    {accept : blake3.Log → Transcript → ℕ → Bool}
    (haccept : ∀ before (s : Transcript), s.context = .fp64Reduction → reading before s = r →
      bridgeQuotientOf s = reduction.exchange.messages.bridgeQuotient →
      ∀ p ∈ reduction.exchange.messages.primes, accept before s p = true) :
    PrimesHit accept Bitz.primeAttempts (G.logFrom O []) := by
  obtain ⟨last, hruns⟩ := runs_of_bitzReduction hlayout h
  have hrows : layout.grid.logRows ≤ 25 := by
    have hvalid := (Bitz.Bridge.keyLayout_of_bitz? hlayout).valid
    unfold Grid.valid at hvalid
    rw [Bool.and_eq_true] at hvalid
    have h2 : layout.grid.logRows + layout.grid.logColumns ≤ 25 := of_decide_eq_true hvalid.2
    omega
  have hwidth : divCeil layout.foldBits 8 < 2 ^ 64 := by
    unfold divCeil BitzLayout.foldBits
    omega
  obtain ⟨s2, s3, hrun, hvalid, hcontext, hprefix, hstarts, hquotient⟩ :=
    primes_of_exchange hwidth (valid_startOf key layout proof reduction.exchange.context)
      (hruns.mono hqueries)
  refine primes_bad G O hvalid hstarts hrun fun later x before hlog hx hbefore p hp => ?_
  have hread := hreading s2.transcript hcontext hprefix hstarts (first_query_of_primes hrun)
    later x before hlog hx hbefore
  exact haccept before s2.transcript hcontext hread hquotient p hp

/-- **The three primes in their set make the log bad**, for the BitZ reduction of a key.
Suppose that the reduction accepts for a key with a layout, that its queries are queries of
`G`, and that the reading gives the bits and the inputs wherever the primes are first touched.
If each of the three primes is in the set of the residual of the bridge, the log of `G` is bad
in the class of the primes. -/
theorem primes_bad_of_bitzReduction {O : blake3.Tables} {key : Key} {layout : BitzLayout}
    {pallas : Pallas.Claim} {terminal : BitSumcheck.Terminal} {proof : Proof}
    {circuit : Transcript} {reduction : Bitz.Reduction} (hlayout : key.bitz? = some layout)
    (h : (key.bitzReduction pallas terminal proof circuit).runTables O
      = some (.ok reduction))
    {α : Type} (G : Blake3Comp α)
    (hqueries : ∀ x ∈ (key.bitzReduction pallas terminal proof circuit).queries O,
      x ∈ G.queries O)
    {reading : blake3.Log → Transcript → Reading} {bit : ℕ → Bool} {masks : ℕ → F128}
    (hreading : ReadsPrimesAt G O reading
      (startOf key layout proof reduction.exchange.context).transcript
      ⟨bit, masks, Bitz.Inputs.of layout.grid pallas terminal proof.bits⟩)
    (hprimes : ∀ prime ∈ reduction.exchange.messages.primes,
      prime ∈ Bitz.Bridge.primeSet (Bitz.Bridge.residual bit
        (Bitz.pallasBridge layout (Bitz.Inputs.of layout.grid pallas terminal proof.bits))
        layout.quotientStart reduction.exchange.messages.bridgeQuotient)) :
    (primesClass layout reading).Bad (G.logFrom O []) := by
  refine samples_bad_of_bitzReduction hlayout h G hqueries hreading
    (accept := primeAccept layout reading) ?_
  intro before state hcontext hread hquotient p hp
  have htargets : primeTargets layout reading before state
      = Bitz.Bridge.primeSet (Bitz.Bridge.residual bit
        (Bitz.pallasBridge layout (Bitz.Inputs.of layout.grid pallas terminal proof.bits))
        layout.quotientStart reduction.exchange.messages.bridgeQuotient) := by
    rw [primeTargets, hread, hquotient]
  refine primeAccept_eq_true ?_ ?_ ?_
  · exact hcontext
  · rw [htargets]
    exact hprimes p hp
  · rw [htargets]
    exact (ncard_fin_le (Bitz.Bridge.finite_primeSet _)).trans
      (Bitz.Bridge.ncard_primeSet_residual_le hlayout h bit _)

/-! ## The stage -/

/-- **The classes of the fifth stage**, in the order of the list of the verifier's terms
(`Counts.bitz`): the three primes, then the root point, the challenges of the layers and the
last block of the product tree. -/
noncomputable def bitzWays (compact : Bool) (layout : BitzLayout)
    (reading : blake3.Log → Transcript → Reading) : List Way :=
  primesClass layout reading :: treeWays compact layout reading

/-- **Each class of the fifth stage charges the queries of the stage.** For a grid that key
generation takes, a class charges a query of the stage, in the context of the fp64 reduction,
its term, and any other query nothing. -/
theorem bitzWays_stage (compact : Bool) {layout : BitzLayout}
    (reading : blake3.Log → Transcript → Reading) (hvalid : layout.grid.valid = true) :
    ∀ w ∈ bitzWays compact layout reading, w.OfStage .fp64Reduction := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact primesClass_stage layout reading
  · exact treeWays_stage compact layout reading hvalid w hw

/-- **The classes of the fifth stage charge a query of the stage `Counts.bitzError` together.**
For a grid that key generation takes and counts with that grid: the primes, the root point and
the sacrifice challenge of each layer charge a query of the stage their terms, and the rounds,
the joins and the last block, which are sampled at different places of the transcript, the
largest of theirs. Any other query is charged nothing. -/
theorem bitzWays_charged (compact : Bool) {layout : BitzLayout}
    (reading : blake3.Log → Transcript → Reading) (hvalid : layout.grid.valid = true)
    {c : Counts} (hgrid : c.grid = layout.grid) :
    Charged (fun log => ∃ w ∈ bitzWays compact layout reading, w.Bad log)
      (stageCharge .fp64Reduction (bound c.bitzError)) := by
  refine ((primesClass_stage layout reading).or
    (treeWays_charged compact layout reading hvalid)).mono ?_ fun log x _ _ => le_of_eq ?_
  · rintro log ⟨w, hw, hbad⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inl hbad
    · exact Or.inr ⟨w, hw, hbad⟩
  · show stageCharge _ _ log x + stageCharge _ _ log x = _
    rw [stageCharge_add, ← bound_add, Counts.bitzError, hgrid]
    simp only [add_assoc]
    rfl

/-- **The chance of each class of the fifth stage.** For a grid that key generation takes, a
computation with `q i` queries to each oracle `i` ends with the log bad in a class with
probability at most the number of its queries times the term of the class. -/
theorem bitzWays_le {α : Type} (compact : Bool) {layout : BitzLayout}
    (reading : blake3.Log → Transcript → Reading) (hvalid : layout.grid.valid = true)
    {G : Blake3Comp α} {q : Blake3Oracle → ℕ} (hq : G.QueryBound q) :
    ∀ w ∈ bitzWays compact layout reading,
      (G.runRandom []).toOuterMeasure {y | w.Bad y.2} ≤ bound ((∑ i, q i : ℕ) * w.term.error) :=
  fun w hw => (bitzWays_stage compact reading hvalid w hw).le hq

end PQZcash.Hinoki.Composition.BitzTie
