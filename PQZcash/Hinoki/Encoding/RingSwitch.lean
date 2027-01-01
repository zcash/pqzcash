module

public import Batteries.Data.UInt
public import PQZcash.Hinoki.Encoding.Bitz
public import PQZcash.Hinoki.RingSwitch.Claim

@[expose] public section

/-!
# The ring switch's part of the opening stream is fixed by what its transcript absorbed

The sixth stage (`RingSwitch.run`) reads the start of the proof's opening stream with the readers
of the fifth (`PQZcash/Hinoki/Encoding/Bitz.lean`), and leaves the rest of the stream to the
opening. It also absorbs tags and the targets of two claims that it computed, samples a seed, and
expands the seed into weights with the keyed hash, which the history does not record. Against the
same oracles the weights are the same for the same seed, so the steps still read what the
transcript records (`Reads`).

* `reads_sampleContext`, `reads_binaryExchange`, `reads_bindingExchange`,
  `reads_batchExchange`, `reads_traceExchange`: the parts of the exchange.
* `reads_ringSwitchReduce`, `reads_ringSwitch`: the two parts of the stage.
* `opening_of_ringSwitchRun`: **two runs of the stage that accept, against the same oracles,
  from the same claim, on proofs with the same commitment and the same reduction stream, and
  leave the same transcript, left the same packed claim and consumed the same start of their
  opening streams**, and left the rest to the opening.

## What is proved, and what is not

Proved: the statements above, against any oracles that are the same for the two runs. Not here:
what the opening reads of the rest.
-/

namespace PQZcash.Hinoki.Encoding

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Composition (Frame Comparable)

/-- The 32 bytes that a list spells, padded with zeros or cut: the seed or the context that a
sampled step holds. -/
def vector32 (bytes : List UInt8) : Vector UInt8 32 := Vector.ofFn fun i => bytes.getD i 0

/-- The 32 bytes of a vector, as a list, spell the vector. -/
theorem vector32_toList (v : Vector UInt8 32) : vector32 v.toList = v := by
  ext i hi
  simp [vector32]

/-- **A sample of 32 bytes reads what the transcript records**: it consumes nothing, and returns
the sampled bytes. -/
theorem reads_sampleContext : BitzReads RingSwitch.sampleContext := by
  have hresult : ∀ (O : blake3.Tables) (e : Bitz.Exchange), RingSwitch.sampleContext.result O e
      = .ok (((e.transcript.sample 32).runTables O).1,
        { e with transcript := ((e.transcript.sample 32).runTables O).2 }) := fun _ _ => rfl
  refine Reads.of_appended 1
    (fun entries => match entries with
      | [.sampled b] => vector32 b
      | _ => vector32 [])
    (fun _ _ => []) ?_ (fun _ _ _ => rfl) ?_
  · intro O e x last h
    rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    exact ⟨[.sampled ((e.transcript.sample 32).runTables O).1.toList], rfl, rfl, rfl,
      (vector32_toList _).symm, rfl⟩
  · intro O O' e e' x x' last last' hagree h h' htranscript
    rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h h'
    rw [← h.2] at htranscript ⊢
    rw [← h'.2] at htranscript ⊢
    exact ⟨htranscript, hagree.2⟩

/-- The sumcheck over the products of the binary circuit reads what the transcript records. -/
theorem reads_binaryExchange (gates products : ℕ) :
    BitzReads (RingSwitch.binaryExchange gates products) :=
  Reads.bind (reads_absorb _) fun _ => Reads.bind (reads_bitzChallenge _) fun _ =>
    Reads.bind reads_bitzField fun _ => Reads.bind (reads_bitzLayer _) fun _ =>
      Reads.bind (reads_bitzChallenge _) fun _ => Reads.pure _

/-- **The weights of the bound bits read what the transcript records**: a tag, a sampled seed,
and its expansion by the keyed hash, which is the same against the same oracles. -/
theorem reads_bindingExchange (count : ℕ) : BitzReads (RingSwitch.bindingExchange count) :=
  Reads.bind (reads_absorb _) fun _ => Reads.bind reads_sampleContext fun _ =>
    Reads.bind (Reads.lift _) fun _ => Reads.pure _

/-- The batch of the two claims reads what the transcript records: two targets that it computed,
and a sample. -/
theorem reads_batchExchange (arithmetic binary : F128) :
    BitzReads (RingSwitch.batchExchange arithmetic binary) :=
  Reads.bind (reads_absorb _) fun _ => Reads.bind (reads_absorb _) fun _ =>
    Reads.bind (reads_bitzFields 1) fun _ => Reads.pure _

/-- Values of trace zero, read one after another, read what the transcript records. -/
theorem reads_traceValues (count : ℕ) : BitzReads (RingSwitch.traceValues count) := by
  induction count with
  | zero => exact Reads.pure _
  | succ count ih =>
    refine Reads.bind reads_bitzField fun value => ?_
    split
    · exact Reads.bind ih fun _ => Reads.pure _
    · exact Reads.refuse

/-- The trace packing reads what the transcript records. -/
theorem reads_traceExchange : BitzReads RingSwitch.traceExchange :=
  Reads.bind (reads_traceValues _) fun _ => Reads.bind (reads_bitzChallenge _) fun _ =>
    Reads.bind reads_bitzField fun _ => Reads.bind reads_bitzScalar fun _ => Reads.pure _

/-- **The first part of the ring switch reads what the transcript records.** -/
theorem reads_ringSwitchReduce (mul : F128 → F128 → F128) (setup : RingSwitch.Setup)
    (answer : RingSwitch.Query → F128) (arithmetic : Bitz.SumClaim) :
    BitzReads (RingSwitch.reduce mul setup answer arithmetic) := by
  unfold RingSwitch.reduce
  split
  · exact Reads.pure _
  · refine Reads.bind (reads_binaryExchange _ _) fun m => ?_
    split
    · exact Reads.refuse
    · refine Reads.bind ?_ fun weights => Reads.bind (reads_batchExchange _ _) fun _ =>
        Reads.pure _
      split
      · exact Reads.bind (reads_bindingExchange _) fun _ => Reads.pure _
      · exact Reads.pure _

/-- **The second part of the ring switch reads what the transcript records.** -/
theorem reads_ringSwitch (mul : F128 → F128 → F128) (setup : RingSwitch.Setup)
    (answer : RingSwitch.Query → F128) (dual : Array F128) (claim : RingSwitch.Claim) :
    BitzReads (RingSwitch.switch mul setup answer dual claim) := by
  unfold RingSwitch.switch
  split
  · exact Reads.refuse
  · exact Reads.bind (reads_bitzRounds _) fun _ => Reads.bind reads_traceExchange fun _ =>
      Reads.bind reads_sampleContext fun _ => Reads.pure _

/-- What an accepted ring switch ran: its two parts, in sequence, from the start of the stage,
to the state whose transcript and stream the stage leaves. -/
theorem of_ringSwitchRun {O : blake3.Tables} {mul : F128 → F128 → F128}
    {setup : RingSwitch.Setup} {answer : RingSwitch.Query → F128} {frame : Vector UInt8 6}
    {compactWork : Bool} {proof : Proof} {context : Vector UInt8 32}
    {arithmetic : Bitz.SumClaim} {output : RingSwitch.Output}
    (h : (RingSwitch.run mul setup answer frame compactWork proof context arithmetic).runTables O
      = .ok output) :
    ∃ (reduced : RingSwitch.Reduced) (switched : RingSwitch.Switched) (last : Bitz.Exchange),
      (RingSwitch.reduce mul setup answer arithmetic >>= fun reduced =>
          RingSwitch.switch mul setup answer (RingSwitch.dualBasis mul) reduced.batched >>=
            fun switched => Pure.pure (reduced, switched)).result O
          (RingSwitch.start context proof setup.grid frame compactWork)
        = .ok ((reduced, switched), last)
      ∧ output.transcript = last.transcript ∧ output.rest = last.bytes
      ∧ output.packed = { root := proof.root, mixerSeed := proof.mixerSeed
                          bindingValues := proof.bindingValues, context := switched.context
                          weights := switched.packed.weights, target := switched.packed.target }
    := by
  unfold RingSwitch.run at h
  rw [runTables_bind] at h
  split at h
  · rw [runTables_pure] at h
    exact absurd h (by simp)
  · rename_i reduced state hreduce
    rw [runTables_bind] at h
    split at h
    · rw [runTables_pure] at h
      exact absurd h (by simp)
    · rename_i switched last hswitch
      rw [runTables_pure, Except.ok.injEq] at h
      refine ⟨reduced, switched, last, ?_, by rw [← h], by rw [← h], by rw [← h]⟩
      rw [Step.result_bind, show Step.result (RingSwitch.reduce mul setup answer arithmetic) O
        (RingSwitch.start context proof setup.grid frame compactWork) = .ok (reduced, state)
        from hreduce]
      dsimp only
      rw [Step.result_bind]
      rw [show Step.result (RingSwitch.switch mul setup answer (RingSwitch.dualBasis mul)
        reduced.batched) O state = .ok (switched, last) from hswitch]
      rfl

/-- **Two runs of the ring switch that absorb the same consumed the same start of the opening
stream.** Against the same oracles, from the same context and claim, on proofs with the same
root, seed of the mixer, binding evaluations and reduction stream: if the stage accepts both and
leaves the same transcript, it leaves the same packed claim, and the two opening streams are the
same bytes followed by what the stage left to the opening. -/
theorem opening_of_ringSwitchRun {O : blake3.Tables} {mul : F128 → F128 → F128}
    {setup : RingSwitch.Setup} {answer : RingSwitch.Query → F128} {frame : Vector UInt8 6}
    {compactWork : Bool} {proof proof' : Proof} {context : Vector UInt8 32}
    {arithmetic : Bitz.SumClaim} {output output' : RingSwitch.Output}
    (h : (RingSwitch.run mul setup answer frame compactWork proof context arithmetic).runTables O
      = .ok output)
    (h' : (RingSwitch.run mul setup answer frame compactWork proof' context arithmetic).runTables
      O = .ok output')
    (hroot : proof.root = proof'.root) (hseed : proof.mixerSeed = proof'.mixerSeed)
    (hvalues : proof.bindingValues = proof'.bindingValues)
    (hreduction : proof.reduction = proof'.reduction)
    (htranscript : output.transcript = output'.transcript) :
    output.packed = output'.packed
      ∧ ∃ c, proof.opening = c ++ output.rest ∧ proof'.opening = c ++ output'.rest := by
  obtain ⟨reduced, switched, last, hrun, ht, hrest, hpacked⟩ := of_ringSwitchRun h
  obtain ⟨reduced', switched', last', hrun', ht', hrest', hpacked'⟩ := of_ringSwitchRun h'
  have hreads : BitzReads (RingSwitch.reduce mul setup answer arithmetic >>= fun reduced =>
      RingSwitch.switch mul setup answer (RingSwitch.dualBasis mul) reduced.batched >>=
        fun switched => Pure.pure (reduced, switched)) :=
    Reads.bind (reads_ringSwitchReduce _ _ _ _) fun _ =>
      Reads.bind (reads_ringSwitch _ _ _ _ _) fun _ => Reads.pure _
  have hagree : bitzFrame.Agree (RingSwitch.start context proof setup.grid frame compactWork)
      (RingSwitch.start context proof' setup.grid frame compactWork) := by
    refine ⟨?_, rfl⟩
    simp only [RingSwitch.start, Bitz.header, hroot, hseed, hvalues, hreduction]
  rw [ht, ht'] at htranscript
  obtain ⟨hresult, -, c, hc, hc'⟩ := hreads.same O _ _ _ _ last last' hagree hrun hrun'
    (Comparable.of_eq (congrArg Transcript.history htranscript))
  rw [Prod.mk.injEq] at hresult
  refine ⟨by rw [hpacked, hpacked', hresult.2, hroot, hseed, hvalues], c, ?_, ?_⟩
  · rw [hrest]
    exact hc
  · rw [hrest']
    exact hc'

end PQZcash.Hinoki.Encoding
