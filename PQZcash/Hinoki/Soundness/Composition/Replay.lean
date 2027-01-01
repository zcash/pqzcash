module

public import PQZcash.Hinoki.Soundness.Composition.Recorded

@[expose] public section

/-!
# Replaying a run from the history that it leaves

A set of a class says that some run of the steps before the challenge, against some oracles,
leaves the state that the challenge is sampled from. To decide it, the run is replayed against
oracles built from that state's history (`canon`): a query that samples from a start of the
history is answered with the bytes that the history recorded for it, the rest of the block zero;
a query of a proof of work is answered with zeros, which pass every check; any other query with
zeros.

* `canon hist`: the oracles of a history.
* `runTables_sample_canon`, `runTables_checkWork_canon`, `runTables_checkCircuitWork_canon`: a
  sample, a proof of work and a circuit proof of work that were accepted, against any oracles,
  give the same against the oracles of any history that their transcript at the end is a start of.
* `Frame.Replays step`: every accepted run of the step, against any oracles, is also the run
  against the oracles of any history that its transcript at the end is a start of. It holds of
  `pure` and of a step that asks no oracle (`of_free`), and gives `Frame.ReplaysFrom`.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open CompPoly.Bytes CompPoly.DelimitedCodec

/-! ## Functions that agree at the queries of a computation -/

/-- Against functions that agree at the queries of a computation against others, it has the
same result and asks the same queries. -/
theorem run_eq_of_agree {α : Type} : ∀ (C : Blake3Comp α) (O O' : blake3.Tables),
    (∀ x ∈ C.queries O', O x.fst x.snd = O' x.fst x.snd) →
      C.runTables O = C.runTables O' ∧ C.queries O = C.queries O'
  | .pure _, _, _, _ => ⟨rfl, rfl⟩
  | .query i t k, O, O', h => by
    have h0 : O i t = O' i t := h ⟨i, t⟩ (by simp [MultiOracleComp.queries])
    obtain ⟨h1, h2⟩ := run_eq_of_agree (k (O' i t)) O O'
      fun x hx => h x (by simp [MultiOracleComp.queries, hx])
    simp only [MultiOracleComp.runTables, MultiOracleComp.queries, h0, h1, h2]
    exact ⟨trivial, trivial⟩

/-! ## The oracles of a history -/

/-- The block of zeros. -/
def zeroBlock : Block := Vector.replicate 64 0

/-- Bytes padded with zeros to a block. -/
def padBlock (bytes : List UInt8) : Block := Vector.ofFn fun i : Fin 64 => bytes.getD i 0

/-- Whether the entry at place `k` of a history was sampled by the query with the bytes `input`:
it is a sample, and `input` is the history before it and the prefix of the sample. -/
def sampledAt (hist : List Transcript.Entry) (input : List UInt8) (k : ℕ) : Bool :=
  match hist[k]? with
  | some (.sampled out) => Transcript.encode (hist.take k) ++ Transcript.samplePrefix out.length
      == input
  | _ => false

/-- **The answer of the transcript oracle that a history gives**: zeros to a proof of work; to a
query that sampled an entry of the history, the recorded bytes; zeros to any other query. -/
def canonAnswer (hist : List Transcript.Entry) (query : Context × List UInt8) : Block :=
  match query.1 with
  | .circuitWork | .openingWork => zeroBlock
  | _ =>
    match (List.range hist.length).find? (sampledAt hist query.2) with
    | some k =>
      match hist[k]? with
      | some (.sampled out) => padBlock out
      | _ => zeroBlock
    | none => zeroBlock

/-- **The oracles of a history.** The transcript oracle answers as `canonAnswer`; the others
with zeros. -/
def canon (hist : List Transcript.Entry) : blake3.Tables
  | .transcript => canonAnswer hist
  | .bindingWeights => fun _ => zeroBlock
  | .merkleLeaf | .merkleSaltedLeaf | .merkleNode => fun _ => Vector.replicate 32 0

/-- Every entry encodes to at least one byte, so a history that encodes to no bytes is empty. -/
theorem eq_nil_of_encode_eq_nil {l : List Transcript.Entry} (h : Transcript.encode l = []) :
    l = [] := by
  cases l with
  | nil => rfl
  | cons e l => simp [Transcript.encode, Transcript.Entry.bytes] at h

/-- **The starts of one history whose encodings, each followed by the prefix of a sample, are
the same, are the same start.** -/
theorem take_eq_of_encode {hist : List Transcript.Entry} {k k' a b : ℕ}
    (heq : Transcript.encode (hist.take k) ++ Transcript.samplePrefix a
      = Transcript.encode (hist.take k') ++ Transcript.samplePrefix b)
    (hlt : k < hist.length) (hlt' : k' < hist.length) : k = k' := by
  wlog hle : k ≤ k' generalizing k k' a b
  · exact (this heq.symm hlt' hlt (by omega)).symm
  have htake : hist.take k' = hist.take k ++ (hist.drop k).take (k' - k) := by
    rw [show k' = k + (k' - k) by omega, List.take_add]
    simp
  rw [htake] at heq
  simp only [Transcript.encode, List.flatMap_append, List.append_assoc] at heq
  have hrest := List.append_cancel_left heq
  have hlen := congrArg List.length hrest
  simp only [Transcript.samplePrefix, List.length_append, List.length_cons, length_encodeU64]
    at hlen
  have hnil : ((hist.drop k).take (k' - k)).flatMap Transcript.Entry.bytes = [] :=
    List.eq_nil_of_length_eq_zero (by omega)
  have := congrArg List.length (eq_nil_of_encode_eq_nil hnil)
  simp at this
  omega

/-- **A query fixes the place of the sample** among the entries of one history. -/
theorem sampledAt_unique {hist : List Transcript.Entry} {input : List UInt8} {k k' : ℕ}
    (hk : sampledAt hist input k = true) (hk' : sampledAt hist input k' = true)
    (hlt : k < hist.length) (hlt' : k' < hist.length) : k = k' := by
  unfold sampledAt at hk hk'
  obtain ⟨out, hk1⟩ : ∃ out : List UInt8, Transcript.encode (hist.take k)
      ++ Transcript.samplePrefix out.length = input := by
    rcases h1 : hist[k]? with _ | ⟨_ | out⟩ <;> rw [h1] at hk <;> simp at hk
    exact ⟨out, hk⟩
  obtain ⟨out', hk2⟩ : ∃ out : List UInt8, Transcript.encode (hist.take k')
      ++ Transcript.samplePrefix out.length = input := by
    rcases h1 : hist[k']? with _ | ⟨_ | out⟩ <;> rw [h1] at hk' <;> simp at hk'
    exact ⟨out, hk'⟩
  exact take_eq_of_encode (hk1.trans hk2.symm) hlt hlt'

/-- **The answer to the query of a recorded sample** is the recorded bytes, padded. -/
theorem canonAnswer_sampleQuery {t : Transcript} {n : ℕ} {out : List UInt8}
    {hist : List Transcript.Entry} (hctx : t.context ≠ .circuitWork ∧ t.context ≠ .openingWork)
    (hlen : out.length = n) (hprefix : t.history ++ [.sampled out] <+: hist) :
    canonAnswer hist (t.sampleQuery n) = padBlock out := by
  obtain ⟨rest, hrest⟩ := hprefix
  have hk : t.history.length < hist.length := by
    rw [← hrest]
    simp
  have hentry : hist[t.history.length]? = some (.sampled out) := by
    rw [← hrest]
    simp
  have htake : hist.take t.history.length = t.history := by
    rw [← hrest]
    simp
  have hat : sampledAt hist (t.sampleQuery n).2 t.history.length = true := by
    unfold sampledAt
    rw [hentry]
    simp [htake, hlen, Transcript.sampleQuery]
  have hfind : (List.range hist.length).find? (sampledAt hist (t.sampleQuery n).2)
      = some t.history.length := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨hat, t.history.length, by simp [hk], by simp, fun j hj => ?_⟩
    rw [List.getElem_range, Bool.not_eq_true']
    by_contra hsome
    have := sampledAt_unique (by simpa using hsome) hat (by omega) hk
    omega
  unfold canonAnswer
  split
  · rename_i h
    exact absurd h hctx.1
  · rename_i h
    exact absurd h hctx.2
  · rw [hfind]
    dsimp only
    rw [hentry]

/-! ## The primitive computations against the oracles of a history -/

/-- **A sample replays**: against the oracles of a history that its transcript at the end is a
start of, a sample gives the same bytes and the same transcript, for a transcript that is not of
a proof of work. -/
theorem runTables_sample_canon {O : blake3.Tables} {t t' : Transcript} {n : ℕ} (hn : n ≤ 64)
    {out : Vector UInt8 n} (hctx : t.context ≠ .circuitWork ∧ t.context ≠ .openingWork)
    (h : (t.sample n hn).runTables O = (out, t')) {hist : List Transcript.Entry}
    (hprefix : t'.history <+: hist) : (t.sample n hn).runTables (canon hist) = (out, t') := by
  have hrun : ∀ O' : blake3.Tables, (t.sample n hn).runTables O'
      = (Vector.ofFn fun i : Fin n => (show Block from O' .transcript (t.sampleQuery n))[i.val],
        { t with history := t.history ++ [.sampled (Vector.ofFn fun i : Fin n =>
          (show Block from O' .transcript (t.sampleQuery n))[i.val]).toList] }) := fun _ => rfl
  rw [hrun] at h ⊢
  rw [Prod.mk.injEq] at h
  obtain ⟨hout, rfl⟩ := h
  have hanswer : canon hist .transcript (t.sampleQuery n) = padBlock out.toList := by
    show canonAnswer hist (t.sampleQuery n) = _
    rw [← hout]
    exact canonAnswer_sampleQuery hctx (by simp) hprefix
  have hvec : (Vector.ofFn fun i : Fin n =>
      (show Block from canon hist .transcript (t.sampleQuery n))[i.val]) = out := by
    rw [hanswer]
    apply Vector.ext
    intro i hi
    simp [padBlock, List.getD_eq_getElem?_getD]
  rw [hvec, hout]

/-- Zeros have every leading zero bit. -/
theorem leadingZeros_zeroBlock (width : ℕ) (hw : width ≤ 64) :
    Transcript.leadingZeros width zeroBlock = 8 * width := by
  unfold Transcript.leadingZeros zeroBlock
  have : (Vector.replicate 64 (0 : UInt8)).toList.take width = List.replicate width 0 := by
    rw [Vector.toList_replicate, List.take_replicate, Nat.min_eq_left hw]
  rw [this]
  have hzero : ∀ n, ofListLE (List.replicate n (0 : UInt8)) = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ofListLE_cons, ih]
  rw [hzero]
  simp

/-- **A proof of work that passed passes against the oracles of any history**, and leaves the
same transcript: the work is answered with zeros. -/
theorem runTables_checkWork_canon {O : blake3.Tables} {t t' : Transcript} {bits : ℕ}
    {nonce : UInt64} (h : (t.checkWork bits nonce).runTables O = some t')
    (hist : List Transcript.Entry) : (t.checkWork bits nonce).runTables (canon hist) = some t' := by
  obtain ⟨ht', -, hbits⟩ := Transcript.of_checkWork h
  have hle : bits ≤ 64 := by
    refine hbits.trans ?_
    unfold Transcript.leadingZeros
    omega
  have hrun : (t.checkWork bits nonce).runTables (canon hist)
      = if bits ≤ Transcript.leadingZeros 8 (canon hist .transcript
          (Transcript.workQuery (canon hist .transcript t.digestQuery) bits nonce))
        then some (t.absorb (encodeU64 nonce.toNat)) else none := rfl
  rw [hrun, ht']
  have hzero : canon hist .transcript
      (Transcript.workQuery (canon hist .transcript t.digestQuery) bits nonce) = zeroBlock := rfl
  rw [hzero, leadingZeros_zeroBlock 8 (by decide)]
  simp only [show bits ≤ 8 * 8 by omega, ↓reduceIte]

/-- **A circuit proof of work that passed passes against the oracles of a history** that its
transcript at the end is a start of, and leaves the same transcript: its sample replays, and its
work is answered with zeros. -/
theorem runTables_checkCircuitWork_canon {O : blake3.Tables} {t t' : Transcript} {nonce : UInt64}
    (hctx : t.context ≠ .circuitWork ∧ t.context ≠ .openingWork)
    (h : (t.checkCircuitWork nonce).runTables O = some t') {hist : List Transcript.Entry}
    (hprefix : t'.history <+: hist) : (t.checkCircuitWork nonce).runTables (canon hist) = some t' := by
  obtain ⟨ht', -, -⟩ := Transcript.of_checkCircuitWork h
  have hsample : (t.sample 32).runTables (canon hist) = (t.sample 32).runTables O := by
    refine runTables_sample_canon (by decide) hctx rfl ?_
    rw [ht'] at hprefix
    exact (List.prefix_append _ _).trans hprefix
  have hrun : ∀ O' : blake3.Tables, (t.checkCircuitWork nonce).runTables O'
      = if 10 ≤ Transcript.leadingZeros 4 (O' .transcript
          (Transcript.circuitWorkQuery ((t.sample 32).runTables O').1 nonce))
        then some (((t.sample 32).runTables O').2.absorb (encodeU64 nonce.toNat)) else none :=
    fun _ => rfl
  rw [hrun, hsample, ht']
  have hzero : canon hist .transcript
      (Transcript.circuitWorkQuery ((t.sample 32).runTables O).1 nonce) = zeroBlock := rfl
  rw [hzero, leadingZeros_zeroBlock 4 (by decide)]
  simp only [show 10 ≤ 8 * 4 by omega, ↓reduceIte]


/-! ## Steps that replay -/

namespace Frame

variable {σ α β γ : Type} (F : Frame σ)

/-- **A step replays**: every accepted run of it, against any oracles, is also its run against
the oracles of any history that the transcript at the end of the run is a start of. -/
def Replays (step : Step σ α) : Prop :=
  ∀ (O : blake3.Tables) (s : σ) (a : α) (last : σ), step.result O s = .ok (a, last) →
    ∀ hist : List Transcript.Entry, (F.transcript last).history <+: hist →
      step.result (canon hist) s = .ok (a, last)

variable {F}

/-- **A step that asks no oracle replays**: its run is the same against any oracles. -/
theorem Replays.of_free {step : Step σ α}
    (h : ∀ (O O' : blake3.Tables) (s : σ), step.result O s = step.result O' s) :
    F.Replays step :=
  fun O s _ _ hrun hist _ => (h (canon hist) O s).trans hrun

/-- A step that only returns replays. -/
theorem Replays.pure (a : α) : F.Replays (Pure.pure a : Step σ α) :=
  Replays.of_free fun _ _ _ => rfl

/-- A refusal replays. -/
theorem Replays.refuse : F.Replays (Step.refuse : Step σ α) :=
  Replays.of_free fun _ _ _ => rfl

end Frame


/-! ## Steps that replay from a transcript that is not of a proof of work

`canon` answers every query of the two contexts of the proofs of work with zeros, so a sample
replays only from a transcript of another context (`runTables_sample_canon`). `Replays` asks
nothing of the state, and a step that samples has it only if its transcript is never of such a
context. `ReplaysFrom` asks it of the state that the run starts from; a step that only extends
the history keeps the context (`Grows`), so it passes through `>>=` and loops the same way. -/

/-- A context that is not of a proof of work: the contexts of the transcripts. -/
def OrdinaryContext (c : Context) : Prop := c ≠ .circuitWork ∧ c ≠ .openingWork

instance (c : Context) : Decidable (OrdinaryContext c) :=
  inferInstanceAs (Decidable (c ≠ .circuitWork ∧ c ≠ .openingWork))

namespace Frame

variable {σ α β γ : Type} (F : Frame σ)

/-- **A step replays from a transcript that is not of a proof of work**: every accepted run of
it, from a state whose transcript has an ordinary context, is also its run against the oracles of
any history that the transcript at the end is a start of. -/
def ReplaysFrom (step : Step σ α) : Prop :=
  ∀ (O : blake3.Tables) (s : σ) (a : α) (last : σ), OrdinaryContext (F.transcript s).context →
    step.result O s = .ok (a, last) →
      ∀ hist : List Transcript.Entry, (F.transcript last).history <+: hist →
        step.result (canon hist) s = .ok (a, last)

variable {F}

/-- A step that replays from every state replays from an ordinary one. -/
theorem Replays.replaysFrom {step : Step σ α} (h : F.Replays step) : F.ReplaysFrom step :=
  fun O s a last _ hrun hist hprefix => h O s a last hrun hist hprefix

/-- **Two steps in sequence replay from an ordinary transcript**, if each does and each only
extends the history (which keeps the context). -/
theorem ReplaysFrom.bind {step : Step σ α} {k : α → Step σ β} (hstep : F.ReplaysFrom step)
    (hk : ∀ a, F.ReplaysFrom (k a)) (hgrows : F.Grows step) (hgrows' : ∀ a, F.Grows (k a)) :
    F.ReplaysFrom (step >>= k) := by
  intro O s b last hctx h hist hprefix
  obtain ⟨a, mid, hrun, hrest⟩ := Step.of_result_bind h
  have hmid := (hgrows' a O mid b last hrest).2
  have hctxmid : OrdinaryContext (F.transcript mid).context := by
    rw [(hgrows O s a mid hrun).1]
    exact hctx
  rw [Step.result_bind, hstep O s a mid hctx hrun hist (hmid.trans hprefix)]
  exact hk a O mid b last hctxmid hrest hist hprefix

/-- **A loop replays from an ordinary transcript**, if each turn does and only extends the
history. -/
theorem ReplaysFrom.forIn (l : List γ) {f : γ → β → Step σ (ForInStep β)}
    (hf : ∀ c b, F.ReplaysFrom (f c b)) (hgrows : ∀ c b, F.Grows (f c b)) (init : β) :
    F.ReplaysFrom (forIn l init f) := by
  induction l generalizing init with
  | nil =>
    rw [List.forIn_nil]
    exact (Replays.pure init).replaysFrom
  | cons c l ih =>
    rw [List.forIn_cons]
    refine ReplaysFrom.bind (hf c init) (fun r => ?_) (hgrows c init) fun r => ?_
    · cases r with
      | done b => exact (Replays.pure b).replaysFrom
      | yield b => exact ih b
    · cases r with
      | done b => exact Grows.pure b
      | yield b => exact Grows.forIn l hgrows b

/-- **A step that reads the state first replays from an ordinary transcript**, if what it then
runs does, from a state with the same context. -/
theorem ReplaysFrom.of_state {step : Step σ α} (prog : σ → Step σ α) (move : σ → σ)
    (hstep : ∀ (O : blake3.Tables) (s : σ), step.result O s = (prog s).result O (move s))
    (hmove : ∀ s, (F.transcript (move s)).context = (F.transcript s).context)
    (hprog : ∀ s, F.ReplaysFrom (prog s)) : F.ReplaysFrom step := by
  intro O s a last hctx h hist hprefix
  rw [hstep] at h ⊢
  exact hprog s O (move s) a last (by rw [hmove]; exact hctx) h hist hprefix

/-- **A step that reads the state and goes on replays from an ordinary transcript**, if what it
goes on with does. -/
theorem ReplaysFrom.get_bind {k : σ → Step σ α} (hk : ∀ s, F.ReplaysFrom (k s)) :
    F.ReplaysFrom (get >>= k) :=
  ReplaysFrom.of_state k id (fun O s => by rw [Step.result_bind, Step.result_get]; rfl)
    (fun _ => rfl) hk

end Frame

end PQZcash.Hinoki.Composition
