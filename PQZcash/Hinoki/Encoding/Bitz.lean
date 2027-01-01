module

public import PQZcash.Hinoki.Encoding
public import PQZcash.Hinoki.Encoding.Reads
public import PQZcash.Hinoki.RingSwitch

@[expose] public section

/-!
# The reduction stream is fixed by what the reduction's transcript absorbed

The fifth stage's exchange (`Bitz.exchange`) reads the proof's reduction stream with two readers.
`Bitz.read` takes a message and absorbs it as it was read. A block of challenges
(`Bitz.challenge`) takes a nonce of 2 bytes, if the nonces are compact, or of 8, and the
transcript absorbs the nonce in 8 bytes. The exchange also absorbs the primes that it samples,
which it did not read. So the stream is not what the transcript absorbed, but it is fixed by it
(`PQZcash/Hinoki/Encoding/Reads.lean`).

* `bitzFrame`: two states of the exchange agree when they have the same transcript and the same
  width of a nonce.
* `reads_bitzRead`, `reads_bitzNonce`, `reads_sampleField`, `reads_absorb`: a read consumes
  the message that it absorbed, a nonce consumes the bytes that spell the absorbed nonce in its
  width, and a sample or an absorb of a value consumes nothing. `bytes_of_bitzField`: a field
  element read consumed its 16 bytes (`Bitz.fieldBytes`), so two streams that a read
  takes to the same element start with the same 16 bytes.
* `reads_bitzExchange`: the whole exchange, through its integers, primes, blocks and layers.
* `reduction_eq_of_runExchange`: **two runs of the stage that accept from the same circuit
  transcript, on proofs with the same commitment, and leave the same transcript, were on the same
  reduction stream.**

## What is proved, and what is not

Proved: the statements above, against any oracles that are the same for the two runs. The
verifier accepts one encoding of each value of the stream: an element is any 16 bytes and has one
spelling, an integer of `width` bytes is refused at or above its bound, which is at most
`2 ^ (8 * width)`, a nonce has the width that the key fixes, and the stage refuses a stream that
it did not use up.
-/

namespace PQZcash.Hinoki.Encoding

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Composition (Frame Comparable)

/-- **The frame of the reduction's exchange**: two states agree when they have the same
transcript and the same width of a nonce, whatever is left of their streams. -/
def bitzFrame : Frame Bitz.Exchange where
  transcript e := e.transcript
  Agree e e' := e.transcript = e'.transcript ∧ e.compactWork = e'.compactWork
  transcript_eq h := h.1

/-- A step of the reduction's exchange reads what its transcript records
(`Reads`), with the stream of the exchange. -/
abbrev BitzReads {α : Type} (step : Bitz.Step α) : Prop := Reads bitzFrame Bitz.Exchange.bytes step

/-! ## The steps that read -/

/-- **What an accepted read consumed**: the message that it returned, which the transcript
absorbed. -/
theorem of_bitzRead {O : blake3.Tables} {n : ℕ} {e last : Bitz.Exchange} {m : List UInt8}
    (h : (Bitz.read n).result O e = .ok (m, last)) :
    ∃ rest, e.bytes = m ++ rest
      ∧ last = { e with bytes := rest, transcript := e.transcript.absorb m } := by
  unfold Bitz.read at h
  rw [Step.result_bind, Step.result_get] at h
  dsimp only at h
  split at h
  · rename_i message rest hread
    rw [Step.result_bind] at h
    change (Step.result (Pure.pure message) O
      { e with bytes := rest, transcript := e.transcript.absorb message }) = _ at h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rest, (eq_append_of_readBytes hread).1, rfl⟩
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)

/-- **A read reads what the transcript records**: it consumes and returns the message that the
transcript absorbed. -/
theorem reads_bitzRead (n : ℕ) : BitzReads (Bitz.read n) := by
  refine Reads.of_appended 1
    (fun entries => match entries with
      | [.absorbed m] => m
      | _ => [])
    (fun _ entries => absorbed entries) ?_ (fun _ _ _ => rfl) ?_
  · intro O e m last h
    obtain ⟨rest, hbytes, rfl⟩ := of_bitzRead h
    exact ⟨[.absorbed m], rfl, rfl, rfl, rfl, by rw [absorbed_absorbed]; exact hbytes⟩
  · intro O O' e e' m m' last last' hagree h h' htranscript
    obtain ⟨rest, -, rfl⟩ := of_bitzRead h
    obtain ⟨rest', -, rfl⟩ := of_bitzRead h'
    exact ⟨htranscript, hagree.2⟩

/-- **A field element read consumed its 16 bytes.** An accepted read of an element leaves the
stream without the 16 bytes of the element that it returned. -/
theorem bytes_of_bitzField {O : blake3.Tables} {e last : Bitz.Exchange} {x : F128}
    (h : Bitz.field.result O e = .ok (x, last)) :
    e.bytes = Bitz.fieldBytes x ++ last.bytes := by
  unfold Bitz.field at h
  obtain ⟨m, mid, hread, h⟩ := Step.of_result_bind h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rest, hbytes, rfl⟩ := of_bitzRead hread
  have hlength : m.length = 16 := by
    unfold Bitz.read at hread
    rw [Step.result_bind, Step.result_get] at hread
    dsimp only at hread
    split at hread
    · rename_i message rest' hreadBytes
      rw [Step.result_bind] at hread
      change (Step.result (Pure.pure message) O
        { e with bytes := rest', transcript := e.transcript.absorb message }) = _ at hread
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hread
      rw [← hread.1]
      exact (eq_append_of_readBytes hreadBytes).2
    · rw [Step.result_refuse] at hread
      exact absurd hread (by simp)
  rw [← h.1, ← h.2, Bitz.fieldBytes_fieldOfBytes hlength, hbytes]

/-- **The nonce of a block of challenges** (the start of `Bitz.challenge`): the next nonce of the
stream, in the width of the exchange, behind a proof of work of `bits` bits. -/
def bitzNonce (bits : ℕ) : Bitz.Step Unit :=
  get >>= fun e =>
    match readBytes (if e.compactWork then 2 else 8) e.bytes with
    | some (nonce, rest) =>
      (e.transcript.checkWork bits (UInt64.ofNat (ofListLE nonce)) : Blake3Comp _) >>= fun
        | some checked => set { e with bytes := rest, transcript := checked }
        | none => throw { e with bytes := rest }
    | none => Step.refuse

/-- **What an accepted nonce consumed**: bytes of its width, whose integer the transcript
absorbed in 8 bytes. -/
theorem of_bitzNonce {O : blake3.Tables} {bits : ℕ} {e last : Bitz.Exchange} {u : Unit}
    (h : (bitzNonce bits).result O e = .ok (u, last)) :
    ∃ nonce rest, e.bytes = nonce ++ rest ∧ nonce.length = Bitz.nonceWidth e.compactWork
      ∧ last = { e with
          bytes := rest
          transcript :=
            e.transcript.absorb (encodeU64 (UInt64.ofNat (ofListLE nonce)).toNat) } := by
  unfold bitzNonce at h
  rw [Step.result_bind, Step.result_get] at h
  dsimp only at h
  split at h
  · rename_i nonce rest hread
    obtain ⟨checked, state, hlift, h⟩ := Step.of_result_bind h
    rw [RingSwitch.result_lift, Except.ok.injEq, Prod.mk.injEq] at hlift
    obtain ⟨hchecked, rfl⟩ := hlift
    cases checked with
    | some t =>
      change (set _ : Bitz.Step PUnit).result O e = _ at h
      have hset : (set { e with bytes := rest, transcript := t } : Bitz.Step PUnit).result O e
          = .ok (⟨⟩, { e with bytes := rest, transcript := t }) := rfl
      rw [hset, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨ht, -, -⟩ := Transcript.of_checkWork hchecked
      refine ⟨nonce, rest, (eq_append_of_readBytes hread).1, (eq_append_of_readBytes hread).2,
        ?_⟩
      rw [← h.2, ht]
    | none =>
      rw [RingSwitch.result_throw] at h
      exact absurd h (by simp)
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)

/-- The bytes of a nonce in a width of at most 8 are fixed by the 8 bytes that the transcript
absorbs. -/
theorem toListLE_ofListLE_encodeU64 {nonce : List UInt8} (hlength : nonce.length ≤ 8) :
    toListLE nonce.length (ofListLE (encodeU64 (UInt64.ofNat (ofListLE nonce)).toNat)) = nonce := by
  have hlt : ofListLE nonce < 2 ^ 64 := by
    have h := ofListLE_lt nonce
    exact h.trans_le ((Nat.pow_le_pow_right (by norm_num) hlength).trans_eq (by norm_num))
  rw [UInt64.toNat_ofNat_of_lt' hlt, encodeU64, ofListLE_toListLE_of_lt (by simpa using hlt),
    toListLE_ofListLE]

/-- **A nonce reads what the transcript records**: the bytes that it consumed spell, in the width
of the exchange, the nonce that the transcript absorbed. -/
theorem reads_bitzNonce (bits : ℕ) : BitzReads (bitzNonce bits) := by
  refine Reads.of_appended 1 (fun _ => ())
    (fun e entries => toListLE (Bitz.nonceWidth e.compactWork) (ofListLE (absorbed entries))) ?_
    (fun e e' hagree => by rw [hagree.2]) ?_
  · intro O e u last h
    obtain ⟨nonce, rest, hbytes, hlength, rfl⟩ := of_bitzNonce h
    refine ⟨[.absorbed _], rfl, rfl, rfl, rfl, ?_⟩
    have hle : nonce.length ≤ 8 := by
      rw [hlength, Bitz.nonceWidth]
      split <;> norm_num
    dsimp only
    rw [absorbed_absorbed, ← hlength, toListLE_ofListLE_encodeU64 hle, hbytes]
  · intro O O' e e' u u' last last' hagree h h' htranscript
    obtain ⟨nonce, rest, -, -, rfl⟩ := of_bitzNonce h
    obtain ⟨nonce', rest', -, -, rfl⟩ := of_bitzNonce h'
    exact ⟨htranscript, hagree.2⟩

/-- Sample one field element, with no proof of work (a turn of `Bitz.fields`). -/
def sampleField : Bitz.Step F128 :=
  get >>= fun e =>
    (e.transcript.sample 16 : Blake3Comp _) >>= fun p =>
      set { e with transcript := p.2 } >>= fun _ => Pure.pure (Bitz.fieldOfBytes p.1.toList)

/-- **A sample reads what the transcript records**: it consumes nothing, and returns the element
that the sampled bytes spell. -/
theorem reads_sampleField : BitzReads sampleField := by
  refine Reads.of_appended 1
    (fun entries => match entries with
      | [.sampled b] => Bitz.fieldOfBytes b
      | _ => 0)
    (fun _ _ => []) ?_ (fun _ _ _ => rfl) ?_
  · intro O e x last h
    have hresult : sampleField.result O e
        = .ok (Bitz.fieldOfBytes ((e.transcript.sample 16).runTables O).1.toList,
          { e with transcript := ((e.transcript.sample 16).runTables O).2 }) := rfl
    rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    exact ⟨[.sampled ((e.transcript.sample 16).runTables O).1.toList], rfl, rfl, rfl, rfl, rfl⟩
  · intro O O' e e' x x' last last' hagree h h' htranscript
    have hresult : ∀ (O : blake3.Tables) (e : Bitz.Exchange), sampleField.result O e
        = .ok (Bitz.fieldOfBytes ((e.transcript.sample 16).runTables O).1.toList,
          { e with transcript := ((e.transcript.sample 16).runTables O).2 }) := fun _ _ => rfl
    rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h h'
    rw [← h.2] at htranscript ⊢
    rw [← h'.2] at htranscript ⊢
    exact ⟨htranscript, hagree.2⟩

/-- **Absorbing a value reads what the transcript records**: it consumes nothing. -/
theorem reads_absorb (message : List UInt8) : BitzReads (RingSwitch.absorb message) := by
  have hresult : ∀ (O : blake3.Tables) (e : Bitz.Exchange), (RingSwitch.absorb message).result O e
      = .ok ((), { e with transcript := e.transcript.absorb message }) := fun _ _ => rfl
  refine Reads.of_appended 1 (fun _ => ()) (fun _ _ => []) ?_ (fun _ _ _ => rfl) ?_
  · intro O e u last h
    rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact ⟨[.absorbed message], rfl, rfl, rfl, rfl, rfl⟩
  · intro O O' e e' u u' last last' hagree h h' htranscript
    rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h h'
    rw [← h.2] at htranscript ⊢
    rw [← h'.2] at htranscript ⊢
    exact ⟨htranscript, hagree.2⟩

/-! ## The steps that are built from those -/

/-- **Samples read what the transcript records**: `count` field elements, one after another. -/
theorem reads_bitzFields (count : ℕ) : BitzReads (Bitz.fields count) := by
  induction count with
  | zero => exact Reads.pure _
  | succ count ih =>
    refine Reads.congr (step' := sampleField >>= fun x =>
      Bitz.fields count >>= fun rest => Pure.pure (x :: rest)) (fun O e => ?_) ?_
    · rw [Step.result_bind]
      rfl
    · exact Reads.bind reads_sampleField fun _ => Reads.bind ih fun _ => Reads.pure _

/-- **A block of challenges reads what the transcript records**: its nonce, and then its
samples. An empty block reads nothing. -/
theorem reads_bitzChallenge (coordinates : ℕ) : BitzReads (Bitz.challenge coordinates) := by
  by_cases hzero : coordinates = 0
  · unfold Bitz.challenge
    simp only [hzero, ↓reduceIte]
    exact Reads.pure _
  · refine Reads.congr (step' := bitzNonce (arity (3 * coordinates)) >>= fun _ =>
      Bitz.fields coordinates) (fun O e => ?_)
      (Reads.bind (reads_bitzNonce _) fun _ => reads_bitzFields _)
    unfold Bitz.challenge bitzNonce
    simp only [hzero, ↓reduceIte]
    rw [Step.result_bind, Step.result_get, Step.result_bind, Step.result_bind, Step.result_get]
    dsimp only
    cases readBytes (if e.compactWork = true then 2 else 8) e.bytes with
    | none => rfl
    | some p =>
      obtain ⟨nonce, rest⟩ := p
      simp only [Step.result_bind, RingSwitch.result_lift]
      cases (e.transcript.checkWork (arity (3 * coordinates))
        (UInt64.ofNat (ofListLE nonce))).runTables O <;> rfl

/-- One challenge reads what the transcript records. -/
theorem reads_bitzScalar : BitzReads Bitz.scalar :=
  Reads.bind (reads_bitzChallenge 1) fun _ => Reads.pure _

/-- An element read reads what the transcript records. -/
theorem reads_bitzField : BitzReads Bitz.field :=
  Reads.bind (reads_bitzRead 16) fun _ => Reads.pure _

/-- Integers read, each below a bound, read what the transcript records. -/
theorem reads_bitzIntegers (width bound count : ℕ) :
    BitzReads (Bitz.integers width bound count) := by
  induction count with
  | zero => exact Reads.pure _
  | succ count ih =>
    refine Reads.bind (Reads.bind (reads_bitzRead width) fun _ => Reads.pure _) fun first => ?_
    split
    · exact Reads.refuse
    · exact Reads.bind ih fun _ => Reads.pure _

/-- Sample a candidate of a prime (the start of a turn of `Bitz.prime`): 8 sampled bytes, with
their top and bottom bits set. -/
def sampleCandidate : Bitz.Step ℕ :=
  get >>= fun e =>
    (e.transcript.sample 8 : Blake3Comp _) >>= fun p =>
      set { e with transcript := p.2 } >>= fun _ => Pure.pure (Bitz.candidateOf p.1.toList)

/-- A candidate reads what the transcript records: it consumes nothing, and is the integer of the
sampled bytes. -/
theorem reads_sampleCandidate : BitzReads sampleCandidate := by
  have hresult : ∀ (O : blake3.Tables) (e : Bitz.Exchange), sampleCandidate.result O e
      = .ok (Bitz.candidateOf ((e.transcript.sample 8).runTables O).1.toList,
        { e with transcript := ((e.transcript.sample 8).runTables O).2 }) := fun _ _ => rfl
  refine Reads.of_appended 1
    (fun entries => match entries with
      | [.sampled b] => Bitz.candidateOf b
      | _ => 0)
    (fun _ _ => []) ?_ (fun _ _ _ => rfl) ?_
  · intro O e x last h
    rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    exact ⟨[.sampled ((e.transcript.sample 8).runTables O).1.toList], rfl, rfl, rfl, rfl, rfl⟩
  · intro O O' e e' x x' last last' hagree h h' htranscript
    rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h h'
    rw [← h.2] at htranscript ⊢
    rw [← h'.2] at htranscript ⊢
    exact ⟨htranscript, hagree.2⟩

/-- **A prime reads what the transcript records**: its candidates are samples, and the prime is
absorbed, which consumes nothing. -/
theorem reads_bitzPrime (earlier : List ℕ) (attempts : ℕ) :
    BitzReads (Bitz.prime earlier attempts) := by
  induction attempts with
  | zero => exact Reads.refuse
  | succ attempts ih =>
    refine Reads.congr (step' := sampleCandidate >>= fun candidate =>
      if (!earlier.contains candidate && Bitz.isPrime candidate) = true then
        RingSwitch.absorb (encodeU64 candidate) >>= fun _ => Pure.pure candidate
      else Bitz.prime earlier attempts) (fun O e => ?_) ?_
    · have hsample : sampleCandidate.result O e
          = .ok (Bitz.candidateOf ((e.transcript.sample 8).runTables O).1.toList,
            { e with transcript := ((e.transcript.sample 8).runTables O).2 }) := rfl
      rw [Step.result_bind sampleCandidate, hsample, Bitz.prime, Step.result_bind,
        Step.result_get]
      dsimp only
      rw [Step.result_bind, RingSwitch.result_lift]
      dsimp only
      split <;> rfl
    · refine Reads.bind reads_sampleCandidate fun candidate => ?_
      split
      · exact Reads.bind (reads_absorb _) fun _ => Reads.pure _
      · exact ih

/-- Primes, one after another, read what the transcript records. -/
theorem reads_bitzPrimes (attempts count : ℕ) (found : List ℕ) :
    BitzReads (Bitz.primes attempts count found) := by
  induction count generalizing found with
  | zero => exact Reads.pure _
  | succ count ih => exact Reads.bind (reads_bitzPrime _ _) fun _ => ih _

/-- Rounds of the product tree read what the transcript records. -/
theorem reads_bitzRounds (count : ℕ) : BitzReads (Bitz.rounds count) := by
  induction count with
  | zero => exact Reads.pure _
  | succ count ih =>
    exact Reads.bind (Reads.bind reads_bitzField fun _ => Reads.bind reads_bitzField fun _ =>
      Reads.bind reads_bitzScalar fun _ => Reads.pure _) fun _ => Reads.bind ih fun _ =>
        Reads.pure _

/-- A layer of the product tree reads what the transcript records. -/
theorem reads_bitzLayer (count : ℕ) : BitzReads (Bitz.layer count) := by
  refine Reads.bind (reads_bitzRounds _) fun _ => Reads.bind reads_bitzField fun _ =>
    Reads.bind reads_bitzField fun _ => Reads.bind reads_bitzScalar fun tau => ?_
  split
  · exact Reads.refuse
  · exact Reads.bind reads_bitzField fun _ => Reads.bind reads_bitzField fun _ =>
      Reads.bind reads_bitzScalar fun _ => Reads.pure _

/-- Layers of the product tree read what the transcript records. -/
theorem reads_bitzLayers (counts : List ℕ) : BitzReads (Bitz.layers counts) := by
  induction counts with
  | nil => exact Reads.pure _
  | cons count counts ih =>
    exact Reads.bind (reads_bitzLayer _) fun _ => Reads.bind ih fun _ => Reads.pure _

/-- **The exchange of the reduction reads what its transcript records**: two accepted runs against
the same oracles, from states that agree, whose histories at the end are comparable, consumed the
same stream. -/
theorem reads_bitzExchange (attempts : ℕ) (layout : BitzLayout) (fits : List ℕ → Bool) :
    BitzReads (Bitz.exchange attempts layout fits) := by
  refine Reads.bind (reads_bitzIntegers _ _ _) fun folds =>
    Reads.bind (reads_bitzIntegers _ _ _) fun _ => Reads.bind (reads_bitzPrimes _ _ _) fun _ =>
      Reads.bind (reads_bitzIntegers _ _ _) fun _ => ?_
  split
  · exact Reads.refuse
  · exact Reads.bind (reads_bitzChallenge _) fun _ => Reads.bind (reads_bitzLayers _) fun _ =>
      Reads.bind (reads_bitzChallenge _) fun _ => Reads.ended _ _ fun O s b last h => by
        rw [Step.result_refuse] at h
        exact absurd h (by simp)

/-- **An accepted exchange of the reduction used its stream up.** -/
theorem bytes_of_bitzExchange {O : blake3.Tables} {attempts : ℕ} {layout : BitzLayout}
    {fits : List ℕ → Bool} {e last : Bitz.Exchange} {messages : Bitz.Messages}
    (h : (Bitz.exchange attempts layout fits).result O e = .ok (messages, last)) :
    last.bytes = [] := by
  unfold Bitz.exchange at h
  obtain ⟨_, _, -, h⟩ := Step.of_result_bind h
  obtain ⟨_, _, -, h⟩ := Step.of_result_bind h
  obtain ⟨_, _, -, h⟩ := Step.of_result_bind h
  obtain ⟨_, _, -, h⟩ := Step.of_result_bind h
  split at h
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)
  · obtain ⟨_, _, -, h⟩ := Step.of_result_bind h
    obtain ⟨_, _, -, h⟩ := Step.of_result_bind h
    obtain ⟨_, mid, -, h⟩ := Step.of_result_bind h
    rw [Step.result_bind, Step.result_get] at h
    dsimp only at h
    split at h
    · rename_i hempty
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      simpa using hempty
    · rw [Step.result_refuse] at h
      exact absurd h (by simp)

/-- **Two runs of the reduction that absorb the same were on the same stream.** For a layout and
a circuit transcript, if the exchange of the reduction accepts two proofs with the same root,
seed of the mixer and binding evaluations, and leaves the same transcript, the two proofs have
the same reduction stream. -/
theorem reduction_eq_of_runExchange {O : blake3.Tables} {attempts : ℕ} {layout : BitzLayout}
    {fits : List ℕ → Bool} {frame : Vector UInt8 6} {compactWork : Bool} {proof proof' : Proof}
    {circuit : Transcript} {output output' : Bitz.Output}
    (h : (Bitz.runExchange attempts layout fits frame compactWork proof circuit).runTables O
      = .ok output)
    (h' : (Bitz.runExchange attempts layout fits frame compactWork proof' circuit).runTables O
      = .ok output')
    (hroot : proof.root = proof'.root) (hseed : proof.mixerSeed = proof'.mixerSeed)
    (hvalues : proof.bindingValues = proof'.bindingValues)
    (htranscript : output.transcript = output'.transcript) :
    proof.reduction = proof'.reduction := by
  rw [Bitz.runTables_runExchange] at h h'
  generalize (circuit.sample 32).runTables O = first at h h'
  obtain ⟨context, sampled⟩ := first
  dsimp only at h h'
  split at h
  · rename_i messages last hresult
    split at h'
    · rename_i messages' last' hresult'
      rw [Except.ok.injEq] at h h'
      have hheader : Bitz.header context proof layout.grid frame compactWork
          = Bitz.header context proof' layout.grid frame compactWork := by
        simp only [Bitz.header, hroot, hseed, hvalues]
      rw [hheader] at hresult
      rw [← h, ← h'] at htranscript
      have hbytes := (reads_bitzExchange attempts layout fits).bytes_eq (by exact ⟨rfl, rfl⟩)
        hresult hresult' (congrArg Transcript.history htranscript) (bytes_of_bitzExchange hresult)
        (bytes_of_bitzExchange hresult')
      exact hbytes
    · exact absurd h' (by simp)
  · exact absurd h (by simp)

end PQZcash.Hinoki.Encoding
