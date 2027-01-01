module

public import PQZcash.Hinoki.Complete.BitzTree
public import PQZcash.Hinoki.Complete.Mirror

@[expose] public section

/-!
# Completeness of the BitZ reduction: the exchange

The honest prover of the BitZ reduction's exchange (`Bitz.exchange`), as a step over the
verifier's own exchange that writes where the verifier reads (`Complete/Mirror.lean`). It sends
the honest folds and quotients (`Complete/BitzIntegers.lean`), samples the primes as the verifier
does, and sends the honest layers of the product tree (`Complete/BitzTree.lean`) for the
challenges that the transcript gives, with a passing nonce before each block of challenges.

* `honestExchange`, from `honestIntegers`, `honestChallenge`, `honestScalar`, `honestRoundStep`,
  `honestRoundsStep`, `honestLayerStep` and `honestLayersStep`.
* `MirrorLast.exchange`: the verifier's exchange, on the bytes that the prover sent, accepts
  with the prover's messages and uses the bytes up.
* `Outcome.exchange`: the prover's messages are the honest ones (`HonestMessages`), or the prover
  stopped where an honest prover can be stopped (`BitzStuck`): no nonce passes a proof of work,
  a sacrifice challenge was zero, or the candidates of a prime met their limit
  (`Bitz.primeAttempts`).

The search for primes and the samples of challenges do not look at the stream (`Blind`), so the
prover runs the verifier's own.

## What is not proved here

The claim that the stage leaves, and the stage from the circuit transcript: they are in
`Complete/BitzStage.lean`.
-/

namespace PQZcash.Hinoki.Complete.BitzExchange
open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Bitz PQZcash.Hinoki.Bitz.ProductTree
open _root_.Polynomial
open PQZcash.Hinoki.Step (refuse)

/-- The proof of work of `bits` bits passes after the transcript `t` on the nonce `nonce`. -/
def WorkPasses (O : blake3.Tables) (t : Transcript) (bits : ℕ) (nonce : List UInt8) : Prop :=
  ((t.checkWork bits (UInt64.ofNat (ofListLE nonce))).runTables O).isSome = true

/-- The width of a nonce on the stream of the reduction. -/
def nonceWidth (e : Exchange) : ℕ := if e.compactWork then 2 else 8

/-- **No nonce passes a proof of work** at the state `s`: for some block of challenges, no nonce
of the stream's width passes the proof of work of the block (`Bitz.challenge`) after the state's
transcript. -/
def NoWork (O : blake3.Tables) (s : Exchange) : Prop :=
  ∃ coordinates, 0 < coordinates ∧ ¬∃ nonce : List UInt8, nonce.length = nonceWidth s
    ∧ WorkPasses O s.transcript (arity (3 * coordinates)) nonce

/-- **The challenge of a sacrifice was zero**: the state's transcript is one after a sample of 16
bytes that is zero as a field element. The verifier refuses it (`Bitz.layer`). -/
def ZeroSacrifice (O : blake3.Tables) (s : Exchange) : Prop :=
  ∃ (t : Transcript) (bytes : Vector UInt8 16),
    (t.sample 16).runTables O = (bytes, s.transcript) ∧ fieldOfBytes bytes.toList = 0

/-- **The candidates of a prime met their limit**: the state is where the search for a prime
(`Bitz.prime`), within `Bitz.primeAttempts` candidates, stopped. `Limits.primeError_le` bounds how
often that happens. -/
def PrimeLimit (O : blake3.Tables) (s : Exchange) : Prop :=
  ∃ (earlier : List ℕ) (e0 : Exchange), (prime earlier primeAttempts).result O e0 = .error s

/-- **Where an honest prover of the BitZ reduction can be stopped**: where no nonce passes a proof
of work, after a sacrifice challenge that is zero, or where the candidates of a prime met their
limit. -/
def BitzStuck (O : blake3.Tables) (s : Exchange) : Prop :=
  NoWork O s ∨ ZeroSacrifice O s ∨ PrimeLimit O s

/-- The exchange of the BitZ reduction holds the reduction stream, and an honest prover of it can
be stopped where `BitzStuck` says. -/
instance bitzMirrored : Mirrored Exchange where
  bytes := Exchange.bytes
  withBytes e b := { e with bytes := b }
  stuck := BitzStuck

/-- The stream of a state of the exchange is its reduction stream. -/
@[simp] theorem stream_bytes (e : Exchange) : Mirrored.bytes e = e.bytes := rfl

/-- A state of the exchange with another stream. -/
@[simp] theorem stream_withBytes (e : Exchange) (b : List UInt8) :
    Mirrored.withBytes e b = { e with bytes := b } := rfl

/-- The prover sends a message: its bytes go on the stream, and the transcript absorbs them. -/
def honestBytes (message : List UInt8) : Bitz.Step (List UInt8) :=
  modify (fun e => { e with
    bytes := e.bytes ++ message
    transcript := e.transcript.absorb message }) >>= fun _ => Pure.pure message

/-- What sending a message leaves. -/
theorem result_honestBytes (O : blake3.Tables) (message : List UInt8) (e : Exchange) :
    (honestBytes message).result O e = .ok (message, { e with
      bytes := e.bytes ++ message
      transcript := e.transcript.absorb message }) := rfl

/-- Sending a message is followed by reading a message of its length. -/
theorem Mirror.read (O : blake3.Tables) (message : List UInt8) :
    Mirror O (honestBytes message) (Bitz.read message.length) := by
  intro e a e' h
  rw [result_honestBytes, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨message, rfl, fun rest => ?_⟩
  simp only [stream_withBytes]
  unfold Bitz.read
  rw [Step.result_bind, Step.result_get]
  dsimp only
  rw [readBytes_append]
  dsimp only
  rw [Step.result_bind, Pallas.result_set]
  rfl

/-- What a result of a step of the reduction is with the stream set to `b`. -/
def rebytes {α : Type} (b : List UInt8) :
    Except Exchange (α × Exchange) → Except Exchange (α × Exchange)
  | .ok (a, e') => .ok (a, { e' with bytes := b })
  | .error s => .error { s with bytes := b }

/-- **A step that does not look at the stream**: from a state with any stream, it does what it
does from the state, and leaves that stream. -/
def Blind {α : Type} (O : blake3.Tables) (step : Bitz.Step α) : Prop :=
  ∀ (e : Exchange) (b : List UInt8),
    step.result O { e with bytes := b } = rebytes b (step.result O e)

/-- A value that is returned does not look at the stream. -/
theorem Blind.pure (O : blake3.Tables) {α : Type} (a : α) :
    Blind O (Pure.pure a : Bitz.Step α) := fun _ _ => rfl

/-- A refusal does not look at the stream. -/
theorem Blind.refuse (O : blake3.Tables) {α : Type} : Blind O (refuse : Bitz.Step α) :=
  fun _ _ => rfl

/-- Two steps in sequence that do not look at the stream do not look at it. -/
theorem Blind.bind {O : blake3.Tables} {α β : Type} {p : Bitz.Step α} {q : α → Bitz.Step β}
    (hp : Blind O p) (hq : ∀ a, Blind O (q a)) : Blind O (p >>= q) := by
  intro e b
  rw [Step.result_bind, Step.result_bind, hp]
  rcases p.result O e with s | ⟨a, e'⟩
  · rfl
  · exact hq a e' b

/-- A choice between two steps that do not look at the stream does not look at it. -/
theorem Blind.ite {O : blake3.Tables} {α : Type} {c : Prop} [Decidable c] {p q : Bitz.Step α}
    (hp : Blind O p) (hq : Blind O q) : Blind O (if c then p else q) := by
  split
  · exact hp
  · exact hq

/-- **A step that does not look at the stream is followed by itself**, and sends nothing. -/
theorem Mirror.ofBlind {O : blake3.Tables} {α : Type} {step : Bitz.Step α} (h : Blind O step) :
    Mirror O step step := by
  intro e a e' hp
  refine ⟨[], ?_, fun rest => ?_⟩
  · have := h e e.bytes
    rw [hp] at this
    simp only [rebytes, Except.ok.injEq, Prod.mk.injEq] at this
    rw [stream_bytes, stream_bytes, List.append_nil]
    rw [this.2]
  · simp only [stream_withBytes, List.nil_append]
    rw [h e rest, hp]
    rfl

/-- Sampling one more field element: a sample of 16 bytes, and the rest. -/
theorem result_fields_succ (O : blake3.Tables) (k : ℕ) (e : Exchange) {bytes : Vector UInt8 16}
    {sampled : Transcript} (hs : (e.transcript.sample 16).runTables O = (bytes, sampled)) :
    (Bitz.fields (k + 1)).result O e
      = ((Bitz.fields k >>= fun rest => Pure.pure (fieldOfBytes bytes.toList :: rest)) :
            Bitz.Step _).result O { e with transcript := sampled } := by
  rw [Bitz.fields, Step.result_bind, Step.result_get]
  dsimp only
  rw [Step.result_bind, Pallas.result_lift, hs]
  dsimp only
  rw [Step.result_bind, Pallas.result_set]

/-- Sampling field elements does not look at the stream. -/
theorem blind_fields (O : blake3.Tables) : ∀ k, Blind O (Bitz.fields k)
  | 0 => Blind.pure O _
  | k + 1 => by
    intro e b
    obtain ⟨⟨bytes, sampled⟩, hs⟩ : ∃ p, (e.transcript.sample 16).runTables O = p := ⟨_, rfl⟩
    rw [result_fields_succ O k { e with bytes := b } hs, result_fields_succ O k e hs]
    exact (Blind.bind (blind_fields O k) fun rest => Blind.pure O _)
      { e with transcript := sampled } b

/-- A prime within one more candidate: the candidate that a sample of 8 bytes gives, if it is new
and passes the test, and the search within one candidate fewer if not. -/
theorem result_prime_succ (O : blake3.Tables) (earlier : List ℕ) (n : ℕ) (e : Exchange)
    {bytes : Vector UInt8 8} {sampled : Transcript}
    (hs : (e.transcript.sample 8).runTables O = (bytes, sampled)) :
    (Bitz.prime earlier (n + 1)).result O e
      = if (!earlier.contains (candidateOf bytes.toList)
            && isPrime (candidateOf bytes.toList)) = true then
          .ok (candidateOf bytes.toList,
            { e with transcript := sampled.absorb (encodeU64 (candidateOf bytes.toList)) })
        else (Bitz.prime earlier n).result O { e with transcript := sampled } := by
  rw [Bitz.prime, Step.result_bind, Step.result_get]
  dsimp only
  rw [Step.result_bind, Pallas.result_lift, hs]
  dsimp only
  split
  · rw [Step.result_bind, Pallas.result_set]
    rfl
  · rw [Step.result_bind, Pallas.result_set]

/-- The search for a prime does not look at the stream. -/
theorem blind_prime (O : blake3.Tables) (earlier : List ℕ) : ∀ n, Blind O (Bitz.prime earlier n)
  | 0 => Blind.refuse O
  | n + 1 => by
    intro e b
    obtain ⟨⟨bytes, sampled⟩, hs⟩ : ∃ p, (e.transcript.sample 8).runTables O = p := ⟨_, rfl⟩
    rw [result_prime_succ O earlier n { e with bytes := b } hs,
      result_prime_succ O earlier n e hs]
    split
    · rfl
    · exact blind_prime O earlier n { e with transcript := sampled } b

/-- The search for primes does not look at the stream. -/
theorem blind_primes (O : blake3.Tables) (attempts : ℕ) :
    ∀ count found, Blind O (Bitz.primes attempts count found)
  | 0, _ => Blind.pure O _
  | count + 1, found =>
    Blind.bind (blind_prime O found attempts) fun _ => blind_primes O attempts count _

/-- The prover sends an integer of `width` bytes, least significant first. -/
def honestInteger (width v : ℕ) : Bitz.Step ℕ :=
  honestBytes (toListLE width v) >>= fun bytes => Pure.pure (ofListLE bytes)

/-- Sending an integer is followed by reading one of the same width. -/
theorem Mirror.integer (O : blake3.Tables) (width v : ℕ) :
    Mirror O (honestInteger width v) (Bitz.integer width) := by
  have h := Mirror.read O (toListLE width v)
  rw [length_toListLE] at h
  exact Mirror.bind h fun _ => Mirror.pure O _

/-- What sending an integer leaves. -/
theorem result_honestInteger (O : blake3.Tables) (width v : ℕ) (e : Exchange) :
    (honestInteger width v).result O e = .ok (ofListLE (toListLE width v), { e with
      bytes := e.bytes ++ toListLE width v
      transcript := e.transcript.absorb (toListLE width v) }) := rfl

/-- The prover sends `count` integers of `width` bytes, one after another, the first `count` of
`vs`; one of `bound` or more is refused, as the verifier refuses it. -/
def honestIntegers (width bound : ℕ) : ℕ → List ℕ → Bitz.Step (List ℕ)
  | 0, _ => Pure.pure []
  | count + 1, vs =>
    honestInteger width (vs.headD 0) >>= fun first =>
      if bound ≤ first then refuse
      else honestIntegers width bound count vs.tail >>= fun rest => Pure.pure (first :: rest)

/-- Sending integers is followed by reading as many of the same width and bound. -/
theorem Mirror.integers (O : blake3.Tables) (width bound : ℕ) :
    ∀ (count : ℕ) (vs : List ℕ),
      Mirror O (honestIntegers width bound count vs) (Bitz.integers width bound count)
  | 0, _ => Mirror.pure O _
  | count + 1, _ =>
    Mirror.bind (Mirror.integer O width _) fun _ =>
      Mirror.ite (Mirror.refuse O _) (Mirror.bind (Mirror.integers O width bound count _) fun _ =>
        Mirror.pure O _)

/-- **Integers below the bound that fit their width are sent as they are**, and the verifier does
not refuse them. -/
theorem Outcome.integers (O : blake3.Tables) (width bound : ℕ) :
    ∀ (vs : List ℕ) (e : Exchange), (∀ v ∈ vs, v < bound ∧ v < 256 ^ width) →
      Outcome O (honestIntegers width bound vs.length vs) e fun r _ => r = vs
  | [], e, _ => Outcome.of_ok (Step.result_pure _ O e) rfl
  | v :: vs, e, h => by
    obtain ⟨hb, hw⟩ := h v List.mem_cons_self
    rw [List.length_cons, honestIntegers]
    refine Outcome.bind (Outcome.of_ok (result_honestInteger O width _ e)
      (post := fun r _ => r = v) (ofListLE_toListLE_of_lt hw)) fun first e1 hfirst => ?_
    rw [hfirst]
    simp only [show ¬ bound ≤ v by omega, ↓reduceIte, List.tail_cons]
    refine Outcome.bind (Outcome.integers O width bound vs e1 fun w hwm =>
      h w (List.mem_cons_of_mem _ hwm)) fun rest e2 hrest =>
        Outcome.of_ok (Step.result_pure _ O e2) (by rw [hrest])

/-- The prover sends a field element. -/
def honestField (v : F128) : Bitz.Step F128 :=
  honestBytes (fieldBytes v) >>= fun bytes => Pure.pure (fieldOfBytes bytes)

/-- Sending a field element is followed by reading one. -/
theorem Mirror.field (O : blake3.Tables) (v : F128) : Mirror O (honestField v) Bitz.field := by
  have h := Mirror.read O (fieldBytes v)
  rw [show (fieldBytes v).length = 16 from length_toListLE _ _] at h
  exact Mirror.bind h fun _ => Mirror.pure O _

/-- What sending a field element leaves. -/
theorem result_honestField (O : blake3.Tables) (v : F128) (e : Exchange) :
    (honestField v).result O e = .ok (v, { e with
      bytes := e.bytes ++ fieldBytes v
      transcript := e.transcript.absorb (fieldBytes v) }) := by
  show Except.ok (fieldOfBytes (fieldBytes v), _) = _
  rw [fieldOfBytes_fieldBytes]

open Classical in
/-- **The prover's block of challenges** (`Bitz.challenge`): a nonce of the stream's width that
passes the proof of work goes on the stream, and the transcript samples the challenges after it.
If no nonce passes, the prover stops there. -/
noncomputable def honestChallenge (O : blake3.Tables) (coordinates : ℕ) : Bitz.Step (List F128) :=
  if coordinates = 0 then Pure.pure []
  else
    get >>= fun e =>
      if h : ∃ nonce : List UInt8, nonce.length = nonceWidth e
          ∧ WorkPasses O e.transcript (arity (3 * coordinates)) nonce then
        match (e.transcript.checkWork (arity (3 * coordinates))
            (UInt64.ofNat (ofListLE (Classical.choose h)))).runTables O with
        | some checked =>
          set { e with bytes := e.bytes ++ Classical.choose h, transcript := checked } >>= fun _ =>
            Bitz.fields coordinates
        | none => throw e
      else throw e

/-- A step that does not look at the stream leaves it as it was. -/
theorem Blind.bytes {O : blake3.Tables} {α : Type} {step : Bitz.Step α} (h : Blind O step)
    {e e' : Exchange} {a : α} (hp : step.result O e = .ok (a, e')) : e'.bytes = e.bytes := by
  have := h e e.bytes
  rw [hp] at this
  simp only [rebytes, Except.ok.injEq, Prod.mk.injEq] at this
  rw [this.2]

/-- **A block of challenges is followed by the verifier's**: the nonce that the prover sent passes
the verifier's proof of work, and the samples after it are the same. -/
theorem Mirror.challenge (O : blake3.Tables) (coordinates : ℕ) :
    Mirror O (honestChallenge O coordinates) (Bitz.challenge coordinates) := by
  unfold honestChallenge Bitz.challenge
  split
  · exact Mirror.pure O _
  · intro e a e' hp
    rw [Step.result_bind, Step.result_get] at hp
    dsimp only at hp
    split at hp
    · rename_i h
      obtain ⟨hlength, hpass⟩ := Classical.choose_spec h
      split at hp
      · rename_i checked hchecked
        rw [Step.result_bind, Pallas.result_set] at hp
        dsimp only at hp
        refine ⟨Classical.choose h, ?_, fun rest => ?_⟩
        · rw [stream_bytes, stream_bytes, Blind.bytes (blind_fields O coordinates) hp]
        · simp only [stream_withBytes]
          rw [Step.result_bind, Step.result_get]
          dsimp only
          have hw : (if e.compactWork = true then 2 else 8) = (Classical.choose h).length := by
            rw [hlength]; rfl
          rw [hw, readBytes_append]
          dsimp only
          rw [Step.result_bind, Pallas.result_lift, hchecked]
          dsimp only
          rw [Step.result_bind, Pallas.result_set]
          dsimp only
          have hb := blind_fields O coordinates
            { e with bytes := e.bytes ++ Classical.choose h, transcript := checked } rest
          rw [hp] at hb
          exact hb
      · rw [Pallas.result_throw] at hp
        exact absurd hp (by simp)
    · rw [Pallas.result_throw] at hp
      exact absurd hp (by simp)

/-- Where an honest prover of the exchange can be stopped. -/
@[simp] theorem stream_stuck (O : blake3.Tables) (s : Exchange) :
    Mirrored.stuck O s = BitzStuck O s := rfl

/-- Sampling field elements never refuses. -/
theorem fields_ok (O : blake3.Tables) :
    ∀ (k : ℕ) (e : Exchange), ∃ r e', (Bitz.fields k).result O e = .ok (r, e')
  | 0, e => ⟨[], e, rfl⟩
  | k + 1, e => by
    obtain ⟨⟨bytes, sampled⟩, hs⟩ : ∃ p, (e.transcript.sample 16).runTables O = p := ⟨_, rfl⟩
    obtain ⟨r, e', h⟩ := fields_ok O k { e with transcript := sampled }
    refine ⟨fieldOfBytes bytes.toList :: r, e', ?_⟩
    rw [result_fields_succ O k e hs, Step.result_bind, h]
    rfl

/-- **The prover's block of challenges** has a challenge for each coordinate, or stops where no
nonce passes the proof of work. -/
theorem Outcome.challenge (O : blake3.Tables) (coordinates : ℕ) (e : Exchange) :
    Outcome O (honestChallenge O coordinates) e fun r _ => r.length = coordinates := by
  unfold honestChallenge
  split
  · rename_i h0
    exact Outcome.of_ok (Step.result_pure _ O e) (by rw [h0]; rfl)
  · rename_i h0
    refine Outcome.get_bind ?_
    split
    · rename_i h
      obtain ⟨hlength, hpass⟩ := Classical.choose_spec h
      split
      · rename_i checked hchecked
        refine Outcome.bind (Outcome.of_ok (Pallas.result_set _ e) (post := fun _ _ => True)
          trivial) fun _ e1 _ => ?_
        obtain ⟨r, e2, hr⟩ := fields_ok O coordinates e1
        exact Outcome.of_ok hr (length_of_fields hr)
      · rename_i hnone
        exfalso
        unfold WorkPasses at hpass
        have h2 : ∀ o : Option Transcript, o = none → o.isSome = true → False := by
          intro o ho; simp [ho]
        exact h2 _ hnone hpass
    · rename_i h
      exact .inr ⟨e, Pallas.result_throw e e, .inl ⟨coordinates, Nat.pos_of_ne_zero h0, h⟩⟩

/-- The prover's single challenge, behind its proof of work (`Bitz.scalar`). -/
noncomputable def honestScalar (O : blake3.Tables) : Bitz.Step F128 :=
  honestChallenge O 1 >>= fun block => Pure.pure (block.headD 0)

/-- The prover's single challenge is followed by the verifier's. -/
theorem Mirror.scalar (O : blake3.Tables) : Mirror O (honestScalar O) Bitz.scalar :=
  Mirror.bind (Mirror.challenge O 1) fun _ => Mirror.pure O _

/-- **A challenge that the transcript sampled**: the state's transcript is one after a sample of 16
bytes, and the challenge is the field element that they spell. -/
def Sampled (O : blake3.Tables) (x : F128) (s : Exchange) : Prop :=
  ∃ (t : Transcript) (bytes : Vector UInt8 16),
    (t.sample 16).runTables O = (bytes, s.transcript) ∧ x = fieldOfBytes bytes.toList

/-- The prover's single challenge is one that the transcript sampled, or the prover stops where
no nonce passes the proof of work. -/
theorem Outcome.scalar (O : blake3.Tables) (e : Exchange) :
    Outcome O (honestScalar O) e (Sampled O) := by
  unfold honestScalar honestChallenge
  simp only [one_ne_zero, ↓reduceIte]
  refine Outcome.bind (mid := fun r s => Sampled O (r.headD 0) s) ?_ fun r s h =>
    Outcome.of_ok (Step.result_pure _ O s) h
  refine Outcome.get_bind ?_
  split
  · rename_i h
    obtain ⟨hlength, hpass⟩ := Classical.choose_spec h
    split
    · rename_i checked hchecked
      refine Outcome.bind (Outcome.of_ok (Pallas.result_set _ e) (post := fun _ _ => True)
        trivial) fun _ e1 _ => ?_
      obtain ⟨⟨bytes, sampled⟩, hs⟩ : ∃ p, (e1.transcript.sample 16).runTables O = p := ⟨_, rfl⟩
      exact Outcome.of_ok (result_fields_succ O 0 e1 hs) ⟨e1.transcript, bytes, hs, rfl⟩
    · rename_i hnone
      exfalso
      unfold WorkPasses at hpass
      have h2 : ∀ o : Option Transcript, o = none → o.isSome = true → False := by
        intro o ho; simp [ho]
      exact h2 _ hnone hpass
  · rename_i h
    exact .inr ⟨e, Pallas.result_throw e e, .inl ⟨1, Nat.one_pos, h⟩⟩

/-- The prover's round: the masked endpoint and leading coefficient of `q`, and the challenge. -/
noncomputable def honestRoundStep (O : blake3.Tables) (masks : ℕ → F128) (q : F128[X]) (y : F128)
    (word : ℕ) : Bitz.Step Round :=
  honestField (honestEndpoint q y + masks word) >>= fun endpoint =>
    honestField (q.coeff 2 + masks (word + 1)) >>= fun high =>
      honestScalar O >>= fun challenge =>
        Pure.pure { endpoint := endpoint, high := high, challenge := challenge }

/-- The prover's round is followed by the verifier's (`Bitz.round`). -/
theorem Mirror.round (O : blake3.Tables) (masks : ℕ → F128) (q : F128[X]) (y : F128) (word : ℕ) :
    Mirror O (honestRoundStep O masks q y word) Bitz.round :=
  Mirror.bind (Mirror.field O _) fun _ => Mirror.bind (Mirror.field O _) fun _ =>
    Mirror.bind (Mirror.scalar O) fun _ => Mirror.pure O _

/-- The prover's round is the honest round (`honestRound`) for its challenge. -/
theorem Outcome.round (O : blake3.Tables) (masks : ℕ → F128) (q : F128[X]) (y : F128) (word : ℕ)
    (e : Exchange) :
    Outcome O (honestRoundStep O masks q y word) e fun r _ =>
      r = honestRound masks q y r.challenge word := by
  unfold honestRoundStep
  refine Outcome.bind (Outcome.of_ok (result_honestField O _ e)
    (post := fun v _ => v = honestEndpoint q y + masks word) rfl) fun endpoint e1 h1 => ?_
  refine Outcome.bind (Outcome.of_ok (result_honestField O _ e1)
    (post := fun v _ => v = q.coeff 2 + masks (word + 1)) rfl) fun high e2 h2 => ?_
  refine Outcome.bind (Outcome.scalar O e2) fun challenge e3 _ => ?_
  refine Outcome.of_ok (Step.result_pure _ O e3) ?_
  rw [h1, h2]
  rfl

/-- The prover's rounds of a layer: `count` of them, for the two halves of the table below and
the coordinates of the point, the last first. -/
noncomputable def honestRoundsStep (O : blake3.Tables) (masks : ℕ → F128) :
    ℕ → (ℕ → F128) → (ℕ → F128) → List F128 → ℕ → Bitz.Step (List Round)
  | 0, _, _, _, _ => Pure.pure []
  | count + 1, left, right, ys, word =>
    honestRoundStep O masks (roundSum left right ys.tail) (ys.headD 0) word >>= fun first =>
      honestRoundsStep O masks count (bindTop first.challenge ys.tail.length left)
          (bindTop first.challenge ys.tail.length right) ys.tail (word + 2) >>= fun rest =>
        Pure.pure (first :: rest)

/-- The prover's rounds are followed by the verifier's (`Bitz.rounds`). -/
theorem Mirror.rounds (O : blake3.Tables) (masks : ℕ → F128) :
    ∀ (count : ℕ) (left right : ℕ → F128) (ys : List F128) (word : ℕ),
      Mirror O (honestRoundsStep O masks count left right ys word) (Bitz.rounds count)
  | 0, _, _, _, _ => Mirror.pure O _
  | count + 1, _, _, _, word =>
    Mirror.bind (Mirror.round O masks _ _ word) fun _ =>
      Mirror.bind (Mirror.rounds O masks count _ _ _ _) fun _ => Mirror.pure O _

/-- **The prover's rounds are the honest rounds** (`honestRounds`) for the challenges that the
transcript gave, a round for each coordinate, or the prover stops where no nonce passes. -/
theorem Outcome.rounds (O : blake3.Tables) (masks : ℕ → F128) :
    ∀ (ys : List F128) (left right : ℕ → F128) (word : ℕ) (e : Exchange),
      Outcome O (honestRoundsStep O masks ys.length left right ys word) e fun r _ =>
        r = honestRounds masks left right ys (r.map (·.challenge)) word
          ∧ r.length = ys.length
  | [], _, _, _, e => Outcome.of_ok (Step.result_pure _ O e) ⟨by simp [honestRounds], rfl⟩
  | y :: ys, left, right, word, e => by
    rw [List.length_cons, honestRoundsStep]
    refine Outcome.bind (Outcome.round O masks _ _ word e) fun first e1 h1 => ?_
    refine Outcome.bind (Outcome.rounds O masks ys _ _ (word + 2) e1) fun rest e2 h2 => ?_
    refine Outcome.of_ok (Step.result_pure _ O e2) ⟨?_, by simp [h2.2]⟩
    rw [List.map_cons, honestRounds]
    simp only [List.tail_cons, List.headD_cons] at h1 h2 ⊢
    rw [← h1, ← h2.1]

/-- **The prover's layer** of `count` rounds: the rounds, the two children at the challenges masked
by the first two words of the layer's end, the sacrifice challenge, which stops the prover if it
is zero as it stops the verifier, the two differences of the sacrifice, and the join. -/
noncomputable def honestLayerStep (O : blake3.Tables) (masks below : ℕ → F128) (count : ℕ)
    (ys : List F128) (word start : ℕ) : Bitz.Step Layer :=
  honestRoundsStep O masks count below (fun i => below (i + 2 ^ ys.length)) ys word
    >>= fun rounds =>
    honestField (extension below (rounds.map (·.challenge)) + masks start) >>= fun left =>
      honestField (extension (fun i => below (i + 2 ^ ys.length)) (rounds.map (·.challenge))
          + masks (start + 1)) >>= fun right =>
        honestScalar O >>= fun tau =>
          if tau = 0 then refuse
          else
            honestField (masks start + tau * masks (start + 3)) >>= fun first =>
              honestField (masks (start + 1) + masks (start + 4)) >>= fun second =>
                honestScalar O >>= fun join =>
                  Pure.pure
                    { rounds := rounds, left := left, right := right, tau := tau, first := first,
                      second := second, join := join }

/-- The prover's layer is followed by the verifier's (`Bitz.layer`). -/
theorem Mirror.layer (O : blake3.Tables) (masks below : ℕ → F128) (count : ℕ) (ys : List F128)
    (word start : ℕ) :
    Mirror O (honestLayerStep O masks below count ys word start) (Bitz.layer count) :=
  Mirror.bind (Mirror.rounds O masks count _ _ ys word) fun _ =>
    Mirror.bind (Mirror.field O _) fun _ => Mirror.bind (Mirror.field O _) fun _ =>
      Mirror.bind (Mirror.scalar O) fun _ => Mirror.ite (Mirror.refuse O _)
        (Mirror.bind (Mirror.field O _) fun _ => Mirror.bind (Mirror.field O _) fun _ =>
          Mirror.bind (Mirror.scalar O) fun _ => Mirror.pure O _)

/-- **The prover's layer is the honest layer** (`honestLayer`) for the challenges that the
transcript gave, or the prover stops where no nonce passes or where the sacrifice challenge is
zero. -/
theorem Outcome.layer (O : blake3.Tables) (masks below : ℕ → F128) (ys : List F128)
    (word start : ℕ) (e : Exchange) :
    Outcome O (honestLayerStep O masks below ys.length ys word start) e fun r _ =>
      r = honestLayer masks below ys (r.rounds.map (·.challenge)) r.tau r.join word start
        ∧ (r.rounds.map (·.challenge)).length = ys.length := by
  unfold honestLayerStep
  refine Outcome.bind (Outcome.rounds O masks ys _ _ word e) fun rounds e1 h1 => ?_
  refine Outcome.bind (Outcome.of_ok (result_honestField O _ e1)
    (post := fun v _ => v = extension below (rounds.map (·.challenge)) + masks start) rfl)
    fun left e2 h2 => ?_
  refine Outcome.bind (Outcome.of_ok (result_honestField O _ e2)
    (post := fun v _ => v = extension (fun i => below (i + 2 ^ ys.length))
      (rounds.map (·.challenge)) + masks (start + 1)) rfl) fun right e3 h3 => ?_
  refine Outcome.bind (Outcome.scalar O e3) fun tau e4 h4 => ?_
  split
  · rename_i htau
    rw [htau] at h4
    obtain ⟨t, bytes, hs, hx⟩ := h4
    exact .inr ⟨e4, Step.result_refuse O e4, .inr (.inl ⟨t, bytes, hs, hx.symm⟩)⟩
  · refine Outcome.bind (Outcome.of_ok (result_honestField O _ e4)
      (post := fun v _ => v = masks start + tau * masks (start + 3)) rfl) fun first e5 h5 => ?_
    refine Outcome.bind (Outcome.of_ok (result_honestField O _ e5)
      (post := fun v _ => v = masks (start + 1) + masks (start + 4)) rfl) fun second e6 h6 => ?_
    refine Outcome.bind (Outcome.scalar O e6) fun join e7 _ => ?_
    refine Outcome.of_ok (Step.result_pure _ O e7) ⟨?_, ?_⟩
    · rw [h2, h3, h5, h6]
      simp only [honestLayer]
      rw [← h1.1]
    · rw [List.length_map, h1.2]

/-- **The prover's layers**, by their numbers of rounds: each layer for the subtree of the leaves
below it, at the point that the layer before left. -/
noncomputable def honestLayersStep (O : blake3.Tables) (masks leaves : ℕ → F128) :
    List ℕ → List F128 → ℕ → ℕ → Bitz.Step (List Layer)
  | [], _, _, _ => Pure.pure []
  | count :: counts, ys, word, start =>
    honestLayerStep O masks (subtree leaves counts.length (ys.length + 1)) count ys word start
      >>= fun first =>
        honestLayersStep O masks leaves counts (first.join :: first.rounds.map (·.challenge))
            (word + 2 * count) (start + 6) >>= fun rest =>
          Pure.pure (first :: rest)

/-- The prover's layers are followed by the verifier's (`Bitz.layers`). -/
theorem Mirror.layers (O : blake3.Tables) (masks leaves : ℕ → F128) :
    ∀ (counts : List ℕ) (ys : List F128) (word start : ℕ),
      Mirror O (honestLayersStep O masks leaves counts ys word start) (Bitz.layers counts)
  | [], _, _, _ => Mirror.pure O _
  | count :: counts, ys, word, start =>
    Mirror.bind (Mirror.layer O masks _ count ys word start) fun _ =>
      Mirror.bind (Mirror.layers O masks leaves counts _ _ _) fun _ => Mirror.pure O _

/-- The challenges of each layer: those of its rounds, the sacrifice's, and the join. -/
def layerChallenges (layers : List Layer) : List LayerChallenges :=
  layers.map fun l => { rounds := l.rounds.map (·.challenge), tau := l.tau, join := l.join }

/-- **The prover's layers are the honest layers** (`honestLayers`) for the challenges that the
transcript gave, which have the shape that `ChallengesShaped` says, or the prover stops. -/
theorem Outcome.layers (O : blake3.Tables) (masks leaves : ℕ → F128) :
    ∀ (k : ℕ) (ys : List F128) (word start : ℕ) (e : Exchange),
      Outcome O (honestLayersStep O masks leaves (List.range' ys.length k) ys word start) e
        fun r _ => r = honestLayers masks leaves ys word start (layerChallenges r)
          ∧ ChallengesShaped ys.length (layerChallenges r) ∧ r.length = k
  | 0, ys, word, start, e => Outcome.of_ok (Step.result_pure _ O e) ⟨rfl, trivial, rfl⟩
  | k + 1, ys, word, start, e => by
    rw [List.range'_succ, honestLayersStep, List.length_range']
    refine Outcome.bind (Outcome.layer O masks _ ys word start e) fun first e1 h1 => ?_
    have hlen : (first.join :: first.rounds.map (·.challenge)).length = ys.length + 1 := by
      rw [List.length_cons, h1.2]
    have h := Outcome.layers O masks leaves k (first.join :: first.rounds.map (·.challenge))
      (word + 2 * ys.length) (start + 6) e1
    rw [hlen] at h
    refine Outcome.bind h fun rest e2 h2 => ?_
    refine Outcome.of_ok (Step.result_pure _ O e2)
      ⟨?_, ⟨h1.2, ?_⟩, by rw [List.length_cons, h2.2.2]⟩
    · simp only [layerChallenges, List.map_cons, honestLayers]
      rw [List.length_map, h2.2.2, ← h1.1, h1.2]
      conv_lhs => rw [h2.1]
      rfl
    · exact h2.2.1

/-- The search for primes within `Bitz.primeAttempts` candidates refuses only at its limit. -/
theorem primeLimit_of_primes {O : blake3.Tables} :
    ∀ (count : ℕ) (found : List ℕ) (e s : Exchange),
      (Bitz.primes primeAttempts count found).result O e = .error s → PrimeLimit O s
  | 0, _, _, _, h => by
    rw [Bitz.primes, Step.result_pure] at h
    exact absurd h (by simp)
  | count + 1, found, e, s, h => by
    rw [Bitz.primes, Step.result_bind] at h
    cases hp : (prime found primeAttempts).result O e with
    | error s' =>
      rw [hp] at h
      cases h
      exact ⟨found, e, hp⟩
    | ok p =>
      obtain ⟨next, e1⟩ := p
      rw [hp] at h
      exact primeLimit_of_primes count _ e1 s h

/-- The numbers of rounds of the layers are consecutive. -/
theorem layerRounds_eq (grid : Grid) :
    layerRounds grid = List.range' (grid.logColumns + 2) (grid.logRows + 1) := by
  rw [layerRounds, List.range'_succ, List.range'_eq_map_range]

/-- **The verifier follows the prover to the end of the stream.** -/
def MirrorLast {α : Type} (O : blake3.Tables) (prover verifier : Bitz.Step α) : Prop :=
  ∀ e a e', prover.result O e = .ok (a, e') → ∃ sent : List UInt8,
    e'.bytes = e.bytes ++ sent
      ∧ verifier.result O { e with bytes := sent } = .ok (a, { e' with bytes := [] })

/-- A step that the verifier follows, and then one that it follows to the end. -/
theorem MirrorLast.bind {α β : Type} {O : blake3.Tables} {p v : Bitz.Step α} {q w : α → Bitz.Step β}
    (hp : Mirror O p v) (hq : ∀ a, MirrorLast O (q a) (w a)) :
    MirrorLast O (p >>= q) (v >>= w) := by
  intro e b e2 h
  obtain ⟨a, e1, h1, h2⟩ := Step.of_result_bind h
  obtain ⟨sent1, hbytes1, hv⟩ := hp e a e1 h1
  obtain ⟨sent2, hbytes2, hw⟩ := hq a e1 b e2 h2
  simp only [stream_bytes] at hbytes1
  refine ⟨sent1 ++ sent2, by rw [hbytes2, hbytes1, List.append_assoc], ?_⟩
  rw [Step.result_bind]
  have := hv sent2
  simp only [stream_withBytes] at this
  rw [this]
  exact hw

/-- A choice between two steps that the verifier follows to the end. -/
theorem MirrorLast.ite {α : Type} {O : blake3.Tables} {c : Prop} [Decidable c]
    {p p' v v' : Bitz.Step α}
    (hp : MirrorLast O p v) (hp' : MirrorLast O p' v') :
    MirrorLast O (if c then p else p') (if c then v else v') := by
  split
  · exact hp
  · exact hp'

/-- A refusal accepts nothing, so anything follows it to the end. -/
theorem MirrorLast.refuse {α : Type} (O : blake3.Tables) (v : Bitz.Step α) :
    MirrorLast O (refuse : Bitz.Step α) v := by
  intro e a e' h
  rw [Step.result_refuse] at h
  exact absurd h (by simp)

/-- The end of the exchange: the verifier accepts if the stream is used up. -/
theorem MirrorLast.done {α : Type} (O : blake3.Tables) (a : α) :
    MirrorLast O (Pure.pure a : Bitz.Step α)
      (get >>= fun e => if e.bytes.isEmpty then Pure.pure a else Step.refuse) := by
  intro e b e' h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨[], by simp, ?_⟩
  rw [Step.result_bind, Step.result_get]
  rfl

/-- **The honest prover of the BitZ reduction's exchange**, for a layout, the inputs, the bits of
the committed message and its masks: the honest folds, the honest quotient of the Pallas bridge,
the verifier's primes, the honest quotients of the five congruences, the root point, the honest
layers of the product tree for the leaves of these messages, and the block that batches the
checks of the masks. -/
noncomputable def honestExchange (O : blake3.Tables) (attempts : ℕ) (layout : BitzLayout)
    (fits : List ℕ → Bool) (x : Inputs) (bit : ℕ → Bool) (masks : ℕ → F128) :
    Bitz.Step Messages :=
  honestIntegers (divCeil layout.foldBits 8) (2 ^ layout.foldBits) layout.folds
      (honestFolds layout x bit) >>= fun folds =>
    honestIntegers 3 (2 ^ 24) 1 [honestBridgeQuotient layout x bit] >>= fun bridge =>
      primes attempts 3 [] >>= fun primes =>
        honestIntegers 3 (2 ^ 24) 5 (honestQuotients layout x bit primes) >>= fun quotients =>
          if !fits folds then refuse
          else
            honestChallenge O (layout.grid.logColumns + 2) >>= fun point =>
              honestLayersStep O (clip (maskWords layout.grid) masks)
                  (leafTable (Powers.new (· * ·)) layout x
                    ⟨folds, bridge.headD 0, primes, quotients, point, [], []⟩ bit)
                  (layerRounds layout.grid) point.reverse 0 (2 * (layerRounds layout.grid).sum)
                >>= fun layers =>
                honestChallenge O (4 * (layout.grid.logRows + 1)) >>= fun batch =>
                  Pure.pure
                    { folds := folds, bridgeQuotient := bridge.headD 0, primes := primes,
                      quotients := quotients, point := point, layers := layers,
                      batch := batch }

/-- **The verifier's exchange follows the honest prover's** (`Bitz.exchange`), on the bytes that
the prover sent. -/
theorem MirrorLast.exchange (O : blake3.Tables) (attempts : ℕ) (layout : BitzLayout)
    (fits : List ℕ → Bool) (x : Inputs) (bit : ℕ → Bool) (masks : ℕ → F128) :
    MirrorLast O (honestExchange O attempts layout fits x bit masks)
      (Bitz.exchange attempts layout fits) :=
  MirrorLast.bind (Mirror.integers O _ _ _ _) fun _ =>
    MirrorLast.bind (Mirror.integers O _ _ _ _) fun _ =>
      MirrorLast.bind (Mirror.ofBlind (blind_primes O attempts 3 [])) fun _ =>
        MirrorLast.bind (Mirror.integers O _ _ _ _) fun _ =>
          MirrorLast.ite (MirrorLast.refuse O _)
            (MirrorLast.bind (Mirror.challenge O _) fun _ =>
              MirrorLast.bind (Mirror.layers O _ _ _ _ _ _) fun _ =>
                MirrorLast.bind (Mirror.challenge O _) fun _ => MirrorLast.done O _)

/-- What the honest exchange leaves. -/
structure HonestMessages (layout : BitzLayout) (x : Inputs) (bit : ℕ → Bool) (masks : ℕ → F128)
    (m : Messages) : Prop where
  folds : m.folds = honestFolds layout x bit
  bridgeQuotient : m.bridgeQuotient = honestBridgeQuotient layout x bit
  quotients : m.quotients = honestQuotients layout x bit m.primes
  primes_length : m.primes.length = 3
  primes : ∀ prime ∈ m.primes, 0 < prime ∧ prime ≤ 2 ^ 64
  layers : m.layers = honestLayers (clip (maskWords layout.grid) masks)
    (leafTable (Powers.new (· * ·)) layout x m bit) m.point.reverse 0
    (2 * (layerRounds layout.grid).sum) (layerChallenges m.layers)
  challenges : ChallengesShaped (layout.grid.logColumns + 2) (layerChallenges m.layers)

/-- An integer of `n` bits fits in `⌈n / 8⌉` bytes. -/
theorem pow_le_divCeil (n : ℕ) : 2 ^ n ≤ 256 ^ divCeil n 8 := by
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by unfold divCeil; omega)

/-- An honest fold has the bits of a fold. -/
theorem honestFold_lt (layout : BitzLayout) (x : Inputs) (bit : ℕ → Bool) (i : ℕ) :
    honestFold layout x bit i < 2 ^ layout.foldBits := ofBits_lt _ _

/-- The honest quotient of the Pallas bridge is an integer of 24 bits. -/
theorem honestBridgeQuotient_lt (layout : BitzLayout) (x : Inputs) (bit : ℕ → Bool) :
    honestBridgeQuotient layout x bit < 2 ^ 24 := ofBits_lt _ _

/-- An integer that `n` masked bits give is below `2 ^ n`. -/
theorem unmasked_lt (bit : ℕ → Bool) (start n masked : ℕ) : unmasked bit start n masked < 2 ^ n :=
  ofBits_lt _ _

/-- The honest quotients of the five congruences are integers of 24 bits. -/
theorem honestQuotients_lt (layout : BitzLayout) (x : Inputs) (bit : ℕ → Bool) (primes : List ℕ) :
    ∀ v ∈ honestQuotients layout x bit primes, v < 2 ^ 24 := by
  intro v hv
  rw [honestQuotients, List.mem_append] at hv
  rcases hv with hv | hv
  · obtain ⟨⟨prime, index⟩, -, rfl⟩ := List.mem_map.mp hv
    exact unmasked_lt _ _ _ _
  · rw [List.mem_cons, List.mem_singleton] at hv
    rcases hv with hv | hv
    · rw [hv]
      exact unmasked_lt bit (layout.quotientStart + 64 * 4) 24 _
    · rw [hv]
      exact unmasked_lt bit (layout.quotientStart + 64 * 5) 24 _

/-- **The honest exchange leaves the honest messages** (`HonestMessages`), or stops where an honest
prover can be stopped (`BitzStuck`), if the congruences fit for the honest folds. -/
theorem Outcome.exchange (O : blake3.Tables) (layout : BitzLayout) (fits : List ℕ → Bool)
    (x : Inputs) (bit : ℕ → Bool) (masks : ℕ → F128)
    (hfits : fits (honestFolds layout x bit) = true) (e : Exchange) :
    Outcome O (honestExchange O primeAttempts layout fits x bit masks) e fun m _ =>
      HonestMessages layout x bit masks m := by
  rw [honestExchange]
  have hfoldsLen : (honestFolds layout x bit).length = layout.folds := by simp [honestFolds]
  have h1 := Outcome.integers O (divCeil layout.foldBits 8) (2 ^ layout.foldBits)
    (honestFolds layout x bit) e (fun v hv => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
      exact ⟨honestFold_lt layout x bit i,
        lt_of_lt_of_le (honestFold_lt layout x bit i) (pow_le_divCeil _)⟩)
  rw [hfoldsLen] at h1
  refine Outcome.bind h1 fun folds e1 hfolds => ?_
  have hb := honestBridgeQuotient_lt layout x bit
  have h2 := Outcome.integers O 3 (2 ^ 24) [honestBridgeQuotient layout x bit] e1
    (fun v hv => by
      rw [List.mem_singleton] at hv
      rw [hv]
      exact ⟨hb, lt_of_lt_of_le hb (by norm_num)⟩)
  rw [List.length_singleton] at h2
  refine Outcome.bind h2 fun bridge e2 hbridge => ?_
  have h3 : Outcome O (primes primeAttempts 3 []) e2 fun ps _ =>
      ps.length = 3 ∧ ∀ p ∈ ps, 0 < p ∧ p ≤ 2 ^ 64 := by
    cases hp : (primes primeAttempts 3 []).result O e2 with
    | ok p =>
      obtain ⟨ps, e3⟩ := p
      obtain ⟨new, hout, hlen, -, hall⟩ := of_primes hp
      rw [List.nil_append] at hout
      subst hout
      exact Outcome.of_ok hp ⟨hlen, fun p hp' => by
        obtain ⟨-, hlo, hhi⟩ := hall p hp'
        exact ⟨lt_of_lt_of_le (by norm_num) hlo, hhi.le⟩⟩
    | error s => exact .inr ⟨s, hp, .inr (.inr (primeLimit_of_primes 3 [] e2 s hp))⟩
  refine Outcome.bind h3 fun ps e3 hps => ?_
  have h4 := Outcome.integers O 3 (2 ^ 24) (honestQuotients layout x bit ps) e3
    (fun v hv => by
      have := honestQuotients_lt layout x bit ps v hv
      exact ⟨this, lt_of_lt_of_le this (by norm_num)⟩)
  have hqlen : (honestQuotients layout x bit ps).length = 5 := by
    simp [honestQuotients, hps.1]
  rw [hqlen] at h4
  refine Outcome.bind h4 fun quotients e4 hquotients => ?_
  rw [hfolds, hfits]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine Outcome.bind (Outcome.challenge O _ e4) fun point e5 hpoint => ?_
  have h6 := Outcome.layers O (clip (maskWords layout.grid) masks)
    (leafTable (Powers.new (· * ·)) layout x
      ⟨honestFolds layout x bit, bridge.headD 0, ps, quotients, point, [], []⟩ bit)
    (layout.grid.logRows + 1) point.reverse 0 (2 * (layerRounds layout.grid).sum) e5
  rw [List.length_reverse, hpoint, ← layerRounds_eq] at h6
  refine Outcome.bind h6 fun layers e6 hlayers => ?_
  refine Outcome.bind (Outcome.challenge O _ e6) fun batch e7 _ => ?_
  refine Outcome.of_ok (Step.result_pure _ O e7) ?_
  exact
    { folds := rfl
      bridgeQuotient := by rw [hbridge]; rfl
      quotients := hquotients
      primes_length := hps.1
      primes := hps.2
      layers := hlayers.1
      challenges := hlayers.2.1 }

end PQZcash.Hinoki.Complete.BitzExchange
