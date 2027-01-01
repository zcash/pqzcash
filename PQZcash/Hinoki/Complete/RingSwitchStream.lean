module

public import PQZcash.Hinoki.Complete.RingSwitchStage
public import PQZcash.Hinoki.Complete.KeySetup
public import PQZcash.Hinoki.Complete.Stream
public import PQZcash.Hinoki.Soundness.RingSwitch.Dual

@[expose] public section

/-!
# The ring switch on the stream, for an honest prover

The sixth stage of Hinoki's verifier reads its messages from the opening stream and samples its
challenges from the ring switch's transcript (`RingSwitch.run`). This file has an honest prover
for it on the stream, built with the tools of `PQZcash/Hinoki/Complete/Stream.lean`: each message
is the one of `PQZcash/Hinoki/Complete/RingSwitchStage.lean` for the challenges that the
transcript has given before it.

## The rounds

The rounds of the sumcheck over the products of the binary circuit and those of the opening's
sumcheck are read alike (`Bitz.rounds`). `Prover.rounds` writes, for each round, the two masked
coefficients of `honestRounds` for the tables folded at the challenges before, its nonce, and
takes the challenge that the transcript samples. What the verifier reads is `honestRounds` at the
sampled challenges (`value_rounds`).

## The stage

`Prover.reduce` is the first part (the sumcheck over the products of the binary circuit, the
weights of the bound bits, the scalar of the batch), `Prover.switch` the second (the rounds of the
opening's sumcheck, the trace packing, the context), and `Prover.ringSwitch` the two. What the
first part leaves is the claim of `honestBatched` at challenges that fit the circuit
(`value_reduce`), and what the second reads is `switchRounds` and `switchTrace` at the sampled
challenges (`value_switch`).

`run_accepts`: if the claims that the stage takes hold of the committed message, with what
`packed_of_holds` takes of the setup and of the committed masks, and the proof's opening stream
starts with what `Prover.ringSwitch` writes from the transcript at the start of the stage, then
`RingSwitch.run` accepts, leaves the rest of the stream, and the packed claim holds of the
message (`Packing.PackedHolds`).

## What is proved, and what is not

Each law holds for every oracle, under the conditions that the provers collect (`Sent.ok`): that
each nonce passes the proof of work at the transcript that the run reaches
(`Stream.WorkPasses`), and that the sacrifice challenge sampled there is not zero. These are the
only conditions: the stage has no sampling loop. That a passing nonce exists for the oracles is
not proved. The honest prover's choice of nonces is a function of the transcript and the number
of bits (`nonce`), which an honest prover implements by search.
-/

namespace PQZcash.Hinoki.Complete.RingSwitch

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing
open PQZcash.Hinoki.Complete.Stream

/-! ## The rounds -/

/-- **A prover for a round**: the two masked fields, its nonce, and the challenge that the
transcript samples. -/
def Prover.round (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (endpoint high : F128) : Prover Bitz.Round :=
  (Prover.field endpoint).bind fun endpoint =>
    (Prover.field high).bind fun high =>
      (Prover.scalar O cw nonce).bind fun challenge =>
        Prover.pure { endpoint := endpoint, high := high, challenge := challenge }

/-- **The reader of a round reads an honest prover's round**, if its nonce passes. -/
theorem honest_round (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (endpoint high : F128) : Honest O cw Bitz.round (Prover.round O cw nonce endpoint high) :=
  honest_bind (honest_field O cw endpoint) fun _ =>
    honest_bind (honest_field O cw high) fun _ =>
      honest_bind (honest_scalar O cw nonce) fun _ => honest_pure O cw _

/-- **A prover for the rounds of a sumcheck over the products of two tables**: for each round,
the two coefficients of the round's polynomial for the tables folded at the challenges before,
masked by the words `word` and `word + 1` of the masks, and the next round for the tables folded
at the challenge that the transcript samples. -/
def Prover.rounds (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (masks : ℕ → F128) : (ℕ → F128) → (ℕ → F128) → ℕ → ℕ → Prover (List Bitz.Round)
  | _, _, _, 0 => Prover.pure []
  | f, h, word, count + 1 =>
    (Prover.round O cw nonce (low f h count + masks word) (high f h count + masks (word + 1))).bind
      fun round =>
        (Prover.rounds O cw nonce masks (fold round.challenge f) (fold round.challenge h)
          (word + 2) count).bind fun rest => Prover.pure (round :: rest)

/-- **The reader of the rounds reads an honest prover's rounds**, if each nonce passes. -/
theorem honest_rounds (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (masks : ℕ → F128) :
    ∀ (count : ℕ) (f h : ℕ → F128) (word : ℕ),
      Honest O cw (Bitz.rounds count) (Prover.rounds O cw nonce masks f h word count)
  | 0, _, _, _ => honest_pure O cw []
  | count + 1, _, _, _ =>
    honest_bind (honest_round O cw nonce _ _) fun _ =>
      honest_bind (honest_rounds O cw nonce masks count _ _ _) fun _ => honest_pure O cw _

/-- An honest prover's rounds are as many as were asked for. -/
theorem length_rounds (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (masks : ℕ → F128) :
    ∀ (count : ℕ) (f h : ℕ → F128) (word : ℕ) (t : Transcript),
      (Prover.rounds O cw nonce masks f h word count t).value.length = count
  | 0, _, _, _, _ => rfl
  | count + 1, f, h, word, t => by
    simp only [Prover.rounds, Prover.bind, Prover.pure, List.length_cons]
    rw [length_rounds O cw nonce masks count]

/-- **What the verifier reads of an honest prover's rounds** is `honestRounds` at the challenges
that the transcript sampled. -/
theorem value_rounds (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (masks : ℕ → F128) :
    ∀ (count : ℕ) (f h : ℕ → F128) (word : ℕ) (t : Transcript),
      (Prover.rounds O cw nonce masks f h word count t).value
        = honestRounds masks f h word
          ((Prover.rounds O cw nonce masks f h word count t).value.map (·.challenge))
  | 0, _, _, _, _ => rfl
  | count + 1, f, h, word, t => by
    simp only [Prover.rounds, Prover.bind, Prover.pure, Prover.round, Prover.field,
      List.map_cons]
    rw [honestRounds, List.length_map, length_rounds O cw nonce masks count]
    congr 1
    exact value_rounds O cw nonce masks count _ _ _ _

/-! ## The sumcheck over the products of the binary circuit -/

/-- **A prover for the layer of the sumcheck over the products**: the rounds over the left and
the right factors, the two children folded at the sampled challenges and masked, the sacrifice
challenge, which the verifier refuses if it is zero (a condition of the run), the two differences
of the sacrifice for it, and the challenge that joins. -/
def Prover.layer (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64) (c : Circuit)
    (bit masks : ℕ → F128) (point : List F128) (count : ℕ) : Prover Bitz.Layer :=
  (Prover.rounds O cw nonce masks (leftAt c bit) (rightAt c bit point) 1 count).bind fun rounds =>
    (Prover.field (foldAll (rounds.map (·.challenge)) (leftAt c bit) 0
        + masks (1 + 2 * rounds.length))).bind fun left =>
      (Prover.field (foldAll (rounds.map (·.challenge)) (rightAt c bit point) 0
          + masks (1 + 2 * rounds.length + 1))).bind fun right =>
        (Prover.scalar O cw nonce).bind fun tau =>
          Prover.unless (tau = 0)
            ((Prover.field (masks (1 + 2 * rounds.length)
                + tau * masks (1 + 2 * rounds.length + 3))).bind fun first =>
              (Prover.field (masks (1 + 2 * rounds.length + 1)
                  + masks (1 + 2 * rounds.length + 4))).bind fun second =>
                (Prover.scalar O cw nonce).bind fun join =>
                  Prover.pure
                    { rounds := rounds, left := left, right := right, tau := tau, first := first
                      second := second, join := join })

/-- **The reader of a layer reads an honest prover's layer**, if each nonce passes and the
sacrifice challenge is not zero. -/
theorem honest_layer (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (c : Circuit) (bit masks : ℕ → F128) (point : List F128) (count : ℕ) :
    Honest O cw (Bitz.layer count) (Prover.layer O cw nonce c bit masks point count) :=
  honest_bind (honest_rounds O cw nonce masks count _ _ 1) fun _ =>
    honest_bind (honest_field O cw _) fun _ =>
      honest_bind (honest_field O cw _) fun _ =>
        honest_bind (honest_scalar O cw nonce) fun _ =>
          honest_unless _ <|
            honest_bind (honest_field O cw _) fun _ =>
              honest_bind (honest_field O cw _) fun _ =>
                honest_bind (honest_scalar O cw nonce) fun _ => honest_pure O cw _

/-- **A prover for the sumcheck over the products of a binary circuit**: the point that batches
the gates behind its nonce, the batch of the gates' outputs and forms at it masked by the first
word of the masks, the layer, and the four challenges of the last block behind their nonce. -/
def Prover.binary (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64) (c : Circuit)
    (bit masks : ℕ → F128) : Prover BinaryMessages :=
  (Prover.absorb "masked binary gate sumcheck v1".toUTF8.toList).bind fun _ =>
    (Prover.challenge O cw nonce (arity c.gates)).bind fun point =>
      (Prover.field (linearAt c bit point + masks 0)).bind fun linear =>
        (Prover.layer O cw nonce c bit masks point (arity c.products)).bind fun layer =>
          (Prover.challenge O cw nonce 4).bind fun batch =>
            Prover.pure { point := point, linear := linear, layer := layer, batch := batch }

/-- **The reader of the sumcheck over the products reads an honest prover's messages**, under
the conditions of the run. -/
theorem honest_binary (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (c : Circuit) (bit masks : ℕ → F128) :
    Honest O cw (binaryExchange c.gates c.products) (Prover.binary O cw nonce c bit masks) :=
  honest_bind (honest_absorb O cw _) fun _ =>
    honest_bind (honest_challenge O cw nonce _) fun _ =>
      honest_bind (honest_field O cw _) fun _ =>
        honest_bind (honest_layer O cw nonce c bit masks _ _) fun _ =>
          honest_bind (honest_challenge O cw nonce 4) fun _ => honest_pure O cw _

/-- **What the verifier reads of an honest prover's sumcheck over the products** is
`honestBinary` at the challenges that the transcript sampled. -/
theorem value_binary (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (c : Circuit) (bit masks : ℕ → F128) (t : Transcript) :
    (Prover.binary O cw nonce c bit masks t).value
      = honestBinary c bit masks (Prover.binary O cw nonce c bit masks t).value.point
        ((Prover.binary O cw nonce c bit masks t).value.layer.rounds.map (·.challenge))
        (Prover.binary O cw nonce c bit masks t).value.layer.tau
        (Prover.binary O cw nonce c bit masks t).value.layer.join
        (Prover.binary O cw nonce c bit masks t).value.batch := by
  simp only [Prover.binary, Prover.layer, Prover.bind, Prover.pure, Prover.unless, Prover.field,
    honestBinary, honestLayer, List.length_map]
  congr 2
  exact value_rounds O cw nonce masks _ _ _ 1 _

/-! ## The weights of the bound bits, and the batch -/

/-- **A prover for the weights of the bound bits**: nothing for a circuit that is not placed
apart, and for one that is, nothing but what the transcript and the keyed oracle give. -/
def Prover.binding (O : blake3.Tables) (c : Circuit) : Prover (Array F128) :=
  match c.placement with
  | some _ =>
    ((Prover.absorb "Halo2 BitZ binary cell bindings v1".toUTF8.toList).bind fun _ =>
      (Prover.context O).bind fun seed =>
        (Prover.lift O (weightsFrom seed c.boundBits 0 (Array.mkEmpty c.boundBits))).bind
          fun weights => Prover.pure ({ seed := seed, weights := weights } : Bindings)).bind
      fun bindings => Prover.pure bindings.weights
  | none => Prover.pure #[]

/-- **The verifier computes the weights of the bound bits**, from the transcript and the keyed
oracle, and an honest prover sends nothing for them. -/
theorem honest_binding (O : blake3.Tables) (cw : Bool) (c : Circuit) :
    Honest O cw
      (match c.placement with
        | some _ => bindingExchange c.boundBits >>= fun bindings => Pure.pure bindings.weights
        | none => Pure.pure #[])
      (Prover.binding O c) := by
  unfold Prover.binding
  split
  · exact honest_bind (honest_bind (honest_absorb O cw _) fun _ =>
      honest_bind (honest_context O cw) fun _ =>
        honest_bind (honest_lift O cw _) fun _ => honest_pure O cw _) fun _ => honest_pure O cw _
  · exact honest_pure O cw _

/-- **A prover for the scalar of the batch**: nothing, for the targets that the verifier absorbs
and the field element that the transcript samples after them. -/
def Prover.batchScalar (O : blake3.Tables) (arithmetic binary : F128) : Prover F128 :=
  (Prover.absorb (Bitz.fieldBytes arithmetic)).bind fun _ =>
    (Prover.absorb (Bitz.fieldBytes binary)).bind fun _ =>
      (Prover.sample O 1).bind fun sampled => Prover.pure (sampled.headD 0)

/-- **The verifier samples the scalar of the batch.** -/
theorem honest_batchScalar (O : blake3.Tables) (cw : Bool) (arithmetic binary : F128) :
    Honest O cw (batchExchange arithmetic binary) (Prover.batchScalar O arithmetic binary) :=
  honest_bind (honest_absorb O cw _) fun _ =>
    honest_bind (honest_absorb O cw _) fun _ =>
      honest_bind (honest_fields O cw 1) fun _ => honest_pure O cw _

/-! ## The first part of the stage -/

/-- **A prover for the first part of the stage**: nothing without a binary circuit; with one,
the sumcheck over the products, with the masks after those of the BitZ reduction, the weights of
the bound bits and the scalar of the batch. Its value is what the verifier computes from them. -/
def Prover.reduce (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (setup : Setup) (arithmetic : Bitz.SumClaim) (bit mask : ℕ → F128) : Prover Reduced :=
  match setup.circuit with
  | none => Prover.pure { binary := none, batched := Claim.ofArithmetic arithmetic, asked := [] }
  | some c =>
    (Prover.binary O cw nonce c bit fun k => mask (setup.masks.gkr.words + k)).bind fun m =>
      (Prover.binding O c).bind fun weights =>
        (Prover.batchScalar O arithmetic.target
          (binaryClaim (· * ·) c setup.masks.gkr.words m
            (setup.answers Circuit.answer (.constant (projectionOf (· * ·) m)))
            weights).target).bind
          fun beta =>
            Prover.pure
              { binary := some (binaryClaim (· * ·) c setup.masks.gkr.words m
                  (setup.answers Circuit.answer (.constant (projectionOf (· * ·) m))) weights)
                batched := batch (· * ·) beta arithmetic
                  (binaryClaim (· * ·) c setup.masks.gkr.words m
                    (setup.answers Circuit.answer (.constant (projectionOf (· * ·) m))) weights)
                asked := [{ query := .constant (projectionOf (· * ·) m)
                            value := setup.answers Circuit.answer
                              (.constant (projectionOf (· * ·) m)) }] }

/-- **The first part of the stage accepts an honest prover**, under the conditions of the run,
for a circuit whose bits are in the witness grid. -/
theorem honest_reduce (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    {setup : Setup} (hstop : ∀ c, setup.circuit = some c → c.stop ≤ 2 ^ setup.grid.logBits)
    (arithmetic : Bitz.SumClaim) (bit mask : ℕ → F128) :
    Honest O cw (reduce (· * ·) setup (setup.answers Circuit.answer) arithmetic)
      (Prover.reduce O cw nonce setup arithmetic bit mask) := by
  unfold reduce Prover.reduce
  split
  · rename_i hc
    simp only [hc]
    exact honest_pure O cw _
  · rename_i c hc
    simp only [hc]
    have hle := hstop c hc
    exact honest_bind (honest_binary O cw nonce c bit _) fun _ =>
      honest_ite_false (Nat.not_lt.mpr hle) <|
        honest_bind (honest_binding O cw c) fun _ =>
          honest_bind (honest_batchScalar O cw _ _) fun _ => honest_pure O cw _

/-- **The challenges of an honest prover's sumcheck over the products fit the circuit**, under
the conditions of the run: a coordinate of the point for each bit of the index of a gate, a round
for each bit of the index of a product, a sacrifice challenge that is not zero, and four
challenges of the last block. -/
theorem fit_binary (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (c : Circuit) (bit masks : ℕ → F128) (t : Transcript)
    (hok : (Prover.binary O cw nonce c bit masks t).ok) :
    (Prover.binary O cw nonce c bit masks t).value.point.length = arity c.gates
      ∧ (Prover.binary O cw nonce c bit masks t).value.layer.rounds.length = arity c.products
      ∧ (Prover.binary O cw nonce c bit masks t).value.layer.tau ≠ 0
      ∧ (Prover.binary O cw nonce c bit masks t).value.batch.length = 4 := by
  simp only [Prover.binary, Prover.layer, Prover.bind, Prover.pure, Prover.unless,
    Prover.absorb, Prover.field] at hok ⊢
  obtain ⟨-, -, -, ⟨-, -, -, -, htau, -⟩, -⟩ := hok
  exact ⟨length_challenge O cw nonce _ _, length_rounds O cw nonce masks _ _ _ _ _, htau,
    length_challenge O cw nonce 4 _⟩

/-- **What the first part of the stage leaves for an honest prover** is the claim of
`honestBatched`, for challenges that the run sampled and that fit the circuit, under the
conditions of the run. -/
theorem value_reduce (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (setup : Setup) (arithmetic : Bitz.SumClaim) (message : List F128) (t : Transcript)
    (hok : (Prover.reduce O cw nonce setup arithmetic
      (bitsOf setup.masks.witnessWords (wordOf message))
      (masksOf setup.masks.witnessWords (wordOf message)) t).ok) :
    ∃ x : BinaryChallenges, (∀ c, setup.circuit = some c → x.Fit c)
      ∧ (Prover.reduce O cw nonce setup arithmetic
          (bitsOf setup.masks.witnessWords (wordOf message))
          (masksOf setup.masks.witnessWords (wordOf message)) t).value.batched
        = honestBatched setup arithmetic message x := by
  unfold Prover.reduce at hok ⊢
  cases hc : setup.circuit with
  | none =>
    refine ⟨⟨[], [], 0, 0, [], #[], 0⟩, fun c h => absurd h (by simp), ?_⟩
    simp only [honestBatched, hc]
    rfl
  | some c =>
    simp only [hc, Prover.bind, Prover.pure] at hok ⊢
    generalize hm : Prover.binary O cw nonce c (bitsOf setup.masks.witnessWords (wordOf message))
      (fun k => masksOf setup.masks.witnessWords (wordOf message) (setup.masks.gkr.words + k)) t
      = sent at hok ⊢
    obtain ⟨hbinary, -⟩ := hok
    have hfit := fit_binary O cw nonce c _ _ t (by rw [hm]; exact hbinary)
    have hvalue := value_binary O cw nonce c (bitsOf setup.masks.witnessWords (wordOf message))
      (fun k => masksOf setup.masks.witnessWords (wordOf message) (setup.masks.gkr.words + k)) t
    rw [hm] at hfit hvalue
    refine ⟨⟨sent.value.point, sent.value.layer.rounds.map (·.challenge), sent.value.layer.tau,
      sent.value.layer.join, sent.value.batch, (Prover.binding O c sent.transcript).value,
      (Prover.batchScalar O arithmetic.target
        (binaryClaim (· * ·) c setup.masks.gkr.words sent.value
        (setup.answers Circuit.answer (.constant (projectionOf (· * ·) sent.value)))
        (Prover.binding O c sent.transcript).value).target
        (Prover.binding O c sent.transcript).transcript).value⟩,
      fun c' hc' => ?_, ?_⟩
    · obtain rfl := Option.some.inj hc'
      exact ⟨hfit.1, by rw [List.length_map]; exact hfit.2.1, hfit.2.2.1, hfit.2.2.2⟩
    · have hconstant : setup.answers Circuit.answer (.constant (projectionOf (· * ·) sent.value))
          = c.constant (Scale.of (· * ·) (projectionOf (· * ·) sent.value))
            (projectionOf (· * ·) sent.value) := by
        simp [Setup.answers, hc, Circuit.answer_eq, Circuit.answerBy]
      have hstage : stageBinary setup c message
          ⟨sent.value.point, sent.value.layer.rounds.map (·.challenge), sent.value.layer.tau,
            sent.value.layer.join, sent.value.batch, (Prover.binding O c sent.transcript).value,
            (Prover.batchScalar O arithmetic.target
              (binaryClaim (· * ·) c setup.masks.gkr.words sent.value
        (setup.answers Circuit.answer (.constant (projectionOf (· * ·) sent.value)))
        (Prover.binding O c sent.transcript).value).target
              (Prover.binding O c sent.transcript).transcript).value⟩ = sent.value := by
        rw [stageBinary]
        exact hvalue.symm
      simp only [honestBatched, hc]
      rw [hstage, hconstant]

/-! ## The second part of the stage -/

/-- **The reader of values of trace zero reads an honest prover's values**, if each has the trace
zero. -/
theorem honest_traceValues (O : blake3.Tables) (cw : Bool) :
    ∀ values : List F128, (∀ value ∈ values, traceZero value = true) →
      Honest O cw (traceValues values.length) (Prover.fieldList values)
  | [], _ => honest_pure O cw []
  | x :: xs, h => fun t => honestAt_bind (honest_field O cw x t) fun _ => by
    show HonestAt O cw (if traceZero x then _ else Step.refuse) _ _
    simp only [h x List.mem_cons_self, ↓reduceIte]
    exact honest_bind (honest_traceValues O cw xs fun v hv => h v (List.mem_cons_of_mem _ hv))
      (fun _ => honest_pure O cw _) _

/-- **A prover for the trace packing**: the 128 values of `honestValue` for what the opening's
sumcheck ended with, the 128 batch weights behind their nonce, the blinded combination for them,
and the last scalar behind its nonce. -/
def Prover.trace (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (dual : Array F128) (witnessWords : ℕ) (terminal : Terminal) (maskWeights : Array F128)
    (word : ℕ → F128) : Prover TraceMessages :=
  (Prover.fieldList ((List.range 128).map
      (honestValue dual witnessWords terminal maskWeights word))).bind fun values =>
    (Prover.challenge O cw nonce 128).bind fun delta =>
      (Prover.field (honestBlinded witnessWords terminal maskWeights delta word)).bind
        fun blinded =>
        (Prover.scalar O cw nonce).bind fun eta =>
          Prover.pure { values := values, delta := delta, blinded := blinded, eta := eta }

/-- **The reader of the trace packing reads an honest prover's messages**, if the values have
the trace zero, under the conditions of the run. -/
theorem honest_trace (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (dual : Array F128) (witnessWords : ℕ) (terminal : Terminal) (maskWeights : Array F128)
    (word : ℕ → F128)
    (htrace : ∀ t < 128,
      trace (honestValue dual witnessWords terminal maskWeights word t) = 0) :
    Honest O cw traceExchange
      (Prover.trace O cw nonce dual witnessWords terminal maskWeights word) := by
  have hzero : ∀ value ∈ (List.range 128).map
      (honestValue dual witnessWords terminal maskWeights word), traceZero value = true := by
    intro value hvalue
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hvalue
    exact (traceZero_iff _).mpr (htrace t (List.mem_range.mp ht))
  have hvalues := honest_traceValues O cw _ hzero
  rw [List.length_map, List.length_range] at hvalues
  exact honest_bind hvalues fun _ =>
    honest_bind (honest_challenge O cw nonce 128) fun _ =>
      honest_bind (honest_field O cw _) fun _ =>
        honest_bind (honest_scalar O cw nonce) fun _ => honest_pure O cw _

/-- What the verifier reads of an honest prover's trace packing is `honestTrace` for the batch
weights and the last scalar that the transcript sampled. -/
theorem value_trace (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (dual : Array F128) (witnessWords : ℕ) (terminal : Terminal) (maskWeights : Array F128)
    (word : ℕ → F128) (t : Transcript) :
    (Prover.trace O cw nonce dual witnessWords terminal maskWeights word t).value
      = honestTrace dual witnessWords terminal maskWeights word
        (Prover.trace O cw nonce dual witnessWords terminal maskWeights word t).value.delta
        (Prover.trace O cw nonce dual witnessWords terminal maskWeights word t).value.eta := by
  simp only [Prover.trace, Prover.bind, Prover.pure, Prover.field, honestTrace, value_fieldList]

/-- **What the second part of the stage leaves**, as the verifier computes it (`switch`) from
the rounds, the trace packing and the context, with the verifier's answers for the binary
circuit. -/
def switchOutput (setup : Setup) (dual : Array F128) (claim : Claim) (rounds : List Bitz.Round)
    (m : TraceMessages) (context : Vector UInt8 32) : Switched :=
  let point := rounds.map (·.challenge)
  let rows := Bitz.eqTable (· * ·) (point.take setup.grid.logRows)
  let columns := Bitz.eqTable (· * ·) (point.drop setup.grid.logRows)
  let asked := claim.ask (setup.answers Circuit.answer) rows columns
  let terminal : Terminal :=
    { point := point
      target := claimAfter (· * ·) claim.target rounds
      weight := claim.value (· * ·) setup.circuit rows columns ((asked.map (·.value)).getD 0) }
  { terminal := terminal, trace := m
    packed := pack (· * ·) dual setup.masks.witnessWords terminal claim.maskWeights m
    context := context, asked := asked.toList }

/-- **A prover for the second part of the stage**: the rounds of the opening's sumcheck over the
weights that the claim gives the bits and the bits, with the masks after those of the claim, the
trace packing for what the rounds end with, and nothing for the context. -/
def Prover.switch (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (setup : Setup) (dual : Array F128) (claim : Claim) (message : List F128) :
    Prover Switched :=
  (Prover.rounds O cw nonce (masksOf setup.masks.witnessWords (wordOf message))
      (weightAt setup claim) (bitsOf setup.masks.witnessWords (wordOf message))
      claim.maskWeights.size setup.grid.logBits).bind fun rounds =>
    (Prover.trace O cw nonce dual setup.masks.witnessWords (terminalOf setup claim rounds)
        claim.maskWeights (wordOf message)).bind fun m =>
      (Prover.context O).bind fun context =>
        Prover.pure (switchOutput setup dual claim rounds m context)

/-- **The second part of the stage accepts an honest prover**, if the claim has a weight for
each mask and the values of the trace packing have the trace zero for every rounds of the right
number that an honest prover sends, under the conditions of the run. -/
theorem honest_switch (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    {setup : Setup} {dual : Array F128} {claim : Claim} {message : List F128}
    (hmasks : claim.maskWeights.size = setup.masks.affineWords)
    (htrace : ∀ rounds : List Bitz.Round, rounds.length = setup.grid.logBits →
      rounds = switchRounds setup claim (bitsOf setup.masks.witnessWords (wordOf message))
        (masksOf setup.masks.witnessWords (wordOf message)) (rounds.map (·.challenge)) →
      ∀ t < 128, trace (honestValue dual setup.masks.witnessWords (terminalOf setup claim rounds)
        claim.maskWeights (wordOf message) t) = 0) :
    Honest O cw (switch (· * ·) setup (setup.answers Circuit.answer) dual claim)
      (Prover.switch O cw nonce setup dual claim message) := by
  intro t
  unfold switch
  refine (honest_ite_false (fun h => h hmasks) ?_) t
  intro t
  refine honestAt_bind (honest_rounds O cw nonce _ _ _ _ _ t) fun _ => ?_
  exact honest_bind (honest_trace O cw nonce dual _ _ _ _
      (htrace _ (length_rounds O cw nonce _ _ _ _ _ t) (value_rounds O cw nonce _ _ _ _ _ t)))
    (fun _ =>
    honest_bind (honest_context O cw) fun _ => honest_pure O cw _) _

/-- What the second part of the stage computes for what the opening's sumcheck ended with is
`terminalOf`, with the verifier's answers for the binary circuit. -/
theorem terminal_switchOutput (setup : Setup) (dual : Array F128) (claim : Claim)
    (rounds : List Bitz.Round) (m : TraceMessages) (context : Vector UInt8 32) :
    (switchOutput setup dual claim rounds m context).terminal = terminalOf setup claim rounds :=
  rfl

/-- **What the verifier reads of an honest prover's second part**: rounds that are `switchRounds`
at their challenges, one for each bit of an address, and the trace packing of `switchTrace` for
128 batch weights that the transcript sampled. -/
theorem value_switch (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (setup : Setup) (dual : Array F128) (claim : Claim) (message : List F128) (t : Transcript) :
    ∃ rounds delta eta context,
      rounds = switchRounds setup claim (bitsOf setup.masks.witnessWords (wordOf message))
          (masksOf setup.masks.witnessWords (wordOf message)) (rounds.map (·.challenge))
        ∧ rounds.length = setup.grid.logBits ∧ delta.length = 128
        ∧ (Prover.switch O cw nonce setup dual claim message t).value
          = switchOutput setup dual claim rounds
            (switchTrace dual setup claim message rounds delta eta) context := by
  simp only [Prover.switch, Prover.bind, Prover.pure]
  generalize hr : Prover.rounds O cw nonce (masksOf setup.masks.witnessWords (wordOf message))
    (weightAt setup claim) (bitsOf setup.masks.witnessWords (wordOf message))
    claim.maskWeights.size setup.grid.logBits t = r
  have hv := value_rounds O cw nonce (masksOf setup.masks.witnessWords (wordOf message))
    setup.grid.logBits (weightAt setup claim) (bitsOf setup.masks.witnessWords (wordOf message))
    claim.maskWeights.size t
  have hl := length_rounds O cw nonce (masksOf setup.masks.witnessWords (wordOf message))
    setup.grid.logBits (weightAt setup claim) (bitsOf setup.masks.witnessWords (wordOf message))
    claim.maskWeights.size t
  rw [hr] at hv hl
  generalize hm : Prover.trace O cw nonce dual setup.masks.witnessWords
    (terminalOf setup claim r.value) claim.maskWeights (wordOf message) r.transcript = m
  have hvt := value_trace O cw nonce dual setup.masks.witnessWords
    (terminalOf setup claim r.value) claim.maskWeights (wordOf message) r.transcript
  rw [hm] at hvt
  have hlen : m.value.delta.length = 128 := by
    rw [← hm]
    simp only [Prover.trace, Prover.bind, Prover.pure, Prover.field]
    exact length_challenge O cw nonce 128 _
  exact ⟨r.value, m.value.delta, m.value.eta, (Prover.context O m.transcript).value, hv, hl, hlen,
    by rw [switchTrace, ← hvt]⟩


/-! ## The stage on the stream -/

/-- **The packed claim that the stage leaves for BEEP**, from the proof and what the second part
of the stage computed (`RingSwitch.run`): the proof's root, seed and binding values, the context
that the transcript sampled last, and the packed weights and target. -/
def packedOf (proof : Proof) (switched : Switched) : PackedClaim where
  root := proof.root
  mixerSeed := proof.mixerSeed
  bindingValues := proof.bindingValues
  context := switched.context
  weights := switched.packed.weights
  target := switched.packed.target

/-- **An honest prover for the stage**: the first part, and the second part for the claim that
the first part leaves. -/
def Prover.ringSwitch (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (setup : Setup) (arithmetic : Bitz.SumClaim) (message : List F128) :
    Prover (Reduced × Switched) :=
  (Prover.reduce O cw nonce setup arithmetic (bitsOf setup.masks.witnessWords (wordOf message))
      (masksOf setup.masks.witnessWords (wordOf message))).bind fun reduced =>
    (Prover.switch O cw nonce setup (dualBasis (· * ·)) reduced.batched message).bind
      fun switched => Prover.pure (reduced, switched)

/-- **The ring switch accepts an honest prover's stream.** Fix the oracles, the committed
message, and the honest prover's choice of nonces. Let the claims of the stages before hold of
the message (the claim of the BitZ reduction, and the gates and bindings of the binary circuit),
with what `packed_of_holds` takes of the setup and of the committed masks. Let the opening stream
of the proof start with what the honest prover writes from the transcript at the start of the
stage, and let the conditions of its run hold (`Sent.ok`): each nonce passes the proof of work
at the transcript that the run reaches, and the sacrifice challenge sampled there is not zero.
Then the stage accepts, leaves the rest of the stream to BEEP, leaves the packed claim of the
honest prover's run (`packedOf`), and that claim holds of the message (`Packing.PackedHolds`). -/
theorem run_accepts {O : blake3.Tables} {nonce : Transcript → ℕ → UInt64} {setup : Setup}
    (hfits : Fits setup) (hwell : ∀ c, setup.circuit = some c → WellFormed c)
    (hstop : ∀ c, setup.circuit = some c → c.stop ≤ 2 ^ setup.grid.logBits)
    (hlayout : setup.masks.circuit
      = setup.circuit.map fun c => MaskLayout.forCircuit (arity c.products))
    {arithmetic : Bitz.SumClaim} (harithmetic : arithmetic.maskWeights.size = setup.masks.gkr.words)
    {message : List F128}
    (hclaim : ClaimHolds setup (Claim.ofArithmetic arithmetic)
      (bitsOf setup.masks.witnessWords (wordOf message))
      (masksOf setup.masks.witnessWords (wordOf message)))
    (hbinary : RingSwitch.Join.BinaryHolds setup.circuit setup.masks.witnessWords message)
    (htriples : ∀ c, setup.circuit = some c →
      Bitz.TriplesHold
        (fun k => masksOf setup.masks.witnessWords (wordOf message) (setup.masks.gkr.words + k))
        (1 + 2 * arity c.products))
    (hsquare : BlindSquared setup message) {frame : Vector UInt8 6} {cw : Bool} {proof : Proof}
    {context : Vector UInt8 32} {rest : List UInt8}
    (hopening : proof.opening = (Prover.ringSwitch O cw nonce setup arithmetic message
      (start context proof setup.grid frame cw).transcript).bytes ++ rest)
    (hok : (Prover.ringSwitch O cw nonce setup arithmetic message
      (start context proof setup.grid frame cw).transcript).ok) :
    ∃ output, (run (· * ·) setup (setup.answers Circuit.answer) frame cw proof context
        arithmetic).runTables O = .ok output
      ∧ output.rest = rest
      ∧ output.packed = packedOf proof (Prover.ringSwitch O cw nonce setup arithmetic message
          (start context proof setup.grid frame cw).transcript).value.2
      ∧ PackedHolds output.packed.weights output.packed.target message := by
  generalize ht : (start context proof setup.grid frame cw).transcript = t at hopening hok ⊢
  have hstart : start context proof setup.grid frame cw
      = { transcript := t, bytes := (Prover.ringSwitch O cw nonce setup arithmetic message t).bytes
            ++ rest, compactWork := cw } := by
    rw [← hopening, ← ht]
    rfl
  simp only [Prover.ringSwitch, Prover.bind, Prover.pure] at hstart hok ⊢
  obtain ⟨hreduceOk, hswitchOk, -⟩ := hok
  generalize hR : Prover.reduce O cw nonce setup arithmetic
    (bitsOf setup.masks.witnessWords (wordOf message))
    (masksOf setup.masks.witnessWords (wordOf message)) t = R at hstart hreduceOk hswitchOk ⊢
  obtain ⟨x, hx, hbatched⟩ := value_reduce O cw nonce setup arithmetic message t
    (by rw [hR]; exact hreduceOk)
  rw [hR] at hbatched
  -- The decoded lemma of the stage, at every point and every batch.
  have hdecoded := fun (point : List F128) (hpoint : point.length = setup.grid.logBits)
      (delta : List F128) (hdelta : delta.length = 128) (eta : F128) =>
    packed_of_holds hfits PQZcash.Hinoki.RingSwitch.Dual.isDual_dualBasis hwell hstop hlayout
      harithmetic hclaim
      hbinary htriples hsquare hx hpoint hdelta eta
  have hmasks : R.value.batched.maskWeights.size = setup.masks.affineWords := by
    rw [hbatched]
    exact (hdecoded (List.replicate setup.grid.logBits 0) (by simp) (List.replicate 128 0)
      (by simp) 0).2.1
  have htrace : ∀ rounds : List Bitz.Round, rounds.length = setup.grid.logBits →
      rounds = switchRounds setup R.value.batched (bitsOf setup.masks.witnessWords (wordOf message))
        (masksOf setup.masks.witnessWords (wordOf message)) (rounds.map (·.challenge)) →
      ∀ i < 128, trace (honestValue (dualBasis (· * ·)) setup.masks.witnessWords
        (terminalOf setup R.value.batched rounds) R.value.batched.maskWeights (wordOf message) i)
        = 0 := by
    intro rounds hlen hrounds i hi
    rw [hbatched] at hrounds ⊢
    have hread := (hdecoded (rounds.map (·.challenge)) (by rw [List.length_map, hlen])
      (List.replicate 128 0) (by simp) 0).2.2.2.1
    rw [← hrounds] at hread
    refine hread.values_trace _ ?_
    simp only [switchTrace, honestTrace]
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have hre := honest_reduce O cw nonce hstop arithmetic
    (bitsOf setup.masks.witnessWords (wordOf message))
    (masksOf setup.masks.witnessWords (wordOf message)) t (by rw [hR]; exact hreduceOk)
  rw [hR] at hre
  have hsw := honest_switch O cw nonce (dual := dualBasis (· * ·)) (message := message) hmasks
    htrace R.transcript hswitchOk rest
  rw [runTables_run, hstart]
  simp only [List.append_nil, List.append_assoc]
  rw [hre]
  dsimp only
  rw [hsw]
  dsimp only
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  obtain ⟨rounds, delta, eta, ctx, hrounds, hlen, hdelta, hvalue⟩ :=
    value_switch O cw nonce setup (dualBasis (· * ·)) R.value.batched message R.transcript
  rw [hvalue]
  rw [hbatched] at hrounds ⊢
  have h := (hdecoded (rounds.map (·.challenge)) (by rw [List.length_map, hlen]) delta hdelta
    eta).2.2.2.2
  rw [← hrounds] at h
  exact h

/-- **The ring switch of a key accepts an honest prover's stream.** For a key with a setup for the
stage, the stage that the verifier runs (`Key.ringSwitch`, with `F128.mulFast` and the verifier's
answers for the binary circuit) accepts what `run_accepts` accepts, with the claim and the context
that the BitZ reduction left, the key's frame and its rule for nonces. The setup fits, its circuit
is well formed and the masks of its sumcheck are a layer of its rounds, as the key's setup is. -/
theorem Key.ringSwitch_accepts {O : blake3.Tables} {nonce : Transcript → ℕ → UInt64} {key : Key}
    {setup : Setup} (hsetup : key.ringSwitchSetup? = some setup)
    (hstop : ∀ c, setup.circuit = some c → c.stop ≤ 2 ^ setup.grid.logBits)
    {reduction : Bitz.Reduction}
    (harithmetic : reduction.claim.maskWeights.size = setup.masks.gkr.words)
    {message : List F128}
    (hclaim : ClaimHolds setup (Claim.ofArithmetic reduction.claim)
      (bitsOf setup.masks.witnessWords (wordOf message))
      (masksOf setup.masks.witnessWords (wordOf message)))
    (hbinary : RingSwitch.Join.BinaryHolds setup.circuit setup.masks.witnessWords message)
    (htriples : ∀ c, setup.circuit = some c →
      Bitz.TriplesHold
        (fun k => masksOf setup.masks.witnessWords (wordOf message) (setup.masks.gkr.words + k))
        (1 + 2 * arity c.products))
    (hsquare : BlindSquared setup message) {proof : Proof} {rest : List UInt8}
    (hopening : proof.opening = (Prover.ringSwitch O key.relation.compactWork nonce setup
      reduction.claim message (start reduction.exchange.context proof setup.grid key.frame
        key.relation.compactWork).transcript).bytes ++ rest)
    (hok : (Prover.ringSwitch O key.relation.compactWork nonce setup reduction.claim message
      (start reduction.exchange.context proof setup.grid key.frame
        key.relation.compactWork).transcript).ok) :
    ∃ output, (key.ringSwitch reduction proof).runTables O = some (.ok output)
      ∧ output.rest = rest
      ∧ output.packed = packedOf proof (Prover.ringSwitch O key.relation.compactWork nonce setup
          reduction.claim message (start reduction.exchange.context proof setup.grid key.frame
            key.relation.compactWork).transcript).value.2
      ∧ PackedHolds output.packed.weights output.packed.target message := by
  obtain ⟨output, hrun, hrest, hclaim', hpacked⟩ := run_accepts (fits_of_ringSwitchSetup? hsetup)
    (fun c hc => wellFormed_of_ringSwitchSetup? hsetup hc) hstop
    (PQZcash.Hinoki.Key.masks_of_ringSwitchSetup? hsetup).1 harithmetic hclaim
    hbinary htriples hsquare hopening hok
  refine ⟨output, ?_, hrest, hclaim', hpacked⟩
  unfold PQZcash.Hinoki.Key.ringSwitch PQZcash.Hinoki.Key.ringSwitchUsing
  rw [hsetup]
  simp only [runTables_bind, runTables_pure]
  rw [show (F128.mulFast : F128 → F128 → F128) = (· * ·) from F128.mulFast_eq_mul, hrun]

end PQZcash.Hinoki.Complete.RingSwitch
