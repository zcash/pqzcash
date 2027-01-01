module

public import PQZcash.Hinoki.Soundness.RingSwitch.Batch

@[expose] public section

/-!
# The first part of the ring switch, with the binary circuit behind it

The first part of the sixth stage of Hinoki's verifier (`reduce` in
`PQZcash/Hinoki/RingSwitch/Claim.lean`) computes the claim of the binary circuit, for a key that
has one, and batches it with the claim of the BitZ reduction. The lemma of the batch
(`Packing.claims_of_batch`) goes from the batched claim to the two claims, and the lemma of the
binary circuit (`Gates.gates_of_binaryClaim`) goes from its claim to its gates and bindings.
This file puts the second behind the first, for a run of the part.

## The steps of the part

The two lemmas are about what the part read and sampled: the messages of the sumcheck over the
products, the weights of the bound bits, and the scalar of the batch. The stage's output does
not hold them. `BinarySteps` holds them, with the states of the exchange between the steps, and
`BinaryRan` says that they are those of a run: each step is named with the state that it ran
from, so each challenge is what one exchange sampled from a state that is named. `Reduces` is
`BinaryRan` for a key with a binary circuit, and says that nothing went through the transcript
for a key without one. An accepted part has such steps (`reduces_of_reduce`).

## What is proved

`claims_of_reduces`: fix the committed bits and masks. If the batched claim of an accepted first
part holds of them, then *either* the claim of the BitZ reduction holds of them, and the gates
and the bindings of the binary circuit hold of the bits, *or* the scalar of the batch is in its
`Packing.batchSet`, *or* a challenge of the sumcheck over the products is in one of its six sets
(`Gates.Hit`). The bounds of the sets are those of the two lemmas.

It is for a binary circuit that `Circuit.read?` returned, which the circuit of a key is. Nothing
is proved here about the chance that a challenge is in its set.
-/

namespace PQZcash.Hinoki.RingSwitch.Join

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing
open Finset

/-! ## The steps of the first part -/

/-- **The step that reads the weights of the bound bits**, as the first part of the stage runs
it. For a circuit that is placed apart it is the exchange of the weights
(`bindingExchange`). For one that is not, nothing goes through the transcript and there are no
weights. -/
def bindingStep (c : Circuit) : Bitz.Step (Array F128) :=
  match c.placement with
  | some _ => bindingExchange c.boundBits >>= fun bindings => Pure.pure bindings.weights
  | none => Pure.pure #[]

/-- **What the step of the weights is**: nothing, for a circuit that is not placed apart, and
the exchange of the weights for one that is. -/
theorem of_bindingStep {O : blake3.Tables} {c : Circuit} {e last : Bitz.Exchange}
    {weights : Array F128} (h : (bindingStep c).result O e = .ok (weights, last)) :
    (c.placement = none ∧ weights = #[] ∧ last = e)
      ∨ ∃ bindings, c.placement.isSome
        ∧ (bindingExchange c.boundBits).result O e = .ok (bindings, last)
        ∧ weights = bindings.weights := by
  unfold bindingStep at h
  split at h
  · rename_i placement hplacement
    obtain ⟨bindings, state, hbindings, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [h.2] at hbindings
    exact Or.inr ⟨bindings, by rw [hplacement]; rfl, hbindings, h.1.symm⟩
  · rename_i hplacement
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨hplacement, h.1.symm, h.2.symm⟩

/-- **What the first part of the stage read and sampled for a binary circuit**, and the states
of the exchange between its three steps. The stage's output does not hold these. -/
structure BinarySteps where
  /-- The binary circuit. -/
  circuit : Circuit
  /-- What the sumcheck over the products read and sampled. -/
  messages : BinaryMessages
  /-- The state of the exchange after that sumcheck. -/
  summed : Bitz.Exchange
  /-- The weights of the bound bits. -/
  weights : Array F128
  /-- The state of the exchange after the weights. -/
  weighed : Bitz.Exchange
  /-- The scalar that batches the claim of the BitZ reduction with the claim of the circuit. -/
  beta : F128

/-- **The claim of the binary circuit that the stage computes** from what it read, where
`gkrWords` masks of the product tree come before those of the circuit's sumcheck. It is
`binaryClaim`, with the constant that a pass of the verifier over the circuit gives. -/
def BinarySteps.claim (b : BinarySteps) (gkrWords : ℕ) : Claim :=
  binaryClaim (· * ·) b.circuit gkrWords b.messages
    (b.circuit.constant (Scale.of (· * ·) (projectionOf (· * ·) b.messages))
      (projectionOf (· * ·) b.messages))
    b.weights

/-- **The steps for the binary circuit are those of a run** of the first part of the stage,
from the state `first` of the exchange to the state `last`, on the claim `arithmetic` of the
BitZ reduction. Each of the three steps is named with the state that it ran from. -/
structure BinaryRan (O : blake3.Tables) (setup : Setup) (arithmetic : Bitz.SumClaim)
    (first last : Bitz.Exchange) (reduced : Reduced) (b : BinarySteps) : Prop where
  /-- The setup has the circuit. -/
  circuit : setup.circuit = some b.circuit
  /-- All the bits of the circuit are in the witness grid. -/
  stop : b.circuit.stop ≤ 2 ^ setup.grid.logBits
  /-- The sumcheck over the products went through the transcript from the state `first`. -/
  sumcheck : (binaryExchange b.circuit.gates b.circuit.products).result O first
    = .ok (b.messages, b.summed)
  /-- The weights of the bound bits were read after it. -/
  bindings : (bindingStep b.circuit).result O b.summed = .ok (b.weights, b.weighed)
  /-- The scalar of the batch was sampled after them, when the transcript had absorbed the
  targets of the two claims. -/
  scalar : (batchExchange arithmetic.target (b.claim setup.masks.gkr.words).target).result O
    b.weighed = .ok (b.beta, last)
  /-- The claim of the binary circuit is the one that the stage computes from what it read. -/
  binary : reduced.binary = some (b.claim setup.masks.gkr.words)
  /-- The batched claim is the batch of the two claims with the scalar. -/
  batched : reduced.batched
    = RingSwitch.batch (· * ·) b.beta arithmetic (b.claim setup.masks.gkr.words)

/-- **The first part of an accepted stage**, from the state `first` of the exchange to the
state `last`. Without a binary circuit nothing goes through the transcript, and the claim of the
BitZ reduction goes on as it is. With one, the steps for it ran (`BinaryRan`). -/
def Reduces (O : blake3.Tables) (setup : Setup) (arithmetic : Bitz.SumClaim)
    (first last : Bitz.Exchange) (reduced : Reduced) : Option BinarySteps → Prop
  | none =>
    setup.circuit = none ∧ last = first ∧ reduced.binary = none
      ∧ reduced.batched = Claim.ofArithmetic arithmetic
  | some b => BinaryRan O setup arithmetic first last reduced b

/-- **An accepted first part of the stage ran its steps**, with the product of the field and
the verifier's passes over the binary circuit. -/
theorem reduces_of_reduce {O : blake3.Tables} {setup : Setup} {arithmetic : Bitz.SumClaim}
    {e last : Bitz.Exchange} {reduced : Reduced}
    (h : (reduce (· * ·) setup (setup.answers Circuit.answer) arithmetic).result O e
      = .ok (reduced, last)) :
    ∃ binary, Reduces O setup arithmetic e last reduced binary := by
  unfold reduce at h
  split at h
  · rename_i hnone
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    refine ⟨none, hnone, h.2.symm, ?_, ?_⟩ <;> rw [← h.1]
  · rename_i c hsome
    obtain ⟨m, summed, hsumcheck, h⟩ := Step.of_result_bind h
    split at h
    · rw [Step.result_refuse] at h
      exact absurd h (by simp)
    · rename_i hstop
      obtain ⟨weights, weighed, hweights, h⟩ := Step.of_result_bind h
      obtain ⟨beta, after, hbeta, h⟩ := Step.of_result_bind h
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      -- The constant of the claim is what a pass of the verifier over the circuit gives.
      have hconstant : setup.answers Circuit.answer (.constant (projectionOf (· * ·) m))
          = c.constant (Scale.of (· * ·) (projectionOf (· * ·) m))
            (projectionOf (· * ·) m) := by
        simp [Setup.answers, hsome, Circuit.answer_eq, Circuit.answerBy]
      rw [hconstant] at hbeta h
      rw [h.2] at hbeta
      refine ⟨some ⟨c, m, summed, weights, weighed, beta⟩, hsome, Nat.le_of_not_lt hstop,
        hsumcheck, hweights, hbeta, ?_, ?_⟩ <;> rw [← h.1] <;> rfl

/-! ## From the batched claim back -/

/-- **The first part of the stage, with the binary circuit behind it.** Fix the committed bits
and masks, and let the first part of the stage accept. If the batched claim that it leaves holds
of them, then *either* the claim of the BitZ reduction holds of them, and the gates and the
bindings of the binary circuit hold of the bits, *or* the scalar of the batch is in its
`batchSet`, *or* a challenge of the sumcheck over the products is in its set (`Gates.Hit`).

It is for a binary circuit that `Circuit.read?` returned, which the circuit of a key is
(`Gates.wellFormed_of_ringSwitchSetup?`). -/
theorem claims_of_reduces {O : blake3.Tables} {setup : Setup}
    (hwell : ∀ c, setup.circuit = some c → WellFormed c) {arithmetic : Bitz.SumClaim}
    {first last : Bitz.Exchange} {reduced : Reduced} {binary : Option BinarySteps}
    (h : Reduces O setup arithmetic first last reduced binary) {bit mask : ℕ → F128}
    (hclaim : ClaimHolds setup reduced.batched bit mask) :
    (ClaimHolds setup (Claim.ofArithmetic arithmetic) bit mask
        ∧ ∀ c, setup.circuit = some c → GatesHold c bit ∧ BindingsHold c bit)
      ∨ ∃ b, binary = some b
        ∧ (b.beta ∈ batchSet setup arithmetic (b.claim setup.masks.gkr.words) bit mask
          ∨ Gates.Hit b.circuit bit (fun k => mask (setup.masks.gkr.words + k)) b.messages
            b.weights) := by
  cases binary with
  | none =>
    obtain ⟨hnone, -, -, hbatched⟩ := h
    rw [hbatched] at hclaim
    refine Or.inl ⟨hclaim, fun c hc => ?_⟩
    rw [hnone] at hc
    exact absurd hc (by simp)
  | some b =>
    have hran : BinaryRan O setup arithmetic first last reduced b := h
    rw [hran.batched] at hclaim
    rcases claims_of_batch hclaim with ⟨harithmetic, hbinary⟩ | hbeta
    · rcases gates_of_binaryClaim setup.masks.gkr.words hran.circuit
          (hwell _ hran.circuit) hran.stop (of_binaryExchange hran.sumcheck) hbinary with
        hgates | hhit
      · refine Or.inl ⟨harithmetic, fun c hc => ?_⟩
        rw [hran.circuit, Option.some.injEq] at hc
        rw [← hc]
        exact hgates
      · exact Or.inr ⟨b, rfl, Or.inr hhit⟩
    · exact Or.inr ⟨b, rfl, Or.inl hbeta⟩

end PQZcash.Hinoki.RingSwitch.Join
