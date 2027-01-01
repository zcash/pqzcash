module

public import PQZcash.Hinoki.Soundness.Join.RingSwitch.Binary
public import PQZcash.Hinoki.Soundness.Join.RingSwitch.Bitz
public import PQZcash.Hinoki.Soundness.RingSwitch
public import PQZcash.Hinoki.Soundness.RingSwitch.Dual

@[expose] public section

/-!
# The ring switch, joined to the binary circuit and to the product tree

The soundness of Hinoki's verifier is proved stage by stage, from the opening back, for one
committed message. This file is the step of the sixth stage (`Key.ringSwitch`): from the packed
claim that the stage leaves for BEEP, back to what the stages before it are about.

## The statement

`bitz_of_packed`: let the sixth stage accept for a key, on what the BitZ reduction left. If the
packed claim holds of a committed message (`Packing.PackedHolds`), then *either*

* the claim of the BitZ reduction holds of the bits and the masks of the message, as a sum over
  the whole witness grid (`BitzHolds`), and
* the gates and the bindings of the key's binary circuit hold of those bits (`BinaryHolds`),

*or* a challenge of the stage is in its set (`Hit`).

`BitzHolds` is the third hypothesis of the product tree's lemma
(`ProductTree.products_of_gridSum`), for the bits as Booleans (`bitOf`), their values as
elements of the field (`Packing.bitsOf`) and the masks (`Packing.masksOf`). The first two
hypotheses hold of every message (`gridSum_of_bitzHolds`). So the conclusion here is what that
lemma assumes.

## The challenges and their sets

The stage's output does not hold all that the stage read and sampled. `Steps` holds the rest,
with the states of the exchange between the steps, and `Ran` names each step with the state that
it ran from. So each challenge is what one exchange sampled from a named state.

`Hit` has three cases. Each set is given by the message and by what went through the transcript
before the challenge, and its size is bounded where it is defined.

* A challenge of the sumcheck over the products of the binary circuit is in one of its six sets
  (`Gates.Hit`): the point that batches the gates, a round, the sacrifice, the join, the block
  of four, the weights of the bound bits.
* The scalar that batches the two claims is in its `Packing.batchSet`, of one element at most.
* A challenge of the opening's sumcheck or of the trace packing is in its set
  (`Packing.SwitchHit`): a round, in a `Gates.roundSet` of two elements at most, or one of the
  128 batch weights or the last scalar, each in a set of one element at most.

## What is not proved

Nothing is proved here about the chance that a challenge is in its set, nor that a run of the whole
verifier gives the run of the stage that the theorem takes.
-/

namespace PQZcash.Hinoki.RingSwitch.Join

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing
open Finset

/-! ## What the stage establishes of the message -/

/-- **The gates and the bindings of the binary circuit hold of the bits of a committed
message**, for the `witnessWords` words that hold the witness. It says nothing for a key without
a binary circuit. -/
def BinaryHolds (circuit : Option Circuit) (witnessWords : ℕ) (message : List F128) : Prop :=
  ∀ c, circuit = some c →
    GatesHold c (bitsOf witnessWords (wordOf message))
      ∧ BindingsHold c (bitsOf witnessWords (wordOf message))

/-- **The three hypotheses of the product tree's lemma, for the readings of a message.** If the
claim of the BitZ reduction holds of a message (`BitzHolds`), then the values of the bits are 1
or 0 with the Booleans, they are zero past the words of the witness, and the sum over the grid
is the target: what `ProductTree.products_of_gridSum` takes of `bit`, `value` and `masks`. -/
theorem gridSum_of_bitzHolds {layout : BitzLayout} {claim : Bitz.SumClaim} {message : List F128}
    (h : BitzHolds layout claim message) :
    (∀ address < layout.endWord * 128,
        bitsOf layout.endWord (wordOf message) address
          = if bitOf layout.endWord message address then 1 else 0)
      ∧ (∀ address, layout.endWord * 128 ≤ address → address < 2 ^ layout.grid.logBits →
        bitsOf layout.endWord (wordOf message) address = 0)
      ∧ ∑ address ∈ range (2 ^ layout.grid.logBits),
            Bitz.ProductTree.weight claim layout.grid.rows address
              * bitsOf layout.endWord (wordOf message) address
          + ∑ word ∈ range claim.maskWeights.size,
            claim.maskWeights.getD word 0 * masksOf layout.endWord (wordOf message) word
        = claim.target :=
  ⟨fun address _ => bitsOf_eq_ite layout.endWord message address,
    fun _ hle _ => bitsOf_eq_zero layout.endWord (wordOf message) hle, h⟩

/-! ## The steps of an accepted stage -/

/-- **What an accepted stage read and sampled that its output does not hold**, and the states
of the exchange between its steps. -/
structure Steps where
  /-- The steps for the binary circuit, for a key that has one. -/
  binary : Option BinarySteps
  /-- The state of the exchange after the first part of the stage. -/
  batched : Bitz.Exchange
  /-- The rounds of the opening's sumcheck. -/
  rounds : List Bitz.Round
  /-- The state of the exchange after the rounds. -/
  folded : Bitz.Exchange
  /-- The state of the exchange after the trace packing. -/
  traced : Bitz.Exchange
  /-- The state of the exchange at the end of the stage. -/
  last : Bitz.Exchange

/-- **The steps are those of an accepted stage**, from the state `first` of the exchange, on
the claim `arithmetic` of the BitZ reduction. Each step is named with the state that it ran
from, and what the stage leaves is computed from what the steps read. -/
structure Ran (O : blake3.Tables) (setup : Setup) (arithmetic : Bitz.SumClaim)
    (first : Bitz.Exchange) (output : Output) (s : Steps) : Prop where
  /-- The first part of the stage ran from the state `first`. -/
  reduces : Reduces O setup arithmetic first s.batched output.reduced s.binary
  /-- The rounds of the opening's sumcheck went through the transcript after it, one for each
  bit of an address in the witness grid. -/
  rounds : (Bitz.rounds setup.grid.logBits).result O s.batched = .ok (s.rounds, s.folded)
  /-- The trace packing went through the transcript after the rounds. -/
  trace : traceExchange.result O s.folded = .ok (output.trace, s.traced)
  /-- The transcript sampled the context of the packed claim last. -/
  context : sampleContext.result O s.traced = .ok (output.packed.context, s.last)
  /-- The stage leaves the transcript where the steps end. -/
  transcript : output.transcript = s.last.transcript
  /-- The stage leaves the bytes that the steps did not read. -/
  rest : output.rest = s.last.bytes
  /-- What the opening's sumcheck ended with is computed from the rounds. -/
  terminal : output.terminal = terminalOf setup output.reduced.batched s.rounds
  /-- The weights of the packed claim are those that the trace packing computes. -/
  weights : output.packed.weights
    = (pack (· * ·) (dualBasis (· * ·)) setup.masks.witnessWords
        (terminalOf setup output.reduced.batched s.rounds) output.reduced.batched.maskWeights
        output.trace).weights
  /-- The target of the packed claim is the one that the trace packing computes. -/
  target : output.packed.target
    = (pack (· * ·) (dualBasis (· * ·)) setup.masks.witnessWords
        (terminalOf setup output.reduced.batched s.rounds) output.reduced.batched.maskWeights
        output.trace).target

/-- The steps for the binary circuit of an accepted stage are those of a run of its first
part. -/
theorem Ran.binaryRan {O : blake3.Tables} {setup : Setup} {arithmetic : Bitz.SumClaim}
    {first : Bitz.Exchange} {output : Output} {s : Steps}
    (h : Ran O setup arithmetic first output s) {b : BinarySteps} (hb : s.binary = some b) :
    BinaryRan O setup arithmetic first s.batched output.reduced b := by
  have hreduces := h.reduces
  rw [hb] at hreduces
  exact hreduces

/-- **An accepted stage ran its steps**, with the product of the field and the verifier's passes
over the binary circuit. -/
theorem ran_of_run {O : blake3.Tables} {setup : Setup} {frame : Vector UInt8 6}
    {compactWork : Bool} {proof : Proof} {context : Vector UInt8 32}
    {arithmetic : Bitz.SumClaim} {output : Output}
    (h : (run (· * ·) setup (setup.answers Circuit.answer) frame compactWork proof context
      arithmetic).runTables O = .ok output) :
    ∃ steps, Ran O setup arithmetic (start context proof setup.grid frame compactWork) output
      steps := by
  rw [runTables_run] at h
  split at h
  · exact absurd h (by simp)
  · rename_i reduced state hreduce
    split at h
    · exact absurd h (by simp)
    · rename_i switched last hswitch
      rw [Except.ok.injEq] at h
      obtain ⟨binary, hbinary⟩ := reduces_of_reduce hreduce
      unfold switch at hswitch
      split at hswitch
      · rw [Step.result_refuse] at hswitch
        exact absurd hswitch (by simp)
      · obtain ⟨rounds, folded, hrounds, hswitch⟩ := Step.of_result_bind hswitch
        obtain ⟨m, traced, htrace, hswitch⟩ := Step.of_result_bind hswitch
        obtain ⟨sampled, final, hcontext, hswitch⟩ := Step.of_result_bind hswitch
        rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hswitch
        rw [hswitch.2] at hcontext
        rw [← h, ← hswitch.1]
        exact ⟨⟨binary, state, rounds, folded, traced, last⟩,
          hbinary, hrounds, htrace, hcontext, rfl, rfl, rfl, rfl, rfl⟩

/-- **The weights of the batched claim of an accepted first part are a table**, for a binary
circuit that `Circuit.read?` returned. -/
theorem isTable_of_reduces {O : blake3.Tables} {setup : Setup}
    (hwell : ∀ c, setup.circuit = some c → WellFormed c) {arithmetic : Bitz.SumClaim}
    {first last : Bitz.Exchange} {reduced : Reduced} {binary : Option BinarySteps}
    (h : Reduces O setup arithmetic first last reduced binary) :
    IsTable setup reduced.batched := by
  cases binary with
  | none =>
    obtain ⟨-, -, -, hbatched⟩ := h
    rw [hbatched]
    exact isTable_of_binary_none setup rfl
  | some b =>
    have hran : BinaryRan O setup arithmetic first last reduced b := h
    rw [hran.batched]
    exact isTable_batch
      (isTable_binaryClaim hran.circuit (hwell _ hran.circuit) hran.stop _ _ _ _) _ _

/-! ## A challenge in its set -/

/-- **A challenge of the stage is in its set**, for the claim of the BitZ reduction, what the
stage left, its steps, and the committed message. The bits and the masks are those of the
message, for the witness words of the setup. -/
inductive Hit (dual : Array F128) (setup : Setup) (arithmetic : Bitz.SumClaim)
    (output : Output) (s : Steps) (message : List F128) : Prop
  /-- A challenge of the sumcheck over the products of the binary circuit is in one of its six
  sets (`Gates.Hit`). The masks of that sumcheck come after those of the product tree. -/
  | gates (b : BinarySteps) (hb : s.binary = some b)
    (h : Gates.Hit b.circuit (bitsOf setup.masks.witnessWords (wordOf message))
      (fun k => masksOf setup.masks.witnessWords (wordOf message) (setup.masks.gkr.words + k))
      b.messages b.weights)
  /-- The scalar that batches the claim of the BitZ reduction with the claim of the binary
  circuit is in its `batchSet`. -/
  | batch (b : BinarySteps) (hb : s.binary = some b)
    (h : b.beta ∈ batchSet setup arithmetic (b.claim setup.masks.gkr.words)
      (bitsOf setup.masks.witnessWords (wordOf message))
      (masksOf setup.masks.witnessWords (wordOf message)))
  /-- A challenge of the opening's sumcheck or of the trace packing is in its set
  (`SwitchHit`). -/
  | switch (h : SwitchHit dual setup output.reduced.batched s.rounds output.trace message)

/-! ## The stage -/

/-- **The stage, on its steps.** Fix the committed message, and let the steps be those of an
accepted stage. If the packed claim that the stage leaves holds of the message, then *either*
the claim of the BitZ reduction holds of the bits and the masks of the message, and the gates
and the bindings of the binary circuit hold of the bits, *or* a challenge of the stage is in its
set (`Hit`).

It is for a setup that fits, with a binary circuit that `Circuit.read?` returned: both hold of what
the stage takes from a key (`bitz_of_packed`). That the verifier's dual basis is dual is
`Dual.isDual_dualBasis`. -/
theorem claims_of_ran {O : blake3.Tables} {setup : Setup} (hfits : Fits setup)
    (hwell : ∀ c, setup.circuit = some c → WellFormed c)
    {arithmetic : Bitz.SumClaim} {first : Bitz.Exchange} {output : Output} {s : Steps}
    (hran : Ran O setup arithmetic first output s) {message : List F128}
    (hpacked : PackedHolds output.packed.weights output.packed.target message) :
    (ClaimHolds setup (Claim.ofArithmetic arithmetic)
          (bitsOf setup.masks.witnessWords (wordOf message))
          (masksOf setup.masks.witnessWords (wordOf message))
        ∧ BinaryHolds setup.circuit setup.masks.witnessWords message)
      ∨ Hit (dualBasis (· * ·)) setup arithmetic output s message := by
  rw [hran.weights, hran.target] at hpacked
  rcases claim_of_packed hfits Dual.isDual_dualBasis (isTable_of_reduces hwell hran.reduces)
    (Bitz.length_of_rounds hran.rounds) (of_traceExchange hran.trace) hpacked with hclaim | hhit
  · rcases claims_of_reduces hwell hran.reduces hclaim with hboth | ⟨b, hb, hbeta | hgates⟩
    · exact Or.inl hboth
    · exact Or.inr (Hit.batch b hb hbeta)
    · exact Or.inr (Hit.gates b hb hgates)
  · exact Or.inr (Hit.switch hhit)

/-- **The ring switch, from the packed claim back.** Let the sixth stage of the verifier accept
for a key, on what the BitZ reduction left. Then the stage ran its steps (`Ran`), from the
exchange at its start. And for every committed message of which the packed claim that the stage
leaves holds, *either* the claim of the BitZ reduction holds of the bits and the masks of the
message, as the sum over the witness grid that the product tree takes (`BitzHolds`), and the
gates and the bindings of the key's binary circuit hold of the bits (`BinaryHolds`), *or* a
challenge of the stage is in its set (`Hit`).

The layout is the key's layout of the BitZ reduction. -/
theorem bitz_of_packed {O : blake3.Tables} {key : Key} {layout : BitzLayout}
    (hlayout : key.bitz? = some layout) {reduction : Bitz.Reduction} {proof : Proof}
    {output : Output}
    (h : (key.ringSwitch reduction proof).runTables O = some (.ok output)) :
    ∃ setup steps, key.ringSwitchSetup? = some setup
      ∧ Ran O setup reduction.claim
        (start reduction.exchange.context proof setup.grid key.frame key.relation.compactWork)
        output steps
      ∧ ∀ message, PackedHolds output.packed.weights output.packed.target message →
        (BitzHolds layout reduction.claim message
            ∧ BinaryHolds setup.circuit layout.endWord message)
          ∨ Hit (dualBasis (· * ·)) setup reduction.claim output steps message := by
  cases hsetup : key.ringSwitchSetup? with
  | none =>
    unfold Key.ringSwitch Key.ringSwitchUsing at h
    rw [hsetup] at h
    exact absurd h (by simp [runTables_pure])
  | some setup =>
    rw [Key.ringSwitch, Key.runTables_ringSwitchUsing O hsetup, Option.some.injEq,
      run_mulFast] at h
    obtain ⟨steps, hran⟩ := ran_of_run h
    refine ⟨setup, steps, rfl, hran, fun message hpacked => ?_⟩
    obtain ⟨-, -, hwords⟩ := setup_of_bitz? hsetup hlayout
    rcases claims_of_ran (fits_of_ringSwitchSetup? hsetup)
      (fun c hc => wellFormed_of_ringSwitchSetup? hsetup hc) hran hpacked with
      ⟨hbitz, hbinary⟩ | hhit
    · refine Or.inl ⟨(bitzHolds_iff_claimHolds hsetup hlayout _ _).mpr hbitz, ?_⟩
      rw [← hwords]
      exact hbinary
    · exact Or.inr hhit

end PQZcash.Hinoki.RingSwitch.Join
