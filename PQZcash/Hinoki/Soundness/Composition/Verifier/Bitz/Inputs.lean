module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Model
public import PQZcash.Hinoki.Soundness.BitSumcheck
public import PQZcash.Hinoki.Soundness.Composition.Verifier.BitStates
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Commitment
public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasStage
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Stages
public import PQZcash.Hinoki.Transcript.Decode

@[expose] public section

/-!
# The inputs of the fifth stage, read from the log

The sets of the BitZ reduction's challenges are for the inputs of the reduction
(`Bitz.Inputs.of`): the claim that the masked Pallas reduction left, the terminal of the bit
sumcheck, and the columns that the proof announces. The reduction's transcript holds them only
through the context that the circuit transcript sampled at its end. This file reads them from a
log and a state of the reduction's transcript.

* `Leaves key c claim terminal bits`: an accepted start, masked Pallas reduction and bit
  sumcheck of the key, against some oracles, left the circuit transcript `c`, with that claim,
  that terminal and those announced columns. `Leaves.unique`: the circuit transcript fixes the
  three, by what the transcript records of the two stages
  (`pallasReduction_recorded`, `same_exchange`).
* `circuitAt before context` is the valid state that the log has a sample of 32 bytes from
  whose answer starts with the context. `circuitAt_eq`: it is the state of a run whose sample
  is in the log, unless two answers of the log agree in their first 32 bytes.
* `contextOf? s` is the context that a state of the reduction's transcript holds, its first
  message.
* `circuit_of_run`: for the stages of an accepted run, the circuit transcript after the bit
  sumcheck is valid, holds the header of the start, and leaves what the stages left.

The inputs themselves, `inputsOfCircuit` and the reading `inputsAt`, are in
`PQZcash/Hinoki/Soundness/Composition/Verifier/Bitz/InputsAt.lean`, after the replay that reads
what a circuit transcript was left with (`leaves?`).

Proved: the statements above, for a key whose domain is shorter than `2 ^ 64` bytes. Not proved
here: that the sample of the context is in the log before a query of the reduction, which is
in the file of the reading.
-/

namespace PQZcash.Hinoki.Composition.BitzTie

open CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

variable {M : StageModel} {prover : Adversary}

/-! ## What a circuit transcript leaves -/

/-- **The circuit transcript `c` was left with a claim, a terminal and announced columns**: an
accepted start of the verifier, masked Pallas reduction and bit sumcheck of the key, against
some oracles and on some public inputs and proof, left `c`, the claim of the reduction, the
terminal of the sumcheck, and the proof's part for the sumcheck. -/
def Leaves (key : Key) (c : Transcript) (claim : Pallas.Claim)
    (terminal : BitSumcheck.Terminal) (bits : BitSumcheckProof) : Prop :=
  ∃ (O : blake3.Tables) (publicInputs : List (List Fp)) (proof : Proof) (start : Transcript)
    (pallas : Pallas.Output) (out : BitSumcheck.Output),
    (Verifier.start key.header publicInputs proof).runTables O = some start
      ∧ (key.pallasReduction publicInputs proof start).runTables O = .ok pallas
      ∧ (key.bitSumcheck pallas.batch.words proof pallas.transcript).runTables O = .ok out
      ∧ out.transcript = c ∧ pallas.claim = claim ∧ out.terminal = terminal
      ∧ proof.bits = bits

/-- **The circuit transcript fixes what the two stages left.** Two runs that left one circuit
transcript left the same claim, the same terminal and the same announced columns. -/
theorem Leaves.unique {key : Key} {c : Transcript} {claim claim' : Pallas.Claim}
    {terminal terminal' : BitSumcheck.Terminal} {bits bits' : BitSumcheckProof}
    (h : Leaves key c claim terminal bits) (h' : Leaves key c claim' terminal' bits') :
    claim = claim' ∧ terminal = terminal' ∧ bits = bits' := by
  obtain ⟨O, publicInputs, proof, start, pallas, out, hstart, hpallas, hbits, rfl, rfl, rfl,
    rfl⟩ := h
  obtain ⟨O', publicInputs', proof', start', pallas', out', hstart', hpallas', hbits',
    htranscript, rfl, rfl, rfl⟩ := h'
  obtain ⟨ch, hexchange, hterminal⟩ := Key.exchange_of_bitSumcheckWithin hbits
  obtain ⟨ch', hexchange', hterminal'⟩ := Key.exchange_of_bitSumcheckWithin hbits'
  have hgrows := grows_exchange _ _ _ _ O _ _ _ hexchange
  have hgrows' := grows_exchange _ _ _ _ O' _ _ _ hexchange'
  obtain ⟨-, -, hclaim, hbatch, hsame⟩ := pallasReduction_recorded hstart hstart' hpallas
    hpallas' (whole := out.transcript.history) hgrows.2 (htranscript ▸ hgrows'.2)
  obtain ⟨⟨hchallenges, hproof⟩, -⟩ := same_exchange _ _ _ proof.bits proof'.bits O O'
    pallas.transcript pallas'.transcript ch ch' out.transcript out'.transcript hsame hexchange
    hexchange' (Comparable.of_eq (congrArg Transcript.history htranscript.symm))
  refine ⟨hclaim, ?_, hproof⟩
  rw [hterminal, hterminal', hbatch, hproof, hchallenges]

/-- Inputs of no run: every part is empty or zero. -/
def noInputs : Bitz.Inputs where
  rowsConstant := #[]
  rowsRoot := #[]
  columns := #[]
  terminal := ⟨0, 0⟩
  roundWeights := []
  bridgeWeights := []
  announcedColumns := []
  pallasTarget := 0
  pallasWeights := []

/-! ## The circuit transcript of a run -/

/-- **The circuit transcript after the bit sumcheck, for the stages of an accepted run**, of a
key whose domain is shorter than `2 ^ 64` bytes: it is valid, it is the circuit's, its history
starts with that of the start, and it was left with the claim, the terminal and the announced
columns of the run. -/
theorem circuit_of_run {key : Key} {O : blake3.Tables} {publicInputs : List (List Fp)}
    {bytes : List UInt8} {s : Stages} (hdomain : key.header.domain.length < 2 ^ 64)
    (hrun : s.Checked O key M prover publicInputs bytes) :
    s.bits.transcript.Valid ∧ s.bits.transcript.context = .circuitProof
      ∧ s.start.history <+: s.bits.transcript.history
      ∧ Leaves key s.bits.transcript s.pallas.claim s.bits.terminal s.proof.bits := by
  obtain ⟨ch, hexchange, -⟩ := Key.exchange_of_bitSumcheckWithin hrun.bits
  have hgrows := grows_exchange _ _ _ _ O _ _ _ hexchange
  have hpallas := grows_of_pallasReduction hrun.pallas
  obtain ⟨seed, hcontext, -, -⟩ := Verifier.history_of_start hrun.starts
  refine ⟨valid_exchange _ _ _ _ O _ _ _ hexchange
      (valid_of_pallasReduction hdomain hrun.starts hrun.pallas),
    hgrows.1.trans (hpallas.1.trans hcontext), hpallas.2.trans hgrows.2,
    O, publicInputs, s.proof, s.start, s.pallas, s.bits, hrun.starts, hrun.pallas, hrun.bits,
    rfl, rfl, rfl, rfl⟩

/-! ## The circuit state of a context, by a log -/

/-- The circuit state of an entry of a log: the valid state that the entry samples 32 bytes
from, if the entry is a sample of the transcript's oracle whose answer starts with the context. -/
def circuitOfEntry (context : Digest) : (Σ x : blake3.Query, blake3.range x.1) → Option Transcript
  | ⟨⟨.transcript, input⟩, block⟩ =>
    match Transcript.sampledState? input with
    | some (c, len) => if len = 32 ∧ Transcript.half block = context then some c else none
    | none => none
  | _ => none

/-- An entry gives a circuit state exactly when it is the sample of 32 bytes from that valid
state, with an answer that starts with the context. -/
theorem circuitOfEntry_eq_some_iff {context : Digest} {e : Σ x : blake3.Query, blake3.range x.1}
    {c : Transcript} :
    circuitOfEntry context e = some c
      ↔ c.Valid ∧ ∃ block : Block,
        e = (⟨⟨.transcript, c.sampleQuery 32⟩, block⟩ : Σ x : blake3.Query, blake3.range x.1)
          ∧ Transcript.half block = context := by
  obtain ⟨⟨i, input⟩, answer⟩ := e
  cases i
  case transcript =>
    cases hq : Transcript.sampledState? input with
    | none =>
      simp only [circuitOfEntry, hq, reduceCtorEq, false_iff, not_and, not_exists]
      intro hc block heq _
      have hinput : input = c.sampleQuery 32 := by
        injection heq with h1 _
        injection h1
      rw [hinput, Transcript.sampledState?_eq_some_iff.mpr ⟨hc, by norm_num, rfl⟩] at hq
      exact absurd hq (by simp)
    | some p =>
      obtain ⟨c', len⟩ := p
      obtain ⟨hc', hlen, hinput⟩ := Transcript.sampledState?_eq_some_iff.mp hq
      simp only [circuitOfEntry, hq]
      constructor
      · intro h
        split_ifs at h with hcond
        obtain ⟨rfl, hhalf⟩ := hcond
        cases h
        exact ⟨hc', answer, by rw [hinput], hhalf⟩
      · rintro ⟨hc, block, heq, hhalf⟩
        injection heq with hqe hblock
        have hinput' : input = c.sampleQuery 32 := by
          injection hqe
        rw [hinput'] at hinput
        obtain ⟨rfl, rfl⟩ := Transcript.sampleQuery_inj hc' hc hlen (by norm_num) hinput
        subst hblock
        simp only [hhalf, and_self, ↓reduceIte]
  all_goals
    simp only [circuitOfEntry, reduceCtorEq, false_iff, not_and, not_exists]
    intro _ block heq
    injection heq with h1 _
    injection h1 with h3 _
    cases h3

/-- **The circuit state that a log has the sample of a context from**: the valid state of the
first sample of 32 bytes in the log whose answer starts with the context, if there is one. -/
def circuitAt (before : blake3.Log) (context : Digest) : Option Transcript :=
  before.findSome? (circuitOfEntry context)

/-- **The circuit state of a context is the one whose sample the log has**, unless two answers
of the log to different queries agree in their first 32 bytes. -/
theorem circuitAt_eq {before : blake3.Log} {context : Digest} {c : Transcript} (hc : c.Valid)
    {block : Block}
    (hmem : (⟨⟨.transcript, c.sampleQuery 32⟩, block⟩ : Σ x : blake3.Query, blake3.range x.1)
      ∈ before)
    (hhalf : Transcript.half block = context)
    (hcollision : ¬before.HasProjCollision .transcript Transcript.half) :
    circuitAt before context = some c := by
  unfold circuitAt
  cases hfind : before.findSome? (circuitOfEntry context) with
  | none =>
    rw [List.findSome?_eq_none_iff] at hfind
    have := hfind _ hmem
    rw [circuitOfEntry_eq_some_iff.mpr ⟨hc, block, rfl, hhalf⟩] at this
    exact absurd this (by simp)
  | some c' =>
    obtain ⟨e, he, hentry⟩ := List.exists_of_findSome?_eq_some hfind
    obtain ⟨hvalid, block', rfl, hhalf'⟩ := circuitOfEntry_eq_some_iff.mp hentry
    by_contra hne
    refine hcollision ⟨c'.sampleQuery 32, c.sampleQuery 32, block', block, fun hq => ?_,
      hhalf'.trans hhalf.symm, he, hmem⟩
    exact hne (congrArg some (Transcript.sampleQuery_inj hvalid hc (by norm_num) (by norm_num) hq).1)

/-- The context that a state of the reduction's transcript holds: its first message, if it has
32 bytes. -/
def contextOf? (s : Transcript) : Option Digest :=
  match s.history with
  | .absorbed message :: _ => digest? message
  | _ => none

end PQZcash.Hinoki.Composition.BitzTie
