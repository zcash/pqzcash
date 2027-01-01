module

public import PQZcash.Hinoki.Complete.RingSwitchRounds
public import PQZcash.Hinoki.Soundness.RingSwitch

@[expose] public section

/-!
# The second part of the ring switch, for an honest prover

The second part of the sixth stage of Hinoki's verifier (`switch` in
`PQZcash/Hinoki/RingSwitch/Claim.lean`) takes a claim about the bits of the committed message,
and leaves the packed claim, which BEEP opens. On the way the prover sends the rounds of the
opening's sumcheck, and then the 128 values and the blinded combination of the trace packing.

This file has what an honest prover sends (`switchRounds`, `switchTrace`), as a function of the
committed message and of the challenges, and the completeness of the part for what was read and
sampled (`packed_of_claim`): if the claim that the part takes holds of the bits and the masks of
the message, then the 128 values have the trace zero, which is the part's own test of what it
reads, and the packed claim that `pack` computes holds of the message. It is the mirror of
`Packing.claim_of_packed`, with the same predicates: `Gates.ClaimHolds` for the claim that the
part takes, `Packing.PackedHolds` for the one that it leaves.

## The messages

* **The rounds** are `honestRounds` for the table of the weights that the claim gives the bits
  (`Gates.weightAt`) and the table of the bits, with the masks after those of the claim.
* **The 128 values** (`honestValue`): value `t` is what makes the gap of bit `t` zero
  (`Packing.laneGap`). It is the seed's mask `s * s + s`, the words of the witness and the value
  of the masks with the weights that give bit `t`, and the element of trace one if bit `t` of
  the claim after the rounds is set. The Rust's prover computes the same sum over the words in
  another order, by the bits of the words' weights (`reduce` in
  `halo2_proofs/src/plonk/hinoki/pcs/ring_switch/trace_packing.rs`).
* **The blinded combination** (`honestBlinded`): the 128 seeds with the batch weights, plus the
  first blind.

The definitions follow the Rust by reading. No message of the Rust's prover is compared with
them here.

## The conditions

`packed_of_claim` takes these of the setup and of the claim, each of which the soundness lemma
takes too: the setup fits (`Packing.Fits`), the dual basis is dual (`Packing.IsDual`), and the
weights of the claim are a table (`Packing.IsTable`). All three hold for the stage of a key.

It takes one condition of the committed message that soundness does not: the second blind of
the trace packing is the square of the first (`BlindSquared`). An honest prover commits to such
blinds. The verifier cannot test it, and the trace packing is sound without it.

It takes that the claim has a weight for each mask of the two transcripts before it, which is
the test that `switch` makes before its first round. It says where the blinds are.

## What is proved, and what is not

The completeness is perfect: `packed_of_claim` holds for every challenge. It is about what the
part reads and samples: nothing here is about the transcript, the proofs of work or the bytes of
a proof, or about the first part of the stage (`reduce`).
-/

namespace PQZcash.Hinoki.Complete.RingSwitch

open PQZcash.Fields
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing
open Finset

/-! ## The opening's sumcheck -/

/-- **The rounds of the opening's sumcheck, as an honest prover sends them**, for the claim
that goes into the sumcheck, the bits and the masks of the committed message, and the
challenges. The tables are the weights that the claim gives the bits, and the bits. The masks
of the rounds are the words after the masks of the claim. -/
def switchRounds (setup : Setup) (claim : Claim) (bit mask : ℕ → F128) (point : List F128) :
    List Bitz.Round :=
  honestRounds mask (weightAt setup claim) bit claim.maskWeights.size point

/-- **The opening's sumcheck, with an honest prover's rounds.** If the claim that goes into the
sumcheck holds of the committed bits and masks, and its weights are a table, then what the
sumcheck ends with holds of them, whatever the challenges are. -/
theorem terminalHolds_switchRounds {setup : Setup} {claim : Claim} {bit mask : ℕ → F128}
    (htable : IsTable setup claim) (hclaim : ClaimHolds setup claim bit mask) {point : List F128}
    (hpoint : point.length = setup.grid.logBits) :
    TerminalHolds claim.maskWeights
      (terminalOf setup claim (switchRounds setup claim bit mask point)) bit mask := by
  have hmap : (switchRounds setup claim bit mask point).map (·.challenge) = point :=
    map_challenge_honestRounds _ _ _ _ _
  have hbefore : claim.target + wsum claim.maskWeights mask
      = total (weightAt setup claim) bit point.length := by
    rw [hpoint]
    exact (CharTwo.add_eq_iff_eq_add.mp hclaim).symm
  have hend := claimAfter_honestRounds mask (weightAt setup claim) bit claim.target
    (wsum claim.maskWeights mask) claim.maskWeights.size point hbefore
  rw [total, pow_zero, sum_range_one] at hend
  have hweight : (terminalOf setup claim (switchRounds setup claim bit mask point)).weight
      = foldAll ((switchRounds setup claim bit mask point).map (·.challenge))
        (weightAt setup claim) 0 :=
    valueAt_eqTable htable (by rw [hmap, hpoint])
  have hat : (terminalOf setup claim (switchRounds setup claim bit mask point)).point
      = (switchRounds setup claim bit mask point).map (·.challenge) := rfl
  have htarget : (terminalOf setup claim (switchRounds setup claim bit mask point)).target
      = claimAfter (· * ·) claim.target (switchRounds setup claim bit mask point) := rfl
  rw [TerminalHolds, hweight, hat, htarget, wsum_sumcheckWeights, hmap]
  exact CharTwo.add_eq_iff_eq_add.mpr hend.symm

/-! ## The trace packing -/

/-- **Value `t` of the trace packing, as an honest prover sends it**: the mask `s * s + s` of
seed `t`, which has the trace zero, the words of the witness and the value of the masks with
the weights that give bit `t` of what the opening's sumcheck ended with, and the element of
trace one if bit `t` of the claim after the rounds is set. It is the value for which the gap of
bit `t` is zero (`laneGap_eq`). -/
def honestValue (dual : Array F128) (witnessWords : ℕ) (terminal : Terminal)
    (maskWeights : Array F128) (word : ℕ → F128) (t : ℕ) : F128 :=
  word (traceWord witnessWords terminal maskWeights + t)
        * word (traceWord witnessWords terminal maskWeights + t)
      + word (traceWord witnessWords terminal maskWeights + t)
    + ∑ i ∈ range witnessWords, ∑ j ∈ range 128,
        bitAt (wordWeight terminal i * laneWeight terminal j) t * (dual.getD j 0 * word i)
    + dual.getD t 0 * maskValue witnessWords terminal maskWeights word
    + bitAt terminal.target t * RingSwitch.rho

/-- **The blinded combination, as an honest prover sends it**: the 128 seeds with the batch
weights, plus the first blind. -/
def honestBlinded (witnessWords : ℕ) (terminal : Terminal) (maskWeights : Array F128)
    (delta : List F128) (word : ℕ → F128) : F128 :=
  ∑ t ∈ range 128, delta.getD t 0 * word (traceWord witnessWords terminal maskWeights + t)
    + word (traceWord witnessWords terminal maskWeights + 128)

/-- **What an honest prover sends in the trace packing**, with what the verifier samples: the
128 values, the batch weights `delta`, the blinded combination for those weights, and the last
scalar `eta`. -/
def honestTrace (dual : Array F128) (witnessWords : ℕ) (terminal : Terminal)
    (maskWeights : Array F128) (word : ℕ → F128) (delta : List F128) (eta : F128) :
    TraceMessages where
  values := (List.range 128).map (honestValue dual witnessWords terminal maskWeights word)
  delta := delta
  blinded := honestBlinded witnessWords terminal maskWeights delta word
  eta := eta

/-- The gap of bit `t` is the value that was sent plus the value that an honest prover
sends. -/
theorem laneGap_eq (dual : Array F128) (witnessWords : ℕ) (terminal : Terminal)
    (maskWeights : Array F128) (values : List F128) (word : ℕ → F128) (t : ℕ) :
    laneGap dual witnessWords terminal maskWeights values word t
      = values.getD t 0 + honestValue dual witnessWords terminal maskWeights word t := by
  unfold laneGap honestValue
  ring

/-- Value `t` of an honest prover's 128 values. -/
theorem getD_values_honestTrace (dual : Array F128) (witnessWords : ℕ) (terminal : Terminal)
    (maskWeights : Array F128) (word : ℕ → F128) (delta : List F128) (eta : F128) {t : ℕ}
    (ht : t < 128) :
    (honestTrace dual witnessWords terminal maskWeights word delta eta).values.getD t 0
      = honestValue dual witnessWords terminal maskWeights word t := by
  simp [honestTrace, List.getD_eq_getElem?_getD, ht]

/-- **An honest prover's values have the trace zero**, if what the opening's sumcheck ended
with holds of the committed message: the trace of value `t` is bit `t` of the sum of the two
sides of `TerminalHolds`. -/
theorem trace_honestValue {dual : Array F128} (hdual : IsDual dual) {witnessWords : ℕ}
    {terminal : Terminal} (maskWeights : Array F128) (hpoint : 7 ≤ terminal.point.length)
    (hwords : witnessWords ≤ 2 ^ (terminal.point.length - 7)) {word : ℕ → F128}
    (hterminal : TerminalHolds maskWeights terminal (bitsOf witnessWords word)
      (masksOf witnessWords word)) {t : ℕ} (ht : t < 128) :
    trace (honestValue dual witnessWords terminal maskWeights word t) = 0 := by
  have hzero : ∀ value ∈ List.replicate 128 (0 : F128), trace value = 0 := fun value hvalue => by
    rw [List.eq_of_mem_replicate hvalue, trace_zero]
  have hgap := trace_laneGap hdual witnessWords terminal maskWeights
    (List.length_replicate (n := 128) (a := (0 : F128))) hzero word ht
  have hnone : (List.replicate 128 (0 : F128)).getD t 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  have hsides : terminal.weight * foldAll terminal.point (bitsOf witnessWords word) 0
      + maskValue witnessWords terminal maskWeights word + terminal.target = 0 :=
    CharTwo.add_eq_zero.mpr hterminal
  rw [laneGap_eq, hnone, zero_add, ← bitAt_terminal hpoint hwords maskWeights word t, hsides,
    bitAt_zero] at hgap
  exact hgap

/-- **The gap of the packed claim is zero for an honest prover's messages**, if the second
blind is the square of the first: the gap of each bit is zero, and so is the gap of the blinded
combination. -/
theorem packedGap_honestTrace (dual : Array F128) (witnessWords : ℕ) (terminal : Terminal)
    (maskWeights : Array F128) {word : ℕ → F128}
    (hsquare : squareGap witnessWords terminal maskWeights word = 0) (delta : List F128)
    (eta : F128) :
    packedGap dual witnessWords terminal maskWeights
      (honestTrace dual witnessWords terminal maskWeights word delta eta).values delta
      (honestBlinded witnessWords terminal maskWeights delta word) eta word = 0 := by
  have hlane : ∀ t ∈ range 128, delta.getD t 0 * delta.getD t 0
      * laneGap dual witnessWords terminal maskWeights
        (honestTrace dual witnessWords terminal maskWeights word delta eta).values word t
      = 0 := fun t ht => by
    rw [laneGap_eq, getD_values_honestTrace _ _ _ _ _ _ _ (mem_range.mp ht),
      CharTwo.add_self_eq_zero, mul_zero]
  have hblind : blindGap witnessWords terminal maskWeights delta
      (honestBlinded witnessWords terminal maskWeights delta word) word = 0 :=
    CharTwo.add_self_eq_zero _
  rw [packedGap, sum_congr rfl hlane, sum_const_zero, hsquare, hblind, mul_zero, mul_zero,
    add_zero, add_zero, add_zero]

/-- **The trace packing, with an honest prover's messages.** Fix the committed message and a
basis that is dual. If what the opening's sumcheck ended with holds of the bits and the masks of
the message, and the second blind is the square of the first, then for every 128 batch weights
and every last scalar the 128 values that an honest prover sends have the trace zero, and the
packed claim holds of the message. It is the mirror of `Packing.terminal_of_packed`. -/
theorem packed_of_terminal {dual : Array F128} (hdual : IsDual dual) {witnessWords : ℕ}
    {terminal : Terminal} {maskWeights : Array F128} (hpoint : 7 ≤ terminal.point.length)
    (hwords : witnessWords ≤ 2 ^ (terminal.point.length - 7)) {message : List F128}
    (hterminal : TerminalHolds maskWeights terminal (bitsOf witnessWords (wordOf message))
      (masksOf witnessWords (wordOf message)))
    (hsquare : squareGap witnessWords terminal maskWeights (wordOf message) = 0)
    {delta : List F128} (hdelta : delta.length = 128) (eta : F128) :
    TraceRead (honestTrace dual witnessWords terminal maskWeights (wordOf message) delta eta)
      ∧ PackedHolds
        (pack (· * ·) dual witnessWords terminal maskWeights
          (honestTrace dual witnessWords terminal maskWeights (wordOf message) delta eta)).weights
        (pack (· * ·) dual witnessWords terminal maskWeights
          (honestTrace dual witnessWords terminal maskWeights (wordOf message) delta eta)).target
        message := by
  have hread : TraceRead
      (honestTrace dual witnessWords terminal maskWeights (wordOf message) delta eta) :=
    { values_length := by simp [honestTrace]
      values_trace := fun value hvalue => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hvalue
        exact trace_honestValue hdual maskWeights hpoint hwords hterminal (List.mem_range.mp ht)
      delta_length := hdelta }
  exact ⟨hread, (packedHolds_iff_gap hdual.size hpoint hwords maskWeights hread message).mpr
    (packedGap_honestTrace dual witnessWords terminal maskWeights hsquare delta eta)⟩

/-! ## The second part of the stage -/

/-- **The second blind of the trace packing is the square of the first**, in a committed
message. The two blinds are the last two words that the layout counts: after the witness, the
masks of the two transcripts, two masks for each round of the opening's sumcheck, and the 128
seeds. An honest prover commits to such blinds (the Rust's prover pushes `blind * blind` after
the blind, in `halo2_proofs/src/plonk/hinoki/pcs/mod.rs`). The verifier cannot test it, and the
soundness of the trace packing does not need it. -/
def BlindSquared (setup : Setup) (message : List F128) : Prop :=
  wordOf message
      (setup.masks.witnessWords + (setup.masks.affineWords + 2 * setup.grid.logBits) + 129)
    = wordOf message
        (setup.masks.witnessWords + (setup.masks.affineWords + 2 * setup.grid.logBits) + 128)
      * wordOf message
        (setup.masks.witnessWords + (setup.masks.affineWords + 2 * setup.grid.logBits) + 128)

/-- **What an honest prover sends in the trace packing of the stage**, for the claim that went
into the opening's sumcheck, its rounds, and the committed message, with what the verifier
samples. -/
def switchTrace (dual : Array F128) (setup : Setup) (claim : Claim) (message : List F128)
    (rounds : List Bitz.Round) (delta : List F128) (eta : F128) : TraceMessages :=
  honestTrace dual setup.masks.witnessWords (terminalOf setup claim rounds) claim.maskWeights
    (wordOf message) delta eta

/-- **The second part of the stage, with an honest prover's messages.** Fix the committed
message. Let the claim that goes into the opening's sumcheck hold of the bits and the masks of
the message, and let the second blind be the square of the first. Then for every challenge of
the part, with the rounds and the trace packing that an honest prover sends:

* there is a round for each bit of an address in the witness grid;
* the trace packing reads 128 values of trace zero (`TraceRead`), so the part refuses none;
* the packed claim that the part computes (`pack`) holds of the message.

It is the mirror of `Packing.claim_of_packed`, and takes of the setup, of the dual basis and of
the claim what that lemma takes. That the claim has a weight for each mask of the two
transcripts is the test that the part makes before its first round. -/
theorem packed_of_claim {setup : Setup} (hfits : Fits setup) {dual : Array F128}
    (hdual : IsDual dual) {claim : Claim} (htable : IsTable setup claim)
    (hmasks : claim.maskWeights.size = setup.masks.affineWords) {message : List F128}
    (hclaim : ClaimHolds setup claim (bitsOf setup.masks.witnessWords (wordOf message))
      (masksOf setup.masks.witnessWords (wordOf message)))
    (hsquare : BlindSquared setup message) {point : List F128}
    (hpoint : point.length = setup.grid.logBits) {delta : List F128}
    (hdelta : delta.length = 128) (eta : F128) :
    (switchRounds setup claim (bitsOf setup.masks.witnessWords (wordOf message))
        (masksOf setup.masks.witnessWords (wordOf message)) point).length = setup.grid.logBits
      ∧ TraceRead
        (switchTrace dual setup claim message
          (switchRounds setup claim (bitsOf setup.masks.witnessWords (wordOf message))
            (masksOf setup.masks.witnessWords (wordOf message)) point) delta eta)
      ∧ PackedHolds
        (pack (· * ·) dual setup.masks.witnessWords
          (terminalOf setup claim
            (switchRounds setup claim (bitsOf setup.masks.witnessWords (wordOf message))
              (masksOf setup.masks.witnessWords (wordOf message)) point))
          claim.maskWeights
          (switchTrace dual setup claim message
            (switchRounds setup claim (bitsOf setup.masks.witnessWords (wordOf message))
              (masksOf setup.masks.witnessWords (wordOf message)) point) delta eta)).weights
        (pack (· * ·) dual setup.masks.witnessWords
          (terminalOf setup claim
            (switchRounds setup claim (bitsOf setup.masks.witnessWords (wordOf message))
              (masksOf setup.masks.witnessWords (wordOf message)) point))
          claim.maskWeights
          (switchTrace dual setup claim message
            (switchRounds setup claim (bitsOf setup.masks.witnessWords (wordOf message))
              (masksOf setup.masks.witnessWords (wordOf message)) point) delta eta)).target
        message := by
  generalize hrounds : switchRounds setup claim (bitsOf setup.masks.witnessWords (wordOf message))
    (masksOf setup.masks.witnessWords (wordOf message)) point = rounds
  have hlength : rounds.length = setup.grid.logBits := by
    rw [← hrounds, switchRounds, length_honestRounds, hpoint]
  have hat : (terminalOf setup claim rounds).point.length = setup.grid.logBits := by
    rw [terminalOf, List.length_map, hlength]
  have hterminal : TerminalHolds claim.maskWeights (terminalOf setup claim rounds)
      (bitsOf setup.masks.witnessWords (wordOf message))
      (masksOf setup.masks.witnessWords (wordOf message)) := by
    rw [← hrounds]
    exact terminalHolds_switchRounds htable hclaim hpoint
  have hword : traceWord setup.masks.witnessWords (terminalOf setup claim rounds)
      claim.maskWeights
      = setup.masks.witnessWords + (setup.masks.affineWords + 2 * setup.grid.logBits) := by
    rw [traceWord, sumcheckWeights, Array.size_append, Array.size_map,
      List.size_toArray (as := sumcheckMaskWeights _ _), length_sumcheckMaskWeights, hat, hmasks]
  have hgap : squareGap setup.masks.witnessWords (terminalOf setup claim rounds)
      claim.maskWeights (wordOf message) = 0 := by
    rw [squareGap, hword, CharTwo.add_eq_zero]
    exact hsquare
  exact ⟨hlength, packed_of_terminal hdual (by rw [hat]; exact hfits.logBits)
    (by rw [hat]; exact hfits.witnessWords) hterminal hgap hdelta eta⟩

end PQZcash.Hinoki.Complete.RingSwitch
