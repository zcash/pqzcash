module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Binary
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Switch
public import PQZcash.Hinoki.Soundness.BinaryGates.Tests
public import PQZcash.Hinoki.Soundness.RingSwitch.Tests

@[expose] public section

/-!
# Tests of the blocks of the sixth stage

A class of blocks of the sixth stage takes `Blocks.accept B` (`RingSwitch/Blocks.lean`), a
`decide` under `open Classical` of "a run of the family leads to the state, and the block is in
the set of the data that the run's lead returned". This file gives what a computed twin is made
of:

* for each family, the test of its set on the data of its lead (`gatesMemTest`,
  `productMemTest`, `tauMemTest`, `joinMemTest`, `fourMemTest`, `betaMemTest`, `roundMemTest`,
  `deltaMemTest`, `etaMemTest`), with the lemma that it decides `Mem`;
* `Blocks.acceptOf`: from a replay `reach?` of the data that a run leaves at a state, and a test
  of `Mem`, the computed function of the type of `Blocks.accept`, with the lemma that the two
  agree at every argument, for a family behind a proof of work and for one with none
  (`Blocks.acceptOf_eq_ofWork`, `Blocks.acceptOf_eq_ofPlain`), given the lemma of the replay.

## What is proved, and what is not

Proved: the tests of `Mem` and the two agreements, for any replay that has its lemma. Not
given here: the replay of each lead, `reach?` with `reach? s = some d ↔ ∃ run, state = s ∧ data
= d`. Its `←` needs, for a state of the right shape, oracles under which the lead is accepted and
leaves that state.
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open PQZcash.Fields
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Join
open PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing

variable {ρ δ π : Type}

/-! ## The computed twin of `Blocks.accept`, from a replay -/

/-- The blocks of a state, computed: replay the data that a run leaves at the state, and test the
block in its set. -/
def Blocks.acceptOf (reach? : Transcript → Option δ) (memTest : δ → ρ → List F128 → Bool)
    (r : ρ) (s : Transcript) (block : List F128) : Bool :=
  match reach? s with
  | some d => memTest d r block
  | none => false

/-- **The computed blocks of a state agree with `Blocks.accept`**, for a family behind a proof of
work, a replay that finds the data of exactly the runs that lead to the state, and a test of the
set. -/
theorem Blocks.acceptOf_eq_ofWork {count : ℕ} {lead : π → Bitz.Step δ}
    {Mem : δ → ρ → List F128 → Prop} (reach? : Transcript → Option δ)
    (hreach : ∀ s d, reach? s = some d ↔ ∃ i : Reach count lead,
      afterWork i.exchange.transcript i.nonce = s ∧ i.data = d)
    (memTest : δ → ρ → List F128 → Bool)
    (hmem : ∀ d r block, memTest d r block = true ↔ Mem d r block)
    (r : ρ) (s : Transcript) (block : List F128) :
    Blocks.acceptOf reach? memTest r s block
      = (Blocks.ofWork count lead Mem).accept r s block := by
  classical
  unfold Blocks.acceptOf Blocks.accept
  cases h : reach? s with
  | some d =>
    obtain ⟨i, hi, hdata⟩ := (hreach s d).mp h
    apply Bool.eq_iff_iff.mpr
    rw [hmem, decide_eq_true_iff]
    constructor
    · intro hm
      refine ⟨i, hi, ?_⟩
      show Mem i.data r block
      rw [hdata]
      exact hm
    · rintro ⟨j, hj, hm⟩
      have hd := (hreach s j.data).mpr ⟨j, hj, rfl⟩
      rw [h, Option.some.injEq] at hd
      exact hd ▸ hm
  | none =>
    symm
    rw [decide_eq_false_iff_not]
    rintro ⟨j, hj, -⟩
    have hd := (hreach s j.data).mpr ⟨j, hj, rfl⟩
    rw [h] at hd
    cases hd

/-- **The computed blocks of a state agree with `Blocks.accept`**, for a family with no proof of
work, a replay that finds the data of exactly the runs that lead to the state, and a test of the
set. -/
theorem Blocks.acceptOf_eq_ofPlain {lead : π → Bitz.Step δ} {Mem : δ → ρ → List F128 → Prop}
    (lead? : Transcript → Option δ)
    (hlead : ∀ s d, lead? s = some d ↔ ∃ i : Lead lead, i.exchange.transcript = s ∧ i.data = d)
    (memTest : δ → ρ → List F128 → Bool)
    (hmem : ∀ d r block, memTest d r block = true ↔ Mem d r block)
    (r : ρ) (s : Transcript) (block : List F128) :
    Blocks.acceptOf lead? memTest r s block = (Blocks.ofPlain lead Mem).accept r s block := by
  classical
  unfold Blocks.acceptOf Blocks.accept
  cases h : lead? s with
  | some d =>
    obtain ⟨i, hi, hdata⟩ := (hlead s d).mp h
    apply Bool.eq_iff_iff.mpr
    rw [hmem, decide_eq_true_iff]
    constructor
    · intro hm
      refine ⟨i, hi, ?_⟩
      show Mem i.data r block
      rw [hdata]
      exact hm
    · rintro ⟨j, hj, hm⟩
      have hd := (hlead s j.data).mpr ⟨j, hj, rfl⟩
      rw [h, Option.some.injEq] at hd
      exact hd ▸ hm
  | none =>
    symm
    rw [decide_eq_false_iff_not]
    rintro ⟨j, hj, -⟩
    have hd := (hlead s j.data).mpr ⟨j, hj, rfl⟩
    rw [h] at hd
    cases hd

/-! ## The tests of the sets of the families -/

/-- Whether a challenge is in `roundSetAfter masks f h v before word left endpoint high`. It
folds the tables at the challenges before, and sums over the entries that are left. -/
def roundSetAfterTest (masks f h : ℕ → F128) (v : F128) (before : List Bitz.Round)
    (word left : ℕ) (endpoint high x : F128) : Bool :=
  roundSetTest (afterRounds masks f h v before word).first
    (afterRounds masks f h v before word).second left (afterRounds masks f h v before word).claim
    (endpoint + masks (word + 2 * before.length)) (high + masks (word + 2 * before.length + 1)) x

/-- **The test of a round after rounds decides its set.** -/
theorem roundSetAfterTest_iff (masks f h : ℕ → F128) (v : F128) (before : List Bitz.Round)
    (word left : ℕ) (endpoint high x : F128) :
    roundSetAfterTest masks f h v before word left endpoint high x = true
      ↔ x ∈ roundSetAfter masks f h v before word left endpoint high :=
  roundSetTest_iff _ _ _ _ _ _ _

/-- The test of `GatesMem`: the point in `gateSet`. -/
def gatesMemTest (setup : Setup) (c : Circuit) (_ : Unit) (message : List F128)
    (block : List F128) : Bool :=
  gateSetTest c (bitsOf setup.masks.witnessWords (wordOf message))
    (fun i : Fin (arity c.gates) => block.getD i 0)

/-- **The test of `GatesMem` decides it.** -/
theorem gatesMemTest_iff (setup : Setup) (c : Circuit) (d : Unit) (message block : List F128) :
    gatesMemTest setup c d message block = true ↔ GatesMem setup c d message block :=
  gateSetTest_iff _ _ _

/-- The test of `ProductMem`. -/
def productMemTest (setup : Setup) (c : Circuit) (j : ℕ) (d : ProductData) (message : List F128)
    (block : List F128) : Bool :=
  roundSetAfterTest (binaryMasks setup message)
    (leftAt c (bitsOf setup.masks.witnessWords (wordOf message)))
    (rightAt c (bitsOf setup.masks.witnessWords (wordOf message)) d.point)
    (d.linear + binaryMasks setup message 0) d.round.before 1 (arity c.products - j - 1)
    d.round.endpoint d.round.high (block.headD 0)

/-- **The test of `ProductMem` decides it.** -/
theorem productMemTest_iff (setup : Setup) (c : Circuit) (j : ℕ) (d : ProductData)
    (message block : List F128) :
    productMemTest setup c j d message block = true ↔ ProductMem setup c j d message block :=
  roundSetAfterTest_iff _ _ _ _ _ _ _ _ _ _

/-- The test of `TauMem`. -/
def tauMemTest (setup : Setup) (c : Circuit) (_ : ChildrenData) (message : List F128)
    (block : List F128) : Bool :=
  sacrificeSetTest (binaryMasks setup message) (1 + 2 * arity c.products) (block.headD 0)

/-- **The test of `TauMem` decides it.** -/
theorem tauMemTest_iff (setup : Setup) (c : Circuit) (d : ChildrenData)
    (message block : List F128) :
    tauMemTest setup c d message block = true ↔ TauMem setup c d message block :=
  sacrificeSetTest_iff _ _ _

/-- The test of `JoinMem`. -/
def joinMemTest (setup : Setup) (c : Circuit) (d : ChildrenData) (message : List F128)
    (block : List F128) : Bool :=
  joinSetTest
    (linearGap c (bitsOf setup.masks.witnessWords (wordOf message))
      (binaryMasks setup message) d.point d.linear)
    (leftGap c (bitsOf setup.masks.witnessWords (wordOf message))
      (binaryMasks setup message) d.rounds d.left)
    (rightGap c (bitsOf setup.masks.witnessWords (wordOf message))
      (binaryMasks setup message) d.point d.rounds d.right) (block.headD 0)

/-- **The test of `JoinMem` decides it.** -/
theorem joinMemTest_iff (setup : Setup) (c : Circuit) (d : ChildrenData)
    (message block : List F128) :
    joinMemTest setup c d message block = true ↔ JoinMem setup c d message block :=
  joinSetTest_iff _ _ _ _

/-- The test of `FourMem`. -/
def fourMemTest (setup : Setup) (c : Circuit) (d : FourData) (message : List F128)
    (block : List F128) : Bool :=
  hyperplaneTest (checkValues d.linear d.layer (binaryMasks setup message))
    (joinedGap c (bitsOf setup.masks.witnessWords (wordOf message))
      (binaryMasks setup message) d.point d.linear d.layer) (fun i : Fin 4 => block.getD i 0)

/-- **The test of `FourMem` decides it.** -/
theorem fourMemTest_iff (setup : Setup) (c : Circuit) (d : FourData) (message block : List F128) :
    fourMemTest setup c d message block = true ↔ FourMem setup c d message block :=
  hyperplaneTest_iff _ _ _

/-- The test of `BetaMem`. -/
def betaMemTest (setup : Setup) (c : Circuit) (m : BinaryMessages) (r : Reading)
    (block : List F128) : Bool :=
  batchSetTest setup r.claim
    (binaryClaim (· * ·) c setup.masks.gkr.words m
      (c.constant (Scale.of (· * ·) (projectionOf (· * ·) m)) (projectionOf (· * ·) m))
      r.weights)
    (bitsOf setup.masks.witnessWords (wordOf r.message))
    (masksOf setup.masks.witnessWords (wordOf r.message)) (block.headD 0)

/-- **The test of `BetaMem` decides it.** -/
theorem betaMemTest_iff (setup : Setup) (c : Circuit) (m : BinaryMessages) (r : Reading)
    (block : List F128) : betaMemTest setup c m r block = true ↔ BetaMem setup c m r block :=
  batchSetTest_iff _ _ _ _ _ _

/-- The test of `RoundMem`. -/
def roundMemTest (setup : Setup) (j : ℕ) (d : OpeningRoundData) (r : Reading)
    (block : List F128) : Bool :=
  roundSetAfterTest (masksOf setup.masks.witnessWords (wordOf r.message))
    (weightAt setup (batchedOf setup r d.binary))
    (bitsOf setup.masks.witnessWords (wordOf r.message))
    ((batchedOf setup r d.binary).target
      + wsum (batchedOf setup r d.binary).maskWeights
        (masksOf setup.masks.witnessWords (wordOf r.message)))
    d.round.before (batchedOf setup r d.binary).maskWeights.size (setup.grid.logBits - j - 1)
    d.round.endpoint d.round.high (block.headD 0)

/-- **The test of `RoundMem` decides it.** -/
theorem roundMemTest_iff (setup : Setup) (j : ℕ) (d : OpeningRoundData) (r : Reading)
    (block : List F128) : roundMemTest setup j d r block = true ↔ RoundMem setup j d r block :=
  roundSetAfterTest_iff _ _ _ _ _ _ _ _ _ _

/-- The test of `DeltaMem`: some weight `t < 128` in its set, a loop over `t`. -/
def deltaMemTest (setup : Setup) (d : DeltaData) (r : Reading) (block : List F128) : Bool :=
  (List.range 128).any fun t =>
    weightSetTest (dualBasis (· * ·)) setup.masks.witnessWords
      (terminalOf setup (batchedOf setup r d.binary) d.rounds)
      (batchedOf setup r d.binary).maskWeights d.values (block.take t) (wordOf r.message) t
      (block.getD t 0)

/-- **The test of `DeltaMem` decides it.** -/
theorem deltaMemTest_iff (setup : Setup) (d : DeltaData) (r : Reading) (block : List F128) :
    deltaMemTest setup d r block = true ↔ DeltaMem setup d r block := by
  unfold deltaMemTest DeltaMem
  simp only [List.any_eq_true, List.mem_range, weightSetTest_iff]

/-- The test of `EtaMem`. -/
def etaMemTest (setup : Setup) (d : EtaData) (r : Reading) (block : List F128) : Bool :=
  scalarSetTest (dualBasis (· * ·)) setup.masks.witnessWords
    (terminalOf setup (batchedOf setup r d.binary) d.rounds)
    (batchedOf setup r d.binary).maskWeights d.values d.delta d.blinded (wordOf r.message)
    (block.headD 0)

/-- **The test of `EtaMem` decides it.** -/
theorem etaMemTest_iff (setup : Setup) (d : EtaData) (r : Reading) (block : List F128) :
    etaMemTest setup d r block = true ↔ EtaMem setup d r block :=
  scalarSetTest_iff _ _ _ _ _ _ _ _ _

end PQZcash.Hinoki.Composition.RingSwitchTie
