module

public import PQZcash.Hinoki.Soundness.Composition.Find.JoinList
public import PQZcash.Hinoki.Soundness.Composition.Find.Asked
public import PQZcash.Hinoki.Soundness.Composition.Find.Weights
public import PQZcash.Hinoki.Soundness.Composition.Find.StageEvents
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.BindingFamilies
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.ReplayFamilies

@[expose] public section

/-!
# The finders of the sixth stage's classes

The ties of the sixth stage (`RingSwitchTie.sixthTies`) have the classes of the binary circuit
(`binaryWays`: the point that batches the gates, the rounds over the products, the sacrifice, the
join, the block of four, the weights of the bound bits and the scalar of the batch), then those
of the ring switch (the rounds of the opening's sumcheck, the 128 weights and the last scalar of
the trace packing), and one event, `ContextGuess`. This file gives each class a finder, from the
computed twins of its argument, and joins them.

* A class of blocks is `Blocks.workWay` or `Blocks.plainWay`, whose property is that of
  `Way.ofAskedWorkBlocks` / `Way.ofAskedBlocks` with the family's `Blocks.accept`. The finder is
  the search for the block (`askedWorkFinder`, `askedFinder`) on the twin (`tauAcceptOf`, …),
  moved to the class by `Finder.ofIff` (`workWay_bad_iff`, `plainWay_bad_iff`): the
  specification stands only in the property. The class of the weights is `weightsWay`, found
  by `weightsFinder` on `weightsAcceptReplay`.
* `SixthClass` names the classes by data, `sixthNames P` lists them in the order of the stage's
  ways, and `sixthTies_ways` says that their classes are the stage's ways, in order.
  `SixthClass.finder` is the finder of each.
* The stage's two finders: `sixthWaysFinder` (`Placed.ofNames`) and `sixthExtraFinder`, of its
  one event.
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open PQZcash.Fields
open PQZcash.Oracle
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Join
open PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing

/-! ## The finder of a class of blocks -/

/-- The property of a class of blocks behind a proof of work, with a computed twin of the
family's `accept`. -/
theorem workWay_bad_iff {ρ : Type} {B : Blocks ρ}
    {reading : blake3.Log → Transcript → Blake3Comp ρ} {count m : ℕ}
    {accept : ρ → Transcript → List F128 → Bool}
    (h : ∀ r s block, accept r s block = B.accept r s block) (log : blake3.Log) :
    (B.workWay reading count m).Bad log
      ↔ AskedWorkHit reading accept (arity (3 * count)) count log
        ∧ ¬log.HasProjCollision .transcript Transcript.half := by
  have h' : accept = B.accept := funext fun r => funext fun s => funext fun block => h r s block
  rw [h']
  exact Iff.rfl

/-- The property of a class of blocks with no proof of work, with a computed twin of the
family's `accept`. -/
theorem plainWay_bad_iff {ρ : Type} {B : Blocks ρ}
    {reading : blake3.Log → Transcript → Blake3Comp ρ} {count m : ℕ}
    {accept : ρ → Transcript → List F128 → Bool}
    (h : ∀ r s block, accept r s block = B.accept r s block) (log : blake3.Log) :
    (B.plainWay reading count m).Bad log ↔ AskedHit reading accept count log := by
  have h' : accept = B.accept := funext fun r => funext fun s => funext fun block => h r s block
  rw [h']
  exact Iff.rfl

/-- The search for a block behind a proof of work in its set, by a computed test of the set. -/
def askedWorkSearch {ρ : Type} (reading : blake3.Log → Transcript → Blake3Comp ρ)
    (accept : ρ → Transcript → List F128 → Bool) (count : ℕ) :
    Finder fun log => AskedWorkHit reading accept (arity (3 * count)) count log
      ∧ ¬log.HasProjCollision .transcript Transcript.half :=
  (askedWorkFinder reading accept (arity (3 * count)) count).withoutHalfCollision

/-! ## The classes of the stage, by name -/

/-- **A class of the sixth stage, by name**, with the circuit for those of the binary circuit. -/
inductive SixthClass
  /-- The point that batches the gates. -/
  | gates (c : Circuit)
  /-- Round `j` over the products. -/
  | product (c : Circuit) (j : ℕ)
  /-- The sacrifice. -/
  | tau (c : Circuit)
  /-- The join. -/
  | join (c : Circuit)
  /-- The block of four. -/
  | four (c : Circuit)
  /-- The weights of the bound bits. -/
  | weights (c : Circuit)
  /-- The scalar of the batch. -/
  | beta (c : Circuit)
  /-- Round `j` of the opening's sumcheck. -/
  | round (j : ℕ)
  /-- The 128 weights of the trace packing. -/
  | delta
  /-- The last scalar of the trace packing. -/
  | eta

variable {scales : ℕ} {key : Key} {A : Adversary}

/-- The reading of the committed message that the binary circuit's classes take. -/
def messageAsk (scales : ℕ) (key : Key) : blake3.Log → Transcript → Blake3Comp (List F128) :=
  fun before t => Pure.pure (messageAt scales key before t)

/-- The class that a name stands for. -/
noncomputable def SixthClass.way (scales : ℕ) (key : Key) (P : KeyParts key) : SixthClass → Way
  | .gates c => (gatesBlocks P.setup c).workWay (messageAsk scales key) (arity c.gates)
      (arity c.gates)
  | .product c j => (productBlocks P.setup c j).workWay (messageAsk scales key) 1 2
  | .tau c => (tauBlocks P.setup c).workWay (messageAsk scales key) 1 1
  | .join c => (joinBlocks P.setup c).workWay (messageAsk scales key) 1 2
  | .four c => (fourBlocks P.setup c).workWay (messageAsk scales key) 4 1
  | .weights c => weightsWay (weightsAccept (.original scales) key P.setup c) (boundList c).length
  | .beta c => (betaBlocks P.setup c).plainWay (sixthReading (.original scales) key P.toStageParts) 1 1
  | .round j => (roundBlocks P.setup j).workWay (sixthReading (.original scales) key P.toStageParts) 1 2
  | .delta => (deltaBlocks P.setup).workWay (sixthReading (.original scales) key P.toStageParts) 128 128
  | .eta => (etaBlocks P.setup).workWay (sixthReading (.original scales) key P.toStageParts) 1 1

/-- **The finder of each class of the sixth stage**: the search on the computed twin of its
argument. -/
def SixthClass.finder (scales : ℕ) (key : Key) (P : KeyParts key) :
    (c : SixthClass) → Finder (c.way scales key P).Bad
  | .gates c => (askedWorkSearch (messageAsk scales key) (gatesAcceptOf P.setup c)
      (arity c.gates)).ofIff (workWay_bad_iff (gatesAcceptOf_eq P.setup c))
  | .product c j => (askedWorkSearch (messageAsk scales key) (productAcceptOf P.setup c j)
      1).ofIff (workWay_bad_iff (productAcceptOf_eq P.setup c j))
  | .tau c => (askedWorkSearch (messageAsk scales key) (tauAcceptOf P.setup c) 1).ofIff
      (workWay_bad_iff (tauAcceptOf_eq P.setup c))
  | .join c => (askedWorkSearch (messageAsk scales key) (joinAcceptOf P.setup c) 1).ofIff
      (workWay_bad_iff (joinAcceptOf_eq P.setup c))
  | .four c => (askedWorkSearch (messageAsk scales key) (fourAcceptOf P.setup c) 4).ofIff
      (workWay_bad_iff (fourAcceptOf_eq P.setup c))
  | .weights c => (weightsFinder (weightsAcceptReplay scales key P.setup c)
      (boundList c).length).ofIff fun log => by
        have h : weightsAcceptReplay scales key P.setup c = weightsAccept (.original scales) key P.setup c :=
          funext fun before => funext fun u => funext fun w =>
            weightsAcceptReplay_eq scales key P.setup c before u w
        rw [h]
        exact Iff.rfl
  | .beta c => (askedFinder (sixthReading (.original scales) key P.toStageParts) (betaAcceptOf P.setup c) 1).ofIff
      (plainWay_bad_iff (betaAcceptOf_eq P.setup c))
  | .round j => (askedWorkSearch (sixthReading (.original scales) key P.toStageParts) (roundAcceptOf P.setup j) 1).ofIff
      (workWay_bad_iff (roundAcceptOf_eq P.setup j))
  | .delta => (askedWorkSearch (sixthReading (.original scales) key P.toStageParts) (deltaAcceptOf P.setup) 128).ofIff
      (workWay_bad_iff (deltaAcceptOf_eq P.setup))
  | .eta => (askedWorkSearch (sixthReading (.original scales) key P.toStageParts) (etaAcceptOf P.setup) 1).ofIff
      (workWay_bad_iff (etaAcceptOf_eq P.setup))

/-- The names of the binary circuit's classes, in the order of `binaryWays`. -/
def binaryNames (c : Circuit) : List SixthClass :=
  (if arity c.gates = 0 then [] else [.gates c])
    ++ (List.range (arity c.products)).map (SixthClass.product c)
    ++ [.tau c, .join c, .four c]
    ++ (if c.placement.isSome then [.weights c] else []) ++ [.beta c]

/-- **The names of the classes of the sixth stage**, in the order of its ways. -/
def sixthNames (setup : Setup) : List SixthClass :=
  (setup.circuit.map binaryNames).getD []
    ++ ((List.range setup.grid.logBits).map SixthClass.round ++ [.delta, .eta])

/-- **The named classes are the classes of the stage's ties, in order.** -/
theorem sixthTies_ways (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    (sixthTies (scales := scales) (A := A) P hdomain).ways
      = (sixthNames P.setup).map (SixthClass.way scales key P) := by
  show (binaryTies _ _ _ _ _ _ _ _ _).ways ++ (switchTies _ _ _ _ _ _).ways = _
  simp only [binaryTies, switchTies, weightsTies, sixthNames, List.map_append]
  congr 1
  · cases P.setup.circuit with
    | none => rfl
    | some c =>
      simp only [Option.map_some, Option.getD_some, binaryWays, binaryNames, List.map_append]
      congr 1
      · congr 1
        · congr 1
          · congr 1
            · split <;> rfl
            · simp only [List.map_map, Function.comp_def, SixthClass.way]
              rfl
        · split <;> rfl
  · simp [List.map_map, Function.comp_def, SixthClass.way]

/-- **The one event of the stage's ties is `ContextGuess`.** -/
theorem sixthTies_extra (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    (sixthTies (scales := scales) (A := A) P hdomain).extra = [BitzTie.ContextGuess] := rfl

/-! ## The stage's two finders -/

/-- **The finder of the classes of the sixth stage's ties**: the finders of the named classes,
joined in the order of `sixthNames`, with the place of a witness at its class. -/
def sixthWaysFinder (scales : ℕ) (A : Adversary) (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) :
    Placed fun log => ∃ w ∈ (sixthTies (scales := scales) (A := A) P hdomain).ways, w.Bad log :=
  (Placed.ofNames (SixthClass.finder scales key P) (sixthNames P.setup)).ofIff fun log => by
    rw [sixthTies_ways, exists_mem_map_bad]

/-- **The finder of the events of the sixth stage's ties**: its one event, `ContextGuess`. -/
def sixthExtraFinder (scales : ℕ) (A : Adversary) (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) :
    Placed fun log => ∃ B ∈ (sixthTies (scales := scales) (A := A) P hdomain).extra, B log :=
  (Placed.one contextGuessFinder).ofIff fun log => by
    rw [sixthTies_extra, exists_mem_cons_event]
    simp only [List.not_mem_nil, false_and, exists_false, or_false]

end PQZcash.Hinoki.Composition.RingSwitchTie
