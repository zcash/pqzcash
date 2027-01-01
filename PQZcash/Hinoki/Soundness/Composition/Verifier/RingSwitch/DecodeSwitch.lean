module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Decode
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Weights

@[expose] public section

/-!
# The spells of the other leads of the sixth stage

The spells that are computed (`Decode.lean`) of the leads that pass through the first part of
the stage, and of the two plain leads:

* behind a proof of work, read from the entries before the nonce: a round of the opening's
  sumcheck (`spells_openingRoundLead`), the 128 weights of the trace packing
  (`spells_deltaLead`) and its last scalar (`spells_etaLead`);
* with no proof of work, read from the last entries of the state: the scalar of the batch
  (`spells_betaLead`) and the seed of the weights of the bound bits (`spells_seedLead`).

The weights of the bound bits are answers of the keyed oracle, not entries: the spells skip
their entries (`Spells.bind_adds`), and no lead returns them.
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open PQZcash.Fields
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Join

variable {κ : Type}

/-! ## The steps -/

/-- `count` values of the trace packing, one entry each. -/
def traceValuesSpell : ℕ → List Transcript.Entry → List F128
  | 0 => fun _ => []
  | count + 1 =>
    Spell.bind 1 fieldSpell fun value => Spell.bind count (traceValuesSpell count)
      fun rest _ => value :: rest

/-- The values of the trace packing are spelled by `traceValuesSpell`. -/
theorem spells_traceValues (count : ℕ) :
    Spells count (traceValuesSpell count) fun _ : κ => traceValues count := by
  induction count with
  | zero => exact Spells.pure _
  | succ count ih =>
    exact (Spells.bind spells_field fun value =>
      Spells.or_refuse (traceZero value = true)
        (Spells.bind ih fun _ => Spells.pure _)).of_eq (by omega)

/-- The first part of the stage: for a circuit, the messages of the sumcheck over the products,
the entries of the weights of the bound bits skipped, and the scalar of the batch after the two
targets. -/
def firstSpell (setup : Setup) : List Transcript.Entry → Option (BinaryMessages × F128) :=
  match setup.circuit with
  | none => fun _ => none
  | some c =>
    Spell.bind (binaryEntries c.gates c.products) (binarySpell c.gates c.products) fun m =>
      Spell.skip (bindingEntries c)
        (Spell.bind (1 + (1 + (1 + 0)))
          (Spell.bind 1 (fun _ => ()) fun _ => Spell.bind 1 (fun _ => ()) fun _ =>
            Spell.bind 1 fieldsSpell fun sampled _ => sampled.headD 0)
          fun beta _ => some (m, beta))

/-- What leads to the end of the first part is spelled by `firstSpell`. -/
theorem spells_firstLead (setup : Setup) :
    Spells (firstEntries setup) (firstSpell setup) (firstLead setup) := by
  unfold firstLead firstEntries firstSpell
  cases setup.circuit with
  | none => exact Spells.pure none
  | some c =>
    exact Spells.bind (spells_binaryExchange _ _) fun m =>
      Spells.bind_adds (fun _ => adds_bindingStep c)
        (Spells.bind
          (Spells.bind (spells_absorb _) fun _ => Spells.bind (spells_absorb _) fun _ =>
            Spells.bind (spells_fields 1) fun _ => Spells.pure _)
          fun _ => Spells.pure _)

/-! ## The leads through the first part -/

/-- The number of entries of what leads to a round of the opening's sumcheck. -/
def roundEntries (setup : Setup) (j : ℕ) : ℕ := firstEntries setup + (4 * j + 2 + 0)

/-- The number of entries of what leads to the block of 128 weights. -/
def deltaEntries (setup : Setup) : ℕ := firstEntries setup + (4 * setup.grid.logBits + (128 + 0))

/-- The number of entries of what leads to the last scalar. -/
def etaEntries (setup : Setup) : ℕ :=
  firstEntries setup + (4 * setup.grid.logBits + (128 + (challengeEntries 128 + (1 + 0))))

/-- What leads to a round of the opening's sumcheck: the first part, and what leads to the
challenge of the round. -/
def openingRoundSpell (setup : Setup) (j : ℕ) : List Transcript.Entry → OpeningRoundData :=
  Spell.bind (firstEntries setup) (firstSpell setup) fun binary =>
    Spell.bind (4 * j + 2) (roundLeadSpell j) fun d _ => { binary := binary, round := d }

/-- What leads to the block of 128 weights: the first part, the rounds and the values. -/
def deltaSpell (setup : Setup) : List Transcript.Entry → DeltaData :=
  Spell.bind (firstEntries setup) (firstSpell setup) fun binary =>
    Spell.bind (4 * setup.grid.logBits) (roundsSpell setup.grid.logBits) fun rounds =>
      Spell.bind 128 (traceValuesSpell 128)
        fun values _ => { binary := binary, rounds := rounds, values := values }

/-- What leads to the last scalar: what leads to the block of 128 weights, the block, and the
blinded combination. -/
def etaSpell (setup : Setup) : List Transcript.Entry → EtaData :=
  Spell.bind (firstEntries setup) (firstSpell setup) fun binary =>
    Spell.bind (4 * setup.grid.logBits) (roundsSpell setup.grid.logBits) fun rounds =>
      Spell.bind 128 (traceValuesSpell 128) fun values =>
        Spell.bind (challengeEntries 128) challengeSpell fun delta =>
          Spell.bind 1 fieldSpell fun blinded _ =>
            { binary := binary, rounds := rounds, values := values, delta := delta,
              blinded := blinded }

/-- What leads to a round of the opening's sumcheck is spelled by `openingRoundSpell`. -/
theorem spells_openingRoundLead (setup : Setup) (j : ℕ) :
    Spells (roundEntries setup j) (openingRoundSpell setup j) (openingRoundLead setup j) :=
  Spells.bind (spells_firstLead setup) fun _ =>
    Spells.bind (spells_roundLead j) fun _ => Spells.pure _

/-- What leads to the block of 128 weights is spelled by `deltaSpell`. -/
theorem spells_deltaLead (setup : Setup) :
    Spells (deltaEntries setup) (deltaSpell setup) (deltaLead setup) :=
  Spells.bind (spells_firstLead setup) fun _ => Spells.bind (spells_rounds _) fun _ =>
    Spells.bind (spells_traceValues 128) fun _ => Spells.pure _

/-- What leads to the last scalar is spelled by `etaSpell`. -/
theorem spells_etaLead (setup : Setup) :
    Spells (etaEntries setup) (etaSpell setup) (etaLead setup) :=
  Spells.bind (spells_firstLead setup) fun _ => Spells.bind (spells_rounds _) fun _ =>
    Spells.bind (spells_traceValues 128) fun _ => Spells.bind (spells_challenge 128) fun _ =>
      Spells.bind spells_field fun _ => Spells.pure _

/-! ## The plain leads -/

/-- The number of entries of what leads to the scalar of the batch. -/
def betaEntries (c : Circuit) : ℕ :=
  binaryEntries c.gates c.products + (bindingEntries c + (1 + (1 + 0)))

/-- The number of entries of what leads to the seed of the weights. -/
def seedEntries (c : Circuit) : ℕ := binaryEntries c.gates c.products + (1 + 0)

/-- What leads to the scalar of the batch: the messages of the sumcheck over the products, the
entries of the weights skipped, and the two targets. -/
def betaSpell (c : Circuit) : List Transcript.Entry → BinaryMessages :=
  Spell.bind (binaryEntries c.gates c.products) (binarySpell c.gates c.products) fun m =>
    Spell.skip (bindingEntries c)
      (Spell.bind 1 (fun _ => ()) fun _ => Spell.bind 1 (fun _ => ()) fun _ _ => m)

/-- What leads to the seed of the weights: the messages of the sumcheck over the products, and
the tag. -/
def seedSpell (c : Circuit) : List Transcript.Entry → BinaryMessages :=
  Spell.bind (binaryEntries c.gates c.products) (binarySpell c.gates c.products) fun m =>
    Spell.bind 1 (fun _ => ()) fun _ _ => m

/-- What leads to the scalar of the batch is spelled by `betaSpell`. -/
theorem spells_betaLead (setup : Setup) (c : Circuit) :
    Spells (betaEntries c) (betaSpell c) (betaLead setup c) :=
  Spells.bind (spells_binaryExchange _ _) fun m =>
    Spells.bind_adds (fun _ => adds_bindingStep c)
      (Spells.bind (spells_absorb _) fun _ => Spells.bind (spells_absorb _) fun _ =>
        Spells.pure m)

/-- What leads to the seed of the weights is spelled by `seedSpell`. -/
theorem spells_seedLead (c : Circuit) : Spells (seedEntries c) (seedSpell c) (seedLead c) :=
  Spells.bind (spells_binaryExchange _ _) fun m =>
    Spells.bind (spells_absorb fun _ => bindingTag) fun _ => Spells.pure m

end PQZcash.Hinoki.Composition.RingSwitchTie
