module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.ReplayLeads
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Tests
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.WeightsTest

@[expose] public section

/-!
# The computed twins of the families of the sixth stage, with no hypothesis

For each family whose lead plays back from its entries (`Plays.lean`), the replay of its lead
(`ReplayLeads.lean`) finds the data of exactly the runs that lead to a state. That is the lemma
that `Blocks.acceptOf_eq_ofWork` and `weightsAcceptOf_eq` take, so the computed twin of the family's
`Blocks.accept` (or of `weightsAccept`) agrees with it at every argument, with no hypothesis.

The families of `betaLead`, `openingRoundLead`, `deltaLead` and `etaLead` are not here: those
leads run the weights of the bound bits, whose answers the history does not hold, and absorb a
target that depends on them.
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open PQZcash.Fields
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Join
open PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing

/-! ## The sacrifice -/

/-- The replay of the lead of the sacrifice: its data at a state, if a run leads there. -/
def tauReach? (c : Circuit) (s : Transcript) : Option ChildrenData :=
  workReach? 1 (tauLead c) (tauEntries c) (tauConsume c) (tauSpell c)
    (fun t => canon t.history) (fun _ => ()) s

/-- **The replay of the sacrifice finds the data of exactly the runs that lead to the state.** -/
theorem tauReach?_iff (c : Circuit) (s : Transcript) (d : ChildrenData) :
    tauReach? c s = some d
      ↔ ∃ i : Reach 1 (tauLead c), afterWork i.exchange.transcript i.nonce = s ∧ i.data = d :=
  workReach?_iff (LeadReplay.ofPlays (spells_tauLead c) (plays_tauLead c)) s d

/-- The computed blocks of the sacrifice at a state. -/
def tauAcceptOf (setup : Setup) (c : Circuit) (r : List F128) (s : Transcript)
    (block : List F128) : Bool :=
  Blocks.acceptOf (tauReach? c) (tauMemTest setup c) r s block

/-- **The computed blocks of the sacrifice are `Blocks.accept` of its family.** -/
theorem tauAcceptOf_eq (setup : Setup) (c : Circuit) (r : List F128) (s : Transcript)
    (block : List F128) : tauAcceptOf setup c r s block = (tauBlocks setup c).accept r s block :=
  Blocks.acceptOf_eq_ofWork _ (tauReach?_iff c) _ (tauMemTest_iff setup c) r s block

/-! ## The point that batches the gates -/

/-- The replay of the lead of the point that batches the gates: whether a run leads to a
state. -/
def gatesReach? (c : Circuit) (s : Transcript) : Option Unit :=
  workReach? (arity c.gates) gatesLead 1 Consume.none (fun _ => ())
    (fun t => canon t.history) (fun _ => ()) s

/-- **The replay of the point that batches the gates finds exactly the runs that lead to the
state.** -/
theorem gatesReach?_iff (c : Circuit) (s : Transcript) (d : Unit) :
    gatesReach? c s = some d
      ↔ ∃ i : Reach (arity c.gates) gatesLead,
        afterWork i.exchange.transcript i.nonce = s ∧ i.data = d :=
  workReach?_iff (LeadReplay.ofPlays spells_gatesLead plays_gatesLead) s d

/-- The computed blocks of the point that batches the gates at a state. -/
def gatesAcceptOf (setup : Setup) (c : Circuit) (r : List F128) (s : Transcript)
    (block : List F128) : Bool :=
  Blocks.acceptOf (gatesReach? c) (gatesMemTest setup c) r s block

/-- **The computed blocks of the point that batches the gates are `Blocks.accept` of its
family.** -/
theorem gatesAcceptOf_eq (setup : Setup) (c : Circuit) (r : List F128) (s : Transcript)
    (block : List F128) :
    gatesAcceptOf setup c r s block = (gatesBlocks setup c).accept r s block :=
  Blocks.acceptOf_eq_ofWork _ (gatesReach?_iff c) _ (gatesMemTest_iff setup c) r s block

/-! ## A round over the products -/

/-- The replay of the lead of round `j` over the products: its data at a state, if a run leads
there. -/
def productReach? (c : Circuit) (j : ℕ) (s : Transcript) : Option ProductData :=
  workReach? 1 (productLead c j) (productEntries c j) (productConsume c j) (productSpell c j)
    (fun t => canon t.history) (fun _ => ()) s

/-- **The replay of a round over the products finds the data of exactly the runs that lead to
the state.** -/
theorem productReach?_iff (c : Circuit) (j : ℕ) (s : Transcript) (d : ProductData) :
    productReach? c j s = some d
      ↔ ∃ i : Reach 1 (productLead c j),
        afterWork i.exchange.transcript i.nonce = s ∧ i.data = d :=
  workReach?_iff (LeadReplay.ofPlays (spells_productLead c j) (plays_productLead c j)) s d

/-- The computed blocks of round `j` over the products at a state. -/
def productAcceptOf (setup : Setup) (c : Circuit) (j : ℕ) (r : List F128) (s : Transcript)
    (block : List F128) : Bool :=
  Blocks.acceptOf (productReach? c j) (productMemTest setup c j) r s block

/-- **The computed blocks of a round over the products are `Blocks.accept` of its family.** -/
theorem productAcceptOf_eq (setup : Setup) (c : Circuit) (j : ℕ) (r : List F128)
    (s : Transcript) (block : List F128) :
    productAcceptOf setup c j r s block = (productBlocks setup c j).accept r s block :=
  Blocks.acceptOf_eq_ofWork _ (productReach?_iff c j) _ (productMemTest_iff setup c j) r s block

/-! ## The join -/

/-- The replay of the lead of the join: its data at a state, if a run leads there. -/
def joinReach? (c : Circuit) (s : Transcript) : Option ChildrenData :=
  workReach? 1 (joinLead c) (joinEntries c) (joinConsume c) (joinSpell c)
    (fun t => canon t.history) (fun _ => ()) s

/-- **The replay of the join finds the data of exactly the runs that lead to the state.** -/
theorem joinReach?_iff (c : Circuit) (s : Transcript) (d : ChildrenData) :
    joinReach? c s = some d
      ↔ ∃ i : Reach 1 (joinLead c), afterWork i.exchange.transcript i.nonce = s ∧ i.data = d :=
  workReach?_iff (LeadReplay.ofPlays (spells_joinLead c) (plays_joinLead c)) s d

/-- The computed blocks of the join at a state. -/
def joinAcceptOf (setup : Setup) (c : Circuit) (r : List F128) (s : Transcript)
    (block : List F128) : Bool :=
  Blocks.acceptOf (joinReach? c) (joinMemTest setup c) r s block

/-- **The computed blocks of the join are `Blocks.accept` of its family.** -/
theorem joinAcceptOf_eq (setup : Setup) (c : Circuit) (r : List F128) (s : Transcript)
    (block : List F128) : joinAcceptOf setup c r s block = (joinBlocks setup c).accept r s block :=
  Blocks.acceptOf_eq_ofWork _ (joinReach?_iff c) _ (joinMemTest_iff setup c) r s block

/-! ## The block of four -/

/-- The replay of the lead of the block of four: its data at a state, if a run leads there. -/
def fourReach? (c : Circuit) (s : Transcript) : Option FourData :=
  workReach? 4 (fourLead c) (fourEntries c) (fourConsume c) (fourSpell c)
    (fun t => canon t.history) (fun _ => ()) s

/-- **The replay of the block of four finds the data of exactly the runs that lead to the
state.** -/
theorem fourReach?_iff (c : Circuit) (s : Transcript) (d : FourData) :
    fourReach? c s = some d
      ↔ ∃ i : Reach 4 (fourLead c), afterWork i.exchange.transcript i.nonce = s ∧ i.data = d :=
  workReach?_iff (LeadReplay.ofPlays (spells_fourLead c) (plays_fourLead c)) s d

/-- The computed blocks of the block of four at a state. -/
def fourAcceptOf (setup : Setup) (c : Circuit) (r : List F128) (s : Transcript)
    (block : List F128) : Bool :=
  Blocks.acceptOf (fourReach? c) (fourMemTest setup c) r s block

/-- **The computed blocks of the block of four are `Blocks.accept` of its family.** -/
theorem fourAcceptOf_eq (setup : Setup) (c : Circuit) (r : List F128) (s : Transcript)
    (block : List F128) : fourAcceptOf setup c r s block = (fourBlocks setup c).accept r s block :=
  Blocks.acceptOf_eq_ofWork _ (fourReach?_iff c) _ (fourMemTest_iff setup c) r s block

/-! ## The weights of the bound bits -/

/-- The replay of the lead of the seed of the weights: its data at a state, if a run leaves
it. -/
def seedLead? (c : Circuit) (s : Transcript) : Option BinaryMessages :=
  plainReach? (seedLead c) (seedEntries c) (seedConsume c) (seedSpell c)
    (fun t => canon t.history) (fun _ => ()) s

/-- **The replay of the seed's lead finds the data of exactly the runs that leave the
state.** -/
theorem seedLead?_iff (c : Circuit) (s : Transcript) (d : BinaryMessages) :
    seedLead? c s = some d ↔ ∃ i : Lead (seedLead c), i.exchange.transcript = s ∧ i.data = d :=
  plainReach?_iff (LeadReplay.ofPlays (spells_seedLead c) (plays_seedLead c)) s d

/-- The computed set of the weights of the bound bits, from the replay of the seed's lead. -/
def weightsAcceptReplay (scales : ℕ) (key : Key) (setup : Setup) (c : Circuit)
    (before : blake3.Log) (u : Transcript) (w : Array F128) : Bool :=
  weightsAcceptOf (seedLead? c) scales key setup c before u w

/-- **The computed set of the weights is `weightsAccept`.** -/
theorem weightsAcceptReplay_eq (scales : ℕ) (key : Key) (setup : Setup) (c : Circuit)
    (before : blake3.Log) (u : Transcript) (w : Array F128) :
    weightsAcceptReplay scales key setup c before u w
      = weightsAccept (.original scales) key setup c before u w :=
  weightsAcceptOf_eq _ (seedLead?_iff c) before u w

end PQZcash.Hinoki.Composition.RingSwitchTie
