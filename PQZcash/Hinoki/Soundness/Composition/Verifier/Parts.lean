module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Terms

@[expose] public section

/-! # Key data shared by the arithmetic stages -/

namespace PQZcash.Hinoki.Composition

/-- **What the stages take from a key**: the layout of the BitZ reduction, the setup of the
binary circuit and the ring switch, and the policy of the opening. A key without one of them
accepts nothing. -/
structure StageParts (key : Key) where
  /-- The layout of the BitZ reduction. -/
  layout : BitzLayout
  /-- The setup of the binary circuit and the ring switch. -/
  setup : RingSwitch.Setup
  /-- The policy of the opening. -/
  policy : Beep.Policy
  /-- The layout is the key's. -/
  layout_eq : key.bitz? = some layout
  /-- The setup is the key's. -/
  setup_eq : key.ringSwitchSetup? = some setup

variable {key : Key}

/-- The counts of the terms, for what the stages take from the key. -/
def StageParts.counts (P : StageParts key) : Counts where
  equations := key.relation.equations.size
  gateRounds := key.relation.gateRounds
  gateDegree := key.relation.gateBound
  products := key.relation.pallasLayout.products
  factors := key.relation.gateDegrees.sum
  grid := P.setup.grid
  binary := P.setup.circuit.map fun c =>
    { gates := c.gates, products := c.products, placed := c.placement.isSome }
  policy := P.policy

/-- The classes of the sixth stage: those of the binary circuit, for a key that has one, and
those of the ring switch. -/
def sixthClasses (c : Counts) : List Class :=
  (c.binary.map BinaryCounts.classes).getD [] ++ c.ringSwitch

end PQZcash.Hinoki.Composition
