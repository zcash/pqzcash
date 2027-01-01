module

public import PQZcash.Hinoki.ZK.ReleaseInstances
public import PQZcash.Hinoki.ZK.RustBasis
public import PQZcash.Hinoki.ZK.RelationGate
public import PQZcash.Hinoki.ZK.RelationBinary

@[expose] public section

/-!
# The circuit records from a relation record

`KeySwitchKeyCircuitFacts` and `JoinSplit2CircuitFacts` (`ReleaseInstances.lean`) bundle ten
hypotheses on the compiled circuit: the trace-dual basis `D`, seven dimension facts
`hslot hpos hwidth hlen hlimb hshape hread`, and the two facts `hcirc` and `hrel` about
satisfying witnesses. This file fills the first eight, for the limbs and the circuit of a
relation record (`RelationModel.lean`) that passes the executable test `Relation.WF` at the
profile of the key, and for the basis of the Rust (`RustBasis.dualBasis`).

* `KeySwitchKeyRelationFacts`, `JoinSplit2RelationFacts`: what is left, `hcirc` and `hrel`,
  stated for `limbs R` and `circuit R`.
* `keySwitchKeyCircuitFacts_of_relation`, `joinSplit2CircuitFacts_of_relation`: the full record
  from the test and the two facts.

* `RelationModel.Holds R pub b`: the equations, the gates and the bindings of `R` hold on the
  Boolean bits `b` with the public cells `pub`. `holds_iff` restates it with each slot value
  as the integer of the bits of the slot.
* `keySwitchKeyRelationFacts_of_holds`: for a relation with no bit product and no selection,
  the two facts from `Holds` on the bits of every satisfying witness, for the gate
  `RelationModel.gate` (`gateSum_gateOf`, `circuit_holds`).
* `RelationModel.gateWeight`, `RelationModel.gridBits`: the gate weights and the bits of a
  packed grid, the other parameters of the profile bounds that this development fixes.

## What is not shown

`Holds` is proved for no relation and no witness, so the full records are still proved for no
circuit of Hinoki. For the JS2 key, whose relation has bit products and selections, the gate
stays a parameter with the hypothesis `hrel`. The test is a hypothesis on a record `R`; that `R`
is the relation of a key is not part of these statements. The weights of the cell bindings
(`bindWeight`) stay a parameter: the Rust expands them from a seed of the transcript, and the
model takes them as a function of the log.
-/

namespace PQZcash.Hinoki.ZK.RelationModel

open PQZcash.Fields CompElliptic.Fields.Pasta Recovery Checks
open PQZcash.Hinoki.Spec (Relation)

/-- The relation holds on the Boolean bits `b` with the public cells `pub`: every Pallas
equation has value zero on the integers that the model reads for the slots (`slotVal` of the
limbs of `R`), and every gate and binding holds. The bit products and the selections of the
optional section and the word additions are not part of it. -/
def Holds (R : Relation) (pub : ℕ → PallasBaseField) (b : ℕ → Bool) : Prop :=
  PallasHolds R pub (fun s => (slotVal 20 b (limbs R) s : PallasBaseField)) ∧ BinaryHolds R b

/-- `Holds` with the slot values written as integers of grid bits: slot `s` has the value of
its `width` bits from `bit`. The limbs do not appear. -/
theorem holds_iff (R : Relation) (pub : ℕ → PallasBaseField) (b : ℕ → Bool) :
    Holds R pub b ↔
      PallasHolds R pub (fun s =>
        ((((R.slots[s]?).map fun x => bitsVal b x.bit x.width).getD 0 : ℕ) : PallasBaseField)) ∧
        BinaryHolds R b := by
  unfold Holds
  simp only [slotVal_limbs]

/-- The weight of gate `g` at the gate point: the equality weight of the index `g`, first
coordinate on the lowest bit (`BinarySumcheck.equality`). The index of a gate of a relation is
its `index`, which is how `circuit` numbers the gates. -/
def gateWeight (point : List F128) (g : ℕ) : F128 := Checks.eqAt point g

/-- Bit `a` of a packed grid: bit `a % 8` of byte `a / 8` (`SeparatedBindings.bitAt`). -/
def gridBits (grid : ByteArray) (a : ℕ) : Bool := Spec.SeparatedBindings.bitAt grid a == 1

end PQZcash.Hinoki.ZK.RelationModel

namespace PQZcash.Hinoki.ZK.Release
open PQZcash.Oracle
open scoped ENNReal

open Recovery PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks
  RustDecoder Recovery.FinalInstance CompElliptic.Fields.Pasta RelationModel
open PQZcash.Hinoki.Spec (Relation)

/-- What the key switch authorization record still assumes of a relation record `R` once the
dimension facts are proved: the circuit of `R` holds on the bits of every satisfying witness,
and the gate sum of the factor tables on the slot values of `R` is minus the constant and the
linear part, at every equation point. Proved for no relation. -/
structure KeySwitchKeyRelationFacts {Stmt Wit Hd : Type} (Satisfies : Stmt → Wit → Prop)
    (data : Stmt → Wit → ℕ → Bool) (R : Relation)
    (gate : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      (Fin 11 → PallasBaseField) → Gate PallasBaseField) : Prop where
  /-- The binary circuit holds on the bits of a satisfying witness. -/
  hcirc : ∀ x w, Satisfies x w → (circuit F128 R).Holds (2 ^ 20) (bitsOf (data x w))
  /-- The batched Pallas equations hold on the slot values of a satisfying witness. -/
  hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128)) (w : Wit), Satisfies cx.stmt w →
    ∀ e : Fin 11 → PallasBaseField,
      gateSum [2] 11
          ((gate cx e).table R.slots.size fun s =>
            (slotVal 20 (data cx.stmt w) (limbs R) s : PallasBaseField)) =
        -(gate cx e).constant -
          (gate cx e).linear R.slots.size fun s =>
            (slotVal 20 (data cx.stmt w) (limbs R) s : PallasBaseField)

/-- **The key switch authorization record from a relation record.** For a relation `R` that
passes the test at the key switch profile, with the two facts `F`, the circuit record holds at
the basis of the Rust, with the slots, limbs and circuit of `R`. The seven dimension
hypotheses and `D` are proved; `hcirc` and `hrel` come from `F`. -/
theorem keySwitchKeyCircuitFacts_of_relation {Stmt Wit Hd : Type}
    {Satisfies : Stmt → Wit → Prop} {data : Stmt → Wit → ℕ → Bool} {R : Relation}
    {gate : Ctx Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) →
      (Fin 11 → PallasBaseField) → Gate PallasBaseField}
    (hwf : R.WF (Spec.profile .ks) (Spec.expectedDimensions .ks))
    (F : KeySwitchKeyRelationFacts Satisfies data R gate) :
    KeySwitchKeyCircuitFacts Satisfies RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho data R.slots.size (fun _ => limbs R) gate (fun _ => circuit F128 R) where
  D := RustBasis.dualBasis
  hslot _ := limbs_slot
  hpos _ := limbs_pos hwf
  hwidth _ := limbs_width
  hlen _ := limbs_length hwf
  hlimb _ := limbs_address hwf
  hshape _ := circuit_wellFormed hwf
  hread _ := circuit_below_mono (circuit_below hwf) (show 357139 ≤ 357248 by norm_num)
  hcirc x w hw _ _ := F.hcirc x w hw
  hrel := F.hrel

/-- **The two facts of the key switch authorization record from the relation.** Let `R` have
no bit product and no selection and pass the test at the key switch profile. If the equations,
the gates and the bindings of `R` hold on the bits of every satisfying witness, with the public
cells `pub` of its statement, then the two facts hold for the gate `RelationModel.gate` at
those public cells. The hypothesis is proved for no relation. -/
theorem keySwitchKeyRelationFacts_of_holds {Stmt Wit Hd : Type}
    {Satisfies : Stmt → Wit → Prop} {data : Stmt → Wit → ℕ → Bool} {R : Relation}
    (pub : Stmt → ℕ → PallasBaseField) (hplain : R.plain = true)
    (hwf : R.WF (Spec.profile .ks) (Spec.expectedDimensions .ks))
    (h : ∀ x w, Satisfies x w → RelationModel.Holds R (pub x) (data x w)) :
    KeySwitchKeyRelationFacts (Hd := Hd) Satisfies data R
      (fun cx e => RelationModel.gate R (pub cx.stmt) e) where
  hcirc x w hw := circuit_holds hwf (show 357139 < 2 ^ 20 by norm_num) (h x w hw).2
  hrel cx w hw e := gateSum_gateOf hplain hwf (h cx.stmt w hw).1 (eqWeight e)

/-- What the JS2 record still assumes of a relation record `R` once the dimension facts are
proved, as `KeySwitchKeyRelationFacts` with the JS2 numerals. Proved for no relation. -/
structure JoinSplit2RelationFacts {Stmt Wit Hd : Type} (Satisfies : Stmt → Wit → Prop)
    (data : Stmt → Wit → ℕ → Bool) (R : Relation)
    (gate : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) →
      (Fin 15 → PallasBaseField) → Gate PallasBaseField) : Prop where
  /-- The binary circuit holds on the bits of a satisfying witness. -/
  hcirc : ∀ x w, Satisfies x w → (circuit F128 R).Holds (2 ^ 22) (bitsOf (data x w))
  /-- The batched Pallas equations hold on the slot values of a satisfying witness. -/
  hrel : ∀ (cx : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128)) (w : Wit), Satisfies cx.stmt w →
    ∀ e : Fin 15 → PallasBaseField,
      gateSum [2, 3, 4, 5, 3] 15
          ((gate cx e).table R.slots.size fun s =>
            (slotVal 20 (data cx.stmt w) (limbs R) s : PallasBaseField)) =
        -(gate cx e).constant -
          (gate cx e).linear R.slots.size fun s =>
            (slotVal 20 (data cx.stmt w) (limbs R) s : PallasBaseField)

/-- **The JS2 record from a relation record.** As `keySwitchKeyCircuitFacts_of_relation`, at
the JS2 profile. -/
theorem joinSplit2CircuitFacts_of_relation {Stmt Wit Hd : Type}
    {Satisfies : Stmt → Wit → Prop} {data : Stmt → Wit → ℕ → Bool} {R : Relation}
    {gate : Ctx Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
      (Fin Geometry.joinSplit2.pins → F128) →
      (Fin 15 → PallasBaseField) → Gate PallasBaseField}
    (hwf : R.WF (Spec.profile .js2) (Spec.expectedDimensions .js2))
    (F : JoinSplit2RelationFacts Satisfies data R gate) :
    JoinSplit2CircuitFacts Satisfies RustBasis.coord RustBasis.basis RustBasis.dual
      RustBasis.rho data R.slots.size (fun _ => limbs R) gate (fun _ => circuit F128 R) where
  D := RustBasis.dualBasis
  hslot _ := limbs_slot
  hpos _ := limbs_pos hwf
  hwidth _ := limbs_width
  hlen _ := limbs_length hwf
  hlimb _ := limbs_address hwf
  hshape _ := circuit_wellFormed hwf
  hread _ := circuit_below_mono (circuit_below hwf) (show 3792238 ≤ 3792256 by norm_num)
  hcirc x w hw _ _ := F.hcirc x w hw
  hrel := F.hrel

end PQZcash.Hinoki.ZK.Release
