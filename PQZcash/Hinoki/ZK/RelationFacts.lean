module

public import PQZcash.Hinoki.ZK.ReleaseInstances
public import PQZcash.Hinoki.ZK.RustBasis
public import PQZcash.Hinoki.ZK.RelationModel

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

## What is not shown

`hcirc` and `hrel` are proved for no relation here, so the full records are still proved for no
circuit of Hinoki. The gate `gate` stays a parameter with the hypothesis `hrel`. The test is a
hypothesis on a record `R`; that `R` is the relation of a key is not part of these statements.
-/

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
  hread _ := circuit_below_mono (circuit_below hwf) (by decide)
  hcirc x w hw _ _ := F.hcirc x w hw
  hrel := F.hrel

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
  hread _ := circuit_below_mono (circuit_below hwf) (by decide)
  hcirc x w hw _ _ := F.hcirc x w hw
  hrel := F.hrel

end PQZcash.Hinoki.ZK.Release
