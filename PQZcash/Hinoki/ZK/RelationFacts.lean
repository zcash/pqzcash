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
* `joinSplit2_hcirc_of_binaryHolds`: the fact `hcirc` of the JS2 record from `BinaryHolds` on
  the bits of every satisfying witness. The fact `hrel` of the JS2 record is in
  `RelationFactsExtra.lean`, for the gate `RelationModel.gateExtra`
  (`joinSplit2RelationFacts_of_holdsExtra`).
* `toy_holds`: `Holds` for the hand-made relation `Relation.toy` on bits that are not all zero,
  so `Holds` is satisfiable for a record that passes `WF` (at the toy profile).
* `RelationModel.gateWeight`, `RelationModel.gridBits`: the gate weights at a gate point and the
  bits of a packed grid. No bound uses `gateWeight`: the bounds keep it as a parameter.
  `gridBits` is the `data` of the `_of_satisfies` bounds (`gridData`), and `RelationEval.lean`
  states on it what the evaluator of a record decides.

## What is not shown

`Holds` is proved for the relation of no key and for no witness of the specification, so the
full records are still proved for no circuit of Hinoki. For the JS2 key, whose relation has bit
products and selections, the gate is a parameter of this file with the hypothesis `hrel`;
`RelationFactsExtra.lean` proves `hrel` for the gate `RelationModel.gateExtra`, which has the
rows of those terms, from `RelationModel.HoldsExtra`. The test is a
hypothesis on a record `R`; that `R` is the relation of a key is not part of these statements.
The weights of the cell bindings (`bindWeight`) stay a parameter: the Rust expands them from a
seed of the transcript, and the model takes them as a function of the log.
-/

namespace PQZcash.Hinoki.ZK.RelationModel

open PQZcash.Fields CompElliptic.Fields.Pasta Recovery Checks
open PQZcash.Hinoki.Spec (Relation)

/-- The relation holds on the Boolean bits `b` with the public cells `pub`: every Pallas
equation has value zero on the integers that the model reads for the slots (`slotVal` of the
limbs of `R`), and every gate and binding holds.

What it does not constrain. The bit products and the selections of the optional section and the
word additions are not part of it. Nor are the binary input wires `R.inputs`, which the
specification compares with the supplied inputs, and the checks of the instance shape and of
the recorded slot values. The header and the region bounds of `R`, and `stop`, `index` and
`slot` of the gates, do not enter either: only `Relation.wf` tests them, and only `circuit`
reads `index` and `slot`. -/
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
its `index`, which is how `circuit` numbers the gates. No theorem uses this definition yet: the
bounds keep the gate weights as a parameter. -/
def gateWeight (point : List F128) (g : ℕ) : F128 := Checks.eqAt point g

/-- Bit `a` of a packed grid: bit `a % 8` of byte `a / 8` (`SeparatedBindings.bitAt`). It is
the `data` of the `_of_satisfies` bounds at KS and JS2 (`gridData` of
`TraceRefinement/Internal/ComposedSatisfies.lean`); the other bounds keep `data` as a
parameter. The evaluator theorems of `RelationEval.lean` are stated on it. -/
def gridBits (grid : ByteArray) (a : ℕ) : Bool := Spec.SeparatedBindings.bitAt grid a == 1

/-! ## `Holds` for the hand-made relation -/

/-- Bits for `Relation.toy`: the three slots have the value one (bits 0, 8 and 16), and the
three wires are set (bits 32, 33 and 34). -/
def toyBits (a : ℕ) : Bool := a == 0 || a == 8 || a == 16 || a == 32 || a == 33 || a == 34

/-- The coefficient `modulus - 1` of the specification is minus one in the Pallas base field. -/
theorem modulus_pred_cast :
    ((Spec.FieldRelation.modulus - 1 : ℕ) : PallasBaseField) = -1 := by
  have h0 : ((PALLAS_BASE_CARD : ℕ) : PallasBaseField) = 0 := ZMod.natCast_self _
  have h : Spec.FieldRelation.modulus - 1 + 1 = PALLAS_BASE_CARD := by
    norm_num [Spec.FieldRelation.modulus, PALLAS_BASE_CARD]
  have hc := congrArg (Nat.cast : ℕ → PallasBaseField) h
  rw [Nat.cast_add, h0, Nat.cast_one] at hc
  exact eq_neg_of_add_eq_zero_left hc

/-- Each slot of `Relation.toy` has the value one on `toyBits`. -/
theorem toy_bitsVal (a : ℕ) (ha : a = 0 ∨ a = 8 ∨ a = 16) : bitsVal toyBits a 8 = 1 := by
  rcases ha with rfl | rfl | rfl <;>
    simp [bitsVal, limbTerms, termSum, toyBits, List.range_succ]

/-- **`Holds` is satisfiable for a record that passes the test.** The hand-made relation
`Relation.toy` holds on `toyBits`, with no public cell: `x * y - z = 0` at `x = y = z = 1`, the
gate `w₂ = (w₀ + w₁) + w₀ * w₁` at `w₀ = w₁ = w₂ = 1`, and `w₀` bound to bit 0 of `x`. With
`toy_wf` this shows that `WF` and `Holds` are jointly satisfiable at the toy profile. It says
nothing about the relation of a key. -/
theorem toy_holds : Holds Relation.toy (fun _ => 0) toyBits := by
  rw [holds_iff]
  refine ⟨fun i hi => ?_, fun g hg => ?_, fun B hB => ?_⟩
  · have hi0 : i = 0 := by simpa [Relation.toy] using hi
    subst hi0
    simp [equationVal, termsVal, productVal, coeff, Relation.toy, toy_bitsVal, modulus_pred_cast]
  · simp only [Relation.toy, List.mem_singleton] at hg
    subst hg
    simp [GateHolds, formVal, derivedVals, wireVal, factorsVal, addr, Relation.toy, toyBits]
  · simp only [Relation.toy, List.mem_singleton] at hB
    subst hB
    intro j hj
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp [addr, Relation.toy, toyBits]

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
those public cells. The hypothesis is proved for the relation of no key. -/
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

/-- **The fact `hcirc` of the JS2 record from the gates and bindings.** For a relation that
passes the test at the JS2 profile, if every gate and binding holds on the bits of every
satisfying witness (`BinaryHolds`), the field `hcirc` of `JoinSplit2RelationFacts` holds
(`circuit_holds`). The field `hrel` is not treated here: the gate of a relation with bit
products and selections is `gateExtra` of `RelationGateExtra.lean`, and both fields are in
`joinSplit2RelationFacts_of_holdsExtra` (`RelationFactsExtra.lean`). `BinaryHolds` is proved
for no relation of a key. -/
theorem joinSplit2_hcirc_of_binaryHolds {Stmt Wit : Type} {Satisfies : Stmt → Wit → Prop}
    {data : Stmt → Wit → ℕ → Bool} {R : Relation}
    (hwf : R.WF (Spec.profile .js2) (Spec.expectedDimensions .js2))
    (h : ∀ x w, Satisfies x w → BinaryHolds R (data x w)) :
    ∀ x w, Satisfies x w → (circuit F128 R).Holds (2 ^ 22) (bitsOf (data x w)) :=
  fun x w hw => circuit_holds hwf (show 3792238 < 2 ^ 22 by norm_num) (h x w hw)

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
