module

public import PQZcash.Hinoki.ZK.RelationGateExtra
public import PQZcash.Hinoki.ZK.RelationSatisfiesExtra
public import PQZcash.Hinoki.Spec.Keygen.RelationGateEval

@[expose] public section

/-!
# The tables of the prover and the gate: an evaluator, and a proposition open at JS2

The gate `gateOfExtra` (`RelationGateExtra.lean`) gives the rows of the bit products and of
the selections as the linear forms of the terminal claim. The prover of the specification
builds its tables for these rows differently (`PallasRun.readExtra`, `subsetBits`): for a
side of a selection row it reads entry 0 and the single-bit entries only, forms the index of
the bits, and puts the value of entry 0 (for the low and the middle side) or the mixed table
entry (for the high side) at that index. It rejects an entry above 1.

## Proved: the evaluator computes the tables of the gate

`Relation.rowValue` (`Spec/Keygen/RelationGateEval.lean`) evaluates a factor of a row on slot
values, as an integer.

* `rowValue_cast`: its cast to a commutative ring in which the modulus of the specification
  is zero is `rowVal`, the factor of the row in the ring.
* `table_gateOfExtra_rowValue`: for a record that passes the test, entry `i` of factor `j`
  of group `g` of `Gate.table` of `gateOfExtra`, on the slot integers of a grid, is the cast
  of `rowValue` at row `i` of group `g` of `Relation.gateGroups`.

So the comparison `Relation.tableDiff`, which `hinoki-check tables` runs on a capture,
compares the tables of the prover of the specification with `Gate.table` of `gateOfExtra`.
The loop of `tableDiff` itself has no theorem.

## Open for a record with optional rows: the two agree on what the specification accepts

`ExtraTablesFromSpec` states that the two agree, for the record of the sections when it
passes four executable tests. It is NOT PROVED here. `RelationTablesPlain.lean` proves it
for the records with no bit product and no selection (`extraTablesFromSpec_of_plain`), which
the checker finds the record of the pinned key switch authorization key to be; for a record
with such rows, as that of the join-split key, it is open. No bound uses it. It is not needed
for the zero-knowledge bound of the model, whose prover computes its round polynomials from
`Gate.table`. It is part of a comparison of the model prover with the bytes of the Rust
prover (`Matches`).

`hinoki-check tables` evaluates its conclusion on a run of a capture, at weights that the
checker fixes. That is an evaluation on one run and two choices of weights, not a proof.

## Why it should hold

For the rows of the products and of the runs of bit products both sides are the same linear
forms, by reading. For a selection row the linear forms use every entry of a side, and they
are the tables of the prover when

1. every slot that the row names is 0 or 1 (`Relation.extraBits`, with `extraBits_le_one`);
2. every entry at a mask with more than one bit is the product of its single-bit entries
   (`Relation.subsetsOk`, with the equations of the record, `PallasHoldsExtra`);
3. entry 0 of every side is one (`Relation.unitOk`, with the equations of the record).

The three tests are evaluated by `hinoki-check relation`; on the pinned join-split key all
three return `true`. These are conditions that should suffice, as read; no proof has checked
that they do, and they are not all necessary (the prover puts the value of entry 0 of the low
and of the middle side into its tables, and ignores entry 0 of the high side).
-/

namespace PQZcash.Hinoki.ZK.RelationModel

open PQZcash.Fields CompElliptic.Fields.Pasta Checks Recovery
open PQZcash.Hinoki.Spec (Relation)
open PQZcash.Hinoki.Spec.Relation (GateRow)

/-! ## The evaluator computes the tables of the gate -/

section Cast

variable {K : Type} [CommRing K] (hp : ((Spec.FieldRelation.modulus : ℕ) : K) = 0)
include hp

/-- The mixed table entry of the evaluator, cast to the ring, is `mixed`. -/
theorem mixedNat_cast (table : Array ℕ) (mix i h : ℕ) :
    ((Relation.mixedNat table mix i h : ℕ) : K) = mixed table (mix : K) i h := by
  unfold Relation.mixedNat mixed
  rw [Nat.cast_add, Nat.cast_mul,
    cast_add_sub hp _ (Nat.le_of_lt (Nat.mod_lt _ modulus_pos)), cast_mod hp]

/-- **The factor of a row that the evaluator computes, cast to the ring, is `rowVal`.** The
slot values `vals` cast to `v` and are below the modulus; the weights of the ring are the
casts of `ws` and the mix is the cast of `mix`. -/
theorem rowValue_cast (R : Relation) (ws : Array ℕ) (mix : ℕ) (vals : Array ℕ) (v : ℕ → K)
    (hv : ∀ s, ((vals.getD s 0 : ℕ) : K) = v s)
    (hlt : ∀ s, vals.getD s 0 < Spec.FieldRelation.modulus) (row : GateRow) (j : ℕ) :
    ((R.rowValue ws mix vals row j : ℕ) : K) =
      rowVal R (fun k => ((ws.getD k 0 : ℕ) : K)) (mix : K) v row j := by
  cases row with
  | product P =>
    simp only [Relation.rowValue, rowVal, factorScale]
    rw [Nat.cast_mul, termsNat_cast R vals v hv]
    refine congrArg (· * _) ?_
    by_cases h : j + 1 = P.factors.size
    · simp only [h, ↓reduceIte, Nat.cast_mul, coeff]
    · simp only [h, ↓reduceIte, Nat.cast_one]
  | bits run =>
    simp only [Relation.rowValue, rowVal]
    by_cases h0 : j = 0
    · simp only [h0, ↓reduceIte]
      cases run with
      | nil => simp only [List.head?_nil, Option.map_none, Option.getD_none, Nat.cast_zero]
      | cons b l => simp only [List.head?_cons, Option.map_some, Option.getD_some, hv]
    · by_cases h1 : j = 1
      · simp only [h1, ↓reduceIte, one_ne_zero]
        exact cast_sum_map _ _ (fun b => by rw [Nat.cast_mul, hv]) _
      · simp only [h0, h1, ↓reduceIte, Nat.cast_zero]
  | select table r i =>
    simp only [Relation.rowValue, rowVal]
    by_cases h0 : j = 0
    · simp only [h0, ↓reduceIte]
      exact (indicators_cast hp 3 _ _ (sideNat_cast vals v hv r.low)
        (sideNat_lt vals hlt r.low)).1 _
    · by_cases h1 : j = 1
      · simp only [h1, ↓reduceIte, one_ne_zero]
        exact (indicators_cast hp 3 _ _ (sideNat_cast vals v hv r.mid)
          (sideNat_lt vals hlt r.mid)).1 _
      · by_cases h2 : j = 2
        · simp only [h2, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
          rw [Nat.cast_mul, Nat.cast_add, sum_range_eq]
          refine congrArg _ (cast_sum_map _ _ (fun h => ?_) _)
          rw [Nat.cast_mul, mixedNat_cast hp,
            (indicators_cast hp 4 _ _ (sideNat_cast vals v hv r.high)
              (sideNat_lt vals hlt r.high)).1]
        · simp only [h0, h1, h2, ↓reduceIte, Nat.cast_zero]

/-- **The tables of the gate are what the evaluator computes.** Let the record `R` pass the
test at a profile, and let its first run of products have degree 2 if it has bit products.
Then entry `i` of factor `j` of group `g` of `Gate.table` of `gateOfExtra R`, at the casts of
the weights `ws` and of the mix `mix`, on the slot integers of the grid, is the cast of
`Relation.rowValue` at row `i` of group `g` of `Relation.gateGroups`, on the slot integers
reduced modulo the field; it is zero when there is no such row. `hp` holds in the Pallas base
field (`cast_modulus`). -/
theorem table_gateOfExtra_rowValue {R : Relation} {p : Spec.Profile} {d : Spec.Dimensions}
    (hwf : R.WF p d) (hbits : R.bitRowsOk = true) (pub : ℕ → K) (ws : Array ℕ) (mix : ℕ)
    (grid : ByteArray) (g j i : ℕ) :
    (gateOfExtra R pub (fun k => ((ws.getD k 0 : ℕ) : K)) ((mix : ℕ) : K)).table R.slots.size
        (fun t => ((((R.slots[t]?).map fun y => bitsVal (gridBits grid) y.bit y.width).getD 0 :
          ℕ) : K)) g j i =
      ((((gateRow R g i).map fun row => R.rowValue ws mix
        ((R.slotValues grid).map (· % Spec.FieldRelation.modulus)) row j).getD 0 : ℕ) : K) := by
  obtain ⟨hf, -, -⟩ := wf_iff.mp hwf
  rw [table_gateOfExtra (gateGroups_ok (fieldFacts hf) (extraFacts hf) hbits)]
  cases gateRow R g i with
  | none => simp only [Option.map_none, Option.getD_none, Nat.cast_zero]
  | some row =>
    simp only [Option.map_some, Option.getD_some]
    refine (rowValue_cast hp R ws mix _ _ (fun s => ?_) (fun s => ?_) row j).symm
    · rw [getD_map_modulus, cast_mod hp, slotValues_getD, gridBits_eq]
    · rw [getD_map_modulus]
      exact Nat.mod_lt _ modulus_pos

end Cast

/-! ## The proposition, open for a record with optional rows -/

/-- **The tables of the prover of the specification are the tables of the gate, as a
proposition. OPEN for a record with bit products or selections; proved for the others
(`extraTablesFromSpec_of_plain`, `RelationTablesPlain.lean`). No bound uses it.** Let `R` be
the record that `Spec.checkRelation` returns for the sections at circuit `c`, so `R` is read
by `Spec.parse` and passes the test `Relation.WF` at the profile and the expected dimensions
of `c`, and let the four tests `Relation.bitRowsOk`, `Relation.extraBits`,
`Relation.subsetsOk` and `Relation.unitOk` return `true` on it. Then for every instance, grid
and recorded slot values that the field check accepts, all weights `ws` and every `mix`: if
`PallasRun.readGates` and then `PallasRun.readExtra` return a batch on the sections, then
entry `j` of row `i` of group `g` of the batch is, in the Pallas base field, factor `j` of
row `i` of group `g` of `gateOfExtra R` on the slot integers of the grid.

What it covers:

* the rows of the products (`readGates` against the coefficients of `gateOf`), which
  `RelationGate.lean` relates to the prover by reading;
* the rows of the bit products and of the selections (`readExtra`);
* the order of the rows and of the groups: the indices `g`, `j`, `i` are those of the
  batch. The order matters for a comparison with the bytes of the Rust prover (`Matches`),
  not for the gate sum.

Without the premises it is false for some `s` and `R`. The public cells do not enter the
tables, so they are left arbitrary. The premise is `checkRelation`, not `parse` alone: the
theorem `table_gateOfExtra_rowValue`, which makes the right-hand side of the test the table
of the gate, needs `WF`, the checker runs the test only after `checkRelation` has accepted,
and in a record that fails `WF` an index out of range makes the right-hand side read
defaults.

It is a statement about the readers of the specification (`PallasRun`), not about the Rust
prover: that the Rust prover builds the tables that `readGates` and `readExtra` build is by
reading the Rust and is stated by no proposition.

`hinoki-check tables` evaluates the conclusion on a run of a capture, with
`Relation.tableDiff`, whose right-hand side is this table by `table_gateOfExtra_rowValue`:
on the run of the pinned join-split key and on the run of the pinned key switch key, at two
choices of the weights, it finds no difference. That is not a proof; for the record of the
key switch key, which has no optional rows, the proof is `extraTablesFromSpec_of_plain`.
The test compares how the rows are built from the slots: an altered entry of the selection
table makes the field check reject while the tables still agree, since both sides read the
table from the same bytes. -/
def ExtraTablesFromSpec (c : Spec.Circuit) (s : Spec.Sections) (e : Spec.Expansion)
    (R : Relation) : Prop :=
  Spec.checkRelation c s e = .ok R → R.bitRowsOk = true → R.extraBits = true →
    R.subsetsOk = true → R.unitOk = true →
  ∀ (shape x grid values : ByteArray) (ws : Array ℕ) (mix : ℕ) (bat bat' : Spec.PallasRun.Batch)
    (pub : ℕ → PallasBaseField),
    Spec.checkField s.fields s.optional shape x grid values = .ok () →
    Spec.FieldRelation.exact "Pallas gate tables" s.fields
        (Spec.PallasRun.readGates shape x grid values ws) = .ok bat →
    Spec.FieldRelation.exact "Pallas lookup tables" s.optional
        (Spec.PallasRun.readExtra bat ws mix) = .ok bat' →
    ∀ g j i : ℕ,
      (((((bat'.groups.getD g default).rows.getD i #[]).getD j 0 : ℕ) : PallasBaseField)) =
        (gateOfExtra R pub (fun k => ((ws.getD k 0 : ℕ) : PallasBaseField))
          ((mix : ℕ) : PallasBaseField)).table R.slots.size
          (fun t => ((((R.slots[t]?).map fun y => bitsVal (gridBits grid) y.bit y.width).getD 0 :
            ℕ) : PallasBaseField)) g j i

end PQZcash.Hinoki.ZK.RelationModel
