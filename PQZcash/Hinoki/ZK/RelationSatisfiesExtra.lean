module

public import PQZcash.Hinoki.ZK.RelationExtraEval
public import PQZcash.Hinoki.ZK.RelationSatisfiesOptional
public import PQZcash.Hinoki.ZK.RelationSatisfies

@[expose] public section

/-!
# From the specification to the equations with the optional section

For a record with no bit product and no selection, `RelationSatisfies.lean` derives
`PallasHolds` from `Spec.Satisfies`. For a record with an optional section (join-split) the
corresponding statement is about `PallasHoldsExtra` (`RelationExtra.lean`). This file proves
it for every record: `pallasHoldsExtra_of_parse`.

* `FieldExtraFromSpec s R`: what the field check of the specification accepts, the evaluator
  with the optional section accepts. It was stated as a proposition before it was proved; it
  is now the theorem `fieldExtraFromSpec_of_parse`, that is `evalFieldExtra_of_checkField`,
  whose main step is `readExtra_pair` (`RelationSatisfiesOptional.lean`).
* `ExtraDecides R`: the evaluator with the optional section returns `true` exactly when
  `PallasHoldsExtra` holds. Also stated first; it is now the theorem `extraDecides`, that is
  `evalFieldExtra_iff` (`RelationExtraEval.lean`).
* `fieldExtraFromSpec_of_plain`, `extraDecides_of_plain`: the earlier proofs of both for a
  record with no bit product and no selection, from `RelationSatisfiesField.lean` and
  `RelationEval.lean`.
* `pallasHoldsExtra_of_satisfies`: `PallasHoldsExtra` from `Spec.Satisfies`, given the two
  propositions; `pallasHoldsExtra_of_parse` supplies them.

## What is not here

Nothing here reaches the circuit record of join-split: no gate is defined for the optional
section, so `hrel` does not follow. No converse is proved. No bound uses `PallasHoldsExtra`.
-/

namespace PQZcash.Hinoki.ZK.RelationModel

open PQZcash.Fields CompElliptic.Fields.Pasta Checks
open PQZcash.Hinoki.Spec (Relation)

/-- **The field half with the optional section, as a proposition.** For every instance shape,
instance, packed grid and recorded slot values: if the field check of the specification
accepts them on the sections, the instance shape was accepted and the evaluator with the
optional section accepts the grid.

It is meant for the record `R` that `Spec.parse s e` returns, and for that record it is a
theorem (`fieldExtraFromSpec_of_parse`). For an unrelated `s` and `R` it can be false. -/
def FieldExtraFromSpec (s : Spec.Sections) (R : Relation) : Prop :=
  ∀ (shape x grid values : ByteArray),
    Spec.checkField s.fields s.optional shape x grid values = .ok () →
    (∃ cols, Spec.FieldRelation.readShape shape x R.columns R.rows = .ok cols) ∧
      R.evalFieldExtra (R.publicCells shape x) grid = true

/-- **The evaluator with the optional section decides `PallasHoldsExtra`, as a proposition.**
It is a theorem for every record (`extraDecides`). -/
def ExtraDecides (R : Relation) : Prop :=
  ∀ (pub : ℕ → ℕ) (grid : ByteArray), R.evalFieldExtra pub grid = true ↔
    PallasHoldsExtra R (fun c => ((pub c : ℕ) : PallasBaseField)) (fun s =>
      ((((R.slots[s]?).map fun x => bitsVal (gridBits grid) x.bit x.width).getD 0 : ℕ) :
        PallasBaseField))

variable {c : Spec.Circuit} {s : Spec.Sections} {e : Spec.Expansion} {R : Relation}
  {x inputs grid values : ByteArray}

/-- `FieldExtraFromSpec` for a record with no bit product and no selection: it is
`evalField_of_checkField`. -/
theorem fieldExtraFromSpec_of_plain (hR : Spec.parse s e = .ok R) (hplain : R.plain = true) :
    FieldExtraFromSpec s R := fun _ _ _ _ h => by
  obtain ⟨h1, h2⟩ := evalField_of_checkField hR hplain h
  exact ⟨h1, (evalFieldExtra_of_plain hplain _ _).trans h2⟩

/-- `ExtraDecides` for a record with no bit product and no selection: it is `evalField_iff`. -/
theorem extraDecides_of_plain (hplain : R.plain = true) : ExtraDecides R := fun pub grid => by
  rw [evalFieldExtra_of_plain hplain, pallasHoldsExtra_iff_of_plain R hplain]
  exact evalField_iff R pub grid

/-- **The equations with the optional section from `Spec.Satisfies`, given the two
propositions.** All of its content is in the hypotheses `hspec` and `hdec`;
`pallasHoldsExtra_of_parse` below supplies them for the record of the sections. -/
theorem pallasHoldsExtra_of_satisfies (hspec : FieldExtraFromSpec s R) (hdec : ExtraDecides R)
    (h : Spec.Satisfies c s e x inputs grid values) :
    PallasHoldsExtra R
      (fun a => ((R.publicCells (Spec.profile c).shapeBytes x a : ℕ) : PallasBaseField))
      (fun i => ((((R.slots[i]?).map fun y => bitsVal (gridBits grid) y.bit y.width).getD 0 :
        ℕ) : PallasBaseField)) :=
  (hdec _ grid).mp (hspec _ x grid values h.1).2

/-! ## The two propositions are theorems -/

/-- **`ExtraDecides` holds for every record**: it is `evalFieldExtra_iff`. -/
theorem extraDecides (R : Relation) : ExtraDecides R := fun pub grid =>
  evalFieldExtra_iff R pub grid

/-- The arithmetic of `evalFieldExtra_of_checkField` at one equation. `e` is the equation
value after the field section, `E` what the optional section adds, `F` and `Fs` the sums of
the evaluator on the slot values and on the slot values reduced, `q` the public sum. -/
theorem extra_arith {p e E F Fs q : ℕ} (h0 : (e + E) % p = 0) (h4 : (e + q) % p = Fs % p)
    (h5 : Fs % p = F % p) : (F + E) % p = q % p := by
  rw [Nat.add_mod, ← h5, ← h4, ← Nat.add_mod]
  have hcomm : e + q + E = e + E + q := by omega
  rw [hcomm, Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod]

/-- The slot values that the specification reads are the slot values of the evaluator,
reduced modulo the field. -/
theorem slotWords_eq_map (R : Relation) (grid : ByteArray) :
    (R.slots.map fun y => slotWord grid y.bit y.width % Spec.FieldRelation.modulus) =
      (R.slotValues grid).map (· % Spec.FieldRelation.modulus) := by
  unfold Relation.slotValues
  rw [Array.map_map]
  refine congrArg (fun f => R.slots.map f) (funext fun y => ?_)
  show slotWord grid y.bit y.width % Spec.FieldRelation.modulus =
    Relation.bitsNat grid y.bit y.width % Spec.FieldRelation.modulus
  rw [slotWord_eq]

/-- **The field check of the specification gives the equations of the record, with the
optional section.** `R` is the record of the sections and `checkField` accepts the instance
`x`, the grid and the recorded slot values. Then the instance shape was accepted for the
columns and rows of `R`, and the evaluator with the bit products and the selections accepts
the grid with the public cells of `x`. Nothing is assumed about the optional section, and no
test of the record (`Relation.wf`) is assumed.

NOT claimed: the converse. The specification also checks the recorded slot values, the
padding of the grid, ranges, and that a selection equation pair starts at an even index. -/
theorem evalFieldExtra_of_checkField {shape : ByteArray} (hR : Spec.parse s e = .ok R)
    (h : Spec.checkField s.fields s.optional shape x grid values = .ok ()) :
    (∃ cols, Spec.FieldRelation.readShape shape x R.columns R.rows = .ok cols) ∧
      R.evalFieldExtra (R.publicCells shape x) grid = true := by
  obtain ⟨f, hf, hopt, hrows, hadv, hcolumns, hslots, hcoeffs, hequations, hproducts,
    hpublics⟩ := parse_fields hR
  obtain ⟨eqs, sS, eqs', h1, h2, hzero⟩ := checkField_ok h
  obtain ⟨cS, hS, -⟩ := ReadPair.exact_ok.mp h1
  obtain ⟨cM, hM, -⟩ := ReadPair.exact_ok.mp hf
  obtain ⟨-, cols, hcols, hsl, hsize, hsum⟩ :=
    readFields_pair (fun _ _ _ h a b => readShape_le h a b) hS hM
  rw [← hrows, ← hcolumns] at hcols
  rw [← hslots, slotWords_eq_map] at hsl
  rw [← hrows, ← hadv, ← hcoeffs, ← hequations, ← hproducts, ← hpublics] at hsum
  rw [← hequations] at hsize
  obtain ⟨cS', hS', -⟩ := ReadPair.exact_ok.mp h2
  obtain ⟨cM', hM', -⟩ := ReadPair.exact_ok.mp hopt
  obtain ⟨-, hcong⟩ := readExtra_pair eqs (congMod_refl eqs) hS' hM'
  have hsz : eqs'.size = (R.extraSums sS eqs).size := hcong.1
  have hc : ∀ i, eqs'.getD i 0 % Spec.FieldRelation.modulus =
      (R.extraSums sS eqs).getD i 0 % Spec.FieldRelation.modulus := hcong.2
  rw [size_extraSums, hsize] at hsz
  refine ⟨⟨cols, hcols⟩, ?_⟩
  have hpub : cellOf cols R.advice R.rows = R.publicCells shape x :=
    funext fun c => (Relation.publicCells_of_readShape hcols c).symm
  rw [hpub] at hsum
  unfold Relation.evalFieldExtra
  dsimp +zetaHave only
  rw [List.all_eq_true]
  intro i hi
  have hi' := List.mem_range.mp hi
  have hE1 := extraSums_getD R sS eqs (i := i) (by rw [hsize]; exact hi')
  have hE2 := extraSums_getD R sS (R.fieldSums (R.slotValues grid)) (i := i)
    (by rw [size_fieldSums]; exact hi')
  rw [Nat.add_assoc] at hE1 hE2
  have hc' := hc i
  rw [hE1, hzero i (by rw [hsz]; exact hi'), Nat.zero_mod] at hc'
  have hcast := (fieldSums_cast R sS
      (fun s => (((R.slotValues grid).getD s 0 : ℕ) : PallasBaseField))
      (fun s => by rw [hsl, getD_map_modulus, cast_mod cast_modulus]) hi').trans
    (fieldSums_cast R (R.slotValues grid) _ (fun _ => rfl) hi').symm
  have hmod := (natCast_eq_iff _ _).mp hcast
  rw [beq_iff_eq, ← hsl, hE2]
  exact extra_arith hc'.symm (hsum i) hmod

/-- **`FieldExtraFromSpec` holds for the record of the sections**: it is
`evalFieldExtra_of_checkField`. -/
theorem fieldExtraFromSpec_of_parse (hR : Spec.parse s e = .ok R) : FieldExtraFromSpec s R :=
  fun _ _ _ _ h => evalFieldExtra_of_checkField hR h

/-- **The equations with the optional section from `Spec.Satisfies`.** `R` is the record of
the sections, and `Spec.Satisfies` holds for the instance `x`, the inputs, the packed grid
and the recorded slot values. Then every equation of `R`, with its bit products and its
selection rows, has value zero in the Pallas base field on the public cells of `x` and on the
integers of the slots of the grid. This holds for every record, with or without an optional
section; it uses only the field check of `Spec.Satisfies`.

NOT claimed: anything about the gates of the proof system. `gateOf` has no gate for the bit
products and the selections, so this does not give `hrel` of the join-split circuit record. -/
theorem pallasHoldsExtra_of_parse (hR : Spec.parse s e = .ok R)
    (h : Spec.Satisfies c s e x inputs grid values) :
    PallasHoldsExtra R
      (fun a => ((R.publicCells (Spec.profile c).shapeBytes x a : ℕ) : PallasBaseField))
      (fun i => ((((R.slots[i]?).map fun y => bitsVal (gridBits grid) y.bit y.width).getD 0 :
        ℕ) : PallasBaseField)) :=
  pallasHoldsExtra_of_satisfies (fieldExtraFromSpec_of_parse hR) (extraDecides R) h

end PQZcash.Hinoki.ZK.RelationModel
