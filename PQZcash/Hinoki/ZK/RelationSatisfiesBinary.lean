module

public import PQZcash.Hinoki.ZK.RelationSatisfiesGrid
public import PQZcash.Hinoki.Spec.Keygen.BinaryRelation

@[expose] public section

/-!
# The binary check of the specification gives the gates and bindings of the record

`evalBinary_of_evaluate`: if `Spec.parse s e = .ok R` and `Spec.Binary.evaluate` accepts a
packed grid, then `R.evalBinary grid = true`. No condition on the record, on the profile, on
the offset or on the binary inputs.

It puts together the reader pairs: the placement section (`read_readPlacement`,
`RelationSatisfiesGrid.lean`), then the derived wires and the gates on the logical grid that
the placement gives (`derivations_readDerived`, `readGates_run`, `gates_run`,
`RelationSatisfiesGates.lean`).

The converse is not stated. `Spec.Binary.evaluate` also checks the metadata of the binary
section and the word additions, which `Relation.evalBinary` does not read.
-/

namespace PQZcash.Hinoki.ZK.RelationModel

open PQZcash.Hinoki.Spec (Relation)
open PQZcash.Hinoki.Spec.FieldRelation (Cursor Read)
open PQZcash.Hinoki.ZK.ReadPair

/-- The binary part of `Spec.parse`: the placement, the derived wires and the gates of the
record are what the storing readers return on the sections, each consumed to its end, with
the counts of the expansion. -/
theorem parse_binary {s : Spec.Sections} {e : Spec.Expansion} {R : Relation}
    (hR : Spec.parse s e = .ok R) :
    ∃ (p : Relation.PlacementPart) (blocks : Array Spec.BlockExpansion.Aligned),
      Spec.FieldRelation.exact "placement" s.placement (Relation.readPlacement e.addresses) =
        .ok p ∧
      Spec.FieldRelation.exact "derived" e.derived
        (Relation.readDerived (Spec.readLE e.counts 16 8)) = .ok R.derived ∧
      Spec.FieldRelation.exact "gates" e.gates
        (Relation.readGates blocks (Spec.readLE e.counts 24 8) (Spec.readLE e.counts 32 8)) =
          .ok R.gates ∧
      R.address = p.address ∧ R.bindings = p.bindings := by
  unfold Spec.parse at hR
  obtain ⟨f, -, hR⟩ := except_bind_ok.mp hR
  obtain ⟨⟨bp, sel⟩, -, hR⟩ := except_bind_ok.mp hR
  obtain ⟨p, hp, hR⟩ := except_bind_ok.mp hR
  split at hR
  swap
  · obtain ⟨_, hthrow, -⟩ := except_bind_ok.mp hR
    cases hthrow
  dsimp +zetaHave only at hR
  split at hR
  swap
  · obtain ⟨_, hthrow, -⟩ := except_bind_ok.mp hR
    cases hthrow
  obtain ⟨blocks, -, hR⟩ := except_bind_ok.mp hR
  obtain ⟨derived, hd, hR⟩ := except_bind_ok.mp hR
  obtain ⟨gates, hg, hR⟩ := except_bind_ok.mp hR
  obtain ⟨additions, -, hR⟩ := except_bind_ok.mp hR
  obtain rfl := Except.ok.inj hR
  exact ⟨p, blocks, hp, hd, hg, rfl, rfl⟩

/-- A gate that the specification checked is a gate the evaluator accepts. -/
theorem gateOk_of_checked (R : Relation) (grid : ByteArray) (auxB : Array Bool)
    (G : Relation.Gate) (h : GateChecked R grid auxB (gateCore G)) :
    Relation.gateOk R grid auxB G = true := by
  unfold GateChecked gateCore at h
  unfold Relation.gateOk
  rw [beq_iff_eq, h]
  cases G.product with
  | none => rfl
  | some f => rfl

/-- A binding that the specification checked is a binding the evaluator accepts. -/
theorem bindingOk_of_checked (R : Relation) (grid : ByteArray) (B : Relation.Binding)
    (h : BindingChecked R.address grid B) : Relation.bindingOk R grid B = true := by
  unfold Relation.bindingOk
  rw [List.all_eq_true]
  intro j hj
  rw [beq_iff_eq]
  exact h j (List.mem_range.mp hj)

/-- **The binary check of the specification gives the gates and the bindings of the record.**
`R` is the record that `Spec.parse` reads from the sections `s` and the expansion `e`. If
`Spec.Binary.evaluate` accepts a packed grid, with any binary inputs, at any offset of the
binary section and for any profile, then every gate and every binding of `R` holds on the
grid.

The proof runs the evaluating readers of the specification and the storing readers of
`Spec.parse` from one cursor on each of the placement, the derived and the gate sections. The
word additions, the metadata of the binary section and the binary inputs are read by the
specification and are not part of the conclusion. -/
theorem evalBinary_of_evaluate {s : Spec.Sections} {e : Spec.Expansion} {R : Relation}
    (hR : Spec.parse s e = .ok R) {p : Spec.Profile} {grid inputs : ByteArray} {offset : ℕ}
    (h : Spec.Binary.evaluate p s e grid inputs offset = .ok ()) :
    R.evalBinary grid = true := by
  obtain ⟨pl, blocks, hpl, hder, hgates, haddr, hbind⟩ := parse_binary hR
  unfold Spec.Binary.evaluate at h
  obtain ⟨g, hg, h⟩ := except_bind_ok.mp h
  obtain ⟨na, -, h⟩ := except_bind_ok.mp h
  dsimp +zetaHave only at h
  split at h
  swap
  · obtain ⟨_, hthrow, -⟩ := except_bind_ok.mp h
    cases hthrow
  obtain ⟨aux, haux, h⟩ := except_bind_ok.mp h
  obtain ⟨_, hgS, -⟩ := except_bind_ok.mp h
  -- the placement
  unfold Spec.binaryGrid at hg
  obtain ⟨c₁, hg, -⟩ := exact_ok.mp hg
  obtain ⟨c₂, hpl, -⟩ := exact_ok.mp hpl
  obtain ⟨-, hbytes, hbindings⟩ := read_readPlacement hg hpl
  rw [← haddr] at hbytes hbindings
  rw [← hbind] at hbindings
  have hG : GridBytes R grid g := hbytes
  -- the derived wires
  obtain ⟨d₁, haux, -⟩ := exact_ok.mp haux
  obtain ⟨d₂, hder, -⟩ := exact_ok.mp hder
  obtain ⟨-, hA⟩ := derivations_readDerived R grid hG haux hder
  -- the gates
  obtain ⟨e₁, hgS, -⟩ := exact_ok.mp hgS
  obtain ⟨e₂, hgates, -⟩ := exact_ok.mp hgates
  obtain ⟨hrun, hsize⟩ := readGates_run hgates
  obtain ⟨-, hchecked⟩ := gates_run R grid hG hA hgS hrun (by
    rw [List.length_map, Array.length_toList]
    exact hsize)
  unfold Relation.evalBinary
  rw [Bool.and_eq_true, Array.all_eq_true', Array.all_eq_true']
  refine ⟨fun G hGm => ?_, fun B hB => ?_⟩
  · exact gateOk_of_checked R grid _ G
      (hchecked _ (List.mem_map_of_mem (Array.mem_toList_iff.mpr hGm)))
  · exact bindingOk_of_checked R grid B (hbindings B (Array.mem_toList_iff.mpr hB))

end PQZcash.Hinoki.ZK.RelationModel
