module
public import PQZcash.Hinoki.Spec.Keygen.Relation

@[expose] public section

/-!
# The relation record and the key check

`Preprocesses c s e k` is what the key check of the trace checker establishes
(`TraceRefinement.Internal.key_iff`): the sections `s` pass the header test `Admissible` and
have the pinned digest, and `measure` returns the expected dimensions on them and on the
expansion `e`. `checkRelation c s e` reads the same sections into a record and tests it
(`parse`, `Relation.wf`). This file states what would connect the two. It proves nothing.

Every place where `parse` can fail and every conjunct of `Relation.wf` was compared with what
`Admissible` and `measure` enforce, by reading the definitions
(`ZK/notes/relation-ast.md` §7; a comparison, not a theorem). As read, they enforce all of
them but one:

* `Relation.fieldOk` requires of every slot that it ends inside the arithmetic columns,
  `bit + width ≤ columns * 2 ^ rowLog`. `measure` obtains this from `Intervals.cover`, which
  skips the slots of width zero. Of such a slot `measure` requires `bit ≤ bits` only
  (`FieldRelation.readSlots`), and the grid has bits beyond the arithmetic columns.

So there are sections on which `Admissible` holds and `measure` returns the expected
dimensions, and which `checkRelation` rejects: the pinned sections with one slot of width zero
appended at the last bit of the grid (evaluated by `hinoki-check tie` on such a bundle). Their
digest is not the pinned one, but no proof can use that. The model has no use for the bound
on such a slot: it has no limb, and its value is zero wherever it starts.

Two more remarks from the comparison. `measure` alone does not enforce the row count that
`Relation.fieldOk` tests; `Admissible` does, so the hypothesis below is `Preprocesses`. And at
join-split `measure` enforces a nonempty list of alignment blocks, which `parse` requires,
only through the expected dimensions, so the statement is at those dimensions.

* `emptySlotsInColumns`: the executable test of the exception, on the field section.
* `RelationOfKey`: the proposition, with that test as a hypothesis. OPEN: not proved, used by
  no theorem, and tested by `hinoki-check tie` on key bundles, pinned and altered.
-/

namespace PQZcash.Hinoki.Spec

/-- Every slot of width zero of the field section starts inside the arithmetic columns of the
profile of `c`, or at their end. The slots are read from the section as `measure` and
`Intervals.placement` read them: the count at byte 24, and the bit and the width of slot `i`
at bytes `8 * i` and `8 * i + 4` after the first label. It is `false` when the section is too
short for the count. Both pinned key bundles pass it (neither has a slot of width zero). -/
def emptySlotsInColumns (c : Circuit) (s : Sections) : Bool :=
  let p := profile c
  let base := 64 + "Pallas relation in short numbers v1".toUTF8.size
  readLE s.fields 24 8 * 8 ≤ s.fields.size &&
    (List.range (readLE s.fields 24 8)).all fun i =>
      readLE s.fields (base + 8 * i + 4) 4 != 0 ||
        readLE s.fields (base + 8 * i) 4 ≤ p.columns * 2 ^ p.rowLog

/-- OPEN, not proved and used by no theorem: sections and an expansion that pass the key check
of circuit `c`, and whose slots of width zero are inside the arithmetic columns, are read by
`checkRelation` into a record. With it, the hypothesis `checkRelation c s e = .ok R` of a
bound would follow from `Preprocesses c s e k`, which names the pinned digest, and from one
more executable test of the sections.

What the statement does not say: that the record means what the sections mean (that is
`RelationModel.evalField_of_checkField` and the theorems next to it, one direction only);
that the numbering of its gates and products is that of the prover; or anything about
sections that do not pass the key check. It has no converse: `checkRelation` accepts sections
that the key check rejects, since `parse` skips the digests that `measure` compares.

The digest part of `Preprocesses` (`DerivesKeyImage`) cannot help a proof, since nothing
about a hash value is proved here; `Admissible` and `measure` are what a proof can use. With
those two in place of `Preprocesses`, and without `emptySlotsInColumns`, the statement is
false (module text); so the side condition is needed by any proof. `hinoki-check tie` tests
the statement with those two in place of `Preprocesses`, which is a stronger statement. -/
def RelationOfKey (c : Circuit) : Prop :=
  ∀ (s : Sections) (e : Expansion) (k : KeyImage),
    Preprocesses c s e k → emptySlotsInColumns c s = true →
      ∃ R, checkRelation c s e = .ok R

end PQZcash.Hinoki.Spec
