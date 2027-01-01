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
them. Three remarks from the comparison shape the statement:

* `measure` alone does not enforce the row count that `Relation.fieldOk` tests; `Admissible`
  does. So the hypothesis is `Preprocesses`, not `measure`.
* At join-split `measure` enforces a nonempty list of alignment blocks, which `parse`
  requires, only through the expected dimensions. So the statement is at those dimensions.
* `measure` does not place a slot of width zero inside the arithmetic columns
  (`Intervals.cover` skips empty ranges). `Relation.fieldOk` does not either: it asks the
  column bound of slots of positive width only. An earlier form of the test asked it of every
  slot, and the statement then needed a side condition.

`RelationOfKey` is the proposition. OPEN: not proved, used by no theorem, and tested by
`hinoki-check tie` on key bundles, pinned and altered.
-/

namespace PQZcash.Hinoki.Spec

/-- OPEN, not proved and used by no theorem: sections and an expansion that pass the key check
of circuit `c` are read by `checkRelation` into a record. With it, the hypothesis
`checkRelation c s e = .ok R` of a bound would follow from `Preprocesses c s e k`, which names
the pinned digest.

What the statement does not say: that the record means what the sections mean (that is
`RelationModel.evalField_of_checkField` and the theorems next to it, one direction only);
that the numbering of its gates and products is that of the prover; or anything about
sections that do not pass the key check. It has no converse: `checkRelation` accepts sections
that the key check rejects, since `parse` skips the digests that `measure` compares.

The digest part of `Preprocesses` (`DerivesKeyImage`) cannot help a proof, since nothing
about a hash value is proved here; `Admissible` and `measure` are what a proof can use.
`hinoki-check tie` tests the statement with those two in place of `Preprocesses`, which is a
stronger statement. -/
def RelationOfKey (c : Circuit) : Prop :=
  ∀ (s : Sections) (e : Expansion) (k : KeyImage),
    Preprocesses c s e k → ∃ R, checkRelation c s e = .ok R

end PQZcash.Hinoki.Spec
