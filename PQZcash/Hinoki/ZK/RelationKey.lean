module
public import PQZcash.Hinoki.Spec.Keygen.RelationKey
public import PQZcash.Hinoki.ZK.RelationSatisfiesField

@[expose] public section

/-!
# The relation record and the key check: what is proved

`Spec/Keygen/RelationKey.lean` states the open proposition `Spec.RelationOfKey`: sections that
pass the key check, and whose slots of width zero are inside the arithmetic columns, are read
by `Spec.checkRelation` into a record. It is not proved here or anywhere.

This file proves two small statements next to it, about the test `Relation.plain` that the
key switch bounds assume of the record:

* `plain_of_optional_empty`: a record that `Spec.parse` reads from sections whose optional
  section has no byte has no bit product and no selection.

* `checkRelation_plain_of_key`: IF `Spec.RelationOfKey .ks` holds, the two hypotheses `hR`
  and `hplain` of the key switch bounds follow from `Spec.Preprocesses .ks s e k` and two
  tests of the sections. Its hypothesis is open, so it establishes neither for any sections.

So at key switch the hypothesis `R.plain = true` can be replaced by `s.optional.size = 0`, a
test of the sections. The key check does not imply it: `measure` returns the expected
dimensions of key switch authorization on the pinned sections with one bit product appended,
whose record is not plain (`hinoki-check tie`, `ZK/notes/relation-ast.md` §7). It is a property
of the pinned sections, which the digest fixes and which no theorem evaluates.

## What is not claimed

Nothing here relates `Spec.parse` or `Relation.wf` to `Spec.measure` or `Spec.Preprocesses`.
The converse of `plain_of_optional_empty` is false: an optional section that holds the label
of the selections and the count zero gives a plain record.
-/

namespace PQZcash.Hinoki.ZK.RelationModel

open PQZcash.Hinoki.Spec FieldRelation
open PQZcash.Hinoki.ZK.ReadPair
open PQZcash.Hinoki.Spec (Relation)

/-- `takeLabel` leaves the bytes of the cursor, and leaves the cursor when it returns
`false`. -/
theorem takeLabel_bytes {name : String} {c c' : Cursor} {b : Bool}
    (h : takeLabel name c = .ok b c') :
    c'.bytes = c.bytes ∧ (b = false → c' = c) := by
  unfold takeLabel at h
  rd_simp at h
  obtain ⟨a, c₁, ⟨rfl, rfl⟩, h⟩ := h
  rcases h with ⟨-, _, _, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · exact ⟨rfl, fun h => Bool.noConfusion h⟩
  · exact ⟨rfl, fun _ => rfl⟩

/-- `readN n` returns only when `n` bytes are left. -/
theorem readN_room {n : ℕ} {c c' : Cursor} {v : ℕ} (h : readN n c = .ok v c') :
    c.pos + n ≤ c.bytes.size := by
  unfold readN at h
  rd_simp at h
  obtain ⟨_, _, hav, -⟩ := h
  exact (available_ok.mp hav).1

/-- On a section with no byte, `Relation.readOptional` returns no bit product and no
selection: after a label it reads a count of eight bytes, and there is none. -/
theorem readOptional_empty {c c' : Cursor} {bp : Array Relation.BitProduct}
    {sel : Array Relation.Selection} (hc : c.bytes.size = 0)
    (h : Relation.readOptional c = .ok (bp, sel) c') : bp = #[] ∧ sel = #[] := by
  unfold Relation.readOptional at h
  obtain ⟨b, c1, hb, h1⟩ := bind_ok.mp h
  clear h
  have hb1 := takeLabel_bytes hb
  cases b with
  | true =>
    simp only [↓reduceIte] at h1
    rd_simp at h1
    obtain ⟨count, c2, hcount, -⟩ := h1
    have := readN_room hcount
    rw [hb1.1, hc] at this
    omega
  | false =>
    obtain rfl := hb1.2 rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨b2, c2, hb2, h2⟩ := bind_ok.mp h1
    clear h1
    have hb2' := takeLabel_bytes hb2
    cases b2 with
    | true =>
      simp only [↓reduceIte] at h2
      rd_simp at h2
      obtain ⟨count, c3, hcount, -⟩ := h2
      have := readN_room hcount
      rw [hb2'.1, hc] at this
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      obtain ⟨h, -⟩ := pure_ok.mp h2
      exact ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩

/-- **A record read from sections with an empty optional section is plain.** If `Spec.parse`
returns `R` for sections whose optional section has no byte, then `R` has no bit product and
no selection. The hypothesis is a test of the sections, not of the record. It is not implied
by the key check (module text), and the converse is false. -/
theorem plain_of_optional_empty {s : Spec.Sections} {e : Spec.Expansion} {R : Relation}
    (hR : Spec.parse s e = .ok R) (h : s.optional.size = 0) : R.plain = true := by
  obtain ⟨f, -, hopt, -⟩ := parse_fields hR
  obtain ⟨c', hread, -⟩ := exact_ok.mp hopt
  obtain ⟨hbp, hsel⟩ := readOptional_empty (c := ⟨s.optional, 0, "optional"⟩) h hread
  unfold Relation.plain
  rw [hbp, hsel, Array.isEmpty_empty, Array.isEmpty_empty, Bool.and_self]

/-- **The two hypotheses of the key switch bounds from the key check, IF `RelationOfKey`
holds.** Assume the open proposition `Spec.RelationOfKey .ks` (`hkey`; proved nowhere). Then
sections and an expansion that pass the key check of key switch authorization, whose slots of
width zero are inside the arithmetic columns and whose optional section is empty, are read by
`Spec.checkRelation` into a record that is plain. These are `hR` and `hplain` of
`keySwitchKey_publication_finite_security_of_satisfies`. For join-split the corresponding
statement is `Spec.RelationOfKey .js2` itself, since its bounds have no `hplain`.

This is a theorem with an unproved hypothesis: it shows what a proof of `RelationOfKey` would
give, and establishes `hR` for no sections. -/
theorem checkRelation_plain_of_key (hkey : Spec.RelationOfKey .ks) {s : Spec.Sections}
    {e : Spec.Expansion} {k : Spec.KeyImage} (hp : Spec.Preprocesses .ks s e k)
    (hempty : Spec.emptySlotsInColumns .ks s = true) (hopt : s.optional.size = 0) :
    ∃ R, Spec.checkRelation .ks s e = .ok R ∧ R.plain = true := by
  obtain ⟨R, hR⟩ := hkey s e k hp hempty
  exact ⟨R, hR, plain_of_optional_empty (Spec.checkRelation_eq_ok.mp hR).1 hopt⟩

end PQZcash.Hinoki.ZK.RelationModel
