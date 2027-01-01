module

public import PQZcash.Hinoki.Soundness.Lookup.Projection
public import PQZcash.Hinoki.Soundness.Pallas.Gate

@[expose] public section

/-!
# What `Relation.parse` gives of the conditions on a key

Of the three conditions that the soundness lemmas take of a key, a compiled circuit that
`Relation.parse` returns has two: every product has a form (`Pallas.productsHaveForms_of_parse`),
and the first equation of each query of each point selection is even
(`Pallas.Lookup.evenEquations_of_parse`). It also has the degree of the gate sumcheck that halo2
computes (`Relation.gateDegree_eq_of_parse`), the counts of its binary circuit are those of
its bytes (`Relation.binary_of_parse`), and none of its slots is wider than a field element
(`Relation.width_le_of_parse`).

## Why it gives them

`Relation.read` refuses a compiled circuit with a product of fewer than two forms
(`Relation.productsHaveTwoForms`) and one with a query on an odd equation
(`Relation.evenEquations`). By the Rust, no compiled circuit of halo2 has either:
`PQZcash/Hinoki/Relation/Bytes.lean` gives the lines. A key with factored gates carries the
number of a product's forms, and one without has two.

## The counts of the binary circuit

`Relation.encode` writes the first bit and the bytes of the binary circuit, and not the eight
numbers that the reader counts in them. `Relation.read` counts them a second time, in the
bytes of the section read alone, and refuses a circuit whose section is not what that gives
(`Relation.binaryCounted`). So for a compiled circuit that is read the counts are a function of
what is written, and the circuit digest fixes them.

## The derived wires of the binary circuit

`Relation.read` refuses a binary circuit with a derived wire that names itself or a later
derived wire (`Relation.BinarySection.derivedInOrder`), which halo2 cannot build. halo2's
verifier computes the derived wires in their order and indexes the ones that it has, and
`RingSwitch.Circuit.derive` gives a wire that is not yet there the value zero: without the
refusal the Lean would take a key where halo2 stops.

## The width of a slot

`Relation.read` refuses a slot wider than 255 bits (`Relation.slotsWithinField`), which halo2
cannot build. The soundness lemmas take the value of a slot as the integer of all of its bits
(`Bitz.Join.slotValues`), and halo2's `Slot::read` reads the first 256: without the refusal the
two would differ on a slot of 257 to 260 bits, which both verifiers admit.

## The degree of the gate sumcheck

`Relation.gateDegree` folds `max` over the degrees of the groups from 2. halo2 takes their
greatest, and 2 if there is no group (`Relation.halo2GateDegree`). The two differ only if there
is a group and every group has fewer than two forms. A group's degree is the number of forms of
a product, or 2 for the group of the bit products, so with two forms in every product the two
are equal.

## What is proved, and what is not

Proved, for every compiled circuit that `Relation.parse` returns: the two conditions, in the
form in which the lemma of the third stage takes them, that its binary section is what the
reader gives for the section's bytes, that its derived wires name derived wires before them,
that its slots are 255 bits wide at most, and that `Relation.gateDegree` is
`Relation.halo2GateDegree`.

Not proved: the third condition, that the bit sumcheck counts every bit of every slot
(`Key.slotsCounted`). It is about the layout of the key, and the reader does not check it. Nor
that `Relation.gateGroups` are the groups of halo2: they follow `Layout::new` and are compared
with it at the Recovery circuit (`PQZcash/Hinoki/Layout.lean`). Nor that the reader counts in a
binary circuit what halo2 counts: the theorem is that it counts the same in the same bytes.
-/

namespace PQZcash.Hinoki.Relation

/-! ## What the reader checks -/

/-- What `Relation.read` checks of a compiled circuit before it returns it: the shapes that
halo2 cannot build, and the counts that the bytes do not carry. -/
structure Checked (r : Relation) : Prop where
  /-- Every product has two forms at least. -/
  twoForms : r.productsHaveTwoForms = true
  /-- The first equation of each query of each point selection is even. -/
  evenEquations : r.evenEquations = true
  /-- The binary section is what the reader gives for its own first bit and bytes. -/
  binaryCounted : r.binaryCounted = true
  /-- No slot is wider than 255 bits. -/
  slotsWithinField : r.slotsWithinField = true
  /-- Every derived wire of the binary circuit names only derived wires before itself. -/
  derivedInOrder : r.binary.all (·.derivedInOrder) = true

/-- A compiled circuit that `Relation.read` returns passed its checks. -/
theorem of_read {bytes : ByteArray} {r : Relation} (h : Relation.read bytes = .ok r) :
    Checked r := by
  unfold Relation.read at h
  cases hrun : (Reader.relation.run bytes).run 0 with
  | error message =>
    rw [hrun] at h
    exact absurd h (by simp [bind, Except.bind])
  | ok pair =>
    obtain ⟨relation, last⟩ := pair
    rw [hrun] at h
    by_cases hlast : last = bytes.size
    case neg =>
      exact absurd h (by simp [bind, Except.bind, hlast, throw, throwThe, MonadExceptOf.throw])
    by_cases hforms : relation.productsHaveTwoForms = true
    case neg =>
      exact absurd h
        (by simp [bind, Except.bind, hlast, hforms, throw, throwThe, MonadExceptOf.throw])
    by_cases heven : relation.evenEquations = true
    case neg =>
      exact absurd h
        (by simp [bind, Except.bind, hlast, hforms, heven, throw, throwThe, MonadExceptOf.throw])
    by_cases hcounted : relation.binaryCounted = true
    case neg =>
      exact absurd h (by
        simp [bind, Except.bind, hlast, hforms, heven, hcounted, throw, throwThe,
          MonadExceptOf.throw])
    by_cases hslots : relation.slotsWithinField = true
    case neg =>
      exact absurd h (by
        simp [bind, Except.bind, hlast, hforms, heven, hcounted, hslots, throw, throwThe,
          MonadExceptOf.throw])
    by_cases hderived : relation.binary.all (·.derivedInOrder) = true
    case neg =>
      exact absurd h (by
        simp [bind, Except.bind, hlast, hforms, heven, hcounted, hslots, hderived, throw,
          throwThe, MonadExceptOf.throw])
    have hr : relation = r := by
      simpa [bind, Except.bind, hlast, hforms, heven, hcounted, hslots, hderived, pure,
        Except.pure] using h
    rw [← hr]
    exact ⟨hforms, heven, hcounted, hslots, hderived⟩

/-- What `Relation.parse` returns is what `Relation.read` returned. -/
theorem read_of_parse {bytes : ByteArray} {r : Relation}
    (h : Relation.parse bytes = .ok r) : Relation.read bytes = .ok r := by
  unfold Relation.parse at h
  cases hread : Relation.read bytes with
  | error message =>
    rw [hread] at h
    exact absurd h (by simp [bind, Except.bind])
  | ok relation =>
    rw [hread] at h
    by_cases hrange : relation.inRange = true
    · by_cases hbytes : relation.encode = bytes
      · have hr : relation = r := by
          simpa [bind, Except.bind, hrange, hbytes, pure, Except.pure] using h
        rw [hr]
      · exact absurd h
          (by simp [bind, Except.bind, hrange, hbytes, throw, throwThe, MonadExceptOf.throw])
    · exact absurd h
        (by simp [bind, Except.bind, hrange, throw, throwThe, MonadExceptOf.throw])

/-- Every product of a compiled circuit that `Relation.parse` returns has two forms at least,
with factored gates or without. -/
theorem two_le_length_forms_of_parse {bytes : ByteArray} {r : Relation}
    (h : Relation.parse bytes = .ok r) :
    ∀ product ∈ r.products.toList, 2 ≤ product.forms.length := by
  have hforms := (of_read (read_of_parse h)).twoForms
  rw [productsHaveTwoForms, Array.all_eq_true_iff_forall_mem] at hforms
  intro product hproduct
  exact of_decide_eq_true (hforms product (Array.mem_toList_iff.mp hproduct))

/-! ## The counts of the binary circuit -/

/-- **The binary section of a compiled circuit that `Relation.parse` returns is what the reader
gives for the section's own first bit and bytes.** Those two are what `Relation.encode` writes
of the section. So the bytes of the compiled circuit, which the circuit digest hashes, fix the
section's eight counts, among them the number of bits of the arithmetic witness. -/
theorem binary_of_parse {bytes : ByteArray} {r : Relation} (h : Relation.parse bytes = .ok r)
    {binary : BinarySection} (hbinary : r.binary = some binary) :
    BinarySection.ofBytes binary.start binary.bytes = some binary := by
  have hcounted := (of_read (read_of_parse h)).binaryCounted
  rw [binaryCounted, hbinary] at hcounted
  simpa using hcounted

/-! ## The width of a slot -/

/-- No slot of a compiled circuit that `Relation.parse` returns is wider than 255 bits, the
bits of an element of the Pallas base field. halo2's `Slot::read` reads the first 256 bits of
a slot, and `Bitz.Join.slotValues` takes the integer of all of its bits: for such a slot they
read the same bits. -/
theorem width_le_of_parse {bytes : ByteArray} {r : Relation}
    (h : Relation.parse bytes = .ok r) : ∀ slot ∈ r.slots.toList, slot.width ≤ 255 := by
  have hslots := (of_read (read_of_parse h)).slotsWithinField
  rw [slotsWithinField, Array.all_eq_true_iff_forall_mem] at hslots
  intro slot hslot
  exact of_decide_eq_true (hslots slot (Array.mem_toList_iff.mp hslot))

/-! ## The degree of the gate sumcheck -/

/-- A fold of `max` from 2 over numbers that are 2 at least is their greatest, and 2 for none:
the default of the fold is below every number, so it does not show. -/
theorem foldl_max_two {l : List ℕ} (h : ∀ x ∈ l, 2 ≤ x) : l.foldl max 2 = l.max?.getD 2 := by
  cases l with
  | nil => rfl
  | cons a l =>
    rw [List.foldl_cons, List.max?_cons', Option.getD_some,
      max_eq_right (h a (List.mem_cons_self ..))]

/-- With two forms at least in every product, every group of the gate sumcheck has a degree of
2 at least: a group's degree is the number of forms of a product, or 2 for the group of the bit
products. -/
theorem two_le_degree_of_mem_gateGroups {r : Relation}
    (h : ∀ product ∈ r.products.toList, 2 ≤ product.forms.length) :
    ∀ group ∈ r.gateGroups, 2 ≤ group.degree := by
  -- The groups of the products: the degree of each is the head of a run of numbers of forms.
  have hruns : ∀ group ∈ ((r.products.toList.map (·.forms.length)).splitBy (· == ·)).filterMap
      (fun run => run.head?.map fun degree =>
        ({ terms := run.length, degree := degree, bitGroups := 0 } : GateGroup)),
      2 ≤ group.degree := by
    intro group hgroup
    obtain ⟨run, hrun, hhead⟩ := List.mem_filterMap.mp hgroup
    obtain ⟨degree, hdegree, rfl⟩ := Option.map_eq_some_iff.mp hhead
    have hmem : degree ∈ r.products.toList.map (·.forms.length) := by
      rw [← List.flatten_splitBy (· == ·) (r.products.toList.map (·.forms.length))]
      exact List.mem_flatten.mpr ⟨run, hrun, List.mem_of_mem_head? hdegree⟩
    obtain ⟨product, hproduct, rfl⟩ := List.mem_map.mp hmem
    exact h product hproduct
  -- The group of the bit products is the first of them with its degree of 2, or a new one.
  unfold gateGroups
  dsimp only
  split
  · exact hruns
  · split
    · rename_i first rest hgroups
      rw [hgroups] at hruns
      split
      · intro group hgroup
        rcases List.mem_cons.mp hgroup with rfl | hmem
        · exact hruns first (List.mem_cons_self ..)
        · exact hruns group (List.mem_cons_of_mem _ hmem)
      · intro group hgroup
        rcases List.mem_cons.mp hgroup with rfl | hmem
        · exact le_refl 2
        · exact hruns group hmem
    · intro group hgroup
      rw [List.mem_singleton] at hgroup
      rw [hgroup]

/-- The degree of the gate sumcheck is the one that halo2 computes, for a compiled circuit whose
products have two forms at least: `gateDegree`, which starts its maximum from 2, is
`halo2GateDegree`, which takes 2 only without a group. -/
theorem gateDegree_eq_halo2GateDegree {r : Relation}
    (h : ∀ product ∈ r.products.toList, 2 ≤ product.forms.length) :
    r.gateDegree = r.halo2GateDegree := by
  have hfold : (r.gateGroups.map (·.degree)).foldl max 2
      = (r.gateGroups.map (·.degree)).max?.getD 2 :=
    foldl_max_two fun degree hdegree => by
      obtain ⟨group, hgroup, rfl⟩ := List.mem_map.mp hdegree
      exact two_le_degree_of_mem_gateGroups h group hgroup
  unfold gateDegree halo2GateDegree
  dsimp only
  rw [hfold]
  simp only [Array.isEmpty_iff_size_eq_zero]

/-- **A compiled circuit that `Relation.parse` returns has halo2's degree of the gate
sumcheck**: `gateDegree`, which the verifier here reads its rounds with, is the number that
`Layout::new` computes from the same groups. -/
theorem gateDegree_eq_of_parse {bytes : ByteArray} {r : Relation}
    (h : Relation.parse bytes = .ok r) : r.gateDegree = r.halo2GateDegree :=
  gateDegree_eq_halo2GateDegree (two_le_length_forms_of_parse h)

end PQZcash.Hinoki.Relation

namespace PQZcash.Hinoki.Pallas

/-- **Every product of a compiled circuit that `Relation.parse` returns has a form**, with
factored gates or without. So the lemma of the third stage has `ProductsHaveForms` of every key
that is read. -/
theorem productsHaveForms_of_parse {bytes : ByteArray} {r : Relation}
    (h : Relation.parse bytes = .ok r) : ProductsHaveForms r := by
  intro product hproduct hforms
  have hlength := Relation.two_le_length_forms_of_parse h product hproduct
  rw [hforms] at hlength
  exact absurd hlength (by simp)

/-- **The first equation of each query of a compiled circuit that `Relation.parse` returns is
even.** So the lemma of the third stage has `Lookup.EvenEquations` of every point selection of
a key that is read. -/
theorem Lookup.evenEquations_of_parse {bytes : ByteArray} {r : Relation}
    (h : Relation.parse bytes = .ok r) :
    ∀ selection ∈ r.selections.toList, Lookup.EvenEquations selection := by
  have heven := (Relation.of_read (Relation.read_of_parse h)).evenEquations
  rw [Relation.evenEquations, Array.all_eq_true_iff_forall_mem] at heven
  intro selection hselection row hrow
  have hrows := heven selection (Array.mem_toList_iff.mp hselection)
  rw [List.all_eq_true] at hrows
  exact beq_iff_eq.mp (hrows row hrow)

end PQZcash.Hinoki.Pallas
