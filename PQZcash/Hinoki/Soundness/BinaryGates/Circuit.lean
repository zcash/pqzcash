module

public import PQZcash.Hinoki.Soundness.BinaryGates.Gates

@[expose] public section

/-!
# A circuit that `Circuit.read?` returns is well formed

`Circuit.read?` finds the parts of a binary circuit in its bytes, and refuses bytes that are not
a circuit (`PQZcash/Hinoki/RingSwitch/Circuit.lean`). `WellFormed` lists what the soundness of
the sixth stage needs of a circuit (`PQZcash/Hinoki/Soundness/BinaryGates/Gates.lean`). This file
proves that a circuit that `read?` returns has all of it (`wellFormed_of_read?`).

## The products, the addresses and the bindings

* **The products.** `read?` counts the gates that have a product while it passes over the gates
  (`Circuit.skipGates`). A pass of the verifier reads the gates again, with the values of their
  forms (`reads`). The two walk the same gates: a form ends at the same position for both, and
  both take the same byte for whether a gate has a product. So `read?` counts the gates of a
  pass that have a product, whatever the values of the bits (`products_skipGates`,
  `products_readGates`).
* **The addresses.** Of a circuit that is placed apart, `read?` checks that the address of every
  bit is below the end of the placement (`lt_of_addressesBelow`). The bits of a circuit that is
  not placed apart are the witness bits from its first one on, and the circuit ends after the
  last of them (`address_lt_of_read?`).
* **The bindings.** `read?` checks that every binding is of bits of the circuit. Of a binding to
  a cell, it checks that the bits of the cell are below the end of the placement: as many as the
  binding has, or as the cell has if it is narrower (`of_readPlacement`, `binding_of_read?`). A
  bound bit is a bit of a binding, so it is a bit of the circuit, and the bit of a cell that it
  is bound to is below the end (`boundBit_of_read?`). A circuit that is not placed apart has no
  binding.

## What is not proved

`read?` checks more than `WellFormed` asks, and nothing here is about the rest: that the bytes
end where their parts end, that the output of every gate names a bit of the circuit, that the
byte which says whether a gate has a product is 0 or 1, and that the circuit has the numbers of
derived wires, of bits, of gates, of products and of word additions that the section counts.
Nothing is proved of the wires of a form, which `read?` does not read. And nothing says that
`read?` returns a circuit for the bytes that `BinaryCircuit::absorb` writes.
-/

namespace PQZcash.Hinoki.RingSwitch.Gates

open PQZcash.Fields

/-! ## The gates that `read?` passes over are the gates of a pass -/

/-- The gate at `position` has a product if the byte after its affine form is 1, and the next
gate is then after the two forms of the product. The positions are those of `Circuit.skipGates`:
a pass finds the end of a form where `Circuit.afterForm` does. -/
theorem read_of_flag {c : Circuit} (slots derived : Array F128) (unit : F128) {position : ℕ}
    (h : byteAt c.bytes
      (Circuit.afterForm c.bytes c.tagged (position + if c.tagged then 12 else 4)) = 1) :
    (read c slots derived unit position).factors.isSome = true
      ∧ (read c slots derived unit position).next
        = Circuit.afterForms c.bytes c.tagged 2
          (Circuit.afterForm c.bytes c.tagged (position + if c.tagged then 12 else 4) + 1) := by
  -- The end of the form, as a pass finds it, is by definition where `afterForm` finds it.
  have hform : byteAt c.bytes
      (c.form slots derived unit (position + if c.tagged then 12 else 4)).next = 1 := h
  unfold read
  dsimp only
  rw [ite_eq_left hform]
  exact ⟨rfl, rfl⟩

/-- The gate at `position` has no product if the byte after its affine form is not 1, and the
next gate is then after that byte. -/
theorem read_of_not_flag {c : Circuit} (slots derived : Array F128) (unit : F128) {position : ℕ}
    (h : ¬byteAt c.bytes
      (Circuit.afterForm c.bytes c.tagged (position + if c.tagged then 12 else 4)) = 1) :
    (read c slots derived unit position).factors.isSome = false
      ∧ (read c slots derived unit position).next
        = Circuit.afterForm c.bytes c.tagged (position + if c.tagged then 12 else 4) + 1 := by
  have hform : ¬byteAt c.bytes
      (c.form slots derived unit (position + if c.tagged then 12 else 4)).next = 1 := h
  unfold read
  dsimp only
  rw [ite_eq_right hform]
  exact ⟨rfl, rfl⟩

/-- **`Circuit.skipGates` counts the gates of a pass that have a product.** Passing over `count`
gates from a state `s` adds to its count the gates that have a product among the `count` gates
that a pass reads from `s.next`, whatever the values of the bits. The state is general so that
the induction on `count` can move to the state after a gate. -/
theorem products_skipGates (c : Circuit) (slots derived : Array F128) (unit : F128)
    (bits count : ℕ) (s : Circuit.Skipped) :
    (Circuit.skipGates c.bytes c.tagged bits count s).products
      = s.products
        + ((reads c slots derived unit count s.next).filter (·.factors.isSome)).length := by
  induction count generalizing s with
  | zero => rfl
  | succ count ih =>
    rw [Circuit.skipGates, reads, List.filter_cons]
    by_cases hflag : byteAt c.bytes
        (Circuit.afterForm c.bytes c.tagged (s.next + if c.tagged then 12 else 4)) = 1
    · -- The gate has a product: both go on after its two factors, with one product more.
      obtain ⟨hsome, hnext⟩ := read_of_flag slots derived unit hflag
      rw [ite_eq_left hflag, ih, hsome, hnext, ite_eq_left rfl, List.length_cons]
      dsimp only
      omega
    · -- The gate has none: both go on after the byte, with the products that there were.
      obtain ⟨hsome, hnext⟩ := read_of_not_flag slots derived unit hflag
      rw [ite_eq_right hflag, ih, hsome, hnext, ite_eq_right Bool.false_ne_true]

/-- The gates of a pass over the circuit that have a product are as many as `Circuit.skipGates`
counts from the first gate, whatever the values of the bits. The number `bits` is any:
`skipGates` takes it only to check the outputs of the gates. -/
theorem products_readGates (c : Circuit) (slots : Array F128) (unit : F128) (bits : ℕ) :
    ((readGates c slots unit).filter (·.factors.isSome)).length
      = (Circuit.skipGates c.bytes c.tagged bits c.gates
        { next := c.gatesAt, products := 0, valid := true }).products := by
  rw [readGates, products_skipGates c slots (derived c slots unit) unit]
  exact (Nat.zero_add _).symm

/-! ## What `readPlacement` checks -/

/-- If `Circuit.addressesBelow` holds of `count` addresses from `position`, then each of them is
below `stop`: address `slot` is the four bytes at `position + 4 * slot`. -/
theorem lt_of_addressesBelow {bytes : ByteArray} {stop count position : ℕ}
    (h : Circuit.addressesBelow bytes stop count position = true) :
    ∀ slot < count, wordAt bytes (position + 4 * slot) % 4294967296 < stop := by
  induction count generalizing position with
  | zero => exact fun slot hslot => absurd hslot (Nat.not_lt_zero slot)
  | succ count ih =>
    rw [Circuit.addressesBelow, Bool.and_eq_true, decide_eq_true_eq] at h
    intro slot hslot
    cases slot with
    | zero => exact h.1
    | succ slot =>
      -- Address `slot + 1` from `position` is address `slot` from `position + 4`.
      have hrest := ih h.2 slot (by omega)
      rw [show position + 4 * (slot + 1) = position + 4 + 4 * slot by omega]
      exact hrest

/-- What `Circuit.readPlacement` checks of a placement that it returns, for a circuit of `bits`
bits. The address of each bit is below the placement's end. Each binding is of bits of the
circuit, and a binding to a cell is to bits below the end: as many as the binding has, or as the
cell has if it is narrower. -/
theorem of_readPlacement {bytes : ByteArray} {bits position last : ℕ} {placement : Placement}
    (h : Circuit.readPlacement bytes bits position = some (some placement, last)) :
    Circuit.addressesBelow bytes placement.stop bits placement.addressesAt = true
      ∧ ∀ binding ∈ placement.bindings, binding.start + binding.width ≤ bits
        ∧ ∀ bit width, binding.bits = .cell bit width →
          bit + min binding.width width ≤ placement.stop := by
  unfold Circuit.readPlacement at h
  split at h
  · dsimp only at h
    split at h
    · rename_i hchecks
      obtain ⟨bindings, -, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · rename_i hall
        rw [Option.some.injEq, Prod.mk.injEq, Option.some.injEq] at h
        rw [← h.1]
        refine ⟨hchecks.2.2, fun binding hbinding => ?_⟩
        -- What was checked of every binding that was found is checked of this one.
        have hbound := Array.all_eq_true_iff_forall_mem.mp hall binding hbinding
        rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbound
        refine ⟨hbound.1.1, fun bit width hcell => ?_⟩
        have hstop := hbound.2
        rw [hcell, decide_eq_true_eq] at hstop
        exact hstop
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · -- Bytes that do not go on with a placement give no placement.
    rw [Option.some.injEq, Prod.mk.injEq] at h
    exact absurd h.1 (by simp)

/-! ## What `read?` leaves -/

/-- What `Circuit.read?` leaves in a circuit that it returns: the circuit's count of products is
what `Circuit.skipGates` counts over its gates, and its placement is what
`Circuit.readPlacement` returns at some position of its bytes. -/
theorem of_read? {binary : Relation.BinarySection} {c : Circuit}
    (h : Circuit.read? binary = some c) :
    c.products = (Circuit.skipGates c.bytes c.tagged c.bits c.gates
        { next := c.gatesAt, products := 0, valid := true }).products
      ∧ ∃ position last,
        Circuit.readPlacement c.bytes c.bits position = some (c.placement, last) := by
  unfold Circuit.read? at h
  -- Each test of `read?` is taken by what it gives, and not by cases: a split by cases would
  -- also split the numbers that depend on the tag.
  -- The bytes start with a tag, the word additions end, and `readPlacement` gives a result.
  obtain ⟨-, h⟩ := Option.ite_none_left_eq_some.mp h
  obtain ⟨bindingsAt, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨placement, last⟩, hplacement, h⟩ := Option.bind_eq_some_iff.mp h
  -- The circuit is the one that the last test lets through, with these parts.
  obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
  rw [Option.some.injEq] at h
  rw [← h]
  exact ⟨rfl, _, _, hplacement⟩

/-- Every bit of a circuit that `Circuit.read?` returns is a witness bit before the circuit's
end. -/
theorem address_lt_of_read? {binary : Relation.BinarySection} {c : Circuit}
    (h : Circuit.read? binary = some c) : ∀ slot < c.bits, c.address slot < c.stop := by
  obtain ⟨-, position, last, hplacement⟩ := of_read? h
  intro slot hslot
  unfold Circuit.address Circuit.stop
  cases hplaced : c.placement with
  | none => exact Nat.add_lt_add_left hslot c.start
  | some placement =>
    rw [hplaced] at hplacement
    exact lt_of_addressesBelow (of_readPlacement hplacement).1 slot hslot

/-- A binding of a circuit that `Circuit.read?` returns is of bits of the circuit, and a binding
to a cell is to witness bits before the circuit's end: as many as the binding has, or as the
cell has if it is narrower. A circuit that is not placed apart has no binding. -/
theorem binding_of_read? {binary : Relation.BinarySection} {c : Circuit}
    (h : Circuit.read? binary = some c) :
    ∀ binding ∈ c.bindings, binding.start + binding.width ≤ c.bits
      ∧ ∀ bit width, binding.bits = .cell bit width →
        bit + min binding.width width ≤ c.stop := by
  obtain ⟨-, position, last, hplacement⟩ := of_read? h
  unfold Circuit.bindings Circuit.stop
  cases hplaced : c.placement with
  | none => exact fun binding hbinding => absurd hbinding (Array.not_mem_empty binding)
  | some placement =>
    rw [hplaced] at hplacement
    exact (of_readPlacement hplacement).2

/-- A bound bit of a circuit that `Circuit.read?` returns is a bit of the circuit, and the bit of
a cell that it is bound to is a witness bit before the circuit's end. -/
theorem boundBit_of_read? {binary : Relation.BinarySection} {c : Circuit}
    (h : Circuit.read? binary = some c) :
    ∀ bound ∈ boundList c, bound.slot < c.bits
      ∧ ∀ cell width, bound.bits = .cell cell width → bound.offset < width →
        cell + bound.offset < c.stop := by
  intro bound hbound
  -- The bound bit is the bit `offset` of a binding of the circuit.
  obtain ⟨binding, hbinding, hbound⟩ := List.mem_flatMap.mp hbound
  obtain ⟨offset, hoffset, rfl⟩ := List.mem_map.mp hbound
  rw [List.mem_range] at hoffset
  obtain ⟨hslot, hcell⟩ := binding_of_read? h binding (Array.mem_toList_iff.mp hbinding)
  refine ⟨?_, fun cell width hbits hwidth => ?_⟩
  · show binding.start + offset < c.bits
    omega
  · -- The bit is within the binding and within the cell, so within the narrower of the two.
    have hstop := hcell cell width hbits
    have hwidth : offset < width := hwidth
    show cell + offset < c.stop
    omega

/-! ## The circuit is well formed -/

/-- **A circuit that `Circuit.read?` returns is well formed.** -/
theorem wellFormed_of_read? {binary : Relation.BinarySection} {c : Circuit}
    (h : Circuit.read? binary = some c) : WellFormed c where
  products slots unit := (products_readGates c slots unit c.bits).trans (of_read? h).1.symm
  address_lt := address_lt_of_read? h
  slot_lt bound hbound := (boundBit_of_read? h bound hbound).1
  cell_lt bound hbound := (boundBit_of_read? h bound hbound).2

end PQZcash.Hinoki.RingSwitch.Gates
