module

public import PQZcash.Hinoki.RingSwitch.Claim
public import PQZcash.Hinoki.Soundness.BinaryGates.Circuit

@[expose] public section

/-!
# What `Circuit.read?` gives of the shapes that halo2 cannot build

`Circuit.read?` finds the parts of a binary circuit in its bytes
(`PQZcash/Hinoki/RingSwitch/Circuit.lean`), and the sixth stage of the verifier takes the
circuit of a key from it (`Key.ringSwitchSetup?`). It refuses two shapes that halo2 cannot
build, and at which halo2's verifier stops where the Lean one would go on: a binding wider than
255 bits, and a first witness bit and a number of bits that add up to `2 ^ 64` or more. This
file proves that a circuit that `read?` returns has neither, and so neither has the circuit
that the stage takes from a key.

## What is proved, and what is not

Proved: no binding of a circuit that `read?` returns is wider than 255 bits
(`width_le_of_read?`), and its first witness bit and its number of bits add up to less than
`2 ^ 64` (`start_add_bits_lt_of_read?`). The circuit that the sixth stage takes from a key is
one that `read?` returned (`read?_of_ringSwitchSetup?`), so both hold of it
(`width_le_of_ringSwitchSetup?`, `start_add_bits_lt_of_ringSwitchSetup?`).

Not proved: that halo2 builds no such circuit. The docstrings of `Circuit.readPlacement` and
`Circuit.read?` give the lines of the Rust.
-/

namespace PQZcash.Hinoki.RingSwitch.Gates

/-! ## The width of a binding -/

/-- No binding of a placement that `Circuit.readPlacement` returns is wider than 255 bits. -/
theorem width_le_of_readPlacement {bytes : ByteArray} {bits position last : ℕ}
    {placement : Placement}
    (h : Circuit.readPlacement bytes bits position = some (some placement, last)) :
    ∀ binding ∈ placement.bindings, binding.width ≤ 255 := by
  unfold Circuit.readPlacement at h
  split at h
  · dsimp only at h
    split at h
    · obtain ⟨bindings, -, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · rename_i hall
        rw [Option.some.injEq, Prod.mk.injEq, Option.some.injEq] at h
        rw [← h.1]
        intro binding hbinding
        -- What was checked of every binding that was found is checked of this one.
        have hbound := Array.all_eq_true_iff_forall_mem.mp hall binding hbinding
        rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hbound
        exact hbound.1.2
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · -- Bytes that do not go on with a placement give no placement.
    rw [Option.some.injEq, Prod.mk.injEq] at h
    exact absurd h.1 (by simp)

/-- **No binding of a circuit that `Circuit.read?` returns is wider than 255 bits.** So
`boundConstant`, which takes a bit of a constant past its 256 for zero, reads no such bit, as
halo2's verifier reads none. A circuit that is not placed apart has no binding. -/
theorem width_le_of_read? {binary : Relation.BinarySection} {c : Circuit}
    (h : Circuit.read? binary = some c) : ∀ binding ∈ c.bindings, binding.width ≤ 255 := by
  obtain ⟨-, position, last, hplacement⟩ := of_read? h
  unfold Circuit.bindings
  cases hplaced : c.placement with
  | none => exact fun binding hbinding => absurd hbinding (Array.not_mem_empty binding)
  | some placement =>
    rw [hplaced] at hplacement
    exact width_le_of_readPlacement hplacement

/-! ## The end of the circuit's bits -/

/-- **The first witness bit and the number of bits of a circuit that `Circuit.read?` returns
add up to less than `2 ^ 64`.** halo2's verifier refuses every proof for a circuit where they
do not, placed apart or not. -/
theorem start_add_bits_lt_of_read? {binary : Relation.BinarySection} {c : Circuit}
    (h : Circuit.read? binary = some c) : c.start + c.bits < 2 ^ 64 := by
  unfold Circuit.read? at h
  -- The tests of `read?` are taken as in `of_read?`: the last one lets the circuit through.
  obtain ⟨-, h⟩ := Option.ite_none_left_eq_some.mp h
  obtain ⟨bindingsAt, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨placement, last⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨htest, h⟩ := Option.ite_none_right_eq_some.mp h
  rw [Option.some.injEq] at h
  rw [← h]
  exact htest.2.2.2.2.2.2

/-! ## The circuit of a key -/

/-- The binary circuit that the sixth stage takes from a key is one that `Circuit.read?`
returned, for the binary section of the key's compiled circuit. -/
theorem read?_of_ringSwitchSetup? {key : Key} {setup : Setup} {c : Circuit}
    (hsetup : key.ringSwitchSetup? = some setup) (hcircuit : setup.circuit = some c) :
    ∃ binary, key.relation.binary = some binary ∧ Circuit.read? binary = some c := by
  unfold Key.ringSwitchSetup? at hsetup
  obtain ⟨layout, -, hsetup⟩ := Option.bind_eq_some_iff.mp hsetup
  split at hsetup
  · -- A key without a binary circuit gives the stage none.
    rw [Option.some.injEq] at hsetup
    rw [← hsetup] at hcircuit
    exact absurd hcircuit (by simp)
  · rename_i binary hbinary
    obtain ⟨found, hread, hsetup⟩ := Option.map_eq_some_iff.mp hsetup
    rw [← hsetup, Option.some.injEq] at hcircuit
    rw [← hcircuit]
    exact ⟨binary, hbinary, hread⟩

/-- No binding of the binary circuit that the sixth stage takes from a key is wider than 255
bits. -/
theorem width_le_of_ringSwitchSetup? {key : Key} {setup : Setup} {c : Circuit}
    (hsetup : key.ringSwitchSetup? = some setup) (hcircuit : setup.circuit = some c) :
    ∀ binding ∈ c.bindings, binding.width ≤ 255 := by
  obtain ⟨binary, -, hread⟩ := read?_of_ringSwitchSetup? hsetup hcircuit
  exact width_le_of_read? hread

/-- The first witness bit and the number of bits of the binary circuit that the sixth stage
takes from a key add up to less than `2 ^ 64`. -/
theorem start_add_bits_lt_of_ringSwitchSetup? {key : Key} {setup : Setup} {c : Circuit}
    (hsetup : key.ringSwitchSetup? = some setup) (hcircuit : setup.circuit = some c) :
    c.start + c.bits < 2 ^ 64 := by
  obtain ⟨binary, -, hread⟩ := read?_of_ringSwitchSetup? hsetup hcircuit
  exact start_add_bits_lt_of_read? hread

end PQZcash.Hinoki.RingSwitch.Gates
