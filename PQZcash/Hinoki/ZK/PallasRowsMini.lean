module

public import Mathlib.Data.ZMod.Basic
public import PQZcash.Hinoki.ZK.PallasBridge
public import PQZcash.Hinoki.ZK.RecoveryBridge

@[expose] public section

/-!
# The Pallas side of a miniature

The field is `ZMod 7`. This file has the gate and the limbs of the instance of the Pallas side that
`PallasRunMini.lean` uses. The witness has two slots of three bits. The gate `gateData` has tables
of two entries.
-/

namespace PQZcash.Hinoki.ZK.Recovery.PallasMini

open PQZcash.Fields Schedule Checks Finset

/-- `7` is prime, so `ZMod 7` is a field. Registered as a local instance below. -/
theorem fact_prime : Fact (Nat.Prime 7) := ⟨by decide⟩

attribute [local instance] fact_prime

/-- The field of the instance. -/
abbrev F : Type := ZMod 7

/-! ## The relation and the witness -/

/-- The gate of the instance. Its five factors have two entries each, and each entry is one
slot or the sum of the two. -/
def gateData : Gate F where
  words := fun s => if s < 2 then 1 else 0
  constant := 6
  coef := fun _ j i s =>
    match j, i, s with
    | 0, 0, 0 => 1
    | 0, 1, 1 => 1
    | 1, 0, 1 => 1
    | 1, 1, 0 => 1
    | 2, 0, 0 => 1
    | 2, 0, 1 => 1
    | 2, 1, 0 => 1
    | 3, 0, 1 => 1
    | 3, 1, 1 => 1
    | 4, 0, 0 => 1
    | 4, 1, 0 => 1
    | 4, 1, 1 => 1
    | _, _, _ => 0

/-- The limbs of the two slots: three bits each, at the addresses 0 and 3. -/
def limbs : List Limb := [⟨0, 0, 3, 0⟩, ⟨1, 3, 3, 0⟩]

/-- The canonical representatives of `ZMod 7`. -/
def canon : Canon F 7 where
  val := ZMod.val
  val_lt := ZMod.val_lt
  cast_val := ZMod.natCast_zmod_val
  unique := fun a x h => by
    subst h
    exact (ZMod.val_natCast 7 a).symm

end PQZcash.Hinoki.ZK.Recovery.PallasMini
