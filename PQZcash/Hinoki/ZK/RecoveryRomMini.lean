module

public import PQZcash.Hinoki.ZK.RecoveryRom
public import PQZcash.Hinoki.ZK.RecoveryRomMiniCheck
public import PQZcash.Hinoki.ZK.RecoveryRomPass
public import PQZcash.Hinoki.ZK.RecoverySource
public import PQZcash.Hinoki.ZK.TablesMini
public import PQZcash.Hinoki.ZK.ColumnSlices

@[expose] public section

/-!
# Blocks and a header for the miniatures

`oneBlock` and `zeroBlock` are two blocks whose first bits differ, and `romHeader` is a header read
from a bit. The instances of the random-oracle endpoints use them for their header readings.
-/

namespace PQZcash.Hinoki.ZK.RecoveryRomMini

open PQZcash.Oracle PQZcash.Fields LinearMap Module Fold Peel Level Disclosures LayoutS
  Schedule Checks Recovery CompactS

/-! ## The decoder -/

section Decoder

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]

/-- The bit that the miniature reads from a challenge: its first byte is not zero. -/
def bit (c : Block) : Bool := c[0] != 0

/-- The challenge with every byte `1`. Its bit is `true`. -/
def oneBlock : Block := Vector.replicate 32 1

/-- The challenge with every byte `0`. Its bit is `false`. -/
def zeroBlock : Block := Vector.replicate 32 0

/-- `oneBlock` reads as the bit `true`. With `bit_zeroBlock` it shows that every header bit of
the miniatures is read from some block, the surjectivity that `RecoveryRomFullPallasMini` and
`RecoveryRomRustPass` need. -/
theorem bit_oneBlock : bit oneBlock = true := by decide

/-- `zeroBlock` reads as the bit `false`; see `bit_oneBlock`. -/
theorem bit_zeroBlock : bit zeroBlock = false := by decide

/-- The header of the miniature: the header coin, a bit. -/
def romHeader (_ : F128) (b : Bool) : Bool := b

end Decoder

end PQZcash.Hinoki.ZK.RecoveryRomMini
