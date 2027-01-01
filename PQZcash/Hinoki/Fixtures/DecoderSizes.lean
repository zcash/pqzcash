module

public import PQZcash.Hinoki.Common.Decode.Backend
public import PQZcash.Hinoki.Common.KeySwitch

@[expose] public section

/-!
# First-level decoder sizes for the S1 schedules

Check the size of the dense interpolation system for one lane without
building the matrix. The definitions of rows and columns are linked to
the actual constraint and monomial arrays by `rows_eq` and `cols_eq`.
The last entry bounds visits to the residual search tree by `visits_le`.
-/

namespace PQZcash.Hinoki.Common.Decode
open Beep Beep.Analysis

private def dimensions (sch : Schedule) : ℕ × ℕ × ℕ × ℕ :=
  let s := setting sch.policy .first
  (m s, rows s, cols s, visitBound s)

example : PaymentSize.two.schedule?.map dimensions =
    some (820, 88240291840, 88253885850, 26892708) := by decide +kernel

example : PaymentSize.five.schedule?.map dimensions =
    some (911, 217797623808, 217827776166, 59743356) := by decide +kernel

example : SwitchPart.authorization.schedule?.map dimensions =
    some (257, 271589376, 271859244, 528903) := by decide +kernel

example : SwitchPart.validity.schedule?.map dimensions =
    some (911, 217797623808, 217827776166, 59743356) := by decide +kernel

example : SwitchPart.orchard.schedule?.map dimensions =
    some (911, 217797623808, 217827776166, 59743356) := by decide +kernel

end PQZcash.Hinoki.Common.Decode
