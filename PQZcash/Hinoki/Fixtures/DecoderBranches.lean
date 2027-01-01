module

public import PQZcash.Hinoki.Common.Decode.Walk
meta import PQZcash.Hinoki.Common.Decode.Walk

@[expose] public section

/-!
# Recursive visits before filtering

Run with `lake env lean --run PQZcash/Hinoki/Fixtures/DecoderBranches.lean`.
A repeated root can split later or lead to a constant equation.
-/

open CompPoly PQZcash.Fields PQZcash.Hinoki.Common.Decode.RR

def main : IO Unit := do
  let x : Bi := CBivariate.monomialXY 1 0 1
  let y : Bi := CBivariate.Y
  let visit := fun Q => walk (fun _ _ => 1) 3 Q 0 default
  -- The two roots agree on the constant and linear coefficients.
  let (ps, seen) := visit ((y - x) * (y - (x + x ^ 2)))
  let a : Prefix := CPolynomial.X
  unless seen == 5 && ps.length == 2 && ps.contains a && ps.contains (a + a ^ 2) do
    throw (IO.userError "expected two roots sharing their first two coefficients")
  -- Y² + X becomes 1 + X Y² after choosing zero and stripping X.
  let (dead, cost) := visit (y ^ 2 + x)
  unless cost == 2 && dead.isEmpty do
    throw (IO.userError "expected one dead branch")
  IO.println "Repeated root split after two steps. Counted the dead branch."
