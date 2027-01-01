module

public import PQZcash.Hinoki.Soundness.Composition.Find.Join
public import PQZcash.Hinoki.Soundness.Composition.Find.Events

@[expose] public section

/-!
# The finder of the eight events of two answers

`pairEvents` (`Composition/Verifier/Pairs.lean`) has eight events: three collisions and five
guesses. Each has its finder, by name (`Composition/Verifier/BreakData.lean`,
`Composition/Find/Events.lean`); this file joins them, in the order of the list
(`pairsFinder`).
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Oracle PQZcash.Oracle.OracleSpec

/-- **The finder of the eight events of two answers**, in the order of `pairEvents`: the place
of a witness is that of its event in the list. -/
def pairsFinder : Placed fun log => ∃ B ∈ pairEvents, B log :=
  ((Placed.one transcriptHalfFinder).or ((Placed.one workGuessFinder).or
    ((Placed.one saltedLeafFinder).or ((Placed.one nodeFinder).or
      ((Placed.one rootGuessFinder).or ((Placed.one leftGuessFinder).or
        ((Placed.one rightGuessFinder).or ((Placed.one seedGuessFinder).or
          (Placed.empty not_exists_mem_nil_event))))))))).ofIff fun log => by
    simp only [pairEvents, exists_mem_cons_event]
    rfl

end PQZcash.Hinoki.Composition
