module

@[expose] public section

/-!
# A test of a set that is given through the datum at a state

The sets of some classes are stated with a datum that a state has: there is a datum at the
state, and the answer is in the set of that datum. With a function that gives the datum at a
state, and a test of the set of a datum, the test of such a set is one step: `datumTest`.
-/

namespace PQZcash.Hinoki.Composition

/-- **The test through a datum**: with a datum, the test of it; with none, false. -/
def datumTest {δ : Type} (datum : Option δ) (test : δ → Bool) : Bool :=
  match datum with
  | some d => test d
  | none => false

/-- **The test through a datum decides "there is a datum with the property"**, if the datum
that is given is exactly the one that there is, and the test decides the property of a
datum. -/
theorem datumTest_iff {δ : Type} {datum : Option δ} {At P : δ → Prop} {test : δ → Bool}
    (hdatum : ∀ d, datum = some d ↔ At d) (htest : ∀ d, test d = true ↔ P d) :
    datumTest datum test = true ↔ ∃ d, At d ∧ P d := by
  cases datum with
  | none =>
    refine ⟨fun hfalse => absurd hfalse Bool.false_ne_true, ?_⟩
    rintro ⟨d, hd, -⟩
    exact absurd ((hdatum d).mpr hd) (Option.some_ne_none d).symm
  | some d =>
    constructor
    · intro hc
      exact ⟨d, (hdatum d).mp rfl, (htest d).mp hc⟩
    · rintro ⟨d', hd', hc⟩
      rw [Option.some.inj ((hdatum d').mpr hd')]
      exact (htest d').mpr hc

end PQZcash.Hinoki.Composition
