module

public import PQZcash.Hinoki.Soundness.Composition.Find.Join

@[expose] public section

/-!
# Finders joined over a computed list of names

Some stages have classes in a number that the key gives: the fifth stage has a class for each
round of each layer of its product tree. Their classes are named by data, a type `ι` of names
and a list `names : List ι` that is computed, with the class of each name only in a property.
This file joins the finders of the names in the order of the list.

* `Placed.ofNames F names`: a finder of `∃ c ∈ names, Bad c log`, from a finder `F c` of each
  `Bad c`. Its parts are the names of the list, and the place of a witness is the place in the
  list of a name whose property the log has.
* `exists_mem_map_bad`: the classes of a list of names are the classes of the names, so the
  finder is moved to `∃ w ∈ names.map way, w.Bad log` by `Placed.ofIff`, with the classes only in
  that proof.
-/

namespace PQZcash.Hinoki.Composition

namespace Placed

/-- **A finder of `∃ c ∈ names, Bad c log`**, from a finder of each name's property: the finder
of the first name, then those of the rest, in the order of the list. -/
def ofNames {ι : Type} {Bad : ι → blake3.Log → Prop} (F : (c : ι) → Finder (Bad c)) :
    (names : List ι) → Placed fun log => ∃ c ∈ names, Bad c log
  | [] => Placed.empty fun log => by simp
  | c :: cs => ((Placed.one (F c)).or (ofNames F cs)).ofIff fun log => by
      simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

end Placed

/-- **The classes of a list of names are the classes of the names.** -/
theorem exists_mem_map_bad {ι : Type} (way : ι → Way) (names : List ι) (log : blake3.Log) :
    (∃ w ∈ names.map way, w.Bad log) ↔ ∃ c ∈ names, (way c).Bad log := by
  simp only [List.mem_map, exists_exists_and_eq_and]

end PQZcash.Hinoki.Composition
