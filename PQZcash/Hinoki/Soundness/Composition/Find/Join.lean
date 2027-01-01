module

public import PQZcash.Hinoki.Soundness.Composition.Find.Search

@[expose] public section

/-!
# Finders joined, with the place of what they find

The classes and the events of the soundness theorems come in lists (`classesOf`, `pairsOf`),
which are specifications and are not computed. A finder for the whole is joined from the finders
of the parts by combinators over the properties alone, so that no list, `Way` or specification
is data in what is computed; the place of what is found is counted by the combinators.

* `Placed Bad`: a finder of `Bad` whose property is made of `parts` parts, with the place of the
  part that a witness is of (`place w < parts`).
* `Placed.one`: a finder of one part. `Placed.empty`: of a property that no log has, in no part.
* `Placed.or`: of `A log ∨ B log`, the parts of `A` first, then those of `B`.
* `Placed.ofIff`: of a property that the same logs have.
* `exists_mem_append_bad`, `exists_mem_cons_event`, `exists_mem_append_event`: the lists of
  classes and of events, as `∨`, for `Placed.ofIff`.

So a finder of `∃ w ∈ ws₁ ++ ws₂, w.Bad log` is `(F.or G).ofIff (exists_mem_append_bad ws₁ ws₂)`:
the lists stand only in the lemmas, which are proofs.
-/

namespace PQZcash.Hinoki.Composition

/-- **A finder with the place of what it finds**: a finder of a property made of `parts` parts,
and for each witness the place of its part. -/
structure Placed (Bad : blake3.Log → Prop) where
  /-- The finder. -/
  finder : Finder Bad
  /-- The number of parts. -/
  parts : ℕ
  /-- The place of the part that a witness is of. -/
  place : ∀ {log}, finder.Witness log → ℕ
  /-- The place is one of the parts. -/
  place_lt : ∀ {log} (w : finder.Witness log), place w < parts

namespace Placed

/-- **A finder of one part**: every witness is of the part `0`. -/
def one {Bad : blake3.Log → Prop} (F : Finder Bad) : Placed Bad where
  finder := F
  parts := 1
  place _ := 0
  place_lt _ := Nat.zero_lt_one

/-- **A finder of a property that no log has**, in no part. -/
def empty {Bad : blake3.Log → Prop} (h : ∀ log, ¬Bad log) : Placed Bad where
  finder :=
    { Witness := fun _ => Empty
      find := fun _ => none
      sound := fun w => w.elim
      complete := fun hbad => absurd hbad (h _) }
  parts := 0
  place w := w.elim
  place_lt w := w.elim

/-- **A finder of `A log ∨ B log`**: that of `A` first, then that of `B`, with the parts of `A`
first and those of `B` after them. -/
def or {A B : blake3.Log → Prop} (F : Placed A) (G : Placed B) :
    Placed fun log => A log ∨ B log where
  finder :=
    { Witness := fun log => F.finder.Witness log ⊕ G.finder.Witness log
      find := fun log =>
        match F.finder.find log with
        | some w => some (.inl w)
        | none => (G.finder.find log).map .inr
      sound := fun w => match w with
        | .inl w => .inl (F.finder.sound w)
        | .inr w => .inr (G.finder.sound w)
      complete := fun {log} hbad => by
        cases hF : F.finder.find log with
        | some w => rfl
        | none =>
          rw [Option.isSome_map]
          rcases hbad with ha | hb
          · have h := F.finder.complete ha
            rw [hF] at h
            cases h
          · exact G.finder.complete hb }
  parts := F.parts + G.parts
  place w := Sum.elim (fun w => F.place w) (fun w => F.parts + G.place w) w
  place_lt w := by
    cases w with
    | inl w => exact Nat.lt_add_right _ (F.place_lt w)
    | inr w => exact Nat.add_lt_add_left (G.place_lt w) _

/-- **A finder of a property that the same logs have**, with the same parts. -/
def ofIff {Bad Bad' : blake3.Log → Prop} (F : Placed Bad) (h : ∀ log, Bad' log ↔ Bad log) :
    Placed Bad' where
  finder := F.finder.ofIff h
  parts := F.parts
  place := F.place
  place_lt := F.place_lt

/-- The scan of a placed finder finds a witness exactly when the property holds. -/
theorem isSome_find_iff {Bad : blake3.Log → Prop} (F : Placed Bad) (log : blake3.Log) :
    (F.finder.find log).isSome ↔ Bad log :=
  F.finder.isSome_find_iff log

end Placed

/-! ## The lists, as `∨` -/

/-- A class of two lists one after the other is a class of the first or of the second. -/
theorem exists_mem_append_bad (ws₁ ws₂ : List Way) (log : blake3.Log) :
    (∃ w ∈ ws₁ ++ ws₂, w.Bad log) ↔ (∃ w ∈ ws₁, w.Bad log) ∨ ∃ w ∈ ws₂, w.Bad log := by
  simp only [List.mem_append, or_and_right, exists_or]

/-- An event of a list whose head is `B₀` is `B₀` or an event of the tail. -/
theorem exists_mem_cons_event (B₀ : blake3.Log → Prop) (Bs : List (blake3.Log → Prop))
    (log : blake3.Log) : (∃ B ∈ B₀ :: Bs, B log) ↔ B₀ log ∨ ∃ B ∈ Bs, B log := by
  simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

/-- An event of two lists one after the other is an event of the first or of the second. -/
theorem exists_mem_append_event (Bs₁ Bs₂ : List (blake3.Log → Prop)) (log : blake3.Log) :
    (∃ B ∈ Bs₁ ++ Bs₂, B log) ↔ (∃ B ∈ Bs₁, B log) ∨ ∃ B ∈ Bs₂, B log := by
  simp only [List.mem_append, or_and_right, exists_or]

/-- No event of the empty list. -/
theorem not_exists_mem_nil_event (log : blake3.Log) :
    ¬∃ B ∈ ([] : List (blake3.Log → Prop)), B log := by
  simp

end PQZcash.Hinoki.Composition
