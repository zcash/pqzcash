module

public import PQZcash.Hinoki.ZK.ReadPair
public import PQZcash.Hinoki.Spec.Keygen.Relation

@[expose] public section

/-!
# The section name of a cursor

A cursor of `FieldRelation.Read` carries the name of its section, for the messages of a
failed read. The specification reads one section under different names: the field section is
`"fields"` for `Spec.parse` and for the field check, and `"Pallas gate tables"` for the tables
of the prover (`PallasRun.readGates` in `Spec.pallasProjection`). The rules of `ReadPair.lean`
compare two readers from one cursor, name included. This file moves a run of a storing reader
to another name.

* `Named x`: when the reader `x` returns from a cursor, it returns the same value from the
  cursor with any other name, and ends at the same position. It is closed under `bind`,
  conditionals and loops, and holds for the primitive readers.
* `named_readFields`, `named_readOptional`: the storing readers of the field section and of
  the optional section (`Relation.readFields`, `Relation.readOptional`).
* `exact_named`: a run of `FieldRelation.exact` that returns under one name returns the same
  value under any other name.

Nothing is claimed of a run that fails: the messages of a failure do contain the name.
-/

namespace PQZcash.Hinoki.ZK.ReadPair

open PQZcash.Hinoki.Spec FieldRelation

variable {α β σ ι : Type}

/-- The cursor `c` with the section name `n`. -/
def rename (n : String) (c : Cursor) : Cursor := ⟨c.bytes, c.pos, n⟩

/-- A reader that returns the same value, and ends at the same position, whatever the section
name of the cursor. It says nothing of a run that fails. -/
def Named (x : Read α) : Prop :=
  ∀ (c : Cursor) (a : α) (c' : Cursor) (n : String),
    x c = .ok a c' → x (rename n c) = .ok a (rename n c')

/-- `pure` does not read the name. -/
theorem Named.pure (a : α) : Named (pure a : Read α) := by
  intro c b c' n h
  obtain ⟨rfl, rfl⟩ := pure_ok.mp h
  exact pure_ok.mpr ⟨rfl, rfl⟩

/-- A bind of readers that do not read the name. -/
theorem Named.bind {x : Read α} {f : α → Read β} (hx : Named x) (hf : ∀ a, Named (f a)) :
    Named (x >>= f) := by
  intro c b c' n h
  obtain ⟨a, c₁, h₁, h₂⟩ := bind_ok.mp h
  exact bind_ok.mpr ⟨a, rename n c₁, hx c a c₁ n h₁, hf a c₁ b c' n h₂⟩

/-- `failRead` returns under no name. -/
theorem Named.failRead (msg : String) : Named (failRead msg : Read α) := by
  intro c a c' n h
  exact (failRead_ok.mp h).elim

/-- A conditional of readers that do not read the name. -/
theorem Named.ite {p : Prop} [Decidable p] {x y : Read α} (hx : Named x) (hy : Named y) :
    Named (if p then x else y) := by
  split
  · exact hx
  · exact hy

/-- `available` does not read the name. -/
theorem Named.available (k : ℕ) : Named (available k) := by
  intro c u c' n h
  obtain ⟨hle, rfl⟩ := available_ok.mp h
  exact available_ok.mpr ⟨hle, rfl⟩

/-- When `readN` returns: the bytes are there, the value is their integer and the position
has moved past them. -/
theorem readN_ok {k : ℕ} {c c' : Cursor} {v : ℕ} :
    readN k c = .ok v c' ↔
      c.pos + k ≤ c.bytes.size ∧ v = le c.bytes c.pos k ∧ c' = { c with pos := c.pos + k } := by
  unfold readN
  simp only [bind_ok, available_ok, get_ok, set_ok, pure_ok]
  constructor
  · rintro ⟨_, _, ⟨hle, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, rfl, rfl, rfl⟩
    exact ⟨hle, rfl, rfl⟩
  · rintro ⟨hle, rfl, rfl⟩
    exact ⟨(), c, ⟨hle, rfl⟩, c, c, ⟨rfl, rfl⟩, PUnit.unit, _, rfl, rfl, rfl⟩

/-- `readN` does not read the name. -/
theorem Named.readN (k : ℕ) : Named (readN k) := by
  intro c v c' n h
  obtain ⟨hle, rfl, rfl⟩ := readN_ok.mp h
  exact readN_ok.mpr ⟨hle, rfl, rfl⟩

/-- `field` does not read the name. -/
theorem Named.field : Named field := by
  unfold FieldRelation.field
  refine Named.bind (Named.readN 32) fun x => ?_
  refine Named.ite ?_ (Named.pure _)
  exact Named.bind (Named.failRead _) fun _ => Named.pure _

/-- When `takeLabel` returns: the flag says whether the bytes at the position are the label,
and the position has moved past the label when they are. -/
theorem takeLabel_ok {name : String} {c c' : Cursor} {b : Bool} :
    takeLabel name c = .ok b c' ↔
      b = (c.bytes.extract c.pos (c.pos + name.toUTF8.size) == name.toUTF8) ∧
        c' = if b then { c with pos := c.pos + name.toUTF8.size } else c := by
  unfold takeLabel
  simp only [bind_ok, get_ok]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩
    split at h
    · rename_i hb
      simp only [bind_ok, set_ok, pure_ok] at h
      obtain ⟨_, _, rfl, rfl, rfl⟩ := h
      exact ⟨hb.symm, rfl⟩
    · rename_i hb
      obtain ⟨rfl, rfl⟩ := pure_ok.mp h
      exact ⟨((Bool.not_eq_true _).mp hb).symm, rfl⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨c, c, ⟨rfl, rfl⟩, ?_⟩
    split
    · rename_i hb
      rw [hb]
      exact bind_ok.mpr ⟨PUnit.unit, _, set_ok.mpr rfl, pure_ok.mpr ⟨rfl, rfl⟩⟩
    · rename_i hb
      rw [(Bool.not_eq_true _).mp hb]
      exact pure_ok.mpr ⟨rfl, rfl⟩

/-- `takeLabel` does not read the name. -/
theorem Named.takeLabel (name : String) : Named (takeLabel name) := by
  intro c b c' n h
  obtain ⟨rfl, rfl⟩ := takeLabel_ok.mp h
  refine takeLabel_ok.mpr ⟨rfl, ?_⟩
  show rename n _ = _
  split <;> rfl

/-- `label` does not read the name. -/
theorem Named.label (name : String) : Named (label name) := by
  unfold FieldRelation.label
  refine Named.bind (Named.takeLabel name) fun b => ?_
  exact Named.ite (Named.pure _) (Named.failRead _)

/-- A loop over a list whose steps do not read the name. -/
theorem Named.forIn_list {f : ι → σ → Read (ForInStep σ)} (hf : ∀ i s, Named (f i s)) :
    ∀ (l : List ι) (s : σ), Named (forIn l s f)
  | [], s => by
    rw [List.forIn_nil]
    exact Named.pure s
  | i :: l, s => by
    rw [List.forIn_cons]
    refine Named.bind (hf i s) fun r => ?_
    cases r with
    | done s' => exact Named.pure s'
    | yield s' => exact Named.forIn_list hf l s'

/-- A loop over a range whose steps do not read the name. -/
theorem Named.forIn_range {f : ℕ → σ → Read (ForInStep σ)} (hf : ∀ i s, Named (f i s))
    (r : Std.Legacy.Range) (s : σ) : Named (forIn r s f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact Named.forIn_list hf _ s

/-- Proves `Named` for a reader built from the primitive readers and a reader with the proof
`t`, with `bind`, conditionals and loops over ranges. A `match` is left as a goal. -/
macro "named_with " t:term : tactic =>
  `(tactic| repeat' first
    | with_reducible exact $t
    | with_reducible exact Named.pure _ | with_reducible exact Named.readN _
    | with_reducible exact Named.available _ | with_reducible exact Named.field
    | with_reducible exact Named.takeLabel _ | with_reducible exact Named.label _
    | with_reducible exact Named.failRead _
    | with_reducible refine Named.forIn_range (fun _ _ => ?_) _ _
    | with_reducible refine Named.bind ?_ (fun _ => ?_)
    | with_reducible refine Named.ite ?_ ?_)

/-! ## The storing readers -/

/-- The storing reader of a linear form does not read the name. -/
theorem named_readTerms : Named Relation.readTerms := by
  unfold Relation.readTerms
  named_with Named.field

/-- **The storing reader of the field section does not read the name.** -/
theorem named_readFields : Named Relation.readFields := by
  unfold Relation.readFields
  named_with named_readTerms

/-- The storing reader of a side of a selection row does not read the name. -/
theorem named_readSide (bits : ℕ) : Named (Relation.readSide bits) := by
  unfold Relation.readSide
  named_with Named.field
  split <;> named_with Named.field

/-- **The storing reader of the optional section does not read the name.** -/
theorem named_readOptional : Named Relation.readOptional := by
  unfold Relation.readOptional
  named_with named_readSide _

/-- **A run of `exact` under another name.** If a reader that does not read the name returns
`v` on the bytes under the name `name`, read to their end, then it does so under any other
name. -/
theorem exact_named {x : Read α} (hx : Named x) {name : String} {bytes : ByteArray} {v : α}
    (h : exact name bytes x = .ok v) (name' : String) : exact name' bytes x = .ok v := by
  obtain ⟨c', hc, hpos⟩ := exact_ok.mp h
  exact exact_ok.mpr ⟨rename name' c', hx _ _ _ name' hc, hpos⟩

end PQZcash.Hinoki.ZK.ReadPair
