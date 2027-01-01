module

public import PQZcash.Hinoki.Spec.Keygen.PallasRelation
public import Mathlib.Data.List.Basic

@[expose] public section

/-!
# Two readers on one cursor

The executable specification checks a witness with cursor parsers that evaluate as they read
(`FieldRelation.readFields`, `Binary.gates`). `Spec/Keygen/Relation.lean` reads the same bytes
with parsers that store what they read. To relate what the first kind accepts with the record
that the second kind returns, both are run from the same cursor. This file has the rules for
that: when a reader returns a value, what its steps returned, and how a relation between the
states of two loops is carried through their iterations.

* `bind_ok`, `pure_ok`, `failRead_ok`, `available_ok`, `checked_ok`, `exact_ok`: when a reader
  of `FieldRelation.Read` returns.
* `det`: a reader run from one cursor returns one value and one cursor.
* `forIn_pair`: two loops over the same list, run from the same cursor, end at the same cursor
  with related states, if each pair of steps keeps the cursors equal and the relation.
* `forIn_inv`, `forIn_count`: an invariant of one loop, and one that counts its iterations.
* `except_forIn_all`: a loop of `Except` that returns has passed every step.

Nothing here is specific to a section of a key.
-/

namespace PQZcash.Hinoki.ZK.ReadPair

open PQZcash.Hinoki.Spec FieldRelation

variable {α β σ τ ι ε : Type}

/-- A bind returns when its first part returns and the rest returns from there. -/
theorem bind_ok {x : Read α} {f : α → Read β} {c : Cursor} {b : β} {c' : Cursor} :
    (x >>= f) c = .ok b c' ↔ ∃ a c₁, x c = .ok a c₁ ∧ f a c₁ = .ok b c' := by
  show EStateM.bind x f c = _ ↔ _
  unfold EStateM.bind
  cases h : x c with
  | ok a c₁ => simp
  | error e c₁ => simp

/-- `pure` returns its value and leaves the cursor. -/
theorem pure_ok {a b : α} {c c' : Cursor} :
    (pure a : Read α) c = .ok b c' ↔ a = b ∧ c = c' := by
  show EStateM.Result.ok a c = _ ↔ _
  simp

/-- `get` returns the cursor. -/
theorem get_ok {s c c' : Cursor} : (get : Read Cursor) c = .ok s c' ↔ c = s ∧ c = c' := by
  show EStateM.Result.ok c c = _ ↔ _
  simp

/-- `set` replaces the cursor. -/
theorem set_ok {s c c' : Cursor} {u : PUnit} :
    (set s : Read PUnit) c = .ok u c' ↔ s = c' := by
  show EStateM.Result.ok PUnit.unit s = _ ↔ _
  simp

/-- `throw` does not return. -/
theorem throw_ok {msg : String} {c c' : Cursor} {a : α} :
    (throw msg : Read α) c = .ok a c' ↔ False := by
  show EStateM.Result.error msg c = _ ↔ _
  simp

/-- `failRead` does not return. -/
theorem failRead_ok {msg : String} {c c' : Cursor} {a : α} :
    (failRead msg : Read α) c = .ok a c' ↔ False := by
  unfold failRead
  simp only [bind_ok, get_ok, throw_ok, and_false, exists_false]

/-- `available n` returns when `n` bytes are left, and leaves the cursor. -/
theorem available_ok {n : ℕ} {c c' : Cursor} {u : Unit} :
    available n c = .ok u c' ↔ c.pos + n ≤ c.bytes.size ∧ c = c' := by
  unfold available
  simp only [bind_ok, get_ok]
  constructor
  · rintro ⟨s, c₁, ⟨rfl, rfl⟩, h⟩
    split at h
    · exact absurd h (by simp only [failRead_ok, not_false_eq_true])
    · exact ⟨by omega, (pure_ok.mp h).2⟩
  · rintro ⟨h, rfl⟩
    refine ⟨c, c, ⟨rfl, rfl⟩, ?_⟩
    split
    · omega
    · exact pure_ok.mpr ⟨rfl, rfl⟩

/-- `checked arr i` returns entry `i` of the array when there is one, and leaves the cursor. -/
theorem checked_ok {arr : Array ℕ} {i : ℕ} {kind : String} {c c' : Cursor} {v : ℕ} :
    checked arr i kind c = .ok v c' ↔ i < arr.size ∧ arr.getD i 0 = v ∧ c = c' := by
  unfold checked
  rw [Array.getD_eq_getD_getElem?]
  by_cases h : i < arr.size
  · rw [Array.getElem?_eq_getElem h]
    simp only [pure_ok, h, true_and, Option.getD_some]
  · rw [Array.getElem?_eq_none (by omega)]
    simp only [failRead_ok, h, false_and]

/-- A reader run from one cursor returns one value and one cursor. -/
theorem det {x : Read α} {c : Cursor} {a a' : α} {c₁ c₂ : Cursor}
    (h : x c = .ok a c₁) (h' : x c = .ok a' c₂) : a = a' ∧ c₁ = c₂ := by
  rw [h] at h'
  exact ⟨(EStateM.Result.ok.inj h').1, (EStateM.Result.ok.inj h').2⟩

/-- `exact` returns the value of a reader that stops at the end of the bytes. -/
theorem exact_ok {name : String} {bytes : ByteArray} {read : Read α} {v : α} :
    exact name bytes read = .ok v ↔
      ∃ c', read ⟨bytes, 0, name⟩ = .ok v c' ∧ c'.pos = bytes.size := by
  unfold exact
  cases h : read ⟨bytes, 0, name⟩ with
  | ok a c₁ =>
    by_cases hp : c₁.pos = bytes.size
    · simp [hp]
    · simp [hp]
  | error e c₁ => simp

/-- A conditional returns when the branch of its condition returns. -/
theorem ite_ok {p : Prop} [Decidable p] {x y : Read α} {c c' : Cursor} {a : α} :
    (if p then x else y) c = .ok a c' ↔ (p ∧ x c = .ok a c') ∨ (¬p ∧ y c = .ok a c') := by
  by_cases h : p
  · simp only [h, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
  · simp only [h, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or]

/-- Rewrites a hypothesis that a reader returns into what its steps returned. Loops, matches
and calls to other readers are left as they are. -/
macro "rd_simp" " at " h:ident : tactic =>
  `(tactic| simp only [bind_ok, pure_ok, get_ok, set_ok, throw_ok, failRead_ok, ite_ok,
    Std.Legacy.Range.forIn_eq_forIn_range', false_and, and_false, exists_false, false_or,
    or_false] at $h:ident)

/-! ## Loops -/

/-- **Two loops on one cursor.** Two loops over the same list start from the same cursor with
states related by `Inv`. If every pair of steps that both return continues, ends at equal
cursors and keeps `Inv`, then two runs that both return end at equal cursors with states
related by `Inv`. -/
theorem forIn_pair (Inv : σ → τ → Cursor → Prop)
    (f : ι → σ → Read (ForInStep σ)) (g : ι → τ → Read (ForInStep τ))
    (step : ∀ i s t c s' t' c₁ c₂, Inv s t c → f i s c = .ok s' c₁ → g i t c = .ok t' c₂ →
      ∃ s'' t'', s' = .yield s'' ∧ t' = .yield t'' ∧ c₁ = c₂ ∧ Inv s'' t'' c₁) :
    ∀ (l : List ι) (s : σ) (t : τ) (c : Cursor) (sf : σ) (tf : τ) (c₁ c₂ : Cursor),
      Inv s t c → forIn l s f c = .ok sf c₁ → forIn l t g c = .ok tf c₂ →
      c₁ = c₂ ∧ Inv sf tf c₁
  | [], s, t, c, sf, tf, c₁, c₂, hI, hf, hg => by
    rw [List.forIn_nil] at hf hg
    obtain ⟨rfl, rfl⟩ := pure_ok.mp hf
    obtain ⟨rfl, rfl⟩ := pure_ok.mp hg
    exact ⟨rfl, hI⟩
  | i :: l, s, t, c, sf, tf, c₁, c₂, hI, hf, hg => by
    rw [List.forIn_cons] at hf hg
    obtain ⟨s', cf, hf1, hf2⟩ := bind_ok.mp hf
    obtain ⟨t', cg, hg1, hg2⟩ := bind_ok.mp hg
    obtain ⟨s'', t'', rfl, rfl, rfl, hI'⟩ := step i s t c s' t' cf cg hI hf1 hg1
    exact forIn_pair Inv f g step l s'' t'' cf sf tf c₁ c₂ hI' hf2 hg2

/-- **An invariant of one loop.** If every step that returns continues and keeps `Inv`, a run
that returns ends in a state with `Inv`. -/
theorem forIn_inv (Inv : σ → Cursor → Prop) (f : ι → σ → Read (ForInStep σ))
    (step : ∀ i s c s' c₁, Inv s c → f i s c = .ok s' c₁ →
      ∃ s'', s' = .yield s'' ∧ Inv s'' c₁) :
    ∀ (l : List ι) (s : σ) (c : Cursor) (sf : σ) (c₁ : Cursor),
      Inv s c → forIn l s f c = .ok sf c₁ → Inv sf c₁
  | [], s, c, sf, c₁, hI, hf => by
    rw [List.forIn_nil] at hf
    obtain ⟨rfl, rfl⟩ := pure_ok.mp hf
    exact hI
  | i :: l, s, c, sf, c₁, hI, hf => by
    rw [List.forIn_cons] at hf
    obtain ⟨s', cf, hf1, hf2⟩ := bind_ok.mp hf
    obtain ⟨s'', rfl, hI'⟩ := step i s c s' cf hI hf1
    exact forIn_inv Inv f step l s'' cf sf c₁ hI' hf2

/-- **An invariant that counts the iterations.** As `forIn_inv`, with the number of steps
taken as an index of the invariant. -/
theorem forIn_count (Inv : ℕ → σ → Cursor → Prop) (f : ι → σ → Read (ForInStep σ))
    (step : ∀ k i s c s' c₁, Inv k s c → f i s c = .ok s' c₁ →
      ∃ s'', s' = .yield s'' ∧ Inv (k + 1) s'' c₁) :
    ∀ (l : List ι) (k : ℕ) (s : σ) (c : Cursor) (sf : σ) (c₁ : Cursor),
      Inv k s c → forIn l s f c = .ok sf c₁ → Inv (k + l.length) sf c₁
  | [], k, s, c, sf, c₁, hI, hf => by
    rw [List.forIn_nil] at hf
    obtain ⟨rfl, rfl⟩ := pure_ok.mp hf
    exact hI
  | i :: l, k, s, c, sf, c₁, hI, hf => by
    rw [List.forIn_cons] at hf
    obtain ⟨s', cf, hf1, hf2⟩ := bind_ok.mp hf
    obtain ⟨s'', rfl, hI'⟩ := step k i s c s' cf hI hf1
    have e : k + (i :: l).length = k + 1 + l.length := by
      rw [List.length_cons]
      omega
    rw [e]
    exact forIn_count Inv f step l (k + 1) s'' cf sf c₁ hI' hf2

/-- A bind of `Except` returns when its first part returns and the rest returns. -/
theorem except_bind_ok {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind]
  | ok a => simp [bind, Except.bind]

/-- The range `[:n]` has `n` indices. -/
theorem range_size (n : ℕ) : [:n].size = n := by
  simp [Std.Legacy.Range.size]

/-- A loop of `Except` without a state that returns has passed every step: if a step that
returns continues and shows `P i`, then `P` holds on the whole list. -/
theorem except_forIn_all (P : ι → Prop) (f : ι → PUnit → Except ε (ForInStep PUnit))
    (step : ∀ i r r', f i r = .ok r' → P i ∧ ∃ u, r' = .yield u) :
    ∀ (l : List ι) (r r' : PUnit), forIn l r f = .ok r' → ∀ i ∈ l, P i
  | [], _, _, _ => fun i hi => absurd hi List.not_mem_nil
  | a :: l, r, r', h => by
    rw [List.forIn_cons] at h
    cases hfa : f a r with
    | error e => rw [hfa] at h; exact absurd h (by simp [bind, Except.bind])
    | ok s =>
      obtain ⟨hP, u, rfl⟩ := step a r s hfa
      rw [hfa] at h
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hP
      · exact except_forIn_all P f step l u r' h i hi

end PQZcash.Hinoki.ZK.ReadPair
