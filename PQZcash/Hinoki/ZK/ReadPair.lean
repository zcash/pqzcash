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
* `forIn_pair_range`: two loops over a range, with the index in the relation.
* `forIn_pair_list`: two loops over a list, with the rest of the list in the relation.
* `modify_ok`: when a change of the cursor returns.
* `forIn_all`: a loop of checks without a state.
* `Run`, `run_snoc`, `forIn_run`: a sequence of runs of one reader, and a loop compared with
  it. This is for two loops of different shapes over the same bytes.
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

/-- **Two loops, with the rest of the list in the relation.** As `forIn_pair`, with a relation
that may depend on the entries still to come: it holds for the whole list before the loops
and for the empty list after them. -/
theorem forIn_pair_list (Inv : List ι → σ → τ → Cursor → Prop)
    (f : ι → σ → Read (ForInStep σ)) (g : ι → τ → Read (ForInStep τ))
    (step : ∀ i rest s t c s' t' c₁ c₂, Inv (i :: rest) s t c → f i s c = .ok s' c₁ →
      g i t c = .ok t' c₂ →
      ∃ s'' t'', s' = .yield s'' ∧ t' = .yield t'' ∧ c₁ = c₂ ∧ Inv rest s'' t'' c₁) :
    ∀ (l : List ι) (s : σ) (t : τ) (c : Cursor) (sf : σ) (tf : τ) (c₁ c₂ : Cursor),
      Inv l s t c → forIn l s f c = .ok sf c₁ → forIn l t g c = .ok tf c₂ →
      c₁ = c₂ ∧ Inv [] sf tf c₁
  | [], s, t, c, sf, tf, c₁, c₂, hI, hf, hg => by
    rw [List.forIn_nil] at hf hg
    obtain ⟨rfl, rfl⟩ := pure_ok.mp hf
    obtain ⟨rfl, rfl⟩ := pure_ok.mp hg
    exact ⟨rfl, hI⟩
  | i :: l, s, t, c, sf, tf, c₁, c₂, hI, hf, hg => by
    rw [List.forIn_cons] at hf hg
    obtain ⟨s', cf, hf1, hf2⟩ := bind_ok.mp hf
    obtain ⟨t', cg, hg1, hg2⟩ := bind_ok.mp hg
    obtain ⟨s'', t'', rfl, rfl, rfl, hI'⟩ := step i l s t c s' t' cf cg hI hf1 hg1
    exact forIn_pair_list Inv f g step l s'' t'' cf sf tf c₁ c₂ hI' hf2 hg2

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

/-- The range `[a:b]` has `b - a` indices. -/
theorem range_size' (a b : ℕ) : [a:b].size = b - a := by
  simp [Std.Legacy.Range.size]

/-- `modify f` returns the cursor `f c`. -/
theorem modify_ok {f : Cursor → Cursor} {c c' : Cursor} {u : PUnit} :
    (modify f : Read PUnit) c = .ok u c' ↔ f c = c' := by
  show EStateM.Result.ok PUnit.unit (f c) = _ ↔ _
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    rfl

/-- **Two loops over a range of indices.** As `forIn_pair`, for two loops over the indices
`a, a + 1, …, a + n - 1`, with the index as a parameter of the relation: the relation holds at
`a` before the loops and at `a + n` after them. -/
theorem forIn_pair_range (Inv : ℕ → σ → τ → Cursor → Prop)
    (f : ℕ → σ → Read (ForInStep σ)) (g : ℕ → τ → Read (ForInStep τ))
    (step : ∀ k s t c s' t' c₁ c₂, Inv k s t c → f k s c = .ok s' c₁ → g k t c = .ok t' c₂ →
      ∃ s'' t'', s' = .yield s'' ∧ t' = .yield t'' ∧ c₁ = c₂ ∧ Inv (k + 1) s'' t'' c₁) :
    ∀ (n a : ℕ) (s : σ) (t : τ) (c : Cursor) (sf : σ) (tf : τ) (c₁ c₂ : Cursor),
      Inv a s t c → forIn (List.range' a n) s f c = .ok sf c₁ →
      forIn (List.range' a n) t g c = .ok tf c₂ → c₁ = c₂ ∧ Inv (a + n) sf tf c₁
  | 0, a, s, t, c, sf, tf, c₁, c₂, hI, hf, hg => by
    rw [List.range'_zero, List.forIn_nil] at hf hg
    obtain ⟨rfl, rfl⟩ := pure_ok.mp hf
    obtain ⟨rfl, rfl⟩ := pure_ok.mp hg
    exact ⟨rfl, hI⟩
  | n + 1, a, s, t, c, sf, tf, c₁, c₂, hI, hf, hg => by
    rw [List.range'_succ, List.forIn_cons] at hf hg
    obtain ⟨s', cf, hf1, hf2⟩ := bind_ok.mp hf
    obtain ⟨t', cg, hg1, hg2⟩ := bind_ok.mp hg
    obtain ⟨s'', t'', rfl, rfl, rfl, hI'⟩ := step a s t c s' t' cf cg hI hf1 hg1
    have e : a + (n + 1) = a + 1 + n := by omega
    rw [e]
    exact forIn_pair_range Inv f g step n (a + 1) s'' t'' cf sf tf c₁ c₂ hI' hf2 hg2

/-- **A loop of checks.** A loop without a state whose steps, when they return, have checked
`P` at their index and left the cursor, has checked `P` at every index and left the cursor. -/
theorem forIn_all (P : ι → Prop) (f : ι → PUnit → Read (ForInStep PUnit))
    (step : ∀ i u c r c₁, f i u c = .ok r c₁ → P i ∧ (∃ u', r = .yield u') ∧ c₁ = c) :
    ∀ (l : List ι) (u : PUnit) (c : Cursor) (r : PUnit) (c₁ : Cursor),
      forIn l u f c = .ok r c₁ → (∀ i ∈ l, P i) ∧ c₁ = c
  | [], u, c, r, c₁, hf => by
    rw [List.forIn_nil] at hf
    exact ⟨fun i hi => absurd hi List.not_mem_nil, (pure_ok.mp hf).2.symm⟩
  | i :: l, u, c, r, c₁, hf => by
    rw [List.forIn_cons] at hf
    obtain ⟨s', cf, hf1, hf2⟩ := bind_ok.mp hf
    obtain ⟨hP, ⟨u', rfl⟩, rfl⟩ := step i u c s' cf hf1
    obtain ⟨hall, rfl⟩ := forIn_all P f step l u' cf r c₁ hf2
    refine ⟨fun j hj => ?_, rfl⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hP
    · exact hall j hj

/-! ## A sequence of reads -/

/-- `Run step l c c'`: running the reader `step` once for each entry of `l`, from the cursor
`c`, returns the entries of `l` in order and ends at `c'`. A storing loop of any shape that
pushes one value per run of `step` is described by it, and an evaluating loop can then be
compared with the list, whatever the shape of the storing loop. -/
def Run (step : Read α) : List α → Cursor → Cursor → Prop
  | [], c, c' => c = c'
  | a :: l, c, c' => ∃ c₁, step c = .ok a c₁ ∧ Run step l c₁ c'

/-- One more run of the reader at the end. -/
theorem run_snoc {step : Read α} : ∀ {l : List α} {c c₁ c₂ : Cursor} {a : α},
    Run step l c c₁ → step c₁ = .ok a c₂ → Run step (l ++ [a]) c c₂
  | [], c, c₁, c₂, a, h, hs => by
    cases h
    exact ⟨c₂, hs, rfl⟩
  | b :: l, c, c₁, c₂, a, ⟨c', hb, h⟩, hs => ⟨c', hb, run_snoc h hs⟩

/-- **A loop against a sequence of reads.** The reader `step`, run once per entry, returns the
list `l` from the cursor `c`. A loop with as many iterations starts from `c`, and each of its
steps, run from the cursor where `step` returns `a`, ends where `step` ends and extends the
invariant by `a`. Then the loop ends where the sequence ends, with the invariant on all of
`l`. -/
theorem forIn_run {step : Read α} (Inv : σ → List α → Prop) (f : ι → σ → Read (ForInStep σ))
    (hstep : ∀ i s pre c s' c₁ a c₂, Inv s pre → f i s c = .ok s' c₁ → step c = .ok a c₂ →
      ∃ s'', s' = .yield s'' ∧ c₁ = c₂ ∧ Inv s'' (pre ++ [a])) :
    ∀ (is : List ι) (l pre : List α) (s : σ) (c : Cursor) (sf : σ) (c₁ c₂ : Cursor),
      is.length = l.length → Inv s pre → forIn is s f c = .ok sf c₁ → Run step l c c₂ →
      c₁ = c₂ ∧ Inv sf (pre ++ l)
  | [], [], pre, s, c, sf, c₁, c₂, _, hI, hf, hr => by
    rw [List.forIn_nil] at hf
    obtain ⟨rfl, rfl⟩ := pure_ok.mp hf
    cases hr
    rw [List.append_nil]
    exact ⟨rfl, hI⟩
  | [], _ :: _, _, _, _, _, _, _, hlen, _, _, _ => by
    rw [List.length_nil, List.length_cons] at hlen
    omega
  | _ :: _, [], _, _, _, _, _, _, hlen, _, _, _ => by
    rw [List.length_nil, List.length_cons] at hlen
    omega
  | i :: is, a :: l, pre, s, c, sf, c₁, c₂, hlen, hI, hf, ⟨c', ha, hr⟩ => by
    rw [List.forIn_cons] at hf
    obtain ⟨s', cf, hf1, hf2⟩ := bind_ok.mp hf
    obtain ⟨s'', rfl, rfl, hI'⟩ := hstep i s pre c s' cf a c' hI hf1 ha
    rw [List.length_cons, List.length_cons] at hlen
    have := forIn_run Inv f hstep is l (pre ++ [a]) s'' cf sf c₁ c₂ (by omega) hI' hf2 hr
    rw [List.append_assoc, List.singleton_append] at this
    exact this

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
