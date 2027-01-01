module

public import PQZcash.Hinoki.Relation.WriteReader
import all Init.Data.String.Defs

@[expose] public section

/-!
# The reader of a binary circuit, on bytes among other bytes

`Relation.encode` copies the bytes of a binary section into the bytes of a compiled circuit, and
`Relation.Reader.binaryCircuit` walks them there (`PQZcash/Hinoki/Relation/Bytes.lean`). It looks
at bytes by their place in the whole array. This file has the lemmas that say that the place does
not matter.

`Reader.Shifts x before after ends i m m'` compares a run of the reader `m` on the bytes `x`
alone, from `i`, with a run of `m'` on `before ++ x ++ after`, from the same byte. If the first
returns a value and stops at `j`, then the second returns that value and stops at the same byte,
which is inside `x` or at its end. There are two readers because a reader that asks for its
position goes on with another number in the two runs. A run on `x` alone that fails is not
compared.

It holds of each step that the reader of a binary circuit is made of: a number
(`Reader.shifts_number`), a skip (`Reader.shifts_skip`), an affine form with its wires
(`Reader.wireNeeds_shift`, `Reader.shifts_affine`), and a tag (`Reader.shifts_tag_bind`). A tag
that is not there is the one step that can look past `x`: near the end of `x` the bytes that it
compares go on in `after`. So `Reader.shifts_tag_bind` asks, for that case alone, that they are
not the tag.

A loop shifts if its body does (`Reader.shifts_forIn`), and the bodies of the loops of
`Reader.binaryCircuit` do: over the derived wires (`Reader.shifts_derived`), the gates
(`Reader.shifts_gateStep`), the word additions (`Reader.shifts_additionStep`) and the bindings of
a placement (`Reader.shifts_placementStep`).

## What is proved, and what is not

Proved: `Reader.binaryFrames`. Bytes that `Reader.binaryCircuit` reads alone, from the first to
the last, it reads the same among other bytes, if the bytes after them do not start with the tag
of a placement. Three places look for a tag that may not be there:

* At the start, the tag of a circuit with derived wires. The other tag has as many bytes, and
  one of the two is there (`Reader.shifts_binaryCircuit`).
* After the gates, the tag of the word additions. If fewer bytes are left than it has, there is
  no binding, and the first byte left is 0 (`Reader.shifts_afterGates`).
* At the end, the tag of a placement. The bytes that are compared are all after the section, so
  the condition is needed (`Reader.shifts_afterAdditions`).

Nothing here says what the reader does among other bytes with bytes that it refuses alone.
-/

namespace PQZcash.Hinoki.Relation.Reader

/-! ## Bytes among other bytes -/

/-- A byte of `x` is at its place shifted by `before` among other bytes. -/
theorem getElem!_shift {x : ByteArray} (before after : ByteArray) {i : ℕ} (hi : i < x.size) :
    (before ++ x ++ after)[before.size + i]! = x[i]! := by
  rw [ByteArray.append_assoc, getElem!_append_right, getElem!_append_left hi]

/-- A number inside `x` is the number at its place shifted by `before` among other bytes. -/
theorem leAt_shift {x : ByteArray} (before after : ByteArray) (width : ℕ) {i : ℕ}
    (hi : i + width ≤ x.size) :
    leAt (before ++ x ++ after) (before.size + i) width = leAt x i width := by
  induction width generalizing i with
  | zero => rfl
  | succ width ih =>
    rw [leAt, leAt, getElem!_shift before after (by omega), Nat.add_assoc, ih (by omega)]

/-- **Wires inside `x` need the same among other bytes**: `wireNeeds` gives for `count` wires of
`x` what it gives for them at their place shifted by `before`. -/
theorem wireNeeds_shift {x : ByteArray} (before after : ByteArray) (hasDerived : Bool)
    (count : ℕ) {position : ℕ} (needs : WireNeeds)
    (h : position + count * (if hasDerived then 5 else 4) ≤ x.size) :
    wireNeeds (before ++ x ++ after) hasDerived count (before.size + position) needs
      = wireNeeds x hasDerived count position needs := by
  induction count generalizing position needs with
  | zero => rfl
  | succ count ih =>
    cases hasDerived with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h ih
      simp only [wireNeeds, Bool.false_eq_true, ite_false]
      rw [leAt_shift before after 4 (by omega), Nat.add_assoc, ih _ (by omega)]
    | true =>
      simp only [ite_true] at h ih
      simp only [wireNeeds, ite_true]
      rw [getElem!_shift before after (by omega), Nat.add_assoc before.size position 1,
        leAt_shift before after 4 (by omega), Nat.add_assoc before.size position 5]
      split
      · exact ih _ (by omega)
      · exact ih _ (by omega)
      · rfl

/-! ## Runs of a reader, taken apart -/

/-- A run of a reader that reads one value and then another is a run of each in turn. -/
theorem reads_bind_inv {α β : Type} {m : Reader α} {f : α → Reader β} {bytes : ByteArray}
    {start stop : ℕ} {b : β} (h : Reads (m >>= f) bytes start b stop) :
    ∃ a middle, Reads m bytes start a middle ∧ Reads (f a) bytes middle b stop := by
  unfold Reads at *
  change ((m.run bytes).run start >>= fun p => ((f p.1).run bytes).run p.2) = _ at h
  cases hm : (m.run bytes).run start with
  | error message =>
    rw [hm] at h
    exact absurd h (by simp [bind, Except.bind])
  | ok p =>
    rw [hm] at h
    exact ⟨p.1, p.2, rfl, h⟩

/-- A reader that fails and would go on returns nothing. -/
theorem not_reads_throw_bind {α β : Type} (message : String) (f : α → Reader β)
    {bytes : ByteArray} {start stop : ℕ} {value : β} :
    ¬Reads (throw message >>= f) bytes start value stop := by
  intro h
  obtain ⟨_, _, h, _⟩ := reads_bind_inv h
  change Except.error message = Except.ok _ at h
  injection h

/-- A run that returns a value without reading returns that value where it started. -/
theorem reads_pure_inv {α : Type} {value value' : α} {bytes : ByteArray} {start stop : ℕ}
    (h : Reads (pure value) bytes start value' stop) : value' = value ∧ stop = start := by
  change Except.ok (value, start) = Except.ok (value', stop) at h
  injection h with h
  injection h with h1 h2
  exact ⟨h1.symm, h2.symm⟩

/-- A run that reads a number stays inside the bytes, and the number is the one that the bytes
spell. -/
theorem reads_number_inv {width n : ℕ} {bytes : ByteArray} {start stop : ℕ}
    (h : Reads (number width) bytes start n stop) :
    start + width ≤ bytes.size ∧ n = leAt bytes start width ∧ stop = start + width := by
  by_cases hsize : start + width ≤ bytes.size
  · unfold Reads at h
    change (((if start + width ≤ bytes.size then
      (do set (start + width); pure (leAt bytes start width)) else throw _) : Reader ℕ).run
        _).run _ = _ at h
    rw [ite_eq_left hsize] at h
    exact ⟨hsize, reads_pure_inv (bytes := bytes) (start := start + width) h⟩
  · unfold Reads at h
    change (((if start + width ≤ bytes.size then
      (do set (start + width); pure (leAt bytes start width)) else throw _) : Reader ℕ).run
        _).run _ = _ at h
    rw [ite_eq_right hsize] at h
    exact absurd h (by intro h; injection h)

/-- A skip that stays inside the bytes stops after the bytes that it passes over. -/
theorem reads_skip {count start : ℕ} {bytes : ByteArray} (h : start + count ≤ bytes.size) :
    Reads (skip count) bytes start () (start + count) := by
  unfold Reads
  show (((if start + count ≤ bytes.size then set (start + count) else throw _) :
    Reader Unit).run _).run _ = _
  rw [ite_eq_left h]
  rfl

/-- A run that passes over bytes stays inside the bytes. -/
theorem reads_skip_inv {count start stop : ℕ} {bytes : ByteArray} {value : Unit}
    (h : Reads (skip count) bytes start value stop) :
    start + count ≤ bytes.size ∧ stop = start + count := by
  by_cases hsize : start + count ≤ bytes.size
  · have hskip := reads_skip hsize
    unfold Reads at h hskip
    rw [hskip] at h
    injection h with h
    injection h with _ h
    exact ⟨hsize, h.symm⟩
  · unfold Reads at h
    change (((if start + count ≤ bytes.size then set (start + count) else throw _) :
      Reader Unit).run _).run _ = _ at h
    rw [ite_eq_right hsize] at h
    exact absurd h (by intro h; injection h)

/-- A number inside the bytes is read, wherever it is. -/
theorem reads_number {width start : ℕ} {bytes : ByteArray} (h : start + width ≤ bytes.size) :
    Reads (number width) bytes start (leAt bytes start width) (start + width) := by
  unfold Reads
  show (((if start + width ≤ bytes.size then
    (do set (start + width); pure (leAt bytes start width)) else throw _) : Reader ℕ).run
      _).run _ = _
  rw [ite_eq_left h]
  rfl

/-- What looking for a tag gives: whether the next bytes are the tag, and the position after it
if they are. -/
theorem reads_tag (tag : String) (bytes : ByteArray) (start : ℕ) :
    Reads (tag? tag) bytes start
      (bytes.extract start (start + tag.toUTF8.size) == tag.toUTF8)
      (if (bytes.extract start (start + tag.toUTF8.size) == tag.toUTF8) = true
        then start + tag.toUTF8.size else start) := by
  unfold Reads
  show (((if (bytes.extract start (start + tag.toUTF8.size) == tag.toUTF8) = true then
    (do set (start + tag.toUTF8.size); pure true) else pure false) : Reader Bool).run _).run _ = _
  cases bytes.extract start (start + tag.toUTF8.size) == tag.toUTF8 <;> rfl

/-! ## The same run among other bytes -/

/-- If the reader `m`, run on the bytes `x` alone from `i`, returns a value and stops at a `j`
with `ends j`, then `j` is not past the end of `x`, and `m'`, run on `before ++ x ++ after` from
`i` shifted by the bytes before, returns the same value and stops at `j` shifted alike. `ends`
is for a reader whose run on `x` is known to stop at the end of `x`. -/
def Shifts {α : Type} (x before after : ByteArray) (ends : ℕ → Prop) (i : ℕ)
    (m m' : Reader α) : Prop :=
  ∀ (value : α) (j : ℕ), ends j → Reads m x i value j →
    j ≤ x.size ∧ Reads m' (before ++ x ++ after) (before.size + i) value (before.size + j)

section

variable {α β : Type} {x before after : ByteArray} {ends : ℕ → Prop} {i : ℕ}

/-- **Shifting composes.** The second reader may use what the run of the first on `x` was. -/
theorem shifts_bind {m m' : Reader α} {f f' : α → Reader β}
    (hm : Shifts x before after (fun _ => True) i m m')
    (hf : ∀ a k, k ≤ x.size → Reads m x i a k → Shifts x before after ends k (f a) (f' a)) :
    Shifts x before after ends i (m >>= f) (m' >>= f') := by
  intro b j hj h
  obtain ⟨a, k, h1, h2⟩ := reads_bind_inv h
  obtain ⟨hk, h1'⟩ := hm a k trivial h1
  obtain ⟨hjx, h2'⟩ := hf a k hk h1 b j hj h2
  exact ⟨hjx, reads_bind h1' h2'⟩

/-- A reader that returns a value without reading does so among other bytes. -/
theorem shifts_pure (hi : i ≤ x.size) (value : α) :
    Shifts x before after ends i (pure value) (pure value) := by
  intro value' j _ h
  obtain ⟨rfl, rfl⟩ := reads_pure_inv h
  exact ⟨hi, rfl⟩

/-- A reader that fails has no run to compare. -/
theorem shifts_throw (message : String) (m' : Reader α) :
    Shifts x before after ends i (throw message) m' := by
  intro _ _ _ h
  change Except.error message = Except.ok _ at h
  injection h

/-- A reader that fails and would go on has no run to compare. -/
theorem shifts_throw_bind (message : String) (f : α → Reader β) (m' : Reader β) :
    Shifts x before after ends i (throw message >>= f) m' :=
  fun _ _ _ h => absurd h (not_reads_throw_bind message f)

/-- A reader that asks for its position goes on with the shifted one among other bytes. -/
theorem shifts_get_bind {f f' : ℕ → Reader β}
    (h : Shifts x before after ends i (f i) (f' (before.size + i))) :
    Shifts x before after ends i (get >>= f) (get >>= f') := h

/-- A reader that asks for the bytes goes on with all of them. -/
theorem shifts_read_bind {f f' : ByteArray → Reader β}
    (h : Shifts x before after ends i (f x) (f' (before ++ x ++ after))) :
    Shifts x before after ends i (MonadReader.read >>= f) (MonadReader.read >>= f') := h

/-- Two readers that branch on the same condition shift if the branches do. -/
theorem shifts_ite {c : Prop} [Decidable c] {m₁ m₁' m₂ m₂' : Reader α}
    (h₁ : c → Shifts x before after ends i m₁ m₁')
    (h₂ : ¬c → Shifts x before after ends i m₂ m₂') :
    Shifts x before after ends i (if c then m₁ else m₂) (if c then m₁' else m₂') := by
  by_cases h : c
  · simpa only [h, ite_true] using h₁ h
  · simpa only [h, ite_false] using h₂ h

/-- **A number shifts.** -/
theorem shifts_number (width : ℕ) :
    Shifts x before after ends i (number width) (number width) := by
  intro n j _ h
  obtain ⟨hsize, rfl, rfl⟩ := reads_number_inv h
  refine ⟨hsize, ?_⟩
  rw [← leAt_shift before after width hsize, ← Nat.add_assoc]
  exact reads_number (by simp only [ByteArray.size_append]; omega)

/-- **A skip shifts.** -/
theorem shifts_skip (count : ℕ) :
    Shifts x before after ends i (skip count) (skip count) := by
  intro _ j _ h
  obtain ⟨hsize, rfl⟩ := reads_skip_inv h
  refine ⟨hsize, ?_⟩
  rw [← Nat.add_assoc]
  exact reads_skip (by simp only [ByteArray.size_append]; omega)

/-- **A tag shifts**, with what is read after it. Where the bytes of the tag's size from `i` are
all in `x`, the two runs compare the same bytes. Where they are not, the run on `x` finds no
tag, and `hpast` has to exclude that the other run finds one, for a run on `x` that goes on
without the tag. -/
theorem shifts_tag_bind {tag : String} {f f' : Bool → Reader β} (hi : i ≤ x.size)
    (hpast : x.size < i + tag.toUTF8.size → ∀ value j, ends j → Reads (f false) x i value j →
      (before ++ x ++ after).extract (before.size + i) (before.size + i + tag.toUTF8.size)
        ≠ tag.toUTF8)
    (htrue : i + tag.toUTF8.size ≤ x.size →
      Shifts x before after ends (i + tag.toUTF8.size) (f true) (f' true))
    (hfalse : Shifts x before after ends i (f false) (f' false)) :
    Shifts x before after ends i (tag? tag >>= f) (tag? tag >>= f') := by
  intro value j hj h
  obtain ⟨found, k, h1, h2⟩ := reads_bind_inv h
  have hx := reads_tag tag x i
  have hy := reads_tag tag (before ++ x ++ after) (before.size + i)
  have hsame := h1.symm.trans hx
  injection hsame with hsame
  injection hsame with hfound hk
  by_cases hin : i + tag.toUTF8.size ≤ x.size
  · have hextract : (before ++ x ++ after).extract (before.size + i)
        (before.size + i + tag.toUTF8.size) = x.extract i (i + tag.toUTF8.size) := by
      rw [Nat.add_assoc, ByteArray.append_assoc, ByteArray.extract_append_size_add,
        ByteArray.extract_append, Nat.sub_eq_zero_of_le hin,
        show after.extract (i - x.size) 0 = .empty from
          ByteArray.extract_eq_empty_iff.mpr (by omega)]
      exact ByteArray.append_empty
    rw [hextract, ← hfound] at hy
    rw [← hfound] at hk
    cases found with
    | true =>
      rw [ite_eq_left rfl] at hy hk
      subst hk
      obtain ⟨hjx, h2'⟩ := htrue hin value j hj h2
      rw [← Nat.add_assoc] at h2'
      exact ⟨hjx, reads_bind hy h2'⟩
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at hy hk
      subst hk
      obtain ⟨hjx, h2'⟩ := hfalse value j hj h2
      exact ⟨hjx, reads_bind hy h2'⟩
  · have hnot : (x.extract i (i + tag.toUTF8.size) == tag.toUTF8) = false := by
      rw [Bool.eq_false_iff]
      intro heq
      have hsize := congrArg ByteArray.size ((beq_iff_eq _ _).mp heq)
      rw [ByteArray.size_extract] at hsize
      omega
    rw [hnot] at hfound hk
    subst hfound
    rw [ite_eq_right Bool.false_ne_true] at hk
    subst hk
    have hne := hpast (by omega) value j hj h2
    have hnot' : ((before ++ x ++ after).extract (before.size + k)
        (before.size + k + tag.toUTF8.size) == tag.toUTF8) = false := by
      rw [Bool.eq_false_iff]
      exact fun heq => hne ((beq_iff_eq _ _).mp heq)
    rw [hnot', ite_eq_right Bool.false_ne_true] at hy
    obtain ⟨hjx, h2'⟩ := hfalse value j hj h2
    exact ⟨hjx, reads_bind hy h2'⟩

/-- **An affine form shifts**, with its wires. -/
theorem shifts_affine (hasDerived : Bool) (needs : WireNeeds) :
    Shifts x before after ends i (affine hasDerived needs) (affine hasDerived needs) := by
  unfold affine
  refine shifts_get_bind (shifts_bind (shifts_number 1) fun constant _ _ _ => ?_)
  refine shifts_ite (fun _ => shifts_throw_bind _ _ _) fun _ => ?_
  refine shifts_bind (shifts_number 8) fun count position _ _ => ?_
  refine shifts_get_bind (shifts_bind (shifts_skip _) fun _ k hk hskip => ?_)
  refine shifts_read_bind ?_
  have hwires := wireNeeds_shift before after hasDerived count needs (reads_skip_inv hskip).1
  rw [hwires]
  cases wireNeeds x hasDerived count position needs with
  | some needs => exact shifts_pure hk needs
  | none => exact shifts_throw _ _

/-! ## The loops of the reader of a binary circuit -/

/-- **A loop shifts**, if its body does from every place inside `x` and in every state. The
state of the loop is the same in the two runs: no loop of the reader keeps a position in it. -/
theorem shifts_forIn {σ : Type} {body : ℕ → σ → Reader (ForInStep σ)} (count : ℕ) (state : σ)
    (hi : i ≤ x.size) (hbody : ∀ index state k, k ≤ x.size →
      Shifts x before after (fun _ => True) k (body index state) (body index state)) :
    Shifts x before after (fun _ => True) i (forIn [0:count] state body)
      (forIn [0:count] state body) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  generalize List.range' _ _ _ = indices
  induction indices generalizing i state with
  | nil => exact shifts_pure hi state
  | cons index indices ih =>
    rw [List.forIn_cons]
    refine shifts_bind (hbody index state i hi) fun step k hk _ => ?_
    cases step with
    | done state => exact shifts_pure hk state
    | yield state => exact ih state hk

/-- Read a derived wire: the body of the loop over them in `Relation.Reader.binaryCircuit`. -/
def derivedStep (hasDerived : Bool) (needs : WireNeeds) : Reader (ForInStep WireNeeds) := do
  let needs ← affine hasDerived needs
  return .yield needs

/-- **The loop over the derived wires shifts.** -/
theorem shifts_derived (hasDerived : Bool) (count : ℕ) (needs : WireNeeds) (hi : i ≤ x.size) :
    Shifts x before after (fun _ => True) i
      (forIn [0:count] needs fun _ needs => derivedStep hasDerived needs)
      (forIn [0:count] needs fun _ needs => derivedStep hasDerived needs) :=
  shifts_forIn count needs hi fun _ needs _ _ =>
    shifts_bind (shifts_affine hasDerived needs) fun _ _ hk _ => shifts_pure hk _

/-- Read a gate, with what the wires before it need and the number of the products before it:
the body of the loop over the gates in `Relation.Reader.binaryCircuit`. -/
def gateStep (hasDerived : Bool) (needs : WireNeeds) (products : ℕ) :
    Reader (ForInStep (WireNeeds × ℕ)) := do
  skip (if hasDerived then 12 else 4)
  let needs ← affine hasDerived needs
  let position ← get
  match ← u8 with
  | 0 => return .yield (needs, products)
  | 1 =>
    let needs ← affine hasDerived needs
    let needs ← affine hasDerived needs
    return .yield (needs, products + 1)
  | _ =>
    throw s!"the byte at {position} does not say whether a gate has a product"
    return .yield (needs, products)

/-- **A gate shifts.** -/
theorem shifts_gateStep (hasDerived : Bool) (needs : WireNeeds) (products : ℕ) :
    Shifts x before after (fun _ => True) i (gateStep hasDerived needs products)
      (gateStep hasDerived needs products) := by
  unfold gateStep
  refine shifts_bind (shifts_skip _) fun _ _ _ _ => ?_
  refine shifts_bind (shifts_affine _ _) fun needs _ _ _ => ?_
  refine shifts_get_bind (shifts_bind (shifts_number 1) fun kind _ hk _ => ?_)
  match kind with
  | 0 => exact shifts_pure hk _
  | 1 =>
    refine shifts_bind (shifts_affine _ _) fun needs _ _ _ => ?_
    exact shifts_bind (shifts_affine _ _) fun _ _ hk _ => shifts_pure hk _
  | _ + 2 => exact shifts_throw_bind _ _ _

/-- Read a bit of a word addition: the body of the inner loop over the additions in
`Relation.Reader.binaryCircuit`. -/
def additionBitStep : Reader (ForInStep PUnit) := do
  let position ← get
  match ← u8 with
  | 0 => return .yield PUnit.unit
  | 1 => return .yield PUnit.unit
  | 2 =>
    skip 4
    return .yield PUnit.unit
  | 3 =>
    skip 4
    return .yield PUnit.unit
  | _ =>
    throw s!"the byte at {position} is no bit of a word addition"
    return .yield PUnit.unit

/-- Read a word addition: the body of the outer loop over the additions in
`Relation.Reader.binaryCircuit`. -/
def additionStep : Reader (ForInStep PUnit) := do
  skip 32
  let count ← u64
  let _ ← forIn [0:count] PUnit.unit fun _ _ => additionBitStep
  return .yield PUnit.unit

/-- **A word addition shifts**, with the loop over its bits. -/
theorem shifts_additionStep :
    Shifts x before after (fun _ => True) i additionStep additionStep := by
  unfold additionStep
  refine shifts_bind (shifts_skip _) fun _ _ _ _ => ?_
  refine shifts_bind (shifts_number 8) fun count _ hk _ => ?_
  refine shifts_bind (shifts_forIn count _ hk fun _ _ _ _ => ?_) fun _ _ hk _ => shifts_pure hk _
  unfold additionBitStep
  refine shifts_get_bind (shifts_bind (shifts_number 1) fun kind _ hk _ => ?_)
  match kind with
  | 0 => exact shifts_pure hk _
  | 1 => exact shifts_pure hk _
  | 2 => exact shifts_bind (shifts_skip _) fun _ _ hk _ => shifts_pure hk _
  | 3 => exact shifts_bind (shifts_skip _) fun _ _ hk _ => shifts_pure hk _
  | _ + 4 => exact shifts_throw_bind _ _ _

/-- Read a binding of a placement: the body of the loop over them in
`Relation.Reader.binaryCircuit`. -/
def placementStep : Reader (ForInStep PUnit) := do
  skip 16
  let position ← get
  match ← u8 with
  | 0 =>
    skip 16
    return .yield PUnit.unit
  | 1 =>
    skip 32
    return .yield PUnit.unit
  | _ =>
    throw s!"the byte at {position} does not say what a binding is bound to"
    return .yield PUnit.unit

/-- **A binding of a placement shifts.** -/
theorem shifts_placementStep :
    Shifts x before after (fun _ => True) i placementStep placementStep := by
  unfold placementStep
  refine shifts_bind (shifts_skip _) fun _ _ _ _ => ?_
  refine shifts_get_bind (shifts_bind (shifts_number 1) fun kind _ _ _ => ?_)
  match kind with
  | 0 => exact shifts_bind (shifts_skip _) fun _ _ hk _ => shifts_pure hk _
  | 1 => exact shifts_bind (shifts_skip _) fun _ _ hk _ => shifts_pure hk _
  | _ + 2 => exact shifts_throw_bind _ _ _

end

/-! ## The reader of a binary circuit -/

/-- Bytes that are a tag start with its first byte. -/
theorem getElem!_of_extract_eq {bytes tag : ByteArray} {start : ℕ} (htag : 0 < tag.size)
    (h : bytes.extract start (start + tag.size) = tag) : bytes[start]! = tag[0]! := by
  have hsize : 0 < (bytes.extract start (start + tag.size)).size := by rw [h]; exact htag
  have hstart : start < bytes.size := by
    rw [ByteArray.size_extract] at hsize
    omega
  have hbyte : (bytes.extract start (start + tag.size))[0]! = bytes[start]! := by
    rw [getElem!_pos _ 0 hsize, ByteArray.getElem_extract, getElem!_pos bytes start hstart]
    simp
  rw [← hbyte, h]

/-- The end of the reader of a binary circuit shifts: it returns what was counted and the bytes
from its first position to its last, which are the same bytes. -/
theorem shifts_last {x before after : ByteArray} {ends : ℕ → Prop} {i : ℕ} (hi : i ≤ x.size)
    (sectionOf : ByteArray → BinarySection) :
    Shifts x before after ends i
      (get >>= fun last => MonadReader.read >>= fun bytes =>
        pure (sectionOf (bytes.extract 0 last)))
      (get >>= fun last => MonadReader.read >>= fun bytes =>
        pure (sectionOf (bytes.extract (before.size + 0) last))) := by
  refine shifts_get_bind (shifts_read_bind ?_)
  have hextract : (before ++ x ++ after).extract (before.size + 0) (before.size + i)
      = x.extract 0 i := by
    rw [ByteArray.append_assoc, ByteArray.extract_append_size_add, ByteArray.extract_append,
      show after.extract (0 - x.size) (i - x.size) = .empty from
        ByteArray.extract_eq_empty_iff.mpr (by omega)]
    exact ByteArray.append_empty
  rw [hextract]
  exact shifts_pure hi _

/-- Read the bindings of a binary circuit and its placement, and return the section: the last
lines of `Relation.Reader.binaryCircuit`. -/
def afterAdditions (start first bits derived inputs gates products additions : ℕ) :
    Reader BinarySection := do
  let bindings ← u64
  skip (32 * bindings)
  let mut arithmeticBits := none
  if ← tag? "separated binary witness v1" then
    arithmeticBits := some (← u64)
    skip 16
    skip (4 * (← u64))
    for _ in [0:← u64] do
      skip 16
      let position ← get
      match ← u8 with
      | 0 => skip 16
      | 1 => skip 32
      | _ => throw s!"the byte at {position} does not say what a binding is bound to"
  let last ← get
  return {
    start := start
    bytes := (← MonadReader.read).extract first last
    bits := bits
    derived := derived
    inputs := inputs
    gates := gates
    products := products
    additions := additions
    bindings := bindings
    arithmeticBits := arithmeticBits }

/-- Read a binary circuit after its gates, from the word additions on: the last lines of
`Relation.Reader.binaryCircuit`. -/
def afterGates (start first bits derived inputs gates products : ℕ) : Reader BinarySection := do
  let mut additions := 0
  if ← tag? "bitz-word-additions-v1" then
    additions ← u64
    if additions = 0 then throw "word additions are announced, and there are none"
    for _ in [0:additions] do
      skip 32
      for _ in [0:← u64] do
        let position ← get
        match ← u8 with
        | 0 | 1 => pure ()
        | 2 | 3 => skip 4
        | _ => throw s!"the byte at {position} is no bit of a word addition"
  afterAdditions start first bits derived inputs gates products additions

/-- Read a binary circuit after its derived wires, from its bits on: the last lines of
`Relation.Reader.binaryCircuit`. -/
def afterDerived (start first : ℕ) (hasDerived : Bool) (derived : ℕ) (needs : WireNeeds) :
    Reader BinarySection := do
  let mut needs := needs
  let bits ← u64
  if bits = 0 then throw "a binary circuit without bits is written"
  let inputs ← u64
  skip (4 * inputs)
  let gates ← u64
  let mut products := 0
  for _ in [0:gates] do
    skip (if hasDerived then 12 else 4)
    needs ← affine hasDerived needs
    let position ← get
    match ← u8 with
    | 0 => pure ()
    | 1 =>
      needs ← affine hasDerived needs
      needs ← affine hasDerived needs
      products := products + 1
    | _ => throw s!"the byte at {position} does not say whether a gate has a product"
  if bits < needs.bits then
    throw s!"a wire of the binary circuit names bit {needs.bits - 1}, and the circuit has \
      {bits}"
  if derived < needs.derived then
    throw s!"a wire of the binary circuit names the derived wire {needs.derived - 1}, and the \
      circuit has {derived}"
  afterGates start first bits derived inputs gates products

section

variable {x before after : ByteArray} {i : ℕ}

/-- **The bindings and the placement shift**, to the end of `x`. This is the one place where the
reader looks past `x`: at the end of a section without a placement it looks for the tag of one,
and there the bytes that it compares are those after `x`. -/
theorem shifts_afterAdditions (start bits derived inputs gates products additions : ℕ)
    (hafter : after.extract 0 "separated binary witness v1".toUTF8.size
      ≠ "separated binary witness v1".toUTF8) :
    Shifts x before after (fun j => j = x.size) i
      (afterAdditions start 0 bits derived inputs gates products additions)
      (afterAdditions start (before.size + 0) bits derived inputs gates products additions) := by
  unfold afterAdditions
  refine shifts_bind (shifts_number 8) fun bindings _ _ _ => ?_
  refine shifts_bind (shifts_skip _) fun _ k hk _ => ?_
  refine shifts_tag_bind hk ?_ (fun htag => ?_) ?_
  · intro _ value j hj h
    have hstop : j = k := (reads_pure_inv (bytes := x) (start := k) h).2
    have hend : k = x.size := hstop.symm.trans hj
    rw [hend, Nat.add_assoc, ByteArray.append_assoc, ByteArray.extract_append_size_add,
      ← Nat.add_zero x.size, Nat.add_assoc, ByteArray.extract_append_size_add, Nat.zero_add]
    exact hafter
  · refine shifts_bind (shifts_number 8) fun arithmeticBits _ _ _ => ?_
    refine shifts_bind (shifts_skip _) fun _ _ _ _ => ?_
    refine shifts_bind (shifts_number 8) fun _ _ _ _ => ?_
    refine shifts_bind (shifts_skip _) fun _ _ _ _ => ?_
    refine shifts_bind (shifts_number 8) fun count _ hk _ => ?_
    refine shifts_bind (shifts_forIn count _ hk fun _ _ _ _ => shifts_placementStep)
      fun _ _ hk _ => ?_
    exact shifts_last hk fun bytes => ⟨start, bytes, bits, derived, inputs, gates, products,
      additions, bindings, some arithmeticBits⟩
  · exact shifts_last hk fun bytes => ⟨start, bytes, bits, derived, inputs, gates, products,
      additions, bindings, none⟩

/-- **The word additions shift**, with what is read after them. Where fewer bytes are left than
the tag of the additions has, there is no binding, so the first byte left is 0, the first of
their number, and the tag's is not. -/
theorem shifts_afterGates (start bits derived inputs gates products : ℕ) (hi : i ≤ x.size)
    (hafter : after.extract 0 "separated binary witness v1".toUTF8.size
      ≠ "separated binary witness v1".toUTF8) :
    Shifts x before after (fun j => j = x.size) i
      (afterGates start 0 bits derived inputs gates products)
      (afterGates start (before.size + 0) bits derived inputs gates products) := by
  unfold afterGates
  refine shifts_tag_bind hi ?_ (fun _ => ?_) ?_
  · intro hshort value j _ h htag
    obtain ⟨bindings, k, hnumber, h⟩ := reads_bind_inv (m := u64) h
    obtain ⟨_, k', hskip, _⟩ := reads_bind_inv (m := skip (32 * bindings)) h
    obtain ⟨hnumberSize, hbindings, hk⟩ := reads_number_inv hnumber
    have hskipSize := (reads_skip_inv hskip).1
    have hsize : "bitz-word-additions-v1".toUTF8.size = 22 := by decide
    have hzero : leAt x i 8 = 0 := by omega
    rw [leAt] at hzero
    have hfirst := getElem!_of_extract_eq (by decide) htag
    rw [getElem!_shift before after (by omega)] at hfirst
    rw [hfirst] at hzero
    have htagFirst : "bitz-word-additions-v1".toUTF8[0]!.toNat = 98 := by decide
    omega
  · refine shifts_bind (shifts_number 8) fun additions _ hk _ => ?_
    refine shifts_ite (fun _ => shifts_throw_bind _ _ _) fun _ => ?_
    refine shifts_bind (shifts_forIn additions _ hk fun _ _ _ _ => shifts_additionStep)
      fun _ _ _ _ => ?_
    exact shifts_afterAdditions start bits derived inputs gates products additions hafter
  · exact shifts_afterAdditions start bits derived inputs gates products 0 hafter

/-- **The bits, the inputs and the gates shift**, with what is read after them. -/
theorem shifts_afterDerived (start : ℕ) (hasDerived : Bool) (derived : ℕ) (needs : WireNeeds)
    (hafter : after.extract 0 "separated binary witness v1".toUTF8.size
      ≠ "separated binary witness v1".toUTF8) :
    Shifts x before after (fun j => j = x.size) i (afterDerived start 0 hasDerived derived needs)
      (afterDerived start (before.size + 0) hasDerived derived needs) := by
  unfold afterDerived
  refine shifts_bind (shifts_number 8) fun bits _ _ _ => ?_
  refine shifts_ite (fun _ => shifts_throw_bind _ _ _) fun _ => ?_
  refine shifts_bind (shifts_number 8) fun inputs _ _ _ => ?_
  refine shifts_bind (shifts_skip _) fun _ _ _ _ => ?_
  refine shifts_bind (shifts_number 8) fun gates _ hk _ => ?_
  refine shifts_bind (shifts_forIn gates _ hk fun _ _ _ _ => shifts_gateStep hasDerived _ _)
    fun state _ hk _ => ?_
  refine shifts_ite (fun _ => shifts_throw_bind _ _ _) fun _ => ?_
  refine shifts_ite (fun _ => shifts_throw_bind _ _ _) fun _ => ?_
  exact shifts_afterGates start bits derived inputs gates _ hk hafter

/-- **The reader of a binary circuit shifts**, for a run that reads `x` from its first byte to
its last. The two tags that it can start with have 22 bytes each, so a run on fewer finds
neither, and fails. -/
theorem shifts_binaryCircuit (start : ℕ)
    (hafter : after.extract 0 "separated binary witness v1".toUTF8.size
      ≠ "separated binary witness v1".toUTF8) :
    Shifts x before after (fun j => j = x.size) 0 (binaryCircuit start) (binaryCircuit start) := by
  have hnone : x.size < 0 + 22 → ∀ {f : Bool → Reader BinarySection} {value : BinarySection}
      {j : ℕ}, Reads (tag? "bitz-binary-circuit-v1" >>= f) x 0 value j →
        ∃ k, Reads (f false) x k value j := by
    intro hshort f value j h
    obtain ⟨found, k, htag, h⟩ := reads_bind_inv h
    have hsame := htag.symm.trans (reads_tag "bitz-binary-circuit-v1" x 0)
    injection hsame with hsame
    injection hsame with hfound _
    cases found with
    | false => exact ⟨k, h⟩
    | true =>
      have hsize := congrArg ByteArray.size ((beq_iff_eq _ _).mp hfound.symm)
      have htagSize : "bitz-binary-circuit-v1".toUTF8.size = 22 := by decide
      rw [ByteArray.size_extract, htagSize] at hsize
      omega
  unfold binaryCircuit
  refine shifts_get_bind (shifts_tag_bind (Nat.zero_le _) ?_ (fun _ => ?_) ?_)
  · intro hshort value j _ h
    obtain ⟨k, h⟩ := hnone hshort h
    exact absurd h (not_reads_throw_bind _ _)
  · refine shifts_bind (shifts_number 8) fun derived _ hk _ => ?_
    refine shifts_ite (fun _ => shifts_throw_bind _ _ _) fun _ => ?_
    refine shifts_bind (shifts_derived true derived _ hk) fun needs _ _ _ => ?_
    exact shifts_afterDerived start true derived needs hafter
  · refine shifts_tag_bind (Nat.zero_le _) ?_ (fun _ => ?_) ?_
    · intro _ value j _ h
      exact absurd h (not_reads_throw_bind _ _)
    · exact shifts_afterDerived start false 0 _ hafter
    · exact shifts_throw_bind _ _ _

/-- **The reader of a binary circuit does not depend on where its bytes are.** Bytes that
`Relation.Reader.binaryCircuit` reads alone, from the first to the last, it reads the same from
where they are among other bytes, if the bytes after them do not start with the tag of a
placement of the binary witness. Without that condition a section without a placement would be
read as one with the placement that follows it. -/
theorem binaryFrames {start : ℕ} {binary : BinarySection}
    (hread : Reads (binaryCircuit start) x 0 binary x.size)
    (hafter : after.extract 0 "separated binary witness v1".toUTF8.size
      ≠ "separated binary witness v1".toUTF8) :
    Reads (binaryCircuit start) (before ++ x ++ after) before.size binary
      (before.size + x.size) :=
  (shifts_binaryCircuit start hafter binary x.size rfl hread).2

end

end PQZcash.Hinoki.Relation.Reader
