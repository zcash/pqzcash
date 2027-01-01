module

public import PQZcash.Hinoki.Relation.Bytes

@[expose] public section

/-!
# The reader of a compiled circuit, on what the writer wrote

`Relation.encode` writes a compiled circuit by appending, part after part, and
`Relation.Reader.relation` reads it back part after part (`PQZcash/Hinoki/Relation/Bytes.lean`).
This file has the lemmas that a round trip of a part is made of. `Reader.ReadsAt m x v` says
that the reader `m`, started where the bytes `x` start, whatever is before and after them,
returns `v` and stops where `x` ends. It composes (`Reader.readsAt_bind`), and holds of the
readers of a number (`Reader.readsAt_number`), of an element of the field
(`Reader.readsAt_field`), of a tag that is there (`Reader.readsAt_tag`), of a loop of the
reader over what a loop of the writer wrote (`Reader.readsAt_many`), and of a linear form
(`Reader.readsAt_form`). A tag that is not there is read as not there if the bytes that follow
are not it (`Reader.reads_tag_absent`).

## What is proved, and what is not

Proved: each lemma above, for every value that the bytes hold: a number below `256 ^ width`
in `width` bytes, and a linear form with fewer than `2 ^ 64` terms and slots below `2 ^ 32`.
Nothing here is about a whole compiled circuit (`PQZcash/Hinoki/Relation/WriteBytes.lean`).
-/

namespace PQZcash.Hinoki.Relation

open CompElliptic.Fields.Pasta

/-! ## Bytes -/

/-- A byte of the left part of an append is that byte of the left part. -/
theorem getElem!_append_left {a b : ByteArray} {i : ℕ} (h : i < a.size) :
    (a ++ b)[i]! = a[i]! := by
  rw [getElem!_pos (a ++ b) i (by rw [ByteArray.size_append]; omega), getElem!_pos a i h,
    ByteArray.getElem_append_left]

/-- A byte past the left part of an append is the byte of the right part that is as far past. -/
theorem getElem!_append_right (a b : ByteArray) (i : ℕ) : (a ++ b)[a.size + i]! = b[i]! := by
  by_cases h : i < b.size
  · rw [getElem!_pos (a ++ b) (a.size + i) (by rw [ByteArray.size_append]; omega),
      getElem!_pos b i h, ByteArray.getElem_append_right]
    all_goals simp
  · rw [getElem!_neg (a ++ b) (a.size + i) (by rw [ByteArray.size_append]; omega),
      getElem!_neg b i h]

/-- The bytes of the middle part of three are the middle part. -/
theorem extract_append_middle (a b c : ByteArray) :
    (a ++ (b ++ c)).extract a.size (a.size + b.size) = b := by
  have h := ByteArray.extract_append_size_add (a := a) (b := b ++ c) (i := 0) (j := b.size)
  rw [Nat.add_zero] at h
  rw [h]
  exact ByteArray.extract_append_eq_left rfl

/-- Two byte arrays are equal under `==` exactly when they are equal. -/
theorem beq_iff_eq (a b : ByteArray) : (a == b) = true ↔ a = b := by
  show (a.data == b.data) = true ↔ a = b
  rw [_root_.beq_iff_eq, ByteArray.ext_iff]

/-- Appending the bytes of a number appends them to nothing, and then the rest. -/
theorem putLE_eq (out : ByteArray) (width n : ℕ) :
    putLE out width n = out ++ putLE .empty width n := by
  induction width generalizing out n with
  | zero => simp [putLE, ByteArray.append_empty]
  | succ width ih =>
    rw [putLE, putLE, ih (out.push _), ih (ByteArray.empty.push _), ← ByteArray.append_assoc]
    congr 1
    rw [← ByteArray.append_toByteArray_singleton, ← ByteArray.append_toByteArray_singleton,
      ByteArray.empty_append]

/-- `putLE` appends `width` bytes. -/
theorem size_putLE (out : ByteArray) (width n : ℕ) :
    (putLE out width n).size = out.size + width := by
  induction width generalizing out n with
  | zero => rfl
  | succ width ih =>
    rw [putLE, ih, ByteArray.size_push]
    omega

/-- A fold that appends the bytes of each value to what it has appends them to nothing, and
then the rest. -/
theorem foldl_append_eq {α : Type} (enc : α → ByteArray) (values : List α) (init : ByteArray) :
    values.foldl (fun out value => out ++ enc value) init
      = init ++ values.foldl (fun out value => out ++ enc value) .empty := by
  induction values generalizing init with
  | nil => simp [ByteArray.append_empty]
  | cons value values ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, ih (ByteArray.empty ++ enc value),
      ByteArray.empty_append, ByteArray.append_assoc]

namespace Reader

/-! ## Reading what was written -/

/-- The reader `m`, run on `bytes` from `start`, returns `value` and stops at `stop`. -/
def Reads {α : Type} (m : Reader α) (bytes : ByteArray) (start : ℕ) (value : α) (stop : ℕ) :
    Prop :=
  (m.run bytes).run start = .ok (value, stop)

/-- The reader `m`, started where the bytes `x` start, returns `value` and stops where `x`
ends, whatever is before and after `x`. -/
def ReadsAt {α : Type} (m : Reader α) (x : ByteArray) (value : α) : Prop :=
  ∀ before after : ByteArray,
    Reads m (before ++ x ++ after) before.size value (before.size + x.size)

/-- A reader that reads one value and then another reads both in turn. -/
theorem reads_bind {α β : Type} {m : Reader α} {f : α → Reader β} {bytes : ByteArray}
    {start middle stop : ℕ} {a : α} {b : β} (hm : Reads m bytes start a middle)
    (hf : Reads (f a) bytes middle b stop) : Reads (m >>= f) bytes start b stop := by
  unfold Reads at *
  show ((m.run bytes).run start >>= fun p => ((f p.1).run bytes).run p.2) = _
  rw [hm]
  exact hf

/-- **Reading composes.** A reader that reads `a` from `x` and then `b` from `y` reads `b` from
`x ++ y`. -/
theorem readsAt_bind {α β : Type} {m : Reader α} {f : α → Reader β} {x y : ByteArray} {a : α}
    {b : β} (hm : ReadsAt m x a) (hf : ReadsAt (f a) y b) : ReadsAt (m >>= f) (x ++ y) b := by
  intro before after
  have hbytes : before ++ (x ++ y) ++ after = before ++ x ++ (y ++ after) := by
    simp only [ByteArray.append_assoc]
  have h2 := hf (before ++ x) after
  rw [show before ++ x ++ y ++ after = before ++ x ++ (y ++ after) by
    simp only [ByteArray.append_assoc], ByteArray.size_append] at h2
  rw [hbytes, ByteArray.size_append, ← Nat.add_assoc]
  exact reads_bind (hm before (y ++ after)) h2

/-- A reader that returns a value without reading reads it from no bytes. -/
theorem readsAt_pure {α : Type} (value : α) : ReadsAt (pure value) .empty value := by
  intro before after
  rw [ByteArray.size_empty, Nat.add_zero]
  rfl

/-- What is read from bytes is read from bytes equal to them. -/
theorem readsAt_of_eq {α : Type} {m : Reader α} {x y : ByteArray} {value : α}
    (h : ReadsAt m x value) (hxy : x = y) : ReadsAt m y value := hxy ▸ h

/-- What is read as a value is read as a value equal to it. -/
theorem readsAt_of_value_eq {α : Type} {m : Reader α} {x : ByteArray} {value value' : α}
    (h : ReadsAt m x value) (hvalue : value = value') : ReadsAt m x value' := hvalue ▸ h

/-- A reader that reads a value and returns what a function makes of it reads that. -/
theorem readsAt_map {α β : Type} {m : Reader α} {x : ByteArray} {a : α} (g : α → β)
    (hm : ReadsAt m x a) : ReadsAt (m >>= fun a => pure (g a)) x (g a) :=
  readsAt_of_eq (readsAt_bind hm (readsAt_pure (g a))) ByteArray.append_empty

/-! ## Numbers, elements of the field and tags -/

/-- The number that `width` bytes spell where `putLE` wrote a number is that number, modulo
`256 ^ width`. -/
theorem leAt_putLE (before after : ByteArray) (width n : ℕ) :
    leAt (before ++ putLE .empty width n ++ after) before.size width = n % 256 ^ width := by
  induction width generalizing before n with
  | zero => simp [leAt, Nat.mod_one]
  | succ width ih =>
    have hbytes : before ++ putLE .empty (width + 1) n ++ after
        = (before ++ ByteArray.empty.push (UInt8.ofNat (n % 256))) ++ putLE .empty width (n / 256)
          ++ after := by
      rw [putLE, putLE_eq]
      simp only [ByteArray.append_assoc]
    have hsize : (before ++ ByteArray.empty.push (UInt8.ofNat (n % 256))).size
        = before.size + 1 := by
      rw [ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty]
    rw [leAt, hbytes, ← hsize, ih, ByteArray.append_assoc,
      getElem!_append_left (by rw [hsize]; omega)]
    have hfirst : (before ++ ByteArray.empty.push (UInt8.ofNat (n % 256)))[before.size]!
        = UInt8.ofNat (n % 256) := by
      have h := getElem!_append_right before (ByteArray.empty.push (UInt8.ofNat (n % 256))) 0
      rw [Nat.add_zero] at h
      rw [h]
      have h0 := ByteArray.getElem!_push_eq ByteArray.empty (UInt8.ofNat (n % 256))
      rw [ByteArray.size_empty] at h0
      exact h0
    rw [hfirst, UInt8.toNat_ofNat', show n % 256 % 2 ^ 8 = n % 256 by omega, pow_succ',
      Nat.mod_mul]

/-- **A number reads back.** `number width` reads a number below `256 ^ width` from where
`putLE` wrote it. -/
theorem readsAt_number {width n : ℕ} (hn : n < 256 ^ width) :
    ReadsAt (number width) (putLE .empty width n) n := by
  intro before after
  have hsize : before.size + width ≤ (before ++ putLE .empty width n ++ after).size := by
    simp only [ByteArray.size_append, size_putLE, ByteArray.size_empty]
    omega
  unfold Reads
  show (((if before.size + width ≤ (before ++ putLE .empty width n ++ after).size then
      (do set (before.size + width); pure (leAt (before ++ putLE .empty width n ++ after)
        before.size width)) else throw _) : Reader ℕ).run _).run _ = _
  rw [ite_eq_left_of_eq_true _ _ (eq_true hsize), leAt_putLE, Nat.mod_eq_of_lt hn, size_putLE,
    ByteArray.size_empty, Nat.zero_add]
  rfl

/-- The modulus of the Pallas base field is below `2 ^ 256`. -/
theorem pallasBaseCard_lt : PALLAS_BASE_CARD < 256 ^ 32 := by
  unfold PALLAS_BASE_CARD
  decide

/-- **An element of the field reads back** from the 32 bytes of its least residue. -/
theorem readsAt_field (x : PallasBaseField) : ReadsAt field (putField .empty x) x := by
  intro before after
  have hnumber := readsAt_number (width := 32) (lt_trans (ZMod.val_lt x) pallasBaseCard_lt)
    before after
  unfold Reads at *
  show ((((number 32) >>= fun n => if n < PALLAS_BASE_CARD then pure (n : PallasBaseField)
      else throw _) : Reader PallasBaseField).run _).run _ = _
  exact reads_bind hnumber (by
    unfold Reads
    rw [ite_eq_left_of_eq_true _ _ (eq_true (ZMod.val_lt x)), ZMod.natCast_zmod_val]
    rfl)

/-- **A tag that is there is read**, and passed over. -/
theorem readsAt_tag (tag : String) : ReadsAt (tag? tag) tag.toUTF8 true := by
  intro before after
  have hextract : (before ++ tag.toUTF8 ++ after).extract before.size
      (before.size + tag.toUTF8.size) = tag.toUTF8 := by
    rw [ByteArray.append_assoc]
    exact extract_append_middle _ _ _
  unfold Reads
  show (((if ((before ++ tag.toUTF8 ++ after).extract before.size
      (before.size + tag.toUTF8.size) == tag.toUTF8) = true then
      (do set (before.size + tag.toUTF8.size); pure true) else pure false) : Reader Bool).run
      _).run _ = _
  rw [ite_eq_left_of_eq_true _ _ (eq_true ((beq_iff_eq _ _).mpr hextract))]
  rfl

/-- **A tag that is not there is read as not there**, if the bytes that follow do not start
with it. -/
theorem reads_tag_absent (tag : String) (before after : ByteArray)
    (h : after.extract 0 tag.toUTF8.size ≠ tag.toUTF8) :
    Reads (tag? tag) (before ++ after) before.size false before.size := by
  have hextract : (before ++ after).extract before.size (before.size + tag.toUTF8.size)
      ≠ tag.toUTF8 := by
    have := ByteArray.extract_append_size_add (a := before) (b := after) (i := 0)
      (j := tag.toUTF8.size)
    rw [Nat.add_zero] at this
    rw [this]
    exact h
  unfold Reads
  show (((if ((before ++ after).extract before.size (before.size + tag.toUTF8.size)
      == tag.toUTF8) = true then (do set (before.size + tag.toUTF8.size); pure true)
      else pure false) : Reader Bool).run _).run _ = _
  rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hb => hextract ((beq_iff_eq _ _).mp hb)))]
  rfl

/-! ## Loops -/

/-- The loop of `many` over any indices, as many as the values, reads the values one after
another from their bytes, after the values that it has. -/
theorem readsAt_forIn {α : Type} (item : Reader α) (enc : α → ByteArray) (values : List α)
    (h : ∀ value ∈ values, ReadsAt item (enc value) value) (acc : Array α) (indices : List ℕ)
    (hlength : indices.length = values.length) :
    ReadsAt (forIn indices acc fun _ (read : Array α) => do
        let value ← item
        pure (ForInStep.yield (read.push value)))
      (values.foldl (fun out value => out ++ enc value) .empty) (acc ++ values.toArray) := by
  induction values generalizing indices acc with
  | nil =>
    cases indices with
    | nil =>
      rw [List.forIn_nil, List.foldl_nil]
      exact readsAt_of_value_eq (readsAt_pure acc) (by simp)
    | cons _ _ => exact absurd hlength (by simp)
  | cons value values ih =>
    cases indices with
    | nil => exact absurd hlength (by simp)
    | cons index indices =>
      rw [List.forIn_cons, List.foldl_cons, foldl_append_eq, ByteArray.empty_append]
      simp only [bind_assoc, pure_bind]
      have hrest := ih (fun v hv => h v (List.mem_cons_of_mem _ hv)) (acc.push value) indices
        (by simpa using hlength)
      refine readsAt_of_value_eq (readsAt_bind (h value (List.mem_cons_self ..)) hrest) ?_
      simp

/-- **A loop reads back.** `many` reads the values that a loop of the writer wrote one after
another, if the reader of one value reads each from its bytes. -/
theorem readsAt_many {α : Type} (item : Reader α) (enc : α → ByteArray) (values : List α)
    (h : ∀ value ∈ values, ReadsAt item (enc value) value) :
    ReadsAt (many values.length item) (values.foldl (fun out value => out ++ enc value) .empty)
      values.toArray := by
  have hloop := readsAt_forIn item enc values h #[] (List.range' 0 values.length 1)
    List.length_range'
  rw [Array.empty_append] at hloop
  unfold many
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, bind_pure]
  simpa using hloop

/-- The bytes of a term of a linear form: its slot in 4 bytes and its coefficient in 32. -/
def termBytes (term : Term) : ByteArray :=
  putU32 .empty term.slot ++ putField .empty term.coefficient

/-- `putForm` appends the number of terms in 8 bytes and the bytes of each term. -/
theorem putForm_eq (out : ByteArray) (form : List Term) :
    putForm out form = out ++ (putU64 .empty form.length
      ++ form.foldl (fun out term => out ++ termBytes term) .empty) := by
  have hstep : (fun out (term : Term) => putField (putU32 out term.slot) term.coefficient)
      = fun out term => out ++ termBytes term := by
    funext out term
    rw [putField, putU32, putLE_eq, putLE_eq out, termBytes, putField, putU32,
      ByteArray.append_assoc]
  rw [putForm, hstep, foldl_append_eq, putU64, putLE_eq, ByteArray.append_assoc]
  rfl

/-- **A linear form reads back**, if it has fewer than `2 ^ 64` terms and its slots are below
`2 ^ 32`. -/
theorem readsAt_form (form : List Term) (hlength : form.length < 2 ^ 64)
    (hslots : ∀ term ∈ form, term.slot < 2 ^ 32) :
    ReadsAt Reader.form (putForm .empty form) form := by
  have hterm : ∀ term ∈ form, ReadsAt (do
      let slot ← u32
      let coefficient ← field
      return ({ slot := slot, coefficient := coefficient } : Term)) (termBytes term) term := by
    intro term hmem
    refine readsAt_of_eq (readsAt_bind (readsAt_number (width := 4) (n := term.slot)
      (lt_of_lt_of_eq (hslots term hmem) (by decide)))
      (readsAt_of_eq (readsAt_map (fun c => ({ slot := term.slot, coefficient := c } : Term))
        (readsAt_field term.coefficient)) rfl)) ?_
    rfl
  have hmany := readsAt_many _ termBytes form hterm
  rw [putForm_eq, ByteArray.empty_append]
  unfold Reader.form
  refine readsAt_of_value_eq (readsAt_bind (readsAt_number (width := 8) (n := form.length)
      (lt_of_lt_of_eq hlength (by decide))) (readsAt_map (fun terms => terms.toList) hmany)) ?_
  simp

end Reader

end PQZcash.Hinoki.Relation
