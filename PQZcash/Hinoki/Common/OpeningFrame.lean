module

public import PQZcash.Hinoki.Common.FramedHeader

@[expose] public section

/-!
# Grouping the opening messages

All grouping decisions preserve the concatenated payload. This includes
the split before the fold polynomial and the empty sibling frame. Once
the tags and widths are fixed, the concatenation determines the entries.
-/

namespace PQZcash.Hinoki.Common.Wire

open Transcript (Entry)

def formatOf (xs : History) := xs.map fun e => (e.tag, e.payload.length)

theorem entries_eq {xs ys : History} (shape : formatOf xs = formatOf ys)
    (eq : xs.flatMap Entry.payload = ys.flatMap Entry.payload) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [formatOf]
  | cons e xs ih =>
    cases ys with
    | nil => simp [formatOf] at shape
    | cons d ys =>
      obtain ⟨front, back⟩ := List.cons.inj shape
      obtain ⟨tag, width⟩ := Prod.mk.inj front
      rw [List.flatMap_cons, List.flatMap_cons] at eq
      obtain ⟨msg, rest⟩ := List.append_inj eq width
      have head : e = d := by
        cases e <;> cases d <;> simp [Entry.tag, Entry.payload] at tag msg ⊢ <;> exact msg
      rw [head, ih back rest]

theorem vectors_payload (k : ℕ) (xs : History) :
    (vectors k xs).flatMap Entry.payload = xs.flatMap Entry.payload := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons e xs =>
      rw [vectors]
      simp only [List.flatMap_cons, grouped, Entry.payload, ih,
        ← List.flatMap_append, List.take_append_drop]

private theorem group_payload (xs : History) (n : ℕ) :
    (grouped (xs.take n)).payload ++ (grouped (xs.drop n)).payload = xs.flatMap Entry.payload := by
  simp only [grouped, Entry.payload, ← List.flatMap_append, List.take_append_drop]

theorem openingBody_payload (p : Beep.Policy) (fuel nonces : ℕ)
    (xs : History) (enough : xs.length ≤ fuel) :
    (openingBody p fuel nonces xs).flatMap Entry.payload = xs.flatMap Entry.payload := by
  induction fuel generalizing nonces xs with
  | zero => cases xs <;> simp_all [openingBody]
  | succ fuel ih =>
    cases xs with
    | nil => rfl
    | cons e xs =>
      have h : xs.length ≤ fuel := Nat.le_of_succ_le_succ enough
      rw [openingBody]
      split
      · let test := fun x : Entry => x.tag == 0 && x.payload.length == e.payload.length
        let run := e :: xs.takeWhile test
        let rest := xs.drop (run.length - 1)
        have hr : rest.length ≤ fuel := by simp [rest]; omega
        have whole : run ++ rest = e :: xs := by
          have pre := List.takeWhile_prefix (l := xs) test
          obtain ⟨tail, ht⟩ := pre
          change (e :: xs.takeWhile test) ++ xs.drop ((xs.takeWhile test).length + 1 - 1) = _
          rw [Nat.add_sub_cancel, List.cons_append]
          have hh : xs.drop (xs.takeWhile test).length = tail := by
            conv => lhs; arg 2; rw [← ht]
            rw [List.drop_left]
          rw [hh, ht]
        have combined : run.flatMap Entry.payload ++
            (openingBody p fuel nonces rest).flatMap Entry.payload = (e :: xs).flatMap Entry.payload := by
          rw [ih _ _ hr, ← List.flatMap_append, whole]
        dsimp only
        split
        · rw [List.flatMap_cons, List.flatMap_cons, ← List.append_assoc, group_payload]
          exact combined
        · split
          · rw [List.flatMap_cons, List.flatMap_cons]
            exact combined
          · exact combined
      · rw [List.flatMap_cons, List.flatMap_cons, ih _ _ h]

theorem openingBody_inj {xs ys : History} {fuel fuel' nonces nonces' : ℕ} {p : Beep.Policy}
    (shape : formatOf xs = formatOf ys)
    (hx : xs.length ≤ fuel) (hy : ys.length ≤ fuel')
    (eq : openingBody p fuel nonces xs = openingBody p fuel' nonces' ys) : xs = ys := by
  apply entries_eq shape
  rw [← openingBody_payload p fuel nonces _ hx, ← openingBody_payload p fuel' nonces' _ hy, eq]

open PQZcash.Hinoki.Composition (Stages)

/-- The compact header binds the claim without any restriction on the
suffix shape. Recovering the suffix itself additionally uses its format. -/
theorem opening_input_inj {key : Key} {O O' : blake3.Tables} {params : Parameters}
    {s s' : Stages} {inputs bytes inputs' bytes' rows tail tail' a b}
    (h : Accepted O key inputs bytes params s) (h' : Accepted O' key inputs' bytes' params s')
    (hf : Fits (describe params.witnessWords s.switched))
    (hx : Sized (opening params.schedule.policy rows (withHeader params s.switched tail)))
    (hy : Sized (opening params.schedule.policy rows (withHeader params s'.switched tail')))
    (ha : Request a) (hb : Request b) (shape : formatOf tail = formatOf tail')
    (eq : input .opening (opening params.schedule.policy rows (withHeader params s.switched tail)) a =
      input .opening (opening params.schedule.policy rows (withHeader params s'.switched tail')) b) :
    withHeader params s.switched tail = withHeader params s'.switched tail' ∧ a = b := by
  obtain ⟨front, rest, rfl⟩ := opening_components h h' hf hx hy ha hb eq
  have t := openingBody_inj shape (by omega) (by omega) rest
  rw [withHeader, withHeader, front, t]
  exact ⟨rfl, rfl⟩

end PQZcash.Hinoki.Common.Wire
