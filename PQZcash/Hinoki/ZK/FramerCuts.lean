module

public import PQZcash.Hinoki.ZK.OpenWorkLayout

@[expose] public section

/-!
# A framer that cuts the message of a step into strings of given lengths

The layout theorems hold for every short framer (`Framer.Short`), and until this file no framer
that gives the strings of the Rust prover was written. The Rust absorbs, before a sample or a
search, a list of strings: labels of items, values of the key, and the parts of the message of
the prover. How many strings, and of which lengths, is fixed by the step and by the key.

`Framer.cuts tbl` is the framer for a table `tbl` of lengths, one list for each step of a
stage: at a step it cuts the message of the prover into consecutive strings of the lengths of
that step. So a table is a concrete value of the parameters `f₁`, `f₂`, `f₃` of the statements
in the order of the Rust, and `Framer.cuts_short` is their hypothesis for it, for every table.

## What is and is not claimed

* `Framer.cuts_short`: the framer is short, whatever the table.
* `cutTo_lengths`: the strings have the lengths of the table, whatever the message; a message
  that is too short is filled with zero bytes, and what is left of a longer one is dropped.
* `flatten_cutTo`: when the message has the total length of the table, the strings are the
  message cut at these lengths, and nothing is filled or dropped.
* Not claimed: that a table is that of the Rust. The tables of the two circuits with captures
  are in `LayoutReplay.lean`; they are read from captures and are compared with captures by
  lengths. Nothing says that the message of the model prover at a step is the concatenation
  of the strings that the Rust absorbs there: that is a property of the serialisation `ser`
  of the games, a parameter, together with the table.
* A framer reads the message of its step and the blocks of the game so far. It does not read
  the earlier messages. A string of the Rust that is a function of earlier messages, and is
  not a part of the message of its step, is therefore outside what a table can give; the
  headers of a chain can read the earlier messages, a framer cannot.
-/

namespace PQZcash.Hinoki.ZK

/-- The message `a` cut into consecutive strings of the lengths `ns`. A string for which the
message has too few bytes left is filled with zero bytes, and the bytes after the last string
are dropped. With `a.length = ns.sum` neither happens (`flatten_cutTo`). -/
def cutTo : List ℕ → List UInt8 → List (List UInt8)
  | [], _ => []
  | n :: ns, a => (a.take n ++ List.replicate (n - a.length) 0) :: cutTo ns (a.drop n)

/-- **The strings of `cutTo` have the given lengths**, whatever the message. -/
theorem cutTo_lengths (ns : List ℕ) (a : List UInt8) :
    (cutTo ns a).map List.length = ns := by
  induction ns generalizing a with
  | nil => rfl
  | cons n ns ih =>
    simp only [cutTo, List.map_cons, List.length_append, List.length_take, List.length_replicate,
      ih, List.cons.injEq, and_true]
    omega

/-- **A message of the total length is cut and nothing else**: the strings of `cutTo`,
concatenated, are the message. -/
theorem flatten_cutTo (ns : List ℕ) (a : List UInt8) (h : a.length = ns.sum) :
    (cutTo ns a).flatten = a := by
  induction ns generalizing a with
  | nil =>
    have h0 : a.length = 0 := by simpa only [List.sum_nil] using h
    rw [List.length_eq_zero_iff.mp h0]
    rfl
  | cons n ns ih =>
    have hs : a.length = n + ns.sum := by simpa only [List.sum_cons] using h
    have hz : n - a.length = 0 := by omega
    have hd : (a.drop n).length = ns.sum := by
      rw [List.length_drop]
      omega
    simp only [cutTo, List.flatten_cons, hz, List.replicate_zero, List.append_nil, ih _ hd,
      List.take_append_drop]

/-- **The framer of a table of lengths.** `tbl` has one list of lengths for each step of a
stage, in the order of the schedule. With `left` steps left, the framer cuts the message into
strings of the lengths of step `tbl.length - left`, each length cut at `2 ^ 64 - 1`; at a step
past the table it absorbs nothing. It does not read the blocks. The table is meant to have as
many entries as the schedule has steps: nothing here asks it, and with another number the
lengths are read at other steps.

The strings have the lengths of the table whatever the message is (`cutTo`). A message with
fewer bytes than the step's total is filled with zero bytes, so the chain then absorbs zeros
that the prover did not send; the bytes of a longer message after the last string are
dropped, and at a step with no length the whole message is. The strings are the message, cut
and nothing else, only when it has exactly the total length of the step (`flatten_cutTo`). -/
def Framer.cuts (tbl : List (List ℕ)) : Framer := fun left a _ =>
  cutTo ((tbl.getD (tbl.length - left) []).map fun n => min n (2 ^ 64 - 1)) a

/-- **The framer of a table is short**, for every table: each string has a length of the
table cut at `2 ^ 64 - 1`. This is the hypothesis `hf₁`, `hf₂`, `hf₃` of the statements in the
order of the Rust. -/
theorem Framer.cuts_short (tbl : List (List ℕ)) : (Framer.cuts tbl).Short := by
  intro left a coins _ x hx
  have hl := cutTo_lengths ((tbl.getD (tbl.length - left) []).map fun n => min n (2 ^ 64 - 1)) a
  have hm : x.length ∈ (cutTo ((tbl.getD (tbl.length - left) []).map
      fun n => min n (2 ^ 64 - 1)) a).map List.length := List.mem_map_of_mem hx
  rw [hl] at hm
  obtain ⟨n, -, hn⟩ := List.mem_map.mp hm
  omega

end PQZcash.Hinoki.ZK
