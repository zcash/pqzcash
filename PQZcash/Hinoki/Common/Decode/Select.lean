module

public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.MinMax
public import PQZcash.Hinoki.Common.Decode.Interleave
public import PQZcash.Hinoki.Soundness.Beep.Analysis

@[expose] public section

/-!
# The same candidate as the exhaustive specification

The specification visits field elements in descending bit order. Taking
the lexicographic maximum of the decoded candidates preserves that choice
even on a binding collision. No new exceptional event is needed.
-/

namespace PQZcash.Hinoki.Common.Decode

open PQZcash.Fields PQZcash.Coding Beep Beep.Analysis

def priority (w : Message) : List ℕ := w.map fun a => a.toBitVec.toNat

private theorem priority_inj : Function.Injective priority := by
  intro a b h
  have eq (v : Message) : (priority v).map fieldOfNat = v := by
    simp [priority, List.map_map, Function.comp_def, fieldOfNat_toNat]
  rw [← eq a, ← eq b, h]

private theorem largest {f : ℕ → Bool} {j k i : ℕ}
    (found : findBelow f k = some j) (lt : i < k) (ok : f i = true) : i ≤ j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [findBelow] at found
    split at found
    · cases found; omega
    · next no =>
      apply ih found
      exact lt_of_le_of_ne (Nat.le_of_lt_succ lt) (fun e => no (e ▸ ok))

private theorem first_max {f : Message → Bool} {v w : Message} {n : ℕ}
    (found : findMessage f n = some w) (len : v.length = n) (ok : f v = true) :
    priority v ≤ priority w := by
  induction n generalizing f v w with
  | zero =>
    rw [List.length_eq_zero_iff.mp len, List.length_eq_zero_iff.mp (findMessage_spec found).1]
  | succ n ih =>
    obtain ⟨a, as, rfl⟩ := List.exists_cons_of_length_eq_add_one len
    let g := fun b => (findMessage (fun t => f (b :: t)) n).isSome
    have yes : g a = true := isSome_findMessage (by simpa using len) ok
    rw [findMessage] at found
    split at found
    · next b hb =>
      obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp found
      change findF128 g = some b at hb
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hb
      have le := largest hj a.toBitVec.isLt (by rwa [fieldOfNat_toNat])
      have bits : (fieldOfNat j).toBitVec.toNat = j := by
        change j % 2 ^ 128 = j
        exact Nat.mod_eq_of_lt (findBelow_spec hj).1
      simp only [priority, List.map_cons, bits]
      rcases le.eq_or_lt with eq | lt
      · subst j
        rw [fieldOfNat_toNat] at hbs
        exact List.cons_le_cons _ (ih hbs (by simpa using len) ok)
      · exact le_of_lt (List.cons_lt_cons_iff.mpr (.inl lt))
    · cases found

def eligible (p : Policy) (word : Fin (Johnson.firstCode p).positions → List F128)
    (points values : List F128) : List Message :=
  let s := setting p .first
  (prefixes s (Setting.lanesOf word) s.code.lanes).filter (isCandidate p word points values)

def select (p : Policy) (word : Fin (Johnson.firstCode p).positions → List F128)
    (points values : List F128) : Option Message :=
  (eligible p word points values).argmax priority

variable {p : Policy} {word : Fin (Johnson.firstCode p).positions → List F128}
  {points values : List F128}

theorem mem_eligible (h : Ranges p) (hk : 1 < 2 ^ (setting p .first).rank) (w : Message) :
    w ∈ eligible p word points values ↔ w ∈ candidates p word points values := by
  simp only [eligible, List.mem_filter, isCandidate_iff]
  refine ⟨And.right, fun hw => ⟨complete h.first hk ?_, hw⟩⟩
  obtain ⟨⟨len, ha⟩, _⟩ := hw
  obtain ⟨S, hs, ok⟩ := le_agreement_iff.mp ha
  refine ⟨?_, S, hs, fun i hi l hl => ?_⟩
  · rw [len, Code.lanes, ← pow_add, Setting.rank, Nat.sub_add_cancel h.first.lanes_le]
    rfl
  · rw [← Setting.getD_codeword _ _ _ hl]
    exact congrArg (fun row : List F128 => row.getD l 0) (ok i hi)

theorem select_eq (h : Ranges p) (hk : 1 < 2 ^ (setting p .first).rank) :
    select p word points values = committed p word points values := by
  unfold select
  cases eq : committed p word points values with
  | none =>
    rw [List.argmax_eq_none]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    have found := isSome_committed ((mem_eligible h hk w).mp hw)
    rw [eq] at found
    cases found
  | some w =>
    have mem := (mem_eligible h hk w).mpr (mem_candidates_of_committed eq)
    cases e : (eligible p word points values).argmax priority with
    | none => rw [List.argmax_eq_none.mp e] at mem; cases mem
    | some v =>
      have good := (mem_eligible h hk v).mp (List.argmax_mem e)
      exact congrArg some <| priority_inj <| le_antisymm
        (first_max eq good.1.1 (isCandidate_iff.mpr good)) (le_of_not_gt (List.not_lt_of_mem_argmax mem e))

end PQZcash.Hinoki.Common.Decode
