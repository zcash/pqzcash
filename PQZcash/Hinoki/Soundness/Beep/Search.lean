module

public import PQZcash.Fields.Binary128.Product

@[expose] public section

/-!
# A search through every message of a length

The extractor of the soundness theorems takes the committed message of a word: the message of
the word's list with given evaluations at given points (`Beep.committed` in
`PQZcash/Hinoki/Soundness/Beep.lean`). This file gives the search that finds it, as a function
that is computed: `findMessage f n` goes through every list of `n` field elements, and returns
one that `f` accepts, if there is one.

The search counts. An element of the field is a 128-bit word (`F128`), so it goes through the
numbers below `2 ^ 128` and reads each as the word with those bits (`fieldOfNat`). A list of
`n + 1` elements is searched for its head first, keeping a head for which the search of the
tail finds a list, and then for its tail. Nothing is held in memory but the counter and the
list built so far, and nothing goes through `Fintype F128`, whose instance is not computed.

This exhaustive search specifies the choice of a committed message. It
remains in the legacy extractor. The S1 extractor uses lane-by-lane list
decoding and returns the same choice by `Common.Decode.select_eq`.

Two properties are proved, and are all that the extractor uses: what the search returns is a
list of the length that `f` accepts (`findMessage_spec`), and if `f` accepts some list of the
length, the search returns one (`isSome_findMessage`).
-/

namespace PQZcash.Hinoki.Beep

open PQZcash.Fields BF128Ghash

/-- **The search below a bound**: the largest number below `k` that `f` accepts, if there is
one. It goes down from `k - 1` and stops at the first that `f` accepts. -/
def findBelow (f : ℕ → Bool) : ℕ → Option ℕ
  | 0 => none
  | k + 1 => if f k then some k else findBelow f k

/-- What the search below a bound returns is below the bound, and `f` accepts it. -/
theorem findBelow_spec {f : ℕ → Bool} : ∀ {k j : ℕ}, findBelow f k = some j → j < k ∧ f j = true
  | 0, _, h => by simp [findBelow] at h
  | k + 1, j, h => by
    unfold findBelow at h
    split at h
    · cases h
      exact ⟨Nat.lt_succ_self _, by assumption⟩
    · obtain ⟨hlt, hj⟩ := findBelow_spec h
      exact ⟨Nat.lt_succ_of_lt hlt, hj⟩

/-- If `f` accepts a number below the bound, the search below the bound finds one. -/
theorem isSome_findBelow {f : ℕ → Bool} : ∀ {k j : ℕ}, j < k → f j = true →
    (findBelow f k).isSome
  | 0, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | k + 1, j, hlt, hj => by
    unfold findBelow
    split
    · rfl
    · rename_i hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt | rfl
      · exact isSome_findBelow hlt hj
      · exact absurd hj hk

/-- Every element is the element of the number that its bits read, which is below `2 ^ 128`. -/
theorem fieldOfNat_toNat (a : F128) : fieldOfNat a.toBitVec.toNat = a := by
  simp [fieldOfNat]

/-- **The search through the field**: an element that `f` accepts, if there is one, found by
counting through the numbers below `2 ^ 128`. -/
def findF128 (f : F128 → Bool) : Option F128 :=
  (findBelow (fun k => f (fieldOfNat k)) (2 ^ 128)).map fieldOfNat

/-- What the search through the field returns, `f` accepts. -/
theorem findF128_spec {f : F128 → Bool} {a : F128} (h : findF128 f = some a) : f a = true := by
  unfold findF128 at h
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
  exact (findBelow_spec hk).2

/-- If `f` accepts an element, the search through the field finds one. -/
theorem isSome_findF128 {f : F128 → Bool} {a : F128} (ha : f a = true) :
    (findF128 f).isSome := by
  unfold findF128
  rw [Option.isSome_map]
  exact isSome_findBelow (j := a.toBitVec.toNat) a.toBitVec.isLt (by rwa [fieldOfNat_toNat])

/-- **The search through the lists of a length**: a list of `n` elements that `f` accepts, if
there is one. For `n + 1` elements it finds a head for which the search of the tail finds a list,
and then that list. -/
def findMessage (f : List F128 → Bool) : ℕ → Option (List F128)
  | 0 => if f [] then some [] else none
  | n + 1 =>
    match findF128 (fun a => (findMessage (fun tail => f (a :: tail)) n).isSome) with
    | some a => (findMessage (fun tail => f (a :: tail)) n).map (a :: ·)
    | none => none

/-- What the search through the lists of a length returns has that length, and `f` accepts
it. -/
theorem findMessage_spec : ∀ {n : ℕ} {f : List F128 → Bool} {message : List F128},
    findMessage f n = some message → message.length = n ∧ f message = true
  | 0, f, message, h => by
    unfold findMessage at h
    split at h
    · cases h
      exact ⟨rfl, by assumption⟩
    · cases h
  | n + 1, f, message, h => by
    unfold findMessage at h
    split at h
    · obtain ⟨tail, htail, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨hlength, hf⟩ := findMessage_spec htail
      exact ⟨by simp [hlength], hf⟩
    · cases h

/-- If `f` accepts a list of length `n`, the search through the lists of that length finds
one. -/
theorem isSome_findMessage : ∀ {n : ℕ} {f : List F128 → Bool} {message : List F128},
    message.length = n → f message = true → (findMessage f n).isSome
  | 0, f, message, hlength, hf => by
    rw [List.length_eq_zero_iff.1 hlength] at hf
    simp [findMessage, hf]
  | n + 1, f, message, hlength, hf => by
    obtain ⟨a, tail, rfl⟩ := List.exists_cons_of_length_eq_add_one hlength
    have htail : (findMessage (fun tail => f (a :: tail)) n).isSome :=
      isSome_findMessage (by simpa using hlength) hf
    unfold findMessage
    split
    · rename_i b hb
      rw [Option.isSome_map]
      exact findF128_spec hb
    · rename_i hnone
      have := isSome_findF128
        (f := fun a => (findMessage (fun tail => f (a :: tail)) n).isSome) htail
      rw [hnone] at this
      cases this

end PQZcash.Hinoki.Beep
