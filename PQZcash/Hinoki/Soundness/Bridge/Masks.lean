module

public import Mathlib.Tactic.Ring
public import PQZcash.Hinoki.Bitz.Congruence

@[expose] public section

/-!
# The BitZ bridge: sums of set bits, and what a pad adds

The congruences of the BitZ reduction are equations between integers: the sum of the coefficients
of the set bits, among some terms, is a target plus a modulus times a quotient
(`PQZcash/Hinoki/Bitz/Congruence.lean`). The lemmas of the bridge read such an equation in a
field, where the modulus is zero. This file has what they share.

* `setSum` is the sum of the coefficients of the set bits.
* `integerAt` is the integer that a run of bits of the committed message holds: a slot's value,
  a limb, or a pad.
* `correction` is what a pad adds to an integer that was sent masked by it, so that the integer
  that the mask hides is what was sent plus the correction (`unmasked_eq`). The terms that the
  verifier gives the bits of a pad have the correction for sum (`cast_setSum_maskTerms`).
* `foldl_range'_induction` and `foldl_index_induction` are how the loops of the verifier are
  reasoned about: a property that every step keeps holds at the end.
-/

namespace PQZcash.Hinoki.Bitz.Bridge

open Finset

/-! ## Loops -/

/-- A property that each step of a loop over `0, …, n - 1` keeps holds at its end. -/
theorem foldl_range'_induction {σ : Type*} (f : σ → ℕ → σ) (P : ℕ → σ → Prop) (init : σ) (n : ℕ)
    (h0 : P 0 init) (hstep : ∀ j < n, ∀ s, P j s → P (j + 1) (f s j)) :
    P n (List.foldl f init (List.range' 0 n)) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add]
    exact hstep n (Nat.lt_succ_self n) _ (ih fun j hj => hstep j (Nat.lt_succ_of_lt hj))

/-- A property that each step of a loop over a list keeps holds at its end, where the property
may depend on the number of steps so far. -/
theorem foldl_index_induction {α σ : Type*} (f : σ → α → σ) (P : ℕ → σ → Prop) (init : σ)
    (l : List α) (h0 : P 0 init)
    (hstep : ∀ k a, l[k]? = some a → ∀ s, P k s → P (k + 1) (f s a)) :
    P l.length (l.foldl f init) := by
  induction l using List.reverseRecOn with
  | nil => exact h0
  | append_singleton l a ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton]
    refine hstep l.length a (by simp) _ (ih fun k b hb s hs => hstep k b ?_ s hs)
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).1]
    exact hb

/-! ## Sums over lists -/

/-- The sum of a function over a list is its sum over the places of the list. -/
theorem sum_map_eq_sum_range {α M : Type*} [AddCommMonoid M] (f : α → M) (l : List α) (d : α) :
    (l.map f).sum = ∑ i ∈ range l.length, f (l.getD i d) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
    simp [add_comm]

/-! ## The sum of the set bits -/

/-- The sum of the coefficients of the set bits, among the terms: the left side of a
congruence. -/
def setSum (bit : ℕ → Bool) (terms : List BitTerm) : ℕ :=
  (terms.map fun term => if bit term.bit then term.coefficient else 0).sum

/-- The sum of no terms is 0. -/
@[simp] theorem setSum_nil (bit : ℕ → Bool) : setSum bit [] = 0 := rfl

/-- The sum of a term and of more terms: the term's coefficient if its bit is set, and the sum of
the rest. -/
theorem setSum_cons (bit : ℕ → Bool) (term : BitTerm) (terms : List BitTerm) :
    setSum bit (term :: terms)
      = (if bit term.bit then term.coefficient else 0) + setSum bit terms := by
  simp [setSum]

/-- The sum of two lists of terms is the sum of their sums. -/
theorem setSum_append (bit : ℕ → Bool) (first second : List BitTerm) :
    setSum bit (first ++ second) = setSum bit first + setSum bit second := by
  simp [setSum]

/-- One more term adds its coefficient if its bit is set. -/
theorem setSum_push (bit : ℕ → Bool) (terms : Array BitTerm) (term : BitTerm) :
    setSum bit (terms.push term).toList
      = setSum bit terms.toList + if bit term.bit then term.coefficient else 0 := by
  simp [setSum]

/-- The sum of the set bits is at most the number of terms times a bound on the coefficients. -/
theorem setSum_le (bit : ℕ → Bool) {terms : List BitTerm} {bound : ℕ}
    (h : ∀ term ∈ terms, term.coefficient ≤ bound) : setSum bit terms ≤ terms.length * bound := by
  induction terms with
  | nil => simp
  | cons term terms ih =>
    have hterm := h term List.mem_cons_self
    have hrest := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    rw [setSum_cons, List.length_cons, Nat.succ_mul]
    split <;> omega

/-! ## Runs of bits -/

/-- The integer that the `n` bits of the committed message from `start` on hold, the first bit
the least significant. -/
def integerAt (bit : ℕ → Bool) (start n : ℕ) : ℕ := ofBits (fun i => bit (start + i)) n

/-- One more bit adds `2 ^ n` to the integer if the bit is set. -/
theorem integerAt_succ (bit : ℕ → Bool) (start n : ℕ) :
    integerAt bit start (n + 1) = integerAt bit start n + if bit (start + n) then 2 ^ n else 0 :=
  ofBits_succ _ _

/-- An integer of `n` bits is below `2 ^ n`. -/
theorem integerAt_lt (bit : ℕ → Bool) (start n : ℕ) : integerAt bit start n < 2 ^ n :=
  ofBits_lt _ _

/-- The integer of a run of bits is the integer of its first `a` bits, and `2 ^ a` times the
integer of the rest. -/
theorem integerAt_add (bit : ℕ → Bool) (start a b : ℕ) :
    integerAt bit start (a + b) = integerAt bit start a + 2 ^ a * integerAt bit (start + a) b := by
  induction b with
  | zero => simp [integerAt, ofBits]
  | succ b ih =>
    rw [← Nat.add_assoc, integerAt_succ, ih, integerAt_succ, Nat.add_assoc start a b]
    split <;> ring

/-- With no bit of a mask set in what was sent, the mask hides the integer of the pad. -/
theorem unmasked_zero (bit : ℕ → Bool) (start n : ℕ) :
    unmasked bit start n 0 = integerAt bit start n := by
  simp [unmasked, integerAt]

/-- **What a pad adds to what was sent.** The prover sent an integer masked by the `n` bits of
the committed message from `start` on. A set bit of the pad adds `2 ^ i` at its place `i` if
the bit that was sent is clear, and takes it away if that bit is set. -/
def correction (bit : ℕ → Bool) (start n masked : ℕ) : ℤ :=
  ∑ i ∈ range n, if bit (start + i) then (if masked.testBit i then -(2 ^ i : ℤ) else 2 ^ i) else 0

/-- One more bit adds its term to the correction: for a bit of the witness that is set, `2 ^ n` if
the bit that was sent is clear and `-2 ^ n` if it is set. -/
theorem correction_succ (bit : ℕ → Bool) (start n masked : ℕ) :
    correction bit start (n + 1) masked = correction bit start n masked
      + if bit (start + n) then (if masked.testBit n then -(2 ^ n : ℤ) else 2 ^ n) else 0 :=
  Finset.sum_range_succ _ _

/-- **The integer that a mask hides is what was sent plus what the pad adds**, for the low `n`
bits of what was sent. -/
theorem unmasked_eq (bit : ℕ → Bool) (start n masked : ℕ) :
    (unmasked bit start n masked : ℤ) = (masked % 2 ^ n : ℕ) + correction bit start n masked := by
  induction n with
  | zero => simp [unmasked, ofBits, correction, Nat.mod_one]
  | succ n ih =>
    rw [unmasked] at ih ⊢
    rw [ofBits_succ, correction_succ, Nat.mod_pow_succ, ← Nat.toNat_testBit]
    push_cast
    rw [ih]
    cases bit (start + n) <;> cases masked.testBit n <;> simp <;> ring

/-- In a ring, the integer that a mask hides is what was sent plus what the pad adds, for an
integer of `n` bits that was sent. -/
theorem cast_unmasked {R : Type*} [Ring R] (bit : ℕ → Bool) (start : ℕ) {n masked : ℕ}
    (h : masked < 2 ^ n) :
    ((unmasked bit start n masked : ℕ) : R)
      = (masked : R) + ((correction bit start n masked : ℤ) : R) := by
  have hcast := congrArg (Int.cast : ℤ → R) (unmasked_eq bit start n masked)
  rw [Nat.mod_eq_of_lt h] at hcast
  push_cast at hcast
  exact hcast

/-- With no bit set in what was sent, the pad adds its own integer. -/
theorem correction_zero (bit : ℕ → Bool) (start n : ℕ) :
    correction bit start n 0 = integerAt bit start n := by
  have h := unmasked_eq bit start n 0
  rw [unmasked_zero, Nat.zero_mod, Nat.cast_zero, zero_add] at h
  exact h.symm

/-- **The terms of a pad's bits sum to the correction.** If the term of bit `start + i` has, in
a ring, the coefficient `w * 2 ^ i` where the bit that was sent is clear and `-(w * 2 ^ i)`
where it is set, then the sum of the set bits is `w` times what the pad adds. -/
theorem cast_setSum_maskTerms {R : Type*} [CommRing R] (bit : ℕ → Bool) (start n masked : ℕ)
    (coefficient : ℕ → ℕ) (w : R)
    (h : ∀ i < n, (coefficient i : R) = if masked.testBit i then -(w * 2 ^ i) else w * 2 ^ i) :
    ((setSum bit ((List.range n).map fun i =>
        { bit := start + i, coefficient := coefficient i }) : ℕ) : R)
      = w * (correction bit start n masked : R) := by
  induction n with
  | zero => simp [correction]
  | succ n ih =>
    rw [List.range_succ, List.map_append, setSum_append, Nat.cast_add,
      ih fun i hi => h i (Nat.lt_succ_of_lt hi), correction_succ, List.map_cons, List.map_nil,
      setSum_cons, setSum_nil, Nat.add_zero]
    have hn := h n (Nat.lt_succ_self n)
    cases bit (start + n) <;> cases hsent : masked.testBit n <;> simp [hsent] at hn ⊢ <;>
      rw [hn] <;> ring

end PQZcash.Hinoki.Bitz.Bridge
