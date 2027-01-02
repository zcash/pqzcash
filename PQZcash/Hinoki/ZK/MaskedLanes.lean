module

public import PQZcash.Hinoki.ZK.LaneForest
public import PQZcash.Hinoki.ZK.Xor

@[expose] public section

/-!
# The lanes of masked integers: column folds and congruences

Rows 14 to 17 of `notes/schedule.md` send integers under XOR pads: the column folds and the
quotients of the integer congruences. For each, `pcs/bitz/mod.rs` builds a product tree whose
leaves read the committed bits and the masked integer, which is public. This file has those
trees as lanes of `LaneForest.lean`, and proves the integer equation of each lane from the
equation of the clear integer. It also has the bounds on the clear integers by counting terms.
The source is `zakura-core/common` at `aebabca8`.

## Objects

* `termSum b terms` is the sum of the weights of the terms whose bit is set, for a list of terms
  `(address, weight)`. `totalWeight terms` is the sum of all weights.
* `padLeaves c s m` are the leaves of the pad bits at the addresses `s + j`, for the masked word
  `m` and the scale `c`: the exponent of bit `j` is `c * 2 ^ j` if bit `j` of `m` is set, and
  `-(c * 2 ^ j)` otherwise (`pcs/bitz/mod.rs:303-311`, `integer_folds.rs:203-240`).
* `foldLane terms s m` is the lane of a column fold: the bits of the column with their weights, the
  pad leaves with scale one, and the root `g ^ m` (`pcs/bitz/mod.rs:508-534`, `587-596`).
* `Cong` is an integer congruence: terms, a modulus and a target. `Cong.Holds b` says that the sum
  of the terms is the target modulo the modulus, and `Cong.quotient b` is the quotient.
  `Cong.lane rows s m` is its lane for the masked quotient `m` (`pcs/bitz/mod.rs:271-314`).

## Results

* `foldLane_sum`: if the clear fold is `termSum b terms` and the pad bits are at `s + j`, the
  exponents of the lane sum to the masked fold.
* `Cong.lane_sum`: if the congruence holds, the clear quotient is `Cong.quotient b` and the pad
  bits are at `s + j`, the exponents of the lane sum to zero.
* `totalWeight_lt_of_weights`, `Cong.quotient_le`: a sum of `n` weights below `2 ^ a` is below
  `n * 2 ^ a`. The quotient of a congruence whose weights are at most the modulus is at most the
  number of terms.

## What is not here

That the Rust builds these leaves in this order, and that its clear integers are these sums and
quotients, is the reading of the cited lines. No theorem compares the model with the Rust.
-/

namespace PQZcash.Hinoki.ZK.Checks

/-! ## Weighted sums of bits -/

/-- The sum of the weights of the terms `(address, weight)` whose bit is set. -/
def termSum (b : ℕ → Bool) (terms : List (ℕ × ℕ)) : ℕ :=
  (terms.map fun t => if b t.1 then t.2 else 0).sum

/-- The sum of the weights of all terms. -/
def totalWeight (terms : List (ℕ × ℕ)) : ℕ :=
  (terms.map Prod.snd).sum

/-- A weighted sum of bits is at most the sum of the weights. -/
theorem termSum_le_total (b : ℕ → Bool) (terms : List (ℕ × ℕ)) :
    termSum b terms ≤ totalWeight terms := by
  induction terms with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    simp only [termSum, totalWeight, List.map_cons, List.sum_cons] at ih ⊢
    split <;> omega

/-- The sum of `n` weights that are at most `c` is at most `n * c`. -/
theorem totalWeight_le {terms : List (ℕ × ℕ)} {c : ℕ} (h : ∀ t ∈ terms, t.2 ≤ c) :
    totalWeight terms ≤ terms.length * c := by
  induction terms with
  | nil => simp [totalWeight]
  | cons t ts ih =>
    have h₁ := h t (List.mem_cons_self ..)
    have h₂ := ih fun t' ht' => h t' (List.mem_cons_of_mem _ ht')
    simp only [totalWeight, List.map_cons, List.sum_cons, List.length_cons] at h₂ ⊢
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- The sum over two lists of terms. -/
theorem termSum_append (b : ℕ → Bool) (s t : List (ℕ × ℕ)) :
    termSum b (s ++ t) = termSum b s + termSum b t := by
  simp [termSum]

/-- A weighted sum reads the bits at the addresses of its terms only. -/
theorem termSum_congr {b b' : ℕ → Bool} {terms : List (ℕ × ℕ)}
    (h : ∀ t ∈ terms, b t.1 = b' t.1) : termSum b terms = termSum b' terms := by
  unfold termSum
  congr 1
  exact List.map_congr_left fun t ht => by rw [h t ht]

/-- **A sum of `n` weights below `2 ^ a` fits `a` more bits than `n`.** If there are at most
`2 ^ r` terms and each weight is below `2 ^ a`, the weights sum to less than `2 ^ (a + r)`. For
the column folds `a = 64` and `r` is the logarithm of the number of rows. -/
theorem totalWeight_lt_of_weights {terms : List (ℕ × ℕ)} {a r : ℕ}
    (hlen : terms.length ≤ 2 ^ r) (hw : ∀ t ∈ terms, t.2 < 2 ^ a) :
    totalWeight terms < 2 ^ (a + r) := by
  by_cases hne : terms = []
  · rw [hne]
    exact Nat.two_pow_pos _
  · have h₂ := totalWeight_le (c := 2 ^ a - 1) fun t ht => Nat.le_sub_one_of_lt (hw t ht)
    have hpos : 0 < terms.length := List.length_pos_iff.mpr hne
    have ha : 0 < 2 ^ a := Nat.two_pow_pos a
    calc totalWeight terms ≤ terms.length * (2 ^ a - 1) := h₂
      _ < terms.length * 2 ^ a := Nat.mul_lt_mul_of_pos_left (by omega) hpos
      _ ≤ 2 ^ r * 2 ^ a := Nat.mul_le_mul_right _ hlen
      _ = 2 ^ (a + r) := by rw [pow_add, Nat.mul_comm]

/-! ## The column sums -/

/-- The terms of one product of a witness limb of `k` bits at `address` with a public digit `d`:
bit `j` of the limb has the weight `2 ^ j * d` (`fp64_bit_sumcheck.rs:138-148`). -/
def limbTerms (k address d : ℕ) : List (ℕ × ℕ) :=
  (List.range k).map fun j => (address + j, 2 ^ j * d)

/-- The weights of one limb product sum to `(2 ^ k - 1) * d`. -/
theorem totalWeight_limbTerms (k address d : ℕ) :
    totalWeight (limbTerms k address d) + d = 2 ^ k * d := by
  induction k with
  | zero => simp [limbTerms, totalWeight]
  | succ k ih =>
    simp only [limbTerms, totalWeight, List.range_succ, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ih ⊢
    have h2 : 2 ^ (k + 1) * d = 2 * (2 ^ k * d) := by ring
    omega

/-! ## The leaves of terms and of pad bits -/

/-- The leaves of a list of terms: the bit at each address with its weight as exponent. -/
def termLeaves (terms : List (ℕ × ℕ)) : List ExpLeaf :=
  terms.map fun t => .bit t.1 t.2

/-- The exponents of the leaves of a list of terms sum to the weighted sum of the bits. -/
theorem exponentSum_termLeaves (b : ℕ → Bool) (terms : List (ℕ × ℕ)) :
    exponentSum b (termLeaves terms) = (termSum b terms : ℤ) := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    simp only [exponentSum, termLeaves, termSum, List.map_cons, List.sum_cons,
      ExpLeaf.exponent] at ih ⊢
    rw [ih]
    split <;> simp

/-- The exponents of two lists of leaves. -/
theorem exponentSum_append (b : ℕ → Bool) (s t : List ExpLeaf) :
    exponentSum b (s ++ t) = exponentSum b s + exponentSum b t := by
  simp [exponentSum]

/-- Splitting a list of leaves keeps the sum of the exponents. -/
theorem exponentSum_take_add_drop (b : ℕ → Bool) (t : List ExpLeaf) (n : ℕ) :
    exponentSum b (t.take n) + exponentSum b (t.drop n) = exponentSum b t := by
  rw [← exponentSum_append, List.take_append_drop]

/-- The leaves of the pad bits of a masked word `m` at the addresses `s + j`, with the scale `c`.
The exponent of bit `j` is `-(c * Xor.coeff ℤ m j)`: `c * 2 ^ j` if bit `j` of `m` is set, and
`-(c * 2 ^ j)` otherwise. -/
def padLeaves (c : ℤ) (s : ℕ) {w : ℕ} (m : BitVec w) : List ExpLeaf :=
  List.ofFn fun j : Fin w => ExpLeaf.bit (s + j) (-(c * Xor.coeff ℤ m j))

/-- There is one pad leaf for each bit of the word. -/
theorem length_padLeaves (c : ℤ) (s : ℕ) {w : ℕ} (m : BitVec w) :
    (padLeaves c s m).length = w := by
  simp [padLeaves]

/-- The exponents of the pad leaves, when the bits at `s + j` are those of `pad`. -/
theorem exponentSum_padLeaves (b : ℕ → Bool) (c : ℤ) (s : ℕ) {w : ℕ} (m pad : BitVec w)
    (hb : ∀ j : Fin w, b (s + j) = pad.getLsbD j) :
    exponentSum b (padLeaves c s m) = -(c * ∑ j : Fin w, Xor.coeff ℤ m j * Xor.bit ℤ pad j) := by
  rw [exponentSum, padLeaves, List.map_ofFn, List.sum_ofFn, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp, ExpLeaf.exponent, hb j, Xor.bit]
  cases pad.getLsbD j <;> simp

/-- **The pad leaves undo the mask.** For the masked word `clear ^^^ pad` and the pad bits at
`s + j`, the exponents of the pad leaves sum to `c * (masked - clear)`. This is
`Xor.cast_toNat_xor` over the integers. -/
theorem exponentSum_padLeaves_masked (b : ℕ → Bool) (c : ℤ) (s : ℕ) {w : ℕ} (clear pad : BitVec w)
    (hb : ∀ j : Fin w, b (s + j) = pad.getLsbD j) :
    exponentSum b (padLeaves c s (clear ^^^ pad)) =
      c * (((clear ^^^ pad).toNat : ℤ) - (clear.toNat : ℤ)) := by
  have h := Xor.cast_toNat_xor ℤ (clear ^^^ pad) pad
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at h
  rw [exponentSum_padLeaves b c s _ pad hb]
  linear_combination c * h

/-! ## The lane of a column fold -/

/-- The lane of one column fold. In the block of the data lanes it has the bits of the column with
the weights of the rows. In the second block it has the pad leaves. Its root is `g` to the masked
fold `m`. -/
def foldLane (terms : List (ℕ × ℕ)) (s : ℕ) {w : ℕ} (m : BitVec w) : Lane :=
  ⟨termLeaves terms, padLeaves 1 s m, m.toNat⟩

/-- **The lane of a column fold satisfies its integer equation.** Let the clear fold be the
weighted sum `termSum b terms` (`hclear`), and let the pad bits be at the addresses `s + j`
(`hb`). Then the exponents of the lane sum to the masked fold. -/
theorem foldLane_sum (b : ℕ → Bool) (terms : List (ℕ × ℕ)) (s : ℕ) {w : ℕ} (clear pad : BitVec w)
    (hclear : clear.toNat = termSum b terms) (hb : ∀ j : Fin w, b (s + j) = pad.getLsbD j) :
    exponentSum b (foldLane terms s (clear ^^^ pad)).head +
      exponentSum b (foldLane terms s (clear ^^^ pad)).tail =
        (foldLane terms s (clear ^^^ pad)).root := by
  simp only [foldLane]
  rw [exponentSum_termLeaves, exponentSum_padLeaves_masked b 1 s clear pad hb, hclear]
  ring

/-- The lane of a column fold for a clear fold that fits its width. The clear fold is computed on
the bits `b₀`, and the lane is read on the bits `b`, which agree with `b₀` at the terms (`hterms`)
and hold the pad at `s + j` (`hb`). -/
theorem foldLane_sum_of_fits (b b₀ : ℕ → Bool) (terms : List (ℕ × ℕ)) (s : ℕ) {w : ℕ}
    (pad : BitVec w) (hfit : termSum b₀ terms < 2 ^ w) (hterms : ∀ t ∈ terms, b t.1 = b₀ t.1)
    (hb : ∀ j : Fin w, b (s + j) = pad.getLsbD j) :
    exponentSum b (foldLane terms s (BitVec.ofNat w (termSum b₀ terms) ^^^ pad)).head +
      exponentSum b (foldLane terms s (BitVec.ofNat w (termSum b₀ terms) ^^^ pad)).tail =
        (foldLane terms s (BitVec.ofNat w (termSum b₀ terms) ^^^ pad)).root :=
  foldLane_sum b terms s _ pad
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit, termSum_congr hterms]) hb

/-- The addresses of the leaves of terms are those of the terms. -/
theorem termLeaves_below {terms : List (ℕ × ℕ)} {B : ℕ} (h : ∀ t ∈ terms, t.1 < B) :
    ∀ l ∈ termLeaves terms, l.Below B := by
  intro l hl
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
  exact h t ht

/-- The addresses of the pad leaves are `s + j`. -/
theorem padLeaves_below (c : ℤ) (s : ℕ) {w : ℕ} (m : BitVec w) {B : ℕ} (h : s + w ≤ B) :
    ∀ l ∈ padLeaves c s m, l.Below B := by
  intro l hl
  simp only [padLeaves, List.mem_ofFn] at hl
  obtain ⟨j, rfl⟩ := hl
  have := j.isLt
  change s + j < B
  omega

/-- The addresses of the lane of a column fold. -/
theorem foldLane_below {terms : List (ℕ × ℕ)} (s : ℕ) {w : ℕ} (m : BitVec w) {B : ℕ}
    (h : ∀ t ∈ terms, t.1 < B) (hs : s + w ≤ B) :
    (∀ l ∈ (foldLane terms s m).head, l.Below B) ∧ ∀ l ∈ (foldLane terms s m).tail, l.Below B :=
  ⟨termLeaves_below h, padLeaves_below 1 s m hs⟩

/-- Each block of the lane of a column fold has at most `rows` leaves. -/
theorem foldLane_length {terms : List (ℕ × ℕ)} (s : ℕ) {w : ℕ} (m : BitVec w) {rows : ℕ}
    (h : terms.length ≤ rows) (hw : w ≤ rows) :
    (foldLane terms s m).head.length ≤ rows ∧ (foldLane terms s m).tail.length ≤ rows := by
  simp only [foldLane, termLeaves, List.length_map, length_padLeaves]
  exact ⟨h, hw⟩

/-! ## Integer congruences -/

/-- An integer congruence over the committed bits: the weighted sum of `terms` is `target` modulo
`modulus`. -/
structure Cong where
  /-- The terms `(address, weight)`. -/
  terms : List (ℕ × ℕ)
  /-- The modulus. -/
  modulus : ℕ
  /-- The target, a residue. -/
  target : ℕ

namespace Cong

/-- The congruence holds for the bits `b`. This is the prover's check `sum % modulus == target`
(`pcs/bitz/mod.rs:280-284`). -/
def Holds (c : Cong) (b : ℕ → Bool) : Prop :=
  termSum b c.terms % c.modulus = c.target

instance (c : Cong) (b : ℕ → Bool) : Decidable (c.Holds b) :=
  inferInstanceAs (Decidable (_ = _))

/-- The clear quotient `sum / modulus` (`pcs/bitz/mod.rs:285-289`). -/
def quotient (c : Cong) (b : ℕ → Bool) : ℕ :=
  termSum b c.terms / c.modulus

/-- A congruence that holds is an equation with its quotient. -/
theorem sum_eq {c : Cong} {b : ℕ → Bool} (h : c.Holds b) :
    termSum b c.terms = c.target + c.modulus * c.quotient b := by
  have := Nat.div_add_mod (termSum b c.terms) c.modulus
  rw [Holds] at h
  rw [quotient]
  omega

/-- **The quotient is at most the number of terms**, when each weight is at most the modulus.
So it fits its width when the number of terms is below `2 ^ width`. -/
theorem quotient_le (c : Cong) (b : ℕ → Bool) (hw : ∀ t ∈ c.terms, t.2 ≤ c.modulus) :
    c.quotient b ≤ c.terms.length :=
  Nat.div_le_of_le_mul (((termSum_le_total b c.terms).trans (totalWeight_le hw)).trans
    (Nat.mul_comm _ _).le)

/-- The leaves of the tree of a congruence for the masked quotient `m`, whose pad bits are at
`s + j`: the constant `g ^ -(target + modulus * m)`, the terms, and the pad leaves with the
modulus as scale (`pcs/bitz/mod.rs:293-311`). -/
def leaves (c : Cong) (s : ℕ) {w : ℕ} (m : BitVec w) : List ExpLeaf :=
  .const (-((c.target : ℤ) + c.modulus * m.toNat)) ::
    (termLeaves c.terms ++ padLeaves c.modulus s m)

/-- The tree of a congruence has one leaf for the constant, one for each term and one for each
bit of the quotient. -/
theorem length_leaves (c : Cong) (s : ℕ) {w : ℕ} (m : BitVec w) :
    (c.leaves s m).length = 1 + c.terms.length + w := by
  simp [leaves, termLeaves, length_padLeaves]
  omega

/-- The lane of a congruence: its first `rows` leaves in the block of the data lanes and the
others in the second block, with root one (`pcs/bitz/mod.rs:548-553`). -/
def lane (c : Cong) (rows s : ℕ) {w : ℕ} (m : BitVec w) : Lane :=
  ⟨(c.leaves s m).take rows, (c.leaves s m).drop rows, 0⟩

/-- **The lane of a congruence satisfies its integer equation.** Let the congruence hold for the
bits `b` (`h`), let the clear quotient be `c.quotient b` (`hclear`), and let the pad bits be at
the addresses `s + j` (`hb`). Then the exponents of the lane sum to zero, the exponent of its
root. -/
theorem lane_sum (c : Cong) (b : ℕ → Bool) (rows s : ℕ) {w : ℕ} (clear pad : BitVec w)
    (h : c.Holds b) (hclear : clear.toNat = c.quotient b)
    (hb : ∀ j : Fin w, b (s + j) = pad.getLsbD j) :
    exponentSum b (c.lane rows s (clear ^^^ pad)).head +
      exponentSum b (c.lane rows s (clear ^^^ pad)).tail = (c.lane rows s (clear ^^^ pad)).root := by
  simp only [lane]
  rw [exponentSum_take_add_drop, leaves]
  have hs : exponentSum b (.const (-((c.target : ℤ) + c.modulus * (clear ^^^ pad).toNat)) ::
      (termLeaves c.terms ++ padLeaves c.modulus s (clear ^^^ pad))) =
      -((c.target : ℤ) + c.modulus * (clear ^^^ pad).toNat) +
        exponentSum b (termLeaves c.terms ++ padLeaves c.modulus s (clear ^^^ pad)) := by
    simp [exponentSum, ExpLeaf.exponent]
  rw [hs, exponentSum_append, exponentSum_termLeaves,
    exponentSum_padLeaves_masked b c.modulus s clear pad hb, hclear, sum_eq h]
  push_cast
  ring

/-- Each block of the lane of a congruence has at most `rows` leaves, when the tree has at most
`2 * rows` leaves. The Rust prover stops otherwise (`pcs/bitz/mod.rs:545-547`). -/
theorem lane_length (c : Cong) (rows s : ℕ) {w : ℕ} (m : BitVec w)
    (h : 1 + c.terms.length + w ≤ 2 * rows) :
    (c.lane rows s m).head.length ≤ rows ∧ (c.lane rows s m).tail.length ≤ rows := by
  have := c.length_leaves s m
  simp only [lane, List.length_take, List.length_drop]
  omega

/-- The lane of a congruence for a clear quotient that fits its width. The congruence holds on
the bits `b₀`, and the lane is read on the bits `b`, which agree with `b₀` at the terms (`hterms`)
and hold the pad at `s + j` (`hb`). -/
theorem lane_sum_of_fits (c : Cong) (b b₀ : ℕ → Bool) (rows s : ℕ) {w : ℕ} (pad : BitVec w)
    (h : c.Holds b₀) (hfit : c.quotient b₀ < 2 ^ w) (hterms : ∀ t ∈ c.terms, b t.1 = b₀ t.1)
    (hb : ∀ j : Fin w, b (s + j) = pad.getLsbD j) :
    exponentSum b (c.lane rows s (BitVec.ofNat w (c.quotient b₀) ^^^ pad)).head +
      exponentSum b (c.lane rows s (BitVec.ofNat w (c.quotient b₀) ^^^ pad)).tail =
        (c.lane rows s (BitVec.ofNat w (c.quotient b₀) ^^^ pad)).root := by
  have hs : termSum b c.terms = termSum b₀ c.terms := termSum_congr hterms
  exact c.lane_sum b rows s _ pad (by rw [Holds, hs]; exact h)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit, quotient, quotient, hs]) hb

/-- The addresses of the lane of a congruence. -/
theorem lane_below (c : Cong) (rows s : ℕ) {w : ℕ} (m : BitVec w) {B : ℕ}
    (h : ∀ t ∈ c.terms, t.1 < B) (hs : s + w ≤ B) :
    (∀ l ∈ (c.lane rows s m).head, l.Below B) ∧ ∀ l ∈ (c.lane rows s m).tail, l.Below B := by
  have hall : ∀ l ∈ c.leaves s m, l.Below B := by
    intro l hl
    simp only [leaves, List.mem_cons, List.mem_append] at hl
    rcases hl with rfl | hl | hl
    · trivial
    · exact termLeaves_below h l hl
    · exact padLeaves_below _ s m hs l hl
  exact ⟨fun l hl => hall l (List.mem_of_mem_take hl), fun l hl => hall l (List.mem_of_mem_drop hl)⟩

end Cong

end PQZcash.Hinoki.ZK.Checks
