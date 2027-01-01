module

public import Mathlib.Tactic.IntervalCases
public import PQZcash.Hinoki.Pallas

@[expose] public section

/-!
# The split lookup: what the equations of a query say

Hinoki's compiler lowers a lookup into a table of 1024 points to a point selection
(`split_lookup` in `halo2_proofs/src/plonk/hinoki/circuit/relation/split_lookup.rs`). A query has
an index of ten bits, in groups of three, three and four. For each group the witness has a slot
for the product of every subset of the group's bits, and the query adds to two equations, one for
each coordinate of the looked-up point, a sum over the table that is linear in the subsets of each
group. This file proves the algebra of that lowering: if the subsets' values are products of bits,
what the query adds is the table's point at the index that the bits give.

## The reading of a selection

The compiled circuit holds a selection as its coefficients and its queries
(`Relation.Selection`). What a query adds to its equations is not in the Lean relation, and halo2
has it in a test alone (`SplitSelection::evaluate`). It is defined here.

| Here | The Rust |
| --- | --- |
| `value`, `group` | `value` in `SplitSelection::evaluate` |
| `indicators` | `indicator` in `SplitSelection::evaluate` |
| `coefficient`, `entry` | `coefficients` in `split_lookup` |
| `selected` | what `SplitSelection::evaluate` adds to an equation |
| `Links`, `Lowered` | `subset_products`, `lookup_subsets`, `selection_slots` |

`indicators bits u` takes the values `u` of the subsets of a group to the group's indicators: the
indicator of a mask is the alternating sum of `u` over the subsets that contain the mask. It is a
linear form in the values of the subsets. `selected selection v row coordinate` is what the query
`row` adds to the equation of a coordinate, for the values `v` of the slots: the sum, over the
1024 indices, of the product of the three groups' indicators at the index's three masks and the
table's coordinate at the index. `evaluate` has the same sum with the high group on the other
side of a pairing, the monomial coefficients of the table against the values of the subsets.
`Hinoki/Soundness/Lookup/Evaluate.lean` transcribes it and proves that the two agree.

## The lemma

`selected_of_lowered`. Fix the values `v` of the slots, a query `row` and ten field elements
`β`, the bits of the index. Suppose that

* each `β i` is 0 or 1;
* in each group, the value of a subset with lowest bit `i` is the value of the subset without that
  bit, times the group's bit `i` (`Links`);
* the empty subsets of the middle and of the high group have the value 1.

Then, for each coordinate,
`selected selection v row coordinate = group v row.low 0 * entry selection (index β) coordinate`:
the value of the low group's empty subset, times the table's coordinate at the index
`∑ i < 10, β i * 2 ^ i`.

The compiler gives a query the equations `selected … 0 - x = 0` and `selected … 1 - y = 0`, for
the two coordinates `x` and `y` that the circuit looks up. The low group's empty subset is the
unit slot for the plain table, and the flag of the query for the tagged one. So the equations
hold only if `(x, y)` is the table's point at the index (`plain_of_equations`), and for the tagged
table only if the query is enabled with that point, or disabled with the index and both
coordinates zero (`tagged_of_equations`).

## What the lemma needs, and what enforces it

The three suppositions are `Lowered`, a hypothesis of the lemma. A circuit that `split_lookup`
compiled meets them for these reasons.

* The bits are bits because of the widths of their slots, and no equation says so. A bit of the
  index is a constant or a slot of one witness bit: `Compiler::bit` gives a view of one bit into
  the index's slot, and `subset_products` refuses an operand that is wider. A slot's value is the
  integer that its witness bits encode, so the index's value is `∑ i < 10, β i * 2 ^ i` in the
  field (`cast_number`).
* A link is an equation of the relation. Where both the subset without the bit and the bit are
  slots, `subset_products` adds a bit product, whose equation is
  `left * right - output = 0`, and the subset's slot is the output (`group_of_bitProduct`). The
  other links need no equation: a subset or a bit that is the constant 0 gives a subset with no
  slot, whose value is 0, a bit that is the constant 1 gives the same slot again, and a subset
  that is the constant 1 gives the bit's slot.
* An empty subset with the value 1 is the unit slot, which has the equation `1 - unit = 0`.

The Lean relation records the slots of a query and the bit products, and not which bit product
makes which subset, nor which slots are the bits. `Relation.parse` does not check it, and neither
does halo2's verifier: it is a property of the compiler. So `Lowered` stays a hypothesis here.

## What is proved

* `products_of_links`: linked subsets are products of the bits, times the empty subset's value.
* `indicators_of_products`: the indicators of such products are the products of `β i` over the
  bits that a mask has and of `1 - β i` over the others, times that value. No bit needs to be 0
  or 1 for this.
* `indicators_of_links`: with bits that are 0 or 1, a group's indicator is the empty subset's
  value at the mask that the bits give, and zero at every other mask.
* `selected_of_lowered`, `plain_of_equations`, `tagged_of_equations`: the lemma, and what the two
  equations of a query say.

Not proved here: that a compiled circuit meets `Lowered`, which is about halo2's compiler. That
`selected` is the sum that `SplitSelection::evaluate` computes is `getD_evaluate`, in
`Hinoki/Soundness/Lookup/Evaluate.lean`.
-/

namespace PQZcash.Hinoki.Pallas.Lookup

open CompElliptic.Fields.Pasta Finset

/-- The Pallas base field, which the slots' values are in. -/
local notation "Fp" => PallasBaseField

/-! ## The reading of a selection -/

/-- The value of a slot of a query, and zero where the query has no slot. -/
def value (v : ℕ → Fp) : Option ℕ → Fp
  | some slot => v slot
  | none => 0

/-- The value of a subset of a group's bits: the value of the subset's slot. A subset is the
number whose bits it has. -/
def group (v : ℕ → Fp) (slots : List (Option ℕ)) (subset : ℕ) : Fp :=
  value v (slots.getD subset none)

/-- One bit of the indicators: a mask without the bit loses the value of the mask with it. -/
def differ (bit : ℕ) (u : ℕ → Fp) (mask : ℕ) : Fp :=
  if mask / 2 ^ bit % 2 = 1 then u mask else u mask - u (mask + 2 ^ bit)

/-- **The indicators of a group** of `bits` bits, from the values `u` of its subsets: the
indicator of a mask is the alternating sum of `u` over the subsets that contain the mask, taken
one bit at a time. -/
def indicators : ℕ → (ℕ → Fp) → ℕ → Fp
  | 0, u => u
  | bits + 1, u => indicators bits (differ bits u)

/-- The indicator of the mask `101` of three bits: the subsets `101` and `111`. -/
example (u : ℕ → Fp) : indicators 3 u 5 = u 5 - u 7 := by
  simp [indicators, differ]

/-- The indicator of the empty mask of three bits: every subset, with the sign of its size. -/
example (u : ℕ → Fp) :
    indicators 3 u 0 = u 0 - u 1 - u 2 + u 3 - u 4 + u 5 + u 6 - u 7 := by
  simp [indicators, differ]
  ring

/-- A coefficient of a selection: for a pair of a low and a middle mask, a coordinate and a high
mask. The pair `low + 8 * middle` has 16 coefficients for each of its two coordinates. -/
def coefficient (selection : Relation.Selection) (pair coordinate upper : ℕ) : Fp :=
  selection.coefficients.getD (32 * pair + 16 * coordinate + upper) 0

/-- A coordinate of the table's point at an index: the index's low six bits are the pair, and
its high four the high mask. -/
def entry (selection : Relation.Selection) (index coordinate : ℕ) : Fp :=
  coefficient selection (index % 64) coordinate (index / 64)

/-- **What a query adds to the equation of a coordinate**, for the values `v` of the slots: the
sum over the pairs and the high masks of the product of the three groups' indicators and the
coefficient. -/
def selected (selection : Relation.Selection) (v : ℕ → Fp) (row : Relation.SelectionRow)
    (coordinate : ℕ) : Fp :=
  ∑ pair ∈ range 64,
    indicators 3 (group v row.low) (pair % 8) * indicators 3 (group v row.middle) (pair / 8)
      * ∑ upper ∈ range 16,
        coefficient selection pair coordinate upper * indicators 4 (group v row.high) upper

/-! ## Products of bits -/

/-- The product of the bits of a subset. -/
def subsetProduct (β : ℕ → Fp) (bits subset : ℕ) : Fp :=
  ∏ i ∈ range bits, if subset.testBit i then β i else 1

/-- The product, over the bits, of `β i` for a bit that the mask has and of `1 - β i` for one
that it lacks. For bits that are 0 or 1 it is 1 at the mask that the bits give, and 0 at the
others (`subsetIndicator_of_bits`). -/
def subsetIndicator (β : ℕ → Fp) (bits mask : ℕ) : Fp :=
  ∏ i ∈ range bits, if mask.testBit i then β i else 1 - β i

/-- The number that bits give: bit `i` counts `2 ^ i` if it is 1. -/
def number (β : ℕ → Fp) (bits : ℕ) : ℕ := ∑ i ∈ range bits, if β i = 1 then 2 ^ i else 0

/-- **The subsets of a group are linked.** The value of a subset with lowest bit `i` is the
value of the subset without that bit, times `β i`. This is how `subset_products` builds the
subsets, and each link is the equation of a bit product or holds without one. -/
def Links (u β : ℕ → Fp) (bits : ℕ) : Prop :=
  ∀ i < bits, ∀ rest < 2 ^ bits, rest % 2 ^ (i + 1) = 0 → u (rest + 2 ^ i) = u rest * β i

/-- A bit product whose equation holds gives the subset of its output slot the product of its
operands. -/
theorem group_of_bitProduct {v : ℕ → Fp} {slots : List (Option ℕ)}
    {product : Relation.BitProduct} {subset : ℕ}
    (hequation : v product.left * v product.right - v product.output = 0)
    (houtput : slots.getD subset none = some product.output) :
    group v slots subset = v product.left * v product.right := by
  rw [group, houtput, value]
  linear_combination -hequation

/-- A mask of one more bit is a mask and its top bit. -/
theorem exists_top_bit {bits mask : ℕ} (h : mask < 2 ^ (bits + 1)) :
    ∃ m t, m < 2 ^ bits ∧ t < 2 ∧ mask = m + 2 ^ bits * t := by
  refine ⟨mask % 2 ^ bits, mask / 2 ^ bits, Nat.mod_lt _ (Nat.two_pow_pos _), ?_,
    (Nat.mod_add_div _ _).symm⟩
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  rw [pow_succ] at h
  omega

/-- A product over the bits of a mask of one more bit is the product over the bits below, times
the factor of the top bit. -/
theorem prod_bits_succ (β γ : ℕ → Fp) (bits : ℕ) {m : ℕ} (hm : m < 2 ^ bits) {t : ℕ}
    (ht : t < 2) :
    ∏ i ∈ range (bits + 1), (if (m + 2 ^ bits * t).testBit i then β i else γ i)
      = (∏ i ∈ range bits, if m.testBit i then β i else γ i)
        * (if t = 1 then β bits else γ bits) := by
  rw [prod_range_succ]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hm]
    simp only [mem_range.mp hi, ↓reduceIte]
  · rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hm]
    interval_cases t <;> simp

/-- **Linked subsets are products.** The value of a subset is the value of the empty subset,
times the product of the subset's bits. -/
theorem products_of_links {u β : ℕ → Fp} {bits : ℕ} (h : Links u β bits) {subset : ℕ}
    (hsubset : subset < 2 ^ bits) : u subset = u 0 * subsetProduct β bits subset := by
  -- Take the low `k` bits off the subset, one at a time.
  have hk : ∀ k ≤ bits, u subset
      = u (subset / 2 ^ k * 2 ^ k) * ∏ i ∈ range k, if subset.testBit i then β i else 1 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hle
      have hsplit : subset / 2 ^ k * 2 ^ k
          = subset / 2 ^ (k + 1) * 2 ^ (k + 1) + subset / 2 ^ k % 2 * 2 ^ k := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]
        have hq := Nat.div_add_mod (subset / 2 ^ k) 2
        calc subset / 2 ^ k * 2 ^ k
            = (2 * (subset / 2 ^ k / 2) + subset / 2 ^ k % 2) * 2 ^ k := by rw [hq]
          _ = _ := by ring
      have hlink : u (subset / 2 ^ k * 2 ^ k) = u (subset / 2 ^ (k + 1) * 2 ^ (k + 1))
          * (if subset.testBit k then β k else 1) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, hsplit]
        rcases Nat.mod_two_eq_zero_or_one (subset / 2 ^ k) with h0 | h1
        · simp [h0]
        · simp only [h1, one_mul, decide_true, ↓reduceIte]
          exact h k (by omega) _ (lt_of_le_of_lt (Nat.div_mul_le_self _ _) hsubset)
            (Nat.mul_mod_left _ _)
      rw [ih (by omega), hlink, prod_range_succ]
      ring
  have := hk bits le_rfl
  rwa [Nat.div_eq_of_lt hsubset, Nat.zero_mul] at this

/-! ## The indicators of products -/

/-- The indicators of products, in a block of masks: if the values of the subsets of a block are
`e` times the products of the bits, the indicators of the block are `e` times the products of
`β i` or `1 - β i`. The block is what the bits above leave of the masks. -/
theorem indicators_block (β : ℕ → Fp) : ∀ (bits : ℕ) (u : ℕ → Fp) (e : Fp) (block : ℕ),
    (∀ subset < 2 ^ bits, u (subset + 2 ^ bits * block) = e * subsetProduct β bits subset) →
    ∀ mask < 2 ^ bits,
      indicators bits u (mask + 2 ^ bits * block) = e * subsetIndicator β bits mask
  | 0, u, e, block, h, mask, hmask => by
    have h0 := h mask hmask
    simp only [subsetProduct, subsetIndicator, range_zero, prod_empty, mul_one] at h0 ⊢
    exact h0
  | bits + 1, u, e, block, h, mask, hmask => by
    obtain ⟨m, t, hm, ht, rfl⟩ := exists_top_bit hmask
    have hpos : 0 < 2 ^ bits := Nat.two_pow_pos _
    have hindex : m + 2 ^ bits * t + 2 ^ (bits + 1) * block
        = m + 2 ^ bits * (t + 2 * block) := by ring
    -- The top bit leaves, in the block of `t`, products of the bits below.
    have hstep : ∀ subset < 2 ^ bits, differ bits u (subset + 2 ^ bits * (t + 2 * block))
        = e * (if t = 1 then β bits else 1 - β bits) * subsetProduct β bits subset := by
      intro subset hsubset
      have hbit : (subset + 2 ^ bits * (t + 2 * block)) / 2 ^ bits % 2 = t := by
        rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hsubset]
        omega
      have hone : subset + 2 ^ bits * 1 < 2 ^ (bits + 1) := by rw [pow_succ]; omega
      have hzero : subset + 2 ^ bits * 0 < 2 ^ (bits + 1) := by rw [pow_succ]; omega
      have h1 := h _ hone
      have h0 := h _ hzero
      rw [subsetProduct, prod_bits_succ β (fun _ => 1) bits hsubset (t := 1) (by norm_num)]
        at h1
      rw [subsetProduct, prod_bits_succ β (fun _ => 1) bits hsubset (t := 0) (by norm_num)]
        at h0
      unfold differ
      rw [hbit]
      interval_cases t
      · have e0 : subset + 2 ^ bits * (0 + 2 * block)
            = subset + 2 ^ bits * 0 + 2 ^ (bits + 1) * block := by ring
        have e1 : subset + 2 ^ bits * (0 + 2 * block) + 2 ^ bits
            = subset + 2 ^ bits * 1 + 2 ^ (bits + 1) * block := by ring
        rw [e1, e0, h0, h1]
        simp [subsetProduct]
        ring
      · have e1 : subset + 2 ^ bits * (1 + 2 * block)
            = subset + 2 ^ bits * 1 + 2 ^ (bits + 1) * block := by ring
        rw [e1, h1]
        simp [subsetProduct]
        ring
    rw [hindex]
    show indicators bits (differ bits u) _ = _
    rw [indicators_block β bits _ _ _ hstep m hm, subsetIndicator, subsetIndicator,
      prod_bits_succ β (fun i => 1 - β i) bits hm ht]
    ring

/-- **The indicators of products.** If the values of the subsets are `e` times the products of
the bits, the indicator of a mask is `e` times the product of `β i` over the bits that the mask
has and of `1 - β i` over the others. -/
theorem indicators_of_products {u β : ℕ → Fp} {e : Fp} {bits : ℕ}
    (h : ∀ subset < 2 ^ bits, u subset = e * subsetProduct β bits subset) {mask : ℕ}
    (hmask : mask < 2 ^ bits) : indicators bits u mask = e * subsetIndicator β bits mask := by
  have := indicators_block β bits u e 0 (by simpa using h) mask hmask
  simpa using this

/-! ## Bits that are bits -/

/-- One more bit adds its power of two, if it is 1. -/
theorem number_succ (β : ℕ → Fp) (bits : ℕ) :
    number β (bits + 1) = number β bits + if β bits = 1 then 2 ^ bits else 0 :=
  sum_range_succ _ _

/-- The number that `bits` bits give is below `2 ^ bits`. -/
theorem number_lt (β : ℕ → Fp) (bits : ℕ) : number β bits < 2 ^ bits := by
  induction bits with
  | zero => simp [number]
  | succ bits ih =>
    rw [number_succ, pow_succ]
    split <;> omega

/-- The number of the first `a + b` bits: the number of the first `a`, and `2 ^ a` times the
number of the `b` after them. -/
theorem number_add (β : ℕ → Fp) (a b : ℕ) :
    number β (a + b) = number β a + 2 ^ a * number (fun i => β (a + i)) b := by
  induction b with
  | zero => simp [number]
  | succ b ih =>
    rw [← Nat.add_assoc, number_succ, ih, number_succ, Nat.mul_add, pow_add]
    split <;> simp [Nat.add_assoc]

/-- The number that bits give, in the field, is the sum of the bits with their powers of two:
the value of a slot that holds them. -/
theorem cast_number {β : ℕ → Fp} : ∀ {bits : ℕ}, (∀ i < bits, β i = 0 ∨ β i = 1) →
    ((number β bits : ℕ) : Fp) = ∑ i ∈ range bits, β i * 2 ^ i
  | 0, _ => by simp [number]
  | bits + 1, h => by
    rw [number_succ, sum_range_succ, Nat.cast_add, cast_number fun i hi => h i (by omega)]
    rcases h bits (by omega) with h0 | h1
    · simp [h0]
    · simp [h1]

/-- **For bits that are 0 or 1, the product is an indicator**: 1 at the mask that the bits give,
and 0 at every other mask. -/
theorem subsetIndicator_of_bits {β : ℕ → Fp} : ∀ {bits : ℕ}, (∀ i < bits, β i = 0 ∨ β i = 1) →
    ∀ mask < 2 ^ bits, subsetIndicator β bits mask = if mask = number β bits then 1 else 0
  | 0, _, mask, hmask => by
    have : mask = 0 := by simpa using hmask
    simp [subsetIndicator, number, this]
  | bits + 1, hbits, mask, hmask => by
    obtain ⟨m, t, hm, ht, rfl⟩ := exists_top_bit hmask
    have ih := subsetIndicator_of_bits (fun i hi => hbits i (by omega)) m hm
    have hnumber := number_lt β bits
    rw [subsetIndicator, prod_bits_succ β (fun i => 1 - β i) bits hm ht]
    change subsetIndicator β bits m * _ = _
    rw [ih, number_succ]
    rcases hbits bits (by omega) with h0 | h1
    · interval_cases t
      · by_cases hmn : m = number β bits <;> simp [h0, hmn]
      · have hne : ¬(m + 2 ^ bits = number β bits) := by omega
        simp [h0, hne]
    · interval_cases t
      · have hne : ¬(m = number β bits + 2 ^ bits) := by omega
        simp [h1, hne]
      · by_cases hmn : m = number β bits <;> simp [h1, hmn]

/-- **The indicator of a group whose subsets are linked by bits**: the value of the empty subset
at the mask that the bits give, and zero at every other mask. -/
theorem indicators_of_links {u β : ℕ → Fp} {bits : ℕ} (hlinks : Links u β bits)
    (hbits : ∀ i < bits, β i = 0 ∨ β i = 1) {mask : ℕ} (hmask : mask < 2 ^ bits) :
    indicators bits u mask = if mask = number β bits then u 0 else 0 := by
  rw [indicators_of_products (fun subset hsubset => products_of_links hlinks hsubset) hmask,
    subsetIndicator_of_bits hbits mask hmask]
  split <;> simp

/-! ## The lemma -/

/-- **What the lowering needs of the values of the slots**, for a query and the ten bits `β` of
its index: the bits are bits, the subsets of each group are linked by the group's bits, and the
empty subsets of the middle and the high group have the value 1.

The module docstring says what enforces each for a circuit that `split_lookup` compiled: the
widths of the bits' slots, the equations of the bit products, and the equation of the unit slot.
The relation does not record which slots are the bits nor which bit product makes which subset,
so this is a hypothesis. -/
structure Lowered (v : ℕ → Fp) (row : Relation.SelectionRow) (β : ℕ → Fp) : Prop where
  /-- The bits of the index are bits. -/
  bits : ∀ i < 10, β i = 0 ∨ β i = 1
  /-- The subsets of the low three bits are linked. -/
  low : Links (group v row.low) β 3
  /-- The subsets of the middle three bits are linked. -/
  middle : Links (group v row.middle) (fun i => β (3 + i)) 3
  /-- The subsets of the high four bits are linked. -/
  high : Links (group v row.high) (fun i => β (6 + i)) 4
  /-- The empty subset of the middle bits is the unit. -/
  middle_unit : group v row.middle 0 = 1
  /-- The empty subset of the high bits is the unit. -/
  high_unit : group v row.high 0 = 1

/-- The index of a query: the number that its ten bits give. -/
def index (β : ℕ → Fp) : ℕ := number β 10

/-- The index, by the numbers of its three groups. -/
theorem index_split (β : ℕ → Fp) :
    index β = number β 3
      + 8 * (number (fun i => β (3 + i)) 3 + 8 * number (fun i => β (6 + i)) 4) := by
  have h1 := number_add β 3 7
  have h2 := number_add (fun i => β (3 + i)) 3 4
  have h3 : (fun i => β (3 + (3 + i))) = fun i => β (6 + i) :=
    funext fun i => by rw [← Nat.add_assoc]
  rw [h3] at h2
  rw [index, show (10 : ℕ) = 3 + 7 from rfl, h1, show (7 : ℕ) = 3 + 4 from rfl, h2]
  norm_num

/-- **The algebra of the lowering.** For values of the slots that meet `Lowered`, what a query
adds to the equation of a coordinate is the value of the low group's empty subset, times the
table's coordinate at the index that the bits give. -/
theorem selected_of_lowered (selection : Relation.Selection) {v : ℕ → Fp}
    {row : Relation.SelectionRow} {β : ℕ → Fp} (h : Lowered v row β) (coordinate : ℕ) :
    selected selection v row coordinate
      = group v row.low 0 * entry selection (index β) coordinate := by
  have hl := number_lt β 3
  have hm := number_lt (fun i => β (3 + i)) 3
  have hh := number_lt (fun i => β (6 + i)) 4
  -- The high indicators leave the coefficient at the high bits' number.
  have hinner : ∀ pair, ∑ upper ∈ range 16,
      coefficient selection pair coordinate upper * indicators 4 (group v row.high) upper
        = coefficient selection pair coordinate (number (fun i => β (6 + i)) 4) := by
    intro pair
    rw [sum_eq_single (number (fun i => β (6 + i)) 4)]
    · rw [indicators_of_links h.high (fun i hi => h.bits (6 + i) (by omega)) hh, h.high_unit]
      simp
    · intro upper hupper hne
      rw [indicators_of_links h.high (fun i hi => h.bits (6 + i) (by omega))
        (show upper < 2 ^ 4 from mem_range.mp hupper)]
      simp [hne]
    · intro hnot
      exact absurd (mem_range.mpr (show number (fun i => β (6 + i)) 4 < 16 from hh)) hnot
  -- The low and the middle indicators leave the pair of the two groups' numbers.
  have hpair : ∀ pair ∈ range 64,
      indicators 3 (group v row.low) (pair % 8) * indicators 3 (group v row.middle) (pair / 8)
          * ∑ upper ∈ range 16,
            coefficient selection pair coordinate upper * indicators 4 (group v row.high) upper
        = if pair = number β 3 + 8 * number (fun i => β (3 + i)) 3 then
            group v row.low 0
              * coefficient selection pair coordinate (number (fun i => β (6 + i)) 4)
          else 0 := by
    intro pair hpair
    have hlt : pair < 64 := mem_range.mp hpair
    rw [hinner, indicators_of_links h.low (fun i hi => h.bits i (by omega))
        (show pair % 8 < 2 ^ 3 by omega),
      indicators_of_links h.middle (fun i hi => h.bits (3 + i) (by omega))
        (show pair / 8 < 2 ^ 3 by omega), h.middle_unit]
    by_cases hlow : pair % 8 = number β 3
    · by_cases hmiddle : pair / 8 = number (fun i => β (3 + i)) 3
      · have hthis : pair = number β 3 + 8 * number (fun i => β (3 + i)) 3 := by omega
        rw [ite_eq_left hlow, ite_eq_left hmiddle, ite_eq_left hthis, mul_one]
      · have hthis : ¬(pair = number β 3 + 8 * number (fun i => β (3 + i)) 3) := by omega
        rw [ite_eq_right hmiddle, ite_eq_right hthis, mul_zero, zero_mul]
    · have hthis : ¬(pair = number β 3 + 8 * number (fun i => β (3 + i)) 3) := by omega
      rw [ite_eq_right hlow, ite_eq_right hthis, zero_mul, zero_mul]
  have hmem : number β 3 + 8 * number (fun i => β (3 + i)) 3 ∈ range 64 :=
    mem_range.mpr (by omega)
  have hindex := index_split β
  rw [selected, sum_congr rfl hpair, sum_ite_eq', ite_eq_left hmem, entry]
  congr 2 <;> omega

/-- **The equations of a query of the plain table**: `x` and `y` are the coordinates of the
table's point at the index. The low group's empty subset is the unit there. -/
theorem plain_of_equations (selection : Relation.Selection) {v : ℕ → Fp}
    {row : Relation.SelectionRow} {β : ℕ → Fp} (h : Lowered v row β)
    (hunit : group v row.low 0 = 1) {x y : Fp} (hx : selected selection v row 0 - x = 0)
    (hy : selected selection v row 1 - y = 0) :
    x = entry selection (index β) 0 ∧ y = entry selection (index β) 1 := by
  rw [selected_of_lowered selection h, hunit, one_mul, sub_eq_zero] at hx hy
  exact ⟨hx.symm, hy.symm⟩

/-- **The equations of a query of the tagged table.** The low group's empty subset is the
query's flag, a bit, and the compiler adds the equation `(1 - flag) * index = 0`. Then the query
is enabled and `x` and `y` are the coordinates of the table's point at the index, or it is
disabled and the index, `x` and `y` are zero: the table's row for a disabled query. -/
theorem tagged_of_equations (selection : Relation.Selection) {v : ℕ → Fp}
    {row : Relation.SelectionRow} {β : ℕ → Fp} (h : Lowered v row β)
    (hflag : group v row.low 0 = 0 ∨ group v row.low 0 = 1) {i x y : Fp}
    (hindex : (1 - group v row.low 0) * i = 0) (hx : selected selection v row 0 - x = 0)
    (hy : selected selection v row 1 - y = 0) :
    (group v row.low 0 = 1 ∧ x = entry selection (index β) 0 ∧ y = entry selection (index β) 1)
      ∨ (group v row.low 0 = 0 ∧ i = 0 ∧ x = 0 ∧ y = 0) := by
  rw [selected_of_lowered selection h, sub_eq_zero] at hx hy
  rcases hflag with h0 | h1
  · right
    rw [h0, zero_mul] at hx hy
    rw [h0, sub_zero, one_mul] at hindex
    exact ⟨h0, hindex, hx.symm, hy.symm⟩
  · left
    rw [h1, one_mul] at hx hy
    exact ⟨h1, hx.symm, hy.symm⟩

end PQZcash.Hinoki.Pallas.Lookup
