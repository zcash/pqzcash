import PQZcash.Hinoki.Bitz.Claim

/-!
# The BitZ reduction: what the leaves of a congruence multiply to

`PQZcash/Hinoki/Bitz/Claim.lean` computes the leaves of the product trees of the reduction: for
each congruence, and for the mask of each integer fold. This file proves what those leaves
mean, with the product of the field.

* **The images are powers of the generator.** The tables of powers hold the powers that they are
  said to hold (`getD_powerTables`), so the image of an integer `e` is `g ^ e`
  (`Powers.word_eq`, `Powers.power_eq`), and the image of `-e` is its inverse
  (`Powers.negative_mul`).
* **The leaves of a mask** turn the image of a masked integer into the image of the integer
  that the mask hides (`prod_maskLeaves`). The prover sends an integer masked by bits of the
  committed message: bit `i` of what is sent is bit `i` of the integer, flipped if the pad's bit
  is set. `unmasked` is the integer. So the lane of a fold, which holds the witness's own leaves
  and the leaves of the fold's mask, multiplies to the image of the masked fold exactly if the
  witness's fold is the integer that the mask hides (`fold_mul_prod_eq_iff`).
* **The leaves of a congruence multiply to 1 exactly if its integer equation holds**
  (`prod_congruence_eq_one_iff`): the sum of the coefficients of the set bits is the target
  plus the modulus times the quotient that the mask hides. One direction needs only that the
  generator's powers multiply as their exponents add. The other needs that the generator has
  the order `2 ^ 128 - 1` (`F128.orderOf_generator`), and that the integers are small, so that
  two sides that agree modulo `2 ^ 128 - 1` are the same.

Nothing here is about the product tree: that the claim which the reduction leaves says that
these products are what the verifier takes them to be is not proved.
-/

namespace PQZcash.Hinoki.Bitz

open PQZcash.Fields
open PQZcash.Fields.F128 (generator)

/-! ## The tables of powers -/

/-- Squaring `k` times is the power `2 ^ k`. -/
theorem iterate_square (b : F128) (k : ℕ) : (fun x : F128 => x * x)^[k] b = b ^ 2 ^ k := by
  induction k generalizing b with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, ← pow_two, ← pow_mul, pow_succ']

/-- The powers from `v` on, after the entries of a table, as a list. -/
theorem toList_powersFrom (b : F128) (count : ℕ) (v : F128) (table : Array F128) :
    (powersFrom (· * ·) b count v table).toList
      = table.toList ++ (List.range count).map fun i => v * b ^ i := by
  induction count generalizing v table with
  | zero => simp [powersFrom]
  | succ count ih =>
    rw [powersFrom, ih, Array.toList_push, List.append_assoc, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    simp only [List.singleton_append, pow_zero, mul_one, List.cons.injEq, true_and,
      List.append_cancel_left_eq]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, pow_succ']
    ring

/-- Entry `v` of the powers of `b` is `b ^ v`. -/
theorem getD_powersOf (b : F128) {count v : ℕ} (h : v < count) (d : F128) :
    (powersOf (· * ·) b count).getD v d = b ^ v := by
  have hlist : (powersOf (· * ·) b count).toList = (List.range count).map fun i => b ^ i := by
    simp [powersOf, toList_powersFrom]
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, hlist, List.getElem?_map,
    List.getElem?_range h, Option.map_some, Option.getD_some]

/-- **The tables hold the powers of the generator**: entry `v` of table `w`, for windows of `k`
bits, is `g ^ (2 ^ (k * w) * v)`. -/
theorem getD_powerTables {windows k w v : ℕ} (hw : w < windows) (hv : v < 2 ^ k) (d : F128) :
    ((powerTables (· * ·) windows k).getD w #[]).getD v d = generator ^ (2 ^ (k * w) * v) := by
  have htable : (powerTables (· * ·) windows k).getD w #[]
      = powersOf (· * ·) (generator ^ 2 ^ (k * w)) (2 ^ k) := by
    unfold powerTables
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range]
    simp only [hw, ↓reduceIte, Option.map_some, Option.getD_some]
    rw [iterate_square]
  rw [htable, getD_powersOf _ hv, ← pow_mul]

/-- The entry that a window of 16 bits of an exponent takes from the tables. -/
theorem window_eq (e : ℕ) {i : ℕ} (hi : i < 4) :
    ((powerTables (· * ·) 4 16).getD i #[]).getD ((e >>> (16 * i)) &&& 65535) 1
      = generator ^ (2 ^ (16 * i) * (e / 2 ^ (16 * i) % 2 ^ 16)) := by
  have hmask : (e >>> (16 * i)) &&& 65535 = e / 2 ^ (16 * i) % 2 ^ 16 := by
    have h65535 : (65535 : ℕ) = 2 ^ 16 - 1 := by norm_num
    rw [h65535, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  rw [hmask, getD_powerTables hi (Nat.mod_lt _ (by norm_num))]

/-- **The image of an integer below `2 ^ 64` is the power of the generator.** -/
theorem Powers.word_eq {e : ℕ} (h : e < 2 ^ 64) :
    (Powers.new (· * ·)).word (· * ·) e = generator ^ e := by
  have hdigits : 2 ^ (16 * 0) * (e / 2 ^ (16 * 0) % 2 ^ 16)
      + 2 ^ (16 * 1) * (e / 2 ^ (16 * 1) % 2 ^ 16)
      + (2 ^ (16 * 2) * (e / 2 ^ (16 * 2) % 2 ^ 16)
        + 2 ^ (16 * 3) * (e / 2 ^ (16 * 3) % 2 ^ 16)) = e := by
    have hlt : e < 18446744073709551616 := by simpa using h
    norm_num
    omega
  rw [Powers.word]
  simp only [Powers.new]
  rw [window_eq e (by norm_num : 0 < 4), window_eq e (by norm_num : 1 < 4),
    window_eq e (by norm_num : 2 < 4), window_eq e (by norm_num : 3 < 4), ← pow_add, ← pow_add,
    ← pow_add, hdigits]

/-- What the image of an integer carries after `n` of its bytes: the power of the generator to
the integer's low `n` bytes. -/
theorem power_fold (e n : ℕ) (hn : n ≤ 16) :
    (List.range n).foldl (fun total i =>
        let byte := (e >>> (8 * i)) &&& 255
        if byte = 0 then total
        else total * ((powerTables (· * ·) 16 8).getD i #[]).getD byte 1) 1
      = generator ^ (e % 2 ^ (8 * n)) := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    have hbyte : (e >>> (8 * n)) &&& 255 = e / 2 ^ (8 * n) % 2 ^ 8 := by
      have h255 : (255 : ℕ) = 2 ^ 8 - 1 := by norm_num
      rw [h255, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    have hstep : e % 2 ^ (8 * (n + 1))
        = e % 2 ^ (8 * n) + 2 ^ (8 * n) * (e / 2 ^ (8 * n) % 2 ^ 8) := by
      rw [Nat.mul_succ, pow_add, Nat.mod_mul]
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [hbyte, hstep]
    split
    · rename_i hzero
      rw [hzero, Nat.mul_zero, Nat.add_zero]
    · rw [getD_powerTables (by omega) (Nat.mod_lt _ (by norm_num)), ← pow_add]

/-- **The image of an integer below `2 ^ 128` is the power of the generator.** -/
theorem Powers.power_eq {e : ℕ} (h : e < 2 ^ 128) :
    (Powers.new (· * ·)).power (· * ·) e = generator ^ e := by
  have hfold := power_fold e 16 (le_refl 16)
  rw [show 8 * 16 = 128 from rfl, Nat.mod_eq_of_lt h] at hfold
  exact hfold

/-- **The negative image of an integer below `2 ^ 128` is the inverse of its image**: the two
multiply to the generator to the order of the group, which is 1. -/
theorem Powers.negative_mul {e : ℕ} (h : e < 2 ^ 128) :
    (Powers.new (· * ·)).negative (· * ·) e * generator ^ e = 1 := by
  have hlt : 2 ^ 128 - 1 - e < 2 ^ 128 := by omega
  have hsum : 2 ^ 128 - 1 - e + e = 2 ^ 128 - 1 := by omega
  rw [Powers.negative, Powers.power_eq hlt, ← pow_add, hsum, F128.generator_pow_card_sub_one]

/-! ## The value of a leaf -/

/-- The value of a leaf, for the bits of the committed message (`Factor::value`): the constant,
or `1 + coefficient` if the leaf's bit is set and 1 if not. -/
def Factor.value (f : Factor) (bit : ℕ → Bool) : F128 :=
  match f.bit with
  | some address => if bit address then 1 + f.coefficient else 1
  | none => f.coefficient

/-- A constant leaf has its constant for value. -/
theorem Factor.value_constant (value : F128) (bit : ℕ → Bool) :
    (Factor.constant value).value bit = value := rfl

/-- The leaf of a bit has `selected` for value if the bit is set, and 1 if not. -/
theorem Factor.value_ofBit (address : ℕ) (selected : F128) (bit : ℕ → Bool) :
    (Factor.ofBit address selected).value bit = if bit address then selected else 1 := by
  have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
  simp only [Factor.value, Factor.ofBit]
  split
  · linear_combination h2
  · rfl

/-! ## What a mask hides -/

/-- The integer whose bit `i` is `q i`, for `i` below `n`. -/
def ofBits (q : ℕ → Bool) (n : ℕ) : ℕ :=
  ((List.range n).map fun i => if q i then 2 ^ i else 0).sum

/-- One more bit of `ofBits`. -/
theorem ofBits_succ (q : ℕ → Bool) (n : ℕ) :
    ofBits q (n + 1) = ofBits q n + if q n then 2 ^ n else 0 := by
  simp [ofBits, List.range_succ]

/-- An integer of `n` bits is below `2 ^ n`. -/
theorem ofBits_lt (q : ℕ → Bool) (n : ℕ) : ofBits q n < 2 ^ n := by
  induction n with
  | zero => simp [ofBits]
  | succ n ih =>
    rw [ofBits_succ, pow_succ]
    split <;> omega

/-- **The integer that a mask hides.** The prover sent `masked`: an integer of `bits` bits, with
bit `i` flipped if bit `start + i` of the committed message is set. This is the integer. -/
def unmasked (bit : ℕ → Bool) (start bits masked : ℕ) : ℕ :=
  ofBits (fun i => masked.testBit i != bit (start + i)) bits

/-- **The leaves of a mask turn the image of what was sent into the image of what it hides**:
the product of the leaves, times the image of `unit` times the hidden integer, is the image of
`unit` times the low `n` bits of the masked integer. -/
theorem prod_maskLeaves (bit : ℕ → Bool) (unit start masked n : ℕ) (h : unit * 2 ^ n ≤ 2 ^ 128) :
    ((maskLeaves (· * ·) (Powers.new (· * ·)) unit start n masked).toList.map
        (·.value bit)).prod * generator ^ (unit * unmasked bit start n masked)
      = generator ^ (unit * (masked % 2 ^ n)) := by
  induction n with
  | zero => simp [maskLeaves, unmasked, ofBits, Nat.mod_one]
  | succ n ih =>
    have hdouble : unit * 2 ^ (n + 1) = 2 * (unit * 2 ^ n) := by rw [pow_succ]; ring
    have hhalf : unit * 2 ^ n < 2 ^ 128 ∧ unit * 2 ^ n ≤ 2 ^ 128 := by
      rw [hdouble] at h
      generalize unit * 2 ^ n = x at h
      norm_num at h ⊢
      omega
    have himage : unit <<< n < 2 ^ 128 := by
      rw [Nat.shiftLeft_eq]
      exact hhalf.1
    have hpower : (Powers.new (· * ·)).power (· * ·) (unit <<< n) = generator ^ (unit * 2 ^ n) := by
      rw [Powers.power_eq himage, Nat.shiftLeft_eq]
    have hnegative : (Powers.new (· * ·)).negative (· * ·) (unit <<< n)
        * generator ^ (unit * 2 ^ n) = 1 := by
      have hmul := Powers.negative_mul himage
      rw [show generator ^ (unit <<< n) = generator ^ (unit * 2 ^ n) by
        rw [Nat.shiftLeft_eq]] at hmul
      exact hmul
    have hprefix := ih hhalf.2
    simp only [maskLeaves, Array.toList_map, Array.toList_range, List.map_map] at hprefix ⊢
    rw [List.range_succ, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, Function.comp_apply, Factor.value_ofBit, unmasked,
      ofBits_succ, Nat.mod_pow_succ, ← Nat.toNat_testBit]
    rw [unmasked] at hprefix
    cases hpad : bit (start + n) <;> cases hsent : masked.testBit n
    · simpa using hprefix
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, bne_iff_ne, ne_eq, Bool.true_eq_false,
        not_false_eq_true, Bool.toNat_true, Nat.mul_add, pow_add]
      rw [← mul_assoc, hprefix]
    · simp only [↓reduceIte, Bool.false_eq_true, bne_iff_ne, ne_eq, Bool.false_eq_true,
        not_false_eq_true, Bool.toNat_false, Nat.mul_zero, Nat.add_zero, Nat.mul_add, pow_add]
      calc _ = (_ * generator ^ (unit * ofBits _ n))
            * ((Powers.new (· * ·)).negative (· * ·) (unit <<< n)
              * generator ^ (unit * 2 ^ n)) := by
            ring
        _ = _ := by rw [hprefix, hnegative, mul_one]
    · simp only [↓reduceIte, bne_self_eq_false, Bool.false_eq_true, Nat.add_zero,
        Bool.toNat_true, Nat.mul_one, Nat.mul_add, pow_add, hpower]
      calc _ = (_ * generator ^ (unit * ofBits _ n)) * generator ^ (unit * 2 ^ n) := by ring
        _ = _ := by rw [hprefix]

/-- **The leaves of a fold's mask**: with the image of the integer that the mask hides, they
multiply to the image of the masked fold that the prover sent. -/
theorem prod_foldLeaves (bit : ℕ → Bool) {start bits masked : ℕ} (hbits : bits ≤ 128)
    (hmasked : masked < 2 ^ bits) :
    ((maskLeaves (· * ·) (Powers.new (· * ·)) 1 start bits masked).toList.map
        (·.value bit)).prod * generator ^ unmasked bit start bits masked
      = generator ^ masked := by
  have h := prod_maskLeaves bit 1 start masked bits
    (by rw [Nat.one_mul]; exact Nat.pow_le_pow_right (by norm_num) hbits)
  rwa [Nat.one_mul, Nat.one_mul, Nat.mod_eq_of_lt hmasked] at h

/-- **What a fold's lane says.** The lane of a fold holds the witness's own leaves, which
multiply to the image of the fold `s`, and the leaves of the fold's mask. Their product is the
image of the masked fold that the prover sent exactly if `s` is the integer that the mask
hides, for a fold below the order of the group and a mask of fewer than 128 bits. -/
theorem fold_mul_prod_eq_iff (bit : ℕ → Bool) {start bits masked s : ℕ} (hbits : bits < 128)
    (hmasked : masked < 2 ^ bits) (hs : s < 2 ^ 128 - 1) :
    generator ^ s * ((maskLeaves (· * ·) (Powers.new (· * ·)) 1 start bits masked).toList.map
        (·.value bit)).prod = generator ^ masked
      ↔ s = unmasked bit start bits masked := by
  have hne : generator ≠ 0 := by decide +kernel
  have hleaves := prod_foldLeaves bit (Nat.le_of_lt hbits) hmasked (start := start)
  have hprod : ((maskLeaves (· * ·) (Powers.new (· * ·)) 1 start bits masked).toList.map
      (·.value bit)).prod ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hleaves
    exact pow_ne_zero masked hne hleaves.symm
  have hhidden : unmasked bit start bits masked < 2 ^ 128 - 1 := by
    have hlt := ofBits_lt (fun i => masked.testBit i != bit (start + i)) bits
    have hpow : 2 ^ bits ≤ 2 ^ 127 := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [unmasked]
    norm_num at hpow ⊢
    omega
  rw [← hleaves, mul_comm, mul_right_inj' hprod, F128.generator_pow_eq_pow_iff]
  exact ⟨fun h => Nat.ModEq.eq_of_lt_of_lt h hs hhidden, fun h => h ▸ Nat.ModEq.refl _⟩

/-! ## The congruences -/

/-- The leaves of the terms of a congruence multiply to the image of the sum of the coefficients
of the set bits. -/
theorem prod_termLeaves (bit : ℕ → Bool) (terms : List BitTerm)
    (h : ∀ term ∈ terms, term.coefficient < 2 ^ 64) :
    (terms.map fun term =>
        (Factor.ofBit term.bit ((Powers.new (· * ·)).word (· * ·) term.coefficient)).value
          bit).prod
      = generator ^ (terms.map fun term => if bit term.bit then term.coefficient else 0).sum := by
  induction terms with
  | nil => simp
  | cons term rest ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, pow_add,
      ih fun t ht => h t (List.mem_cons_of_mem _ ht), Factor.value_ofBit,
      Powers.word_eq (h term List.mem_cons_self)]
    split <;> simp

/-- The sum of the coefficients of the set bits is at most the sum of all of them. -/
theorem sum_set_le (bit : ℕ → Bool) (terms : List BitTerm) :
    (terms.map fun term => if bit term.bit then term.coefficient else 0).sum
      ≤ (terms.map (·.coefficient)).sum := by
  induction terms with
  | nil => simp
  | cons term rest ih =>
    simp only [List.map_cons, List.sum_cons]
    split <;> omega

/-- **The leaves of a congruence multiply to 1 exactly if its integer equation holds**, for any
bits of the committed message: the sum of the coefficients of the set bits is the target plus
the modulus times the quotient that the mask hides. The integers have to be small: the
coefficients below `2 ^ 64`, the masked quotient below `2 ^ 24`, and both sides of the equation
below the order of the group. -/
theorem prod_congruence_eq_one_iff (bit : ℕ → Bool) {terms : Array BitTerm}
    {target modulus pad masked : ℕ} (hcoefficients : ∀ term ∈ terms, term.coefficient < 2 ^ 64)
    (hleft : (terms.toList.map (·.coefficient)).sum + modulus * 2 ^ 24 < 2 ^ 128 - 1)
    (hright : target + 2 * (modulus * 2 ^ 24) < 2 ^ 128 - 1) (hmasked : masked < 2 ^ 24) :
    ((congruence (· * ·) (Powers.new (· * ·)) terms target modulus pad masked).toList.map
        (·.value bit)).prod = 1
      ↔ (terms.toList.map fun term => if bit term.bit then term.coefficient else 0).sum
        = target + modulus * unmasked bit pad 24 masked := by
  have hne : generator ≠ 0 := by decide +kernel
  have hquotient : unmasked bit pad 24 masked < 2 ^ 24 := ofBits_lt _ _
  have hsum := sum_set_le bit terms.toList
  have hsent : modulus * masked ≤ modulus * 2 ^ 24 := Nat.mul_le_mul_left _ (Nat.le_of_lt hmasked)
  have hhidden : modulus * unmasked bit pad 24 masked ≤ modulus * 2 ^ 24 :=
    Nat.mul_le_mul_left _ (Nat.le_of_lt hquotient)
  have hmask := prod_maskLeaves bit modulus pad masked 24 (by omega)
  rw [Nat.mod_eq_of_lt hmasked] at hmask
  have hterms := prod_termLeaves bit terms.toList fun term ht =>
    hcoefficients term (Array.mem_toList_iff.mp ht)
  have hconstant := Powers.negative_mul (e := target + modulus * masked) (by omega)
  have hprod :
      ((congruence (· * ·) (Powers.new (· * ·)) terms target modulus pad masked).toList.map
          (·.value bit)).prod
          * generator ^ (target + modulus * masked + modulus * unmasked bit pad 24 masked)
        = generator ^ ((terms.toList.map fun term =>
            if bit term.bit then term.coefficient else 0).sum + modulus * masked) := by
    simp only [congruence, Array.toList_append, List.map_append, List.prod_append,
      Array.toList_map, List.map_map]
    rw [show ((#[Factor.constant ((Powers.new (· * ·)).negative (· * ·)
          (target + modulus * masked))] : Array Factor).toList.map (·.value bit)).prod
        = (Powers.new (· * ·)).negative (· * ·) (target + modulus * masked) by
      simp [Factor.value_constant]]
    have hterms' : (terms.toList.map ((fun f : Factor => f.value bit) ∘ fun term : BitTerm =>
          Factor.ofBit term.bit ((Powers.new (· * ·)).word (· * ·) term.coefficient))).prod
        = generator ^ (terms.toList.map fun term =>
            if bit term.bit then term.coefficient else 0).sum := hterms
    rw [hterms', pow_add, pow_add, pow_add]
    calc _ = ((Powers.new (· * ·)).negative (· * ·) (target + modulus * masked)
            * (generator ^ target * generator ^ (modulus * masked)))
          * generator ^ (terms.toList.map fun term =>
              if bit term.bit then term.coefficient else 0).sum
          * (((maskLeaves (· * ·) (Powers.new (· * ·)) modulus pad 24 masked).toList.map
              (·.value bit)).prod * generator ^ (modulus * unmasked bit pad 24 masked)) := by ring
      _ = _ := by rw [← pow_add, hconstant, hmask, one_mul]
  rw [← mul_eq_right₀ (pow_ne_zero (target + modulus * masked
    + modulus * unmasked bit pad 24 masked) hne), hprod, F128.generator_pow_eq_pow_iff]
  constructor
  · intro h
    have heq := Nat.ModEq.eq_of_lt_of_lt h (by omega) (by omega)
    omega
  · intro h
    rw [h]
    exact (congrArg _ (by ring)).mpr (Nat.ModEq.refl _)

end PQZcash.Hinoki.Bitz

namespace PQZcash.Hinoki

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Fields.F128 (generator)

/-! ## In an accepted stage

An accepted stage read masked folds and masked quotients in their ranges (`Bitz.Read`), which is
what the two statements above ask of what was sent. For the three fingerprints of the Pallas
bridge, whose terms are residues of the primes, the rest of what the statement of a congruence
asks holds as well (`Key.fingerprint_of_bitzReductionWithin`). For the two congruences of the
terminal it is left to the caller: their terms are computed in a loop, of which nothing is
proved here. -/

/-- **What the lane of a fold says, in an accepted stage**, for a grid of fewer than `2 ^ 64`
rows: with the witness's own leaves, which multiply to the image of a fold `s` below the order
of the group, the leaves of the mask of a fold that was read multiply to the image of what was
read exactly if `s` is the integer that the mask hides. -/
theorem Key.fold_of_bitzReductionWithin {O : blake3.Tables} {key : Key} {attempts : ℕ}
    {pallas : Pallas.Claim} {terminal : BitSumcheck.Terminal} {proof : Proof}
    {circuit : Transcript} {layout : BitzLayout} {reduction : Bitz.Reduction}
    (hlayout : key.bitz? = some layout) (hrows : layout.grid.logRows < 64)
    (h : (key.bitzReductionWithin attempts pallas terminal proof circuit).runTables O
      = some (.ok reduction))
    (bit : ℕ → Bool) {masked : ℕ} (hfold : masked ∈ reduction.exchange.messages.folds)
    (start : ℕ) {s : ℕ} (hs : s < 2 ^ 128 - 1) :
    generator ^ s
        * ((Bitz.maskLeaves (· * ·) (Bitz.Powers.new (· * ·)) 1 start layout.foldBits
          masked).toList.map (·.value bit)).prod = generator ^ masked
      ↔ s = Bitz.unmasked bit start layout.foldBits masked :=
  Bitz.fold_mul_prod_eq_iff bit (by unfold BitzLayout.foldBits; omega)
    ((Key.of_bitzReductionWithin hlayout h).1.folds_lt masked hfold) hs

/-- **What a congruence says, in an accepted stage**: for a masked quotient that was read, and
terms, a target and a modulus that are small, the leaves of the congruence multiply to 1 exactly
if its integer equation holds with the quotient that the mask hides. -/
theorem Key.congruence_of_bitzReductionWithin {O : blake3.Tables} {key : Key} {attempts : ℕ}
    {pallas : Pallas.Claim} {terminal : BitSumcheck.Terminal} {proof : Proof}
    {circuit : Transcript} {layout : BitzLayout} {reduction : Bitz.Reduction}
    (hlayout : key.bitz? = some layout)
    (h : (key.bitzReductionWithin attempts pallas terminal proof circuit).runTables O
      = some (.ok reduction))
    (bit : ℕ → Bool) {masked : ℕ} (hquotient : masked ∈ reduction.exchange.messages.quotients)
    {terms : Array Bitz.BitTerm} {target modulus : ℕ} (pad : ℕ)
    (hcoefficients : ∀ term ∈ terms, term.coefficient < 2 ^ 64)
    (hleft : (terms.toList.map (·.coefficient)).sum + modulus * 2 ^ 24 < 2 ^ 128 - 1)
    (hright : target + 2 * (modulus * 2 ^ 24) < 2 ^ 128 - 1) :
    ((Bitz.congruence (· * ·) (Bitz.Powers.new (· * ·)) terms target modulus pad
        masked).toList.map (·.value bit)).prod = 1
      ↔ (terms.toList.map fun term => if bit term.bit then term.coefficient else 0).sum
        = target + modulus * Bitz.unmasked bit pad 24 masked :=
  Bitz.prod_congruence_eq_one_iff bit hcoefficients hleft hright
    ((Key.of_bitzReductionWithin hlayout h).1.quotients_lt masked hquotient)

/-- The coefficients of a fingerprint's terms are below its prime. -/
theorem Bitz.coefficient_lt_of_mem_fingerprintTerms {bridge : Bitz.Equation}
    {pad announced prime : ℕ} (hprime : 0 < prime) {term : Bitz.BitTerm}
    (h : term ∈ Bitz.fingerprintTerms bridge pad announced prime) : term.coefficient < prime := by
  simp only [Bitz.fingerprintTerms, Array.mem_append, Array.mem_map, Array.mem_range] at h
  rcases h with ⟨source, -, rfl⟩ | ⟨j, -, rfl⟩
  · exact Nat.mod_lt _ hprime
  · dsimp only
    split <;> exact Nat.mod_lt _ hprime

/-- **What a fingerprint says, in an accepted stage**, for a grid of at most `2 ^ 32` rows. For
each of the three primes, the leaves of its fingerprint multiply to 1 exactly if the sum of the
coefficients of the set bits, among the terms of the fingerprint, is the fingerprint's target
plus the prime times the quotient that its mask hides. Here every hypothesis of
`Bitz.prod_congruence_eq_one_iff` is discharged: the coefficients and the target are residues
of a prime of 64 bits, the masked quotient is in its range, and the terms are no more than the
product tree holds. -/
theorem Key.fingerprint_of_bitzReductionWithin {O : blake3.Tables} {key : Key} {attempts : ℕ}
    {pallas : Pallas.Claim} {terminal : BitSumcheck.Terminal} {proof : Proof}
    {circuit : Transcript} {layout : BitzLayout} {reduction : Bitz.Reduction}
    (hlayout : key.bitz? = some layout) (hrows : layout.grid.logRows ≤ 32)
    (h : (key.bitzReductionWithin attempts pallas terminal proof circuit).runTables O
      = some (.ok reduction))
    (bit : ℕ → Bool) {prime index : ℕ}
    (hprime : reduction.exchange.messages.primes[index]? = some prime) :
    ((Bitz.congruence (· * ·) (Bitz.Powers.new (· * ·))
          (Bitz.fingerprintTerms
            (Bitz.pallasBridge layout (Bitz.Inputs.of layout.grid pallas terminal proof.bits))
            layout.quotientStart reduction.exchange.messages.bridgeQuotient prime)
          (((Bitz.pallasBridge layout
              (Bitz.Inputs.of layout.grid pallas terminal proof.bits)).target % prime
            + Bitz.pallasModulus % prime * reduction.exchange.messages.bridgeQuotient) % prime)
          prime (layout.quotientStart + 64 * (1 + index))
          (reduction.exchange.messages.quotients.getD index 0)).toList.map (·.value bit)).prod = 1
      ↔ ((Bitz.fingerprintTerms
            (Bitz.pallasBridge layout (Bitz.Inputs.of layout.grid pallas terminal proof.bits))
            layout.quotientStart reduction.exchange.messages.bridgeQuotient prime).toList.map
          fun term => if bit term.bit then term.coefficient else 0).sum
        = ((Bitz.pallasBridge layout
              (Bitz.Inputs.of layout.grid pallas terminal proof.bits)).target % prime
            + Bitz.pallasModulus % prime * reduction.exchange.messages.bridgeQuotient) % prime
          + prime * Bitz.unmasked bit (layout.quotientStart + 64 * (1 + index)) 24
            (reduction.exchange.messages.quotients.getD index 0) := by
  obtain ⟨hread, -⟩ := Key.of_bitzReductionWithin hlayout h
  obtain ⟨-, hlarge, hlt⟩ := hread.primes prime (List.mem_of_getElem? hprime)
  have hpos : 0 < prime := Nat.lt_of_lt_of_le (by norm_num) hlarge
  have hquotient : reduction.exchange.messages.quotients.getD index 0 < 2 ^ 24 := by
    rw [List.getD_eq_getElem?_getD]
    cases hq : reduction.exchange.messages.quotients[index]? with
    | none => norm_num
    | some quotient => exact hread.quotients_lt quotient (List.mem_of_getElem? hq)
  have hsize : (Bitz.fingerprintTerms
      (Bitz.pallasBridge layout (Bitz.Inputs.of layout.grid pallas terminal proof.bits))
      layout.quotientStart reduction.exchange.messages.bridgeQuotient prime).size ≤ 2 ^ 33 := by
    have hfits := hread.fits
    simp only [Bitz.fits, Bitz.leafCounts, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq] at hfits
    have hgrid : layout.grid.rows ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hrows
    simp only [Bitz.fingerprintTerms, Array.size_append, Array.size_map, Array.size_range]
    have h1 := hfits.1
    norm_num at hgrid ⊢
    omega
  have hcoefficients : ∀ term ∈ Bitz.fingerprintTerms
      (Bitz.pallasBridge layout (Bitz.Inputs.of layout.grid pallas terminal proof.bits))
      layout.quotientStart reduction.exchange.messages.bridgeQuotient prime,
      term.coefficient < prime := fun term hterm =>
    Bitz.coefficient_lt_of_mem_fingerprintTerms hpos hterm
  have hsum : ((Bitz.fingerprintTerms
      (Bitz.pallasBridge layout (Bitz.Inputs.of layout.grid pallas terminal proof.bits))
      layout.quotientStart reduction.exchange.messages.bridgeQuotient prime).toList.map
        (·.coefficient)).sum ≤ 2 ^ 33 * 2 ^ 64 := by
    refine le_trans (List.sum_le_length_nsmul _ (2 ^ 64) ?_) ?_
    · intro value hvalue
      obtain ⟨term, hterm, rfl⟩ := List.mem_map.mp hvalue
      exact Nat.le_of_lt (Nat.lt_trans (hcoefficients term (Array.mem_toList_iff.mp hterm)) hlt)
    · rw [List.length_map, Array.length_toList, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hsize
  have htarget : ((Bitz.pallasBridge layout
      (Bitz.Inputs.of layout.grid pallas terminal proof.bits)).target % prime
      + Bitz.pallasModulus % prime * reduction.exchange.messages.bridgeQuotient) % prime < 2 ^ 64 :=
    Nat.lt_trans (Nat.mod_lt _ hpos) hlt
  have hmodulus : prime * 2 ^ 24 ≤ 2 ^ 64 * 2 ^ 24 := Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
  refine Bitz.prod_congruence_eq_one_iff bit
    (fun term hterm => Nat.lt_trans (hcoefficients term hterm) hlt) ?_ ?_ hquotient
  · norm_num at hsum hmodulus ⊢
    omega
  · norm_num at htarget hmodulus ⊢
    omega

end PQZcash.Hinoki
