module

public import PQZcash.Hinoki.ZK.PallasBridge

@[expose] public section

/-!
# The public bounds of a bridge whose Pallas side is the model

`Bridge.shape` gives `Rows.Shape` for the rows of a bridge from three bounds on what is a
parameter of a `Bridge`: `hcol` on the weights of a column sum, and `hpw`, `hpc` on the Pallas
congruence. For `Pallas.bridge` the column terms and the congruence are defined, and this file
proves the three from numbers of the key.

## Results

* `Checks.colBound`: a number computed from the limbs, the width of a digit and the number of
  digits. `Checks.totalWeight_colTerms_le`: the weights of column `k` sum to at most
  `colBound` at `k`, for all weights of the slots.
* `Pallas.columnTerms_weight`: `hcol` of `Bridge.shape` for `Pallas.columnTerms`, when
  `colBound` is below `2 ^ columnBits` at each column.
* `Pallas.pallas_address`: the terms of `Pallas.pallasCong` are pad bits of the column sums and
  of the Pallas pad words. This is `hpa` of `Bridge.Packed.quotientLayout`.
* `Pallas.shape`: `Rows.Shape` for the rows of `Pallas.bridge`, with `hcol`, `hpw` and `hpc`
  proved.

## Scope

`colBound` does not use that a weight is below the modulus: each digit is bounded by
`2 ^ limbBits - 1`. At the Recovery key a limb and a digit have 20 bits, so a limb gives at
most `(2 ^ 20 - 1) ^ 2` to a column, and `hcol` holds when the number of limbs times
`(2 ^ 20 - 1) ^ 2` is below `2 ^ 58` (`Checks.colBound_le_length`). This is the bound from
which the Rust sets `column_bits` (`fp64_bit_sumcheck.rs:110-112`). The limbs of the Recovery
relation are not defined in this development, so that count stays a hypothesis there.
-/

namespace PQZcash.Hinoki.ZK

namespace Checks

/-- The total weight of a concatenation of slot lists is the sum of the totals. The step of the
inductions over digits and limbs that bound the weights of a column. -/
theorem totalWeight_append (s t : List (ℕ × ℕ)) :
    totalWeight (s ++ t) = totalWeight s + totalWeight t := by
  simp [totalWeight]

/-- The weights of one limb against one number: `(2 ^ k - 1) * d`. -/
theorem totalWeight_limbTerms_eq (k a d : ℕ) :
    totalWeight (limbTerms k a d) = (2 ^ k - 1) * d := by
  have h := totalWeight_limbTerms k a d
  have hk : 0 < 2 ^ k := Nat.two_pow_pos k
  have h2 : (2 ^ k - 1) * d + d = 2 ^ k * d := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
  omega

/-- A bound on the weights of column `k`: each limb that meets the column, which is a limb
whose position is at most `k` and more than `k` minus the number of digits, against the largest
digit. -/
def colBound (ρ L : ℕ) (limbs : List Limb) (k : ℕ) : ℕ :=
  (limbs.map fun l =>
    if l.pos ≤ k ∧ k < l.pos + L then (2 ^ l.width - 1) * (2 ^ ρ - 1) else 0).sum

/-- One limb against the digits of a number gives at most one product to a column. -/
theorem totalWeight_digitTerms_le (ρ pos w a n k : ℕ) : ∀ L : ℕ,
    totalWeight ((List.range L).flatMap fun d =>
      if pos + d = k then limbTerms w a (digit ρ d n) else []) ≤
        if pos ≤ k ∧ k < pos + L then (2 ^ w - 1) * (2 ^ ρ - 1) else 0
  | 0 => by simp [totalWeight]
  | L + 1 => by
    have ih := totalWeight_digitTerms_le ρ pos w a n k L
    rw [List.range_succ, List.flatMap_append, totalWeight_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    by_cases hk : pos + L = k
    · have h0 : ¬(pos ≤ k ∧ k < pos + L) := by omega
      have h1 : pos ≤ k ∧ k < pos + (L + 1) := by omega
      rw [ite_eq_right h0] at ih
      rw [ite_eq_left hk, ite_eq_left h1, totalWeight_limbTerms_eq]
      have hd : digit ρ L n ≤ 2 ^ ρ - 1 := Nat.le_sub_one_of_lt (digit_lt ρ L n)
      have := Nat.mul_le_mul_left (2 ^ w - 1) hd
      omega
    · rw [ite_eq_right hk]
      have hT : totalWeight ([] : List (ℕ × ℕ)) = 0 := rfl
      rw [hT, Nat.add_zero]
      refine ih.trans ?_
      by_cases h0 : pos ≤ k ∧ k < pos + L
      · have h1 : pos ≤ k ∧ k < pos + (L + 1) := by omega
        rw [ite_eq_left h0, ite_eq_left h1]
      · rw [ite_eq_right h0]
        exact Nat.zero_le _

/-- **The weights of a column sum are at most `colBound`**, for all weights of the slots. -/
theorem totalWeight_colTerms_le (ρ L : ℕ) (W : ℕ → ℕ) (k : ℕ) : ∀ limbs : List Limb,
    totalWeight (colTerms ρ L limbs W k) ≤ colBound ρ L limbs k
  | [] => Nat.le_refl _
  | l :: ls => by
    have ih := totalWeight_colTerms_le ρ L W k ls
    have h := totalWeight_digitTerms_le ρ l.pos l.width l.address (W l.slot) k L
    simp only [colTerms, colBound, List.flatMap_cons, List.map_cons, List.sum_cons,
      totalWeight_append] at ih h ⊢
    exact Nat.add_le_add h ih

/-- `colBound` from a count: when each limb has at most `ρ` bits, the bound is at most
`(2 ^ ρ - 1) ^ 2` for each limb that meets column `k`. -/
theorem colBound_le (ρ L k : ℕ) : ∀ limbs : List Limb, (∀ l ∈ limbs, l.width ≤ ρ) →
    colBound ρ L limbs k ≤
      (limbs.filter fun l => l.pos ≤ k ∧ k < l.pos + L).length * (2 ^ ρ - 1) ^ 2
  | [], _ => by simp [colBound]
  | l :: ls, h => by
    have ih := colBound_le ρ L k ls fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hw : 2 ^ l.width - 1 ≤ 2 ^ ρ - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (h l (List.mem_cons_self ..))) 1
    have hm := Nat.mul_le_mul_right (2 ^ ρ - 1) hw
    rw [← Nat.pow_two] at hm
    simp only [colBound, List.map_cons, List.sum_cons, List.filter_cons] at ih ⊢
    by_cases h0 : l.pos ≤ k ∧ k < l.pos + L
    · simp only [h0, and_self, ↓reduceIte, decide_true, List.length_cons, Nat.succ_mul]
      omega
    · simp only [h0, ↓reduceIte, decide_false, Nat.zero_add]
      exact ih

/-- `colBound` from the number of limbs: `limbs.length * (2 ^ ρ - 1) ^ 2`, the bound from which
the Rust sets `column_bits` (`fp64_bit_sumcheck.rs:110-112`). -/
theorem colBound_le_length (ρ L k : ℕ) (limbs : List Limb) (h : ∀ l ∈ limbs, l.width ≤ ρ) :
    colBound ρ L limbs k ≤ limbs.length * (2 ^ ρ - 1) ^ 2 :=
  (colBound_le ρ L k limbs h).trans (Nat.mul_le_mul_right _ (List.length_filter_le _ _))

end Checks

namespace Recovery

open Schedule Checks

section Shape

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt Wit Hd Pins : Type} {p : Profile} {q m : ℕ}

section Data

variable {words : ℕ} (A : Pallas p words q m Fp Fq2 Stmt Wit Hd Pins)

/-- **The weights of a column sum of the model fit `columnBits`**: `hcol` of `Bridge.shape` for
`Pallas.columnTerms`, on every log. Conditional on `h`: the number `colBound` of the limbs is
below `2 ^ columnBits` at each column. -/
theorem Pallas.columnTerms_weight
    (h : ∀ ctx, ∀ k : Fin p.columns,
      colBound A.limbBits A.digits (A.limbs ctx) k < 2 ^ p.columnBits)
    (ctx : Ctx Stmt Hd Pins) (evs : List (Event p Fp Fq2)) (k : Fin p.columns) :
    totalWeight (A.columnTerms ctx evs k) < 2 ^ p.columnBits :=
  (totalWeight_colTerms_le _ _ _ _ _).trans_lt (h ctx k)

/-- **The terms of the congruence of the model are pad bits** of the column sums and of the
Pallas pad words, on every log: their addresses are below `N` when these pads end at or before
`N`. -/
theorem Pallas.pallas_address {N : ℕ}
    (hc : ∀ k : Fin p.columns, A.columnPad k + p.columnBits ≤ N)
    (hp : ∀ i < A.padWords, A.pallasPad i + 256 ≤ N)
    (ctx : Ctx Stmt Hd Pins) (evs : List (Event p Fp Fq2)) :
    ∀ t ∈ (A.pallasCong ctx evs).terms, t.1 < N := by
  intro t ht
  cases hout : (A.state ctx evs).out with
  | none =>
    rw [Pallas.pallasCong, hout] at ht
    exact absurd ht List.not_mem_nil
  | some a =>
    rw [Pallas.pallasCong, hout] at ht
    simp only [Canon.cong, Canon.terms, List.mem_filterMap] at ht
    obtain ⟨t', ht', hx⟩ := ht
    have h1 : t'.1 < N := by
      rw [Pallas.bridgeTerms, List.mem_append, List.mem_flatMap, List.mem_flatMap] at ht'
      rcases ht' with ⟨k, -, hk⟩ | ⟨i, hi, hk⟩
      · exact signedBits_address _ _ _ (hc k) t' hk
      · exact signedBits_address _ _ _
          (hp (A.padAt i) (A.padAt_lt i (List.mem_range.mp hi))) t' hk
    split at hx
    · cases hx
    · obtain rfl := Option.some.inj hx
      exact h1

end Data

variable (P : Compiled p Fp Fq2 Stmt Hd Pins)
  (A : Pallas p P.witnessWords q m Fp Fq2 Stmt Wit Hd Pins)

/-- **`Rows.Shape` for the rows of the bridge of the model.** The three bounds of
`Bridge.shape` on what is a parameter of a bridge are proved: `hcol` from `colBound`
(`Pallas.columnTerms_weight`), `hpw` by `Pallas.pallas_weight`, and `hpc` from the count of
`Pallas.pallas_length`.

Conditional on numbers of the key: `K`; `hcol`: `colBound` of the limbs is below
`2 ^ columnBits`; `hpc`: the pad bits of the columns and of the Pallas pad words, with the pad
bits of a quotient, are fewer than `2 ^ quotientBits`; `hfold` and `hcount` as in
`Bridge.shape`. -/
theorem Pallas.shape (K : (A.bridge P).Public)
    (hcol : ∀ ctx, ∀ k : Fin p.columns,
      colBound A.limbBits A.digits (A.limbs ctx) k < 2 ^ p.columnBits)
    (hpc : p.columns * p.columnBits + A.padWords * 256 + p.quotientBits < 2 ^ p.quotientBits)
    (hfold : 64 + p.rowsLog ≤ p.foldBits)
    (hcount : p.folds * p.foldBits + 256 * p.logBits + p.columns * p.columnBits <
      2 ^ p.quotientBits) : ((A.bridge P).rows P).Shape :=
  Bridge.shape (P := P) (B := A.bridge P) K (A.columnTerms_weight hcol) A.pallas_weight
    (fun ctx evs => (Nat.add_le_add_right (A.pallas_length ctx evs) _).trans_lt hpc) hfold
    hcount

end Shape

end Recovery

end PQZcash.Hinoki.ZK
