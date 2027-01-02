module

public import PQZcash.Fields.Binary128Nat
public import PQZcash.Hinoki.Spec.Prover.RingSwitch
public import PQZcash.Hinoki.ZK.Trace

@[expose] public section

/-!
# The field arithmetic of the executable specification is that of `F128`

The specification of the prover computes in the binary field on natural numbers: `gfMul`
multiplies, `HonestRows.doubleField` multiplies by `X`, exclusive or adds, and
`RingSwitch.fieldTrace` sums the 128 Frobenius powers. This file proves that they are the
operations of the model field `F128` on the words of its elements (`F128.ofNat`, `F128.toNat`).

Each loop of the specification is first rewritten as an iteration of a pure step
(`gfMul_eq_mulNat`, `fieldTrace_eq_iterate`, `traceParity_eq_foldl`); the iteration is then
related to the field by induction. Nothing here is evaluated.

The statements need the first argument of `gfMul` to be below `2 ^ 128`. Above it the
specification's shift-and-reduce step is not multiplication by `X`.
-/

namespace PQZcash.Hinoki.ZK.SpecField

open PQZcash.Fields PQZcash.Hinoki.Spec Trace

/-- A fold whose step ignores the list element is an iteration. -/
theorem foldl_const_iterate {α β : Type} (f : β → β) (l : List α) (b : β) :
    l.foldl (fun s _ => f s) b = f^[l.length] b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp [ih]

/-! ## Multiplication -/

/-- The loop of `gfMul` is the shift-and-add iteration `F128.mulNat`. -/
theorem gfMul_eq_mulNat (a b : ℕ) : gfMul a b = F128.mulNat a b := by
  unfold gfMul F128.mulNat
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have hbody : ∀ s : ℕ × ℕ × ℕ,
      (if (s.2.1 % 2 == 1) = true then
          (pure (ForInStep.yield
            (s.1 <<< 1 % 2 ^ 128 ^^^ s.1 >>> 127 * 135, s.2.1 >>> 1, s.2.2 ^^^ s.1)) : Id _)
        else pure (ForInStep.yield
          (s.1 <<< 1 % 2 ^ 128 ^^^ s.1 >>> 127 * 135, s.2.1 >>> 1, s.2.2))) =
      pure (ForInStep.yield (F128.mulStep s)) := by
    intro s
    unfold F128.mulStep F128.mulXNat
    split <;> simp_all
  simp only [hbody]
  rw [List.forIn_pure_yield_eq_foldl]
  simp [foldl_const_iterate]

/-- **`gfMul` is multiplication in `F128`**, when the first word is below `2 ^ 128`. -/
theorem ofNat_gfMul {a : ℕ} (ha : a < 2 ^ 128) (b : ℕ) :
    F128.ofNat (gfMul a b) = F128.ofNat a * F128.ofNat b := by
  rw [gfMul_eq_mulNat, F128.ofNat_mulNat ha]

/-- `gfMul` gives a word below `2 ^ 128` when the first word is. -/
theorem gfMul_lt {a : ℕ} (ha : a < 2 ^ 128) (b : ℕ) : gfMul a b < 2 ^ 128 := by
  rw [gfMul_eq_mulNat]
  exact F128.mulNat_lt ha b

/-- **Multiplication in `F128` is `gfMul` on words.** -/
theorem toNat_mul (x y : F128) : F128.toNat (x * y) = gfMul (F128.toNat x) (F128.toNat y) := by
  rw [gfMul_eq_mulNat, F128.toNat_mul]

/-- `gfMul` on words below `2 ^ 128` is the word of the product. -/
theorem gfMul_eq_toNat {a : ℕ} (ha : a < 2 ^ 128) (b : ℕ) :
    gfMul a b = F128.toNat (F128.ofNat a * F128.ofNat b) := by
  rw [← ofNat_gfMul ha, F128.toNat_ofNat_of_lt (gfMul_lt ha b)]

/-! ## Multiplication by `X` -/

/-- `HonestRows.doubleField` is `F128.mulXNat`, by definition. -/
theorem doubleField_eq_mulXNat (x : ℕ) : HonestRows.doubleField x = F128.mulXNat x := rfl

/-- **`doubleField` is multiplication by `X`**, on words below `2 ^ 128`. -/
theorem ofNat_doubleField {x : ℕ} (hx : x < 2 ^ 128) :
    F128.ofNat (HonestRows.doubleField x) = F128.X * F128.ofNat x :=
  (F128.X_mul_ofNat hx).symm

/-- `doubleField` keeps a word below `2 ^ 128`. -/
theorem doubleField_lt {x : ℕ} (hx : x < 2 ^ 128) : HonestRows.doubleField x < 2 ^ 128 :=
  F128.mulXNat_lt hx

/-! ## The trace -/

/-- One step of the trace loop on the state `(traceValue, power)`. -/
def traceStep (s : ℕ × ℕ) : ℕ × ℕ := (s.1 ^^^ gfMul s.2 s.2, gfMul s.2 s.2)

/-- The loop of `fieldTrace` is 127 steps from `(a, a)`. -/
theorem fieldTrace_eq_iterate (a : ℕ) : RingSwitch.fieldTrace a = (traceStep^[127] (a, a)).1 := by
  unfold RingSwitch.fieldTrace
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have hbody : ∀ s : ℕ × ℕ,
      (pure (ForInStep.yield (s.1 ^^^ gfMul s.2 s.2, gfMul s.2 s.2)) : Id _) =
        pure (ForInStep.yield (traceStep s)) := fun _ => rfl
  simp only [hbody]
  rw [List.forIn_pure_yield_eq_foldl]
  simp [foldl_const_iterate, RingSwitch.lanes, RingSwitch.laneLog]

/-- The invariant of the trace loop. After `k` steps from `(a, a)` with `a < 2 ^ 128`, the state is
`(t, p)` with both words below `2 ^ 128`, `p = a ^ 2 ^ k` and `t = tr (k + 1) a` in `F128`. -/
theorem traceStep_iterate {a : ℕ} (ha : a < 2 ^ 128) (k : ℕ) :
    ∃ t p, traceStep^[k] (a, a) = (t, p) ∧ t < 2 ^ 128 ∧ p < 2 ^ 128 ∧
      F128.ofNat p = F128.ofNat a ^ 2 ^ k ∧ F128.ofNat t = tr (k + 1) (F128.ofNat a) := by
  induction k with
  | zero => exact ⟨a, a, rfl, ha, ha, by simp, by simp [tr]⟩
  | succ k ih =>
    obtain ⟨t, p, hs, ht, hp, hpv, htv⟩ := ih
    have hsq : F128.ofNat (gfMul p p) = F128.ofNat a ^ 2 ^ (k + 1) := by
      rw [ofNat_gfMul hp, hpv, ← pow_two, ← pow_mul, ← pow_succ]
    refine ⟨t ^^^ gfMul p p, gfMul p p, ?_, Nat.xor_lt_two_pow ht (gfMul_lt hp p),
      gfMul_lt hp p, hsq, ?_⟩
    · rw [Function.iterate_succ_apply', hs, traceStep]
    · rw [F128.ofNat_xor, htv, hsq, tr, tr, Finset.sum_range_succ _ (k + 1)]

/-- **`fieldTrace` is the trace of `F128`**, on words below `2 ^ 128`. -/
theorem ofNat_fieldTrace {a : ℕ} (ha : a < 2 ^ 128) :
    F128.ofNat (RingSwitch.fieldTrace a) = tr 128 (F128.ofNat a) := by
  obtain ⟨t, p, hs, -, -, -, htv⟩ := traceStep_iterate ha 127
  rw [fieldTrace_eq_iterate, hs, htv]

/-- `fieldTrace` gives a word below `2 ^ 128` when its argument is. -/
theorem fieldTrace_lt {a : ℕ} (ha : a < 2 ^ 128) : RingSwitch.fieldTrace a < 2 ^ 128 := by
  obtain ⟨t, p, hs, ht, -, -, -⟩ := traceStep_iterate ha 127
  rw [fieldTrace_eq_iterate, hs]
  exact ht

/-- `fieldTrace` on a word below `2 ^ 128` is the word of the trace. -/
theorem fieldTrace_eq_toNat {a : ℕ} (ha : a < 2 ^ 128) :
    RingSwitch.fieldTrace a = F128.toNat (tr 128 (F128.ofNat a)) := by
  rw [← ofNat_fieldTrace ha, F128.toNat_ofNat_of_lt (fieldTrace_lt ha)]

/-! ## The parity under a mask -/

/-- The loop of `traceParity` is a fold over the bit positions below 128. -/
theorem traceParity_eq_foldl (mask value : ℕ) :
    RingSwitch.traceParity mask value =
      (List.range 128).foldl
        (fun odd i => if mask.testBit i && value.testBit i then !odd else odd) false := by
  unfold RingSwitch.traceParity
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have hbody : ∀ (i : ℕ) (odd : Bool),
      (if (mask.testBit i && value.testBit i) = true then
          (pure (ForInStep.yield !odd) : Id _)
        else pure (ForInStep.yield odd)) =
      pure (ForInStep.yield (if mask.testBit i && value.testBit i then !odd else odd)) := by
    intro i odd
    split <;> rfl
  simp only [hbody]
  rw [List.forIn_pure_yield_eq_foldl]
  simp [RingSwitch.lanes, RingSwitch.laneLog, List.range_eq_range']

end PQZcash.Hinoki.ZK.SpecField
