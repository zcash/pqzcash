module

public import PQZcash.Hinoki.ZK.RustBasis
public import PQZcash.Hinoki.ZK.SpecField

@[expose] public section

/-!
# The trace basis of the executable specification is `RustBasis`

`Spec.RingSwitch.traceBasis` follows `TraceBasis::new` of the Rust: it computes the trace mask
from the traces of the basis words, builds the Gram matrix of the trace form, and inverts it by
Gaussian elimination on rows of bits. This file proves that it returns the trace mask
`2 ^ 121 + 2 ^ 127`, the table `RustBasis.dualWords` and the word `2 ^ 121` (`traceBasis_eq`).

The proof does not evaluate the elimination. It keeps an invariant (`Inv`): each row of the
working matrix holds the traces of the word in the same row of the second matrix against the
basis, the columns already eliminated are unit columns, and the words of the second matrix span
the field. The span gives a pivot in every column (`exists_pivot`), so the specification does not
fail. At the end each word satisfies the Gram identity, which determines it
(`RustBasis.dual_unique`).

Three small facts are evaluated by the kernel, with `decide +kernel`: the trace mask assembled
from its 128 bits, the list of its set bits, and the position of its lowest set bit.
-/

namespace PQZcash.Hinoki.ZK.RustBasisSpec

open PQZcash.Fields PQZcash.Hinoki.Spec Trace

/-! ## Loops -/

/-- A conditional between two `yield`s is the `yield` of the conditional. It turns the bodies of
the loops of the specification into pure steps. -/
theorem ite_pure_yield {m : Type → Type} [Monad m] {β : Type} (c : Prop) [Decidable c]
    (x y : β) :
    (if c then (pure (ForInStep.yield x) : m _) else pure (ForInStep.yield y)) =
      pure (ForInStep.yield (if c then x else y)) := by
  split <;> rfl

/-- A loop whose body always continues is a fold. -/
theorem forIn_eq_of_step {ε α β : Type} (l : List α)
    (body : α → β → Except ε (ForInStep β)) (step : α → β → β)
    (h : ∀ a ∈ l, ∀ b, body a b = pure (ForInStep.yield (step a b))) (init : β) :
    forIn l init body = pure (l.foldl (fun b a => step a b) init) := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, h a List.mem_cons_self]
    simp only [pure_bind, List.foldl_cons]
    exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) _

/-- An invariant of a fold over `0, …, n - 1`. -/
theorem foldl_range'_inv {β : Type} (f : β → ℕ → β) (Q : ℕ → β → Prop) (init : β) (n : ℕ)
    (h0 : Q 0 init) (hs : ∀ m < n, ∀ b, Q m b → Q (m + 1) (f b m)) :
    Q n ((List.range' 0 n).foldl f init) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add]
    exact hs n (Nat.lt_succ_self n) _ (ih fun m hm b hb => hs m (Nat.lt_succ_of_lt hm) b hb)

/-- A loop over `s, …, s + n - 1` whose body continues under an invariant returns a value that
satisfies the invariant. -/
theorem forIn_range'_total_aux {ε β : Type} (body : ℕ → β → Except ε (ForInStep β))
    (P : ℕ → β → Prop) (n : ℕ) :
    ∀ (s : ℕ) (init : β), P s init →
      (∀ m, s ≤ m → m < s + n → ∀ b, P m b →
        ∃ b', body m b = .ok (.yield b') ∧ P (m + 1) b') →
      ∃ r, forIn (List.range' s n) init body = .ok r ∧ P (s + n) r := by
  induction n with
  | zero => exact fun s init h0 _ => ⟨init, rfl, h0⟩
  | succ n ih =>
    intro s init h0 hs
    obtain ⟨b', hb, hP⟩ := hs s (le_refl s) (by omega) init h0
    obtain ⟨r, hr, hPr⟩ := ih (s + 1) b' hP fun m hm1 hm2 => hs m (by omega) (by omega)
    refine ⟨r, ?_, by rwa [show s + (n + 1) = s + 1 + n by omega]⟩
    rw [List.range'_succ, List.forIn_cons, hb]
    exact hr

/-- A loop over `0, …, n - 1` whose body continues under an invariant, followed by a
continuation that succeeds on every value that satisfies the invariant. -/
theorem forIn_range'_bind {ε β γ : Type} (body : ℕ → β → Except ε (ForInStep β))
    (P : ℕ → β → Prop) (n : ℕ) (init : β) (f : β → Except ε γ) (c : γ) (h0 : P 0 init)
    (hs : ∀ m < n, ∀ b, P m b → ∃ b', body m b = .ok (.yield b') ∧ P (m + 1) b')
    (hf : ∀ r, P n r → f r = .ok c) :
    forIn (List.range' 0 n) init body >>= f = .ok c := by
  obtain ⟨r, hr, hP⟩ := forIn_range'_total_aux body P n 0 init h0 fun m _ hm => hs m (by omega)
  rw [hr]
  rw [Nat.zero_add] at hP
  exact hf r hP

/-- A loop that stops at the first element that passes a test returns that element, or the
initial value when none passes. -/
theorem forIn_find {ε : Type} (c : ℕ → Bool) (l : List ℕ) (init : ℕ) :
    ∃ r, forIn l init (fun j p =>
        if c j = true then (pure (ForInStep.done j) : Except ε _)
        else pure (ForInStep.yield p)) = .ok r ∧
      ((r = init ∧ ∀ j ∈ l, c j = false) ∨ (r ∈ l ∧ c r = true)) := by
  induction l with
  | nil => exact ⟨init, rfl, Or.inl ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩⟩
  | cons a l ih =>
    by_cases ha : c a = true
    · refine ⟨a, ?_, Or.inr ⟨List.mem_cons_self, ha⟩⟩
      rw [List.forIn_cons]
      simp only [ha, ↓reduceIte]
      rfl
    · obtain ⟨r, hr, hspec⟩ := ih
      refine ⟨r, ?_, ?_⟩
      · rw [List.forIn_cons]
        simp only [ha]
        exact hr
      · rcases hspec with ⟨rfl, hall⟩ | ⟨hmem, hc⟩
        · refine Or.inl ⟨rfl, fun j hj => ?_⟩
          rcases List.mem_cons.mp hj with rfl | hj
          · exact Bool.eq_false_iff.mpr ha
          · exact hall j hj
        · exact Or.inr ⟨List.mem_cons_of_mem _ hmem, hc⟩

/-! ## Reading arrays -/

/-- Reading a pushed array: position `a.size` holds the new element, and the other positions are
unchanged. -/
theorem getElem!_push {α : Type} [Inhabited α] (a : Array α) (x : α) (r : ℕ) :
    (a.push x)[r]! = if r = a.size then x else a[r]! := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl

/-- Reading after `set!`: position `j` holds `v` when `j` is in bounds, and the other positions are
unchanged. -/
theorem getElem!_set! (a : Array ℕ) (j v r : ℕ) :
    (a.set! j v)[r]! = if j = r ∧ j < a.size then v else a[r]! := by
  simp only [Array.set!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  by_cases h1 : j = r
  · subst h1
    by_cases h2 : j < a.size
    · simp [h2]
    · simp [h2]
  · simp [h1]

/-- Reading after a swap of the in-bounds positions `i` and `j`. -/
theorem getElem!_swapIfInBounds (a : Array ℕ) {i j : ℕ} (hi : i < a.size) (hj : j < a.size)
    (r : ℕ) :
    (a.swapIfInBounds i j)[r]! = if r = i then a[j]! else if r = j then a[i]! else a[r]! := by
  simp only [Array.swapIfInBounds, hi, hj, dite_true, Array.getElem!_eq_getD,
    Array.getD_eq_getD_getElem?, Array.getElem?_swap]
  by_cases h1 : r = i
  · subst h1
    by_cases h2 : j = r
    · subst h2
      simp [hj]
    · simp [h2, hj]
  · by_cases h2 : r = j
    · subst h2
      simp [hi, h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-! ## The trace mask and the parity of the specification -/

/-- The trace mask: bits 121 and 127. -/
def traceMask : ℕ := 0x82000000000000000000000000000000

/-- The traces of the basis words, as the specification computes them. -/
theorem fieldTrace_two_pow {i : ℕ} (hi : i < 128) :
    RingSwitch.fieldTrace (1 <<< i) = if i = 121 ∨ i = 127 then 1 else 0 := by
  have hlt : 1 <<< i < 2 ^ 128 := by
    rw [Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_right (by norm_num) hi
  rw [SpecField.fieldTrace_eq_toNat hlt, Nat.one_shiftLeft, F128.ofNat_two_pow hi,
    RustBasis.tr_X_pow hi]
  split <;> rfl

/-- Over the positions `l`, toggling the parity at the bits set in both `m` and `v` is toggling it
at the bits of `v` among the positions of `l` set in `m`. -/
theorem foldl_filter_toggle (m v : ℕ) (l : List ℕ) (b : Bool) :
    l.foldl (fun odd i => if m.testBit i && v.testBit i then !odd else odd) b =
      (l.filter m.testBit).foldl (fun odd i => if v.testBit i then !odd else odd) b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, List.filter_cons]
    cases hm : m.testBit a
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ih b
    · simp only [Bool.true_and, ↓reduceIte, List.foldl_cons]
      exact ih _

/-- The parity of the specification under the trace mask is the parity of bits 121 and 127. -/
theorem traceParity_traceMask (v : ℕ) :
    RingSwitch.traceParity traceMask v = RustBasis.maskBit v := by
  rw [SpecField.traceParity_eq_foldl, foldl_filter_toggle,
    show (List.range 128).filter traceMask.testBit = [121, 127] by decide +kernel]
  simp only [List.foldl_cons, List.foldl_nil, RustBasis.maskBit]
  cases v.testBit 121 <;> cases v.testBit 127 <;> rfl

/-- The trace of a word is one exactly when its parity under the trace mask is odd. -/
theorem tr_ofNat_eq_one_iff (v : ℕ) :
    tr 128 (F128.ofNat v) = 1 ↔ RingSwitch.traceParity traceMask v = true := by
  rw [RustBasis.tr_ofNat, traceParity_traceMask]
  cases RustBasis.maskBit v <;> simp

/-! ## The rows of traces -/

/-- Whether the trace of the word `v` times `X ^ j` is one. -/
def Tb (v j : ℕ) : Bool := decide (tr 128 (F128.ofNat v * F128.X ^ j) = 1)

/-- `Tb` is additive: the traces of `a ^^^ b` are the sums of those of `a` and `b`. -/
theorem Tb_xor (a b j : ℕ) : Tb (a ^^^ b) j = (Tb a j ^^ Tb b j) := by
  unfold Tb
  rw [F128.ofNat_xor, add_mul, tr_add]
  rcases tr_eq_zero_or_eq_one F128.card (F128.ofNat a * F128.X ^ j) with ha | ha <;>
    rcases tr_eq_zero_or_eq_one F128.card (F128.ofNat b * F128.X ^ j) with hb | hb <;>
    simp [ha, hb, CharTwo.add_self_eq_zero]

/-- For the word `2 ^ r`, `Tb` at `j` is the mask parity of `X ^ (r + j)`, computed by `r + j`
multiplications by `X`. -/
theorem Tb_two_pow {r : ℕ} (hr : r < 128) (j : ℕ) :
    Tb (2 ^ r) j = RustBasis.maskBit (F128.mulXNat^[r + j] 1) := by
  obtain ⟨-, hv⟩ := F128.ofNat_mulXNat_iterate (n := 1) (by norm_num) (r + j)
  rw [F128.ofNat_one, mul_one] at hv
  unfold Tb
  rw [F128.ofNat_two_pow hr, ← pow_add, ← hv, RustBasis.tr_ofNat]
  cases RustBasis.maskBit (F128.mulXNat^[r + j] 1) <;> simp

/-- The parities of `1, X, …, X ^ 254`, as the second loop of the specification computes them. -/
def traces : Array Bool :=
  ((List.range' 0 255).foldl
    (fun (b : ℕ × Array Bool) (_ : ℕ) =>
      (HonestRows.doubleField b.1, b.2.push (RingSwitch.traceParity traceMask b.1))) (1, #[])).2

/-- Entry `k < 255` of `traces` is the mask parity of `X ^ k`, computed by `k` multiplications by
`X`. -/
theorem traces_spec {k : ℕ} (hk : k < 255) :
    traces[k]! = RustBasis.maskBit (F128.mulXNat^[k] 1) := by
  have h := foldl_range'_inv
    (fun (b : ℕ × Array Bool) (_ : ℕ) =>
      (HonestRows.doubleField b.1, b.2.push (RingSwitch.traceParity traceMask b.1)))
    (fun m b => b.1 = F128.mulXNat^[m] 1 ∧ b.2.size = m ∧
      ∀ k < m, b.2[k]! = RustBasis.maskBit (F128.mulXNat^[k] 1)) (1, #[]) 255
    ⟨rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    (fun m _ b ⟨h1, h2, h3⟩ =>
      ⟨by rw [Function.iterate_succ_apply', ← h1]; rfl, by simp [h2], fun k hk => by
        rw [getElem!_push, h2]
        split
        · next hkm => rw [traceParity_traceMask, h1, hkm]
        · exact h3 k (by omega)⟩)
  exact h.2.2 k hk

/-- Row `i` of the Gram matrix, as the third loop of the specification computes it. -/
def gramRow (i : ℕ) : ℕ :=
  (List.range' 0 128).foldl (fun b j => if traces[i + j]! = true then b ||| 1 <<< j else b) 0

/-- `gramRow i` is a word below `2 ^ 128` whose bit `j < 128` is entry `i + j` of `traces`. -/
theorem gramRow_spec (i : ℕ) :
    gramRow i < 2 ^ 128 ∧ ∀ j < 128, (gramRow i).testBit j = traces[i + j]! := by
  refine foldl_range'_inv (fun b j => if traces[i + j]! = true then b ||| 1 <<< j else b)
    (fun m b => b < 2 ^ m ∧ ∀ j < m, b.testBit j = traces[i + j]!) 0 128
    ⟨by norm_num, fun j hj => absurd hj (Nat.not_lt_zero j)⟩ ?_
  intro m _ b ⟨h1, h2⟩
  have hm : 2 ^ m < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m)
  by_cases ht : traces[i + m]! = true
  · simp only [ht, ↓reduceIte, Nat.one_shiftLeft]
    refine ⟨Nat.or_lt_two_pow (lt_trans h1 hm) hm, fun j hj => ?_⟩
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [h2 j hj]
      simp [Nat.ne_of_gt hj]
    · rw [Nat.testBit_lt_two_pow h1, ht]
      simp
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    refine ⟨lt_trans h1 hm, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact h2 j hj
    · rw [Nat.testBit_lt_two_pow h1]
      exact (Bool.eq_false_iff.mpr ht).symm

/-- The Gram matrix and the identity matrix, as the third loop of the specification builds
them. -/
def gramInit : Array ℕ × Array ℕ :=
  (List.range' 0 128).foldl
    (fun (b : Array ℕ × Array ℕ) i =>
      (b.1.push
        ((List.range' 0 128).foldl
          (fun b j => if traces[i + j]! = true then b ||| 1 <<< j else b) 0),
        b.2.push (1 <<< i))) (#[], #[])

/-- Both matrices of `gramInit` have 128 rows; row `r` of the first is `gramRow r`, and row `r`
of the second is the word `1 <<< r`. -/
theorem gramInit_spec :
    gramInit.1.size = 128 ∧ gramInit.2.size = 128 ∧
      ∀ r < 128, gramInit.1[r]! = gramRow r ∧ gramInit.2[r]! = 1 <<< r := by
  refine foldl_range'_inv
    (fun (b : Array ℕ × Array ℕ) i => (b.1.push (gramRow i), b.2.push (1 <<< i)))
    (fun m b => b.1.size = m ∧ b.2.size = m ∧
      ∀ r < m, b.1[r]! = gramRow r ∧ b.2[r]! = 1 <<< r) (#[], #[]) 128
    ⟨rfl, rfl, fun r hr => absurd hr (Nat.not_lt_zero r)⟩ ?_
  intro m _ b ⟨h1, h2, h3⟩
  refine ⟨by simp [h1], by simp [h2], fun r hr => ?_⟩
  rw [getElem!_push, getElem!_push, h1, h2]
  by_cases hrm : r = m
  · simp [hrm]
  · simp only [hrm, ↓reduceIte]
    exact h3 r (by omega)

/-! ## The elimination -/

/-- A row of the working matrix beside the word in the same row of the second matrix: the row
holds the traces of the word against the basis. -/
def RowOK (g v : ℕ) : Prop := g < 2 ^ 128 ∧ v < 2 ^ 128 ∧ ∀ j < 128, g.testBit j = Tb v j

/-- Adding two rows, and the two words beside them, keeps `RowOK`. -/
theorem RowOK.xor {g v g' v' : ℕ} (h : RowOK g v) (h' : RowOK g' v') :
    RowOK (g ^^^ g') (v ^^^ v') :=
  ⟨Nat.xor_lt_two_pow h.1 h'.1, Nat.xor_lt_two_pow h.2.1 h'.2.1, fun j hj => by
    rw [Nat.testBit_xor, Tb_xor, h.2.2 j hj, h'.2.2 j hj]⟩

/-- The trace of a word times `X ^ j` is the bit `j` of its row of traces. -/
theorem RowOK.tr_eq {g v : ℕ} (h : RowOK g v) {j : ℕ} (hj : j < 128) :
    tr 128 (F128.ofNat v * F128.X ^ j) = if g.testBit j then 1 else 0 := by
  have hT := h.2.2 j hj
  rw [Tb] at hT
  rcases tr_eq_zero_or_eq_one F128.card (F128.ofNat v * F128.X ^ j) with h0 | h0
  · rw [h0] at hT ⊢
    simp [hT]
  · rw [h0] at hT ⊢
    simp [hT]

/-- The words of a matrix span the field: only zero has trace zero against all of them. -/
def Spans (v : Array ℕ) : Prop :=
  ∀ y : F128, (∀ r < 128, tr 128 (F128.ofNat v[r]! * y) = 0) → y = 0

/-- Only zero has trace zero against every basis word. -/
theorem eq_zero_of_tr_basis {y : F128} (h : ∀ r < 128, tr 128 (F128.X ^ r * y) = 0) : y = 0 := by
  by_contra hy
  have h1 : tr 128 (y * (y⁻¹ * RustBasis.rho)) = 1 := by
    rw [mul_inv_cancel_left₀ hy]
    exact RustBasis.dualBasis.tr_rho
  have h0 : ∀ x : F128, tr 128 (y * x) = 0 := by
    intro x
    conv_lhs => rw [← F128.sum_coord_mul x, Finset.mul_sum]
    rw [show tr 128 (∑ i ∈ Finset.range 128, y * (F128.coord x i * F128.X ^ i)) =
      ∑ i ∈ Finset.range 128, tr 128 (y * (F128.coord x i * F128.X ^ i)) from
      map_sum (trHom 128) _ _]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [mul_left_comm, RustBasis.tr_bit_mul (F128.coord_eq_zero_or_one x i), mul_comm y,
      h i (Finset.mem_range.mp hi), mul_zero]
  rw [h0] at h1
  exact zero_ne_one h1

/-- Swapping two rows keeps `Spans`. -/
theorem Spans.swap {v : Array ℕ} (h : Spans v) (hv : v.size = 128) {k p : ℕ} (hk : k < 128)
    (hp : p < 128) : Spans (v.swapIfInBounds k p) := by
  intro y hy
  refine h y fun r hr => ?_
  by_cases h1 : r = k
  · have := hy p hp
    rw [getElem!_swapIfInBounds _ (by omega) (by omega)] at this
    by_cases h2 : p = k
    · rw [h1, ← h2]
      simpa [h2] using this
    · simpa [h1, h2] using this
  · by_cases h2 : r = p
    · have := hy k hk
      rw [getElem!_swapIfInBounds _ (by omega) (by omega)] at this
      simpa [h2] using this
    · have := hy r hr
      rw [getElem!_swapIfInBounds _ (by omega) (by omega)] at this
      simpa [h1, h2] using this

/-- Adding row `k` to a different row `m` keeps `Spans`. -/
theorem Spans.set_xor {v : Array ℕ} (h : Spans v) (hv : v.size = 128) {k m : ℕ} (hk : k < 128)
    (hm : m < 128) (hkm : k ≠ m) : Spans (v.set! m (v[m]! ^^^ v[k]!)) := by
  intro y hy
  have hk0 : tr 128 (F128.ofNat v[k]! * y) = 0 := by
    have := hy k hk
    rw [getElem!_set!] at this
    simpa [Ne.symm hkm] using this
  refine h y fun r hr => ?_
  have := hy r hr
  rw [getElem!_set!] at this
  by_cases hrm : m = r
  · subst hrm
    simp only [hv, hm, and_self, ↓reduceIte, F128.ofNat_xor, add_mul, tr_add, hk0,
      add_zero] at this
    exact this
  · simpa [hrm] using this

/-- The invariant of the elimination before column `k`: both matrices have 128 rows, each row of
the first holds the traces of the word beside it, the columns below `k` are unit columns, and
the words span the field. -/
def Inv (k : ℕ) (s : Array ℕ × Array ℕ) : Prop :=
  s.1.size = 128 ∧ s.2.size = 128 ∧ Spans s.2 ∧
    ∀ r < 128, RowOK s.1[r]! s.2[r]! ∧ ∀ c < k, s.1[r]!.testBit c = decide (r = c)

/-- The matrices of `gramInit` satisfy the invariant before the first column. -/
theorem inv_gramInit : Inv 0 gramInit := by
  obtain ⟨h1, h2, h3⟩ := gramInit_spec
  refine ⟨h1, h2, fun y hy => eq_zero_of_tr_basis fun r hr => ?_,
    fun r hr => ⟨?_, fun c hc => absurd hc (Nat.not_lt_zero c)⟩⟩
  · have := hy r hr
    rwa [(h3 r hr).2, Nat.one_shiftLeft, F128.ofNat_two_pow hr] at this
  rw [(h3 r hr).1, (h3 r hr).2, Nat.one_shiftLeft]
  refine ⟨(gramRow_spec r).1, Nat.pow_lt_pow_right (by norm_num) hr, fun j hj => ?_⟩
  rw [(gramRow_spec r).2 j hj, traces_spec (by omega), Tb_two_pow hr]

/-- The row operation of the elimination at column `k` on row `a`. -/
def elimRow (k : ℕ) (b : Array ℕ × Array ℕ) (a : ℕ) : Array ℕ × Array ℕ :=
  if (k != a && b.1[a]!.testBit k) = true then
    (b.1.set! a (b.1[a]! ^^^ b.1[k]!), b.2.set! a (b.2[a]! ^^^ b.2[k]!))
  else b

/-- **One column of the elimination keeps the invariant**, when the pivot row `p` is at or below
row `k` and has bit `k` set. -/
theorem inv_elim {k : ℕ} (hk : k < 128) {s : Array ℕ × Array ℕ} (hI : Inv k s) {p : ℕ}
    (hp1 : k ≤ p) (hp2 : p < 128) (hpiv : s.1[p]!.testBit k = true) :
    Inv (k + 1) ((List.range' 0 128).foldl (elimRow k)
      (s.1.swapIfInBounds k p, s.2.swapIfInBounds k p)) := by
  obtain ⟨hs1, hs2, hspan, hrows⟩ := hI
  have hswap : ∀ r < 128,
      RowOK (s.1.swapIfInBounds k p)[r]! (s.2.swapIfInBounds k p)[r]! ∧
        ∀ c < k, (s.1.swapIfInBounds k p)[r]!.testBit c = decide (r = c) := by
    intro r hr
    rw [getElem!_swapIfInBounds _ (by omega) (by omega),
      getElem!_swapIfInBounds _ (by omega) (by omega)]
    by_cases h1 : r = k
    · subst h1
      simp only [↓reduceIte]
      refine ⟨(hrows p hp2).1, fun c hc => ?_⟩
      rw [(hrows p hp2).2 c hc]
      have e1 : p ≠ c := by omega
      have e2 : r ≠ c := by omega
      simp [e1, e2]
    · by_cases h2 : r = p
      · subst h2
        simp only [h1, ↓reduceIte]
        refine ⟨(hrows k hk).1, fun c hc => ?_⟩
        rw [(hrows k hk).2 c hc]
        have e1 : k ≠ c := by omega
        have e2 : r ≠ c := by omega
        simp [e1, e2]
      · simp only [h1, h2, ↓reduceIte]
        exact hrows r hr
  have h := foldl_range'_inv (elimRow k)
    (fun m b => b.1.size = 128 ∧ b.2.size = 128 ∧ Spans b.2 ∧ b.1[k]!.testBit k = true ∧
      ∀ r < 128, RowOK b.1[r]! b.2[r]! ∧ (∀ c < k, b.1[r]!.testBit c = decide (r = c)) ∧
        (r < m → b.1[r]!.testBit k = decide (r = k)))
    (s.1.swapIfInBounds k p, s.2.swapIfInBounds k p) 128
    ⟨by simp [hs1], by simp [hs2], hspan.swap hs2 hk hp2, by
      rw [getElem!_swapIfInBounds _ (by omega) (by omega)]
      simpa using hpiv,
      fun r hr => ⟨(hswap r hr).1, (hswap r hr).2, fun h0 => absurd h0 (Nat.not_lt_zero r)⟩⟩ ?_
  · obtain ⟨h1, h2, h3, -, h4⟩ := h
    refine ⟨h1, h2, h3, fun r hr => ⟨(h4 r hr).1, fun c hc => ?_⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | rfl
    · exact (h4 r hr).2.1 c hc
    · exact (h4 r hr).2.2 hr
  · intro m hm b ⟨hb1, hb2, hbs, hbk, hb⟩
    unfold elimRow
    by_cases hc : (k != m && b.1[m]!.testBit k) = true
    · have hc' := hc
      rw [Bool.and_eq_true, bne_iff_ne] at hc'
      obtain ⟨hkm, hbit⟩ := hc'
      simp only [hc, ↓reduceIte]
      refine ⟨by simp [Array.set!, hb1], by simp [Array.set!, hb2],
        hbs.set_xor hb2 hk hm hkm, ?_, fun r hr => ?_⟩
      · rw [getElem!_set!]
        simpa [Ne.symm hkm] using hbk
      · rw [getElem!_set!, getElem!_set!, hb1, hb2]
        by_cases hrm : m = r
        · subst hrm
          simp only [hm, and_self, ↓reduceIte]
          refine ⟨(hb m hm).1.xor (hb k hk).1, fun c hc => ?_, fun _ => ?_⟩
          · rw [Nat.testBit_xor, (hb m hm).2.1 c hc, (hb k hk).2.1 c hc]
            have e1 : k ≠ c := by omega
            simp [e1]
          · rw [Nat.testBit_xor, hbit, hbk]
            simp [Ne.symm hkm]
        · simp only [hrm, false_and, ↓reduceIte]
          exact ⟨(hb r hr).1, (hb r hr).2.1, fun hlt => (hb r hr).2.2 (by omega)⟩
    · simp only [hc]
      refine ⟨hb1, hb2, hbs, hbk, fun r hr => ⟨(hb r hr).1, (hb r hr).2.1, fun hlt => ?_⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
      · exact (hb r hr).2.2 h
      · by_cases hkm : k = r
        · subst hkm
          simpa using hbk
        · have hbit : b.1[r]!.testBit k = false := by
            rw [Bool.and_eq_true, bne_iff_ne] at hc
            exact Bool.eq_false_iff.mpr fun h => hc ⟨hkm, h⟩
          simp [hbit, Ne.symm hkm]

/-- At the end of the elimination the second matrix is the table of dual words. -/
theorem dual_of_inv {s : Array ℕ × Array ℕ} (h : Inv 128 s) :
    s.2 = RustBasis.dualWords.toArray := by
  obtain ⟨-, h2, -, hrows⟩ := h
  have hgram : ∀ i j : Fin 128,
      tr 128 (F128.ofNat s.2[(i : ℕ)]! * RustBasis.basis j) = if i = j then 1 else 0 := by
    intro i j
    have hT := (hrows i i.isLt).1.2.2 j j.isLt
    rw [(hrows i i.isLt).2 j j.isLt, Tb] at hT
    unfold RustBasis.basis
    rcases tr_eq_zero_or_eq_one F128.card (F128.ofNat s.2[(i : ℕ)]! * F128.X ^ (j : ℕ))
      with h0 | h0
    · rw [h0] at hT ⊢
      have hne : ¬ (i : ℕ) = j := by simpa using hT
      simp [Fin.ext_iff, hne]
    · rw [h0] at hT ⊢
      have heq : (i : ℕ) = j := by simpa using hT
      simp [Fin.ext_iff, heq]
  have hd := RustBasis.dual_unique (dual' := fun i => F128.ofNat s.2[(i : ℕ)]!) hgram
  have hw : ∀ r, (hr : r < 128) → s.2[r]! = RustBasis.dualWords.getD r 0 := by
    intro r hr
    have h1 : F128.ofNat s.2[r]! = F128.ofNat (RustBasis.dualWords.getD r 0) :=
      congrFun hd ⟨r, hr⟩
    rw [← F128.toNat_ofNat_of_lt (hrows r hr).1.2.1,
      ← F128.toNat_ofNat_of_lt (RustBasis.dualWords_lt hr), h1]
  apply Array.ext
  · rw [h2, List.size_toArray, RustBasis.dualWords_length]
  · intro i hi1 hi2
    have hi : i < 128 := by omega
    have h3 := hw i hi
    rw [getElem!_pos s.2 i hi1] at h3
    rw [h3, List.getElem_toArray, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
    rfl

/-- **A pivot exists.** Under the invariant, some row at or below row `k` has bit `k` set.
Otherwise the word `X ^ k` plus the basis words `X ^ r` of the rows `r < k` with bit `k` set has
trace zero against every word of the second matrix, and it is not zero. -/
theorem exists_pivot {k : ℕ} (hk : k < 128) {s : Array ℕ × Array ℕ} (hI : Inv k s) :
    ∃ j, k ≤ j ∧ j < 128 ∧ s.1[j]!.testBit k = true := by
  obtain ⟨-, -, hspan, hrows⟩ := hI
  by_contra hno
  have hno' : ∀ j, k ≤ j → j < 128 → s.1[j]!.testBit k = false := fun j h1 h2 =>
    Bool.eq_false_iff.mpr fun h => hno ⟨j, h1, h2, h⟩
  let w : F128 := F128.X ^ k +
    ∑ r ∈ Finset.range k, if s.1[r]!.testBit k then F128.X ^ r else 0
  have hw : w = 0 := by
    refine hspan w fun r hr => ?_
    have hsum : tr 128 (F128.ofNat s.2[r]! *
          ∑ r' ∈ Finset.range k, if s.1[r']!.testBit k then F128.X ^ r' else 0) =
        if r < k ∧ s.1[r]!.testBit k = true then 1 else 0 := by
      rw [Finset.mul_sum, show tr 128 (∑ i ∈ Finset.range k, F128.ofNat s.2[r]! *
          (if s.1[i]!.testBit k then F128.X ^ i else 0)) =
        ∑ i ∈ Finset.range k, tr 128 (F128.ofNat s.2[r]! *
          (if s.1[i]!.testBit k then F128.X ^ i else 0)) from map_sum (trHom 128) _ _]
      have hterm : ∀ i ∈ Finset.range k, tr 128 (F128.ofNat s.2[r]! *
            (if s.1[i]!.testBit k then F128.X ^ i else 0)) =
          if i = r then (if s.1[r]!.testBit k then 1 else 0) else 0 := by
        intro i hi
        have hik : i < k := Finset.mem_range.mp hi
        by_cases hb : s.1[i]!.testBit k = true
        · simp only [hb, ↓reduceIte]
          rw [(hrows r hr).1.tr_eq (by omega), (hrows r hr).2 i hik]
          by_cases hir : i = r
          · subst hir
            simp [hb]
          · simp [hir, Ne.symm hir]
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, mul_zero, tr_zero]
          by_cases hir : i = r
          · subst hir
            simp [hb]
          · simp [hir]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range k) r]
      by_cases hrk : r < k
      · simp [hrk]
      · simp [hrk]
    show tr 128 (F128.ofNat s.2[r]! * (F128.X ^ k +
      ∑ r ∈ Finset.range k, if s.1[r]!.testBit k then F128.X ^ r else 0)) = 0
    rw [mul_add, tr_add, hsum, (hrows r hr).1.tr_eq hk]
    by_cases hrk : r < k
    · by_cases hb : s.1[r]!.testBit k = true
      · simp [hrk, hb, CharTwo.add_self_eq_zero]
      · simp [hb]
    · have hb := hno' r (by omega) hr
      simp [hrk, hb]
  have hcoord : F128.coord w k = 1 := by
    show F128.coordHom k (F128.X ^ k +
      ∑ r ∈ Finset.range k, if s.1[r]!.testBit k then F128.X ^ r else 0) = 1
    rw [map_add, map_sum, Finset.sum_eq_zero, add_zero]
    · show F128.coord (F128.X ^ k) k = 1
      rw [F128.coord_X_pow hk]
      simp
    · intro r hr
      have hrk : r < k := Finset.mem_range.mp hr
      show F128.coord (if s.1[r]!.testBit k then F128.X ^ r else 0) k = 0
      split
      · rw [F128.coord_X_pow (by omega)]
        simp [Nat.ne_of_gt hrk]
      · exact F128.coord_zero k
  rw [hw, F128.coord_zero] at hcoord
  exact zero_ne_one hcoord

/-! ## The specification -/

/-- **The trace basis of the specification.** `Spec.RingSwitch.traceBasis` returns the trace mask
`2 ^ 121 + 2 ^ 127`, the table `RustBasis.dualWords` and the word `2 ^ 121`. -/
theorem traceBasis_eq :
    RingSwitch.traceBasis = .ok ⟨traceMask, RustBasis.dualWords.toArray, 2 ^ 121⟩ := by
  unfold RingSwitch.traceBasis
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, RingSwitch.lanes,
    RingSwitch.laneLog, ite_pure_yield, List.forIn_pure_yield_eq_foldl, pure_bind, Prod.mk.eta,
    Nat.reducePow, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  rw [forIn_eq_of_step _ _ (fun i m => m ||| (if i = 121 ∨ i = 127 then 1 else 0) <<< i)]
  swap
  · intro i hi m
    have hi' : i < 128 := by simpa using hi
    simp only [fieldTrace_two_pow hi']
    by_cases hc : i = 121 ∨ i = 127 <;> simp [hc]
  rw [show (List.range' 0 128).foldl
      (fun b a => b ||| (if a = 121 ∨ a = 127 then 1 else 0) <<< a) 0 = traceMask by
    decide +kernel]
  simp only [pure_bind]
  rw [show List.find? traceMask.testBit (List.range 128) = some 121 by decide +kernel]
  refine forIn_range'_bind _ Inv 128 _ _ _ inv_gramInit ?_ ?_
  · intro m hm b hP
    obtain ⟨j, hj1, hj2, hjbit⟩ := exists_pivot hm hP
    obtain ⟨p, hp, hspec⟩ := forIn_find (ε := String) (fun j => b.1[j]!.testBit m)
      (List.range' m (128 - m)) m
    have hp3 : m ≤ p ∧ p < 128 ∧ b.1[p]!.testBit m = true := by
      rcases hspec with ⟨-, hall⟩ | ⟨hmem, hbit⟩
      · have := hall j (List.mem_range'_1.mpr ⟨hj1, by omega⟩)
        rw [hjbit] at this
        cases this
      · have := List.mem_range'_1.mp hmem
        exact ⟨this.1, by omega, hbit⟩
    refine ⟨_, ?_, inv_elim hm hP hp3.1 hp3.2.1 hp3.2.2⟩
    rw [hp]
    show (if b.1[p]!.testBit m = true then _ else _) = _
    simp only [hp3.2.2, ↓reduceIte]
    rfl
  · intro r hI
    rw [dual_of_inv hI, Nat.one_shiftLeft]
    rfl

/-- The dual words of the specification are the dual family of the model. -/
theorem ofNat_dualWords (i : Fin 128) :
    F128.ofNat RustBasis.dualWords.toArray[(i : ℕ)]! = RustBasis.dual i := by
  rw [RustBasis.dual, List.getElem!_toArray, List.getElem!_eq_getElem?_getD,
    List.getD_eq_getElem?_getD]
  rfl

/-- **The basis that the specification computes is the basis of the model.** For the value `b`
that `Spec.RingSwitch.traceBasis` returns, the words `b.dual` are `RustBasis.dual`, the word
`b.rho` is `RustBasis.rho`, and the parity under `b.traceMask` is the trace. -/
theorem traceBasis_spec :
    ∃ b, RingSwitch.traceBasis = .ok b ∧
      (∀ i : Fin 128, F128.ofNat b.dual[(i : ℕ)]! = RustBasis.dual i) ∧
      F128.ofNat b.rho = RustBasis.rho ∧
      ∀ v, tr 128 (F128.ofNat v) = 1 ↔ RingSwitch.traceParity b.traceMask v = true :=
  ⟨_, traceBasis_eq, ofNat_dualWords, RustBasis.rho_eq_ofNat.symm, tr_ofNat_eq_one_iff⟩

end PQZcash.Hinoki.ZK.RustBasisSpec
