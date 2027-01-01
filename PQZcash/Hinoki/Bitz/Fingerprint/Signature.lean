module

public import PQZcash.Hinoki.Bitz.Primality

@[expose] public section

/-!
# Prime factors of a BitZ fingerprint modulus

A passing candidate may be treated as a divisor without assuming that it is prime.
For each base, all of its prime factors have the same exponent of two in the
multiplicative order of the base. We record this by the step at which the test
sees 1 or -1. The step is unique even if the odd exponent changes.

A second consequence of the test restricts repeated factors. If p² divides
the candidate then each base raised to p - 1 is 1 modulo p².
-/

namespace PQZcash.Hinoki.Bitz.Fingerprint

def bases : List ℕ := [2, 325, 9375, 28178, 450775, 9780504, 1795265022]

structure Passes (n : ℕ) : Prop where
  large : 2 ^ 63 ≤ n
  small : n < 2 ^ 64
  test : isPrime n = true

variable {n p a i j : ℕ}

theorem Passes.strong (h : Passes n) (ha : a ∈ bases) : StrongProbablePrime n a :=
  (strongProbablePrime_of_isPrime h.large h.small h.test).2 a ha

theorem Passes.noSmall (h : Passes n) (hp : p.Prime) (hd : p ∣ n) : 37 < p := by
  have hn := h.large
  have test := h.test
  unfold isPrime at test
  rw [ite_eq_right (by omega)] at test
  split at test
  · rename_i q hq
    have mem := List.mem_of_find?_eq_some hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rw [beq_iff_eq] at test
    omega
  · rename_i hnone
    by_contra! small
    have mem : p ∈ [2,3,5,7,11,13,17,19,23,29,31,37] := by
      have aux : ∀ k : Fin 38, k.val.Prime → k.val ∈ [2,3,5,7,11,13,17,19,23,29,31,37] := by
        decide +kernel
      exact aux ⟨p, by omega⟩ hp
    exact List.find?_eq_none.mp hnone p mem (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))

/-- Step zero records an initial 1. Step i+1 records -1 after i squarings. -/
def StepAt (p a j : ℕ) : Prop :=
  ∃ d : ℕ, Odd d ∧ (if j = 0 then (a : ZMod p) ^ d = 1
    else (a : ZMod p) ^ (d * 2 ^ (j - 1)) = -1)

theorem StepAt.one (h : StepAt p a i) (hi : i ≤ j) :
    ∃ d : ℕ, Odd d ∧ (a : ZMod p) ^ (d * 2 ^ j) = 1 := by
  obtain ⟨d, odd, e⟩ := h
  refine ⟨d, odd, ?_⟩
  split at e
  · rw [pow_mul, e, one_pow]
  · rw [show j = (i - 1 + 1) + (j - i) by omega, pow_add, pow_succ, ← mul_assoc,
      ← mul_assoc, pow_mul, pow_mul, e, neg_one_sq, one_pow]

theorem StepAt.not_lt (hp : 2 < p) (h : StepAt p a i) (g : StepAt p a j) : ¬ i < j := by
  intro lt
  obtain ⟨d, odd, one⟩ := h.one (show i ≤ j - 1 by omega)
  obtain ⟨e, _, minus⟩ := g
  rw [ite_eq_right (by omega)] at minus
  have eq : (1 : ZMod p) = -1 := by
    calc
      _ = ((a : ZMod p) ^ (d * 2 ^ (j - 1))) ^ e := by rw [one, one_pow]
      _ = ((a : ZMod p) ^ (e * 2 ^ (j - 1))) ^ d := by rw [← pow_mul, ← pow_mul]; ring_nf
      _ = -1 := by rw [minus, odd.neg_one_pow]
  have hz : (2 : ZMod p) = 0 := by rw [show (2 : ZMod p) = 1 + 1 by ring, eq_neg_iff_add_eq_zero.mp eq]
  exact (Nat.not_dvd_of_pos_of_lt (by decide) hp)
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz))

noncomputable def stepOf (p a : ℕ) : ℕ := Classical.epsilon (StepAt p a)

theorem StepAt.eq (hp : 2 < p) (h : StepAt p a j) : stepOf p a = j := by
  have g : StepAt p a (stepOf p a) := Classical.epsilon_spec ⟨_, h⟩
  exact le_antisymm (le_of_not_gt (h.not_lt hp g)) (le_of_not_gt (g.not_lt hp h))

theorem step_of_strong (h : StrongProbablePrime n a) (hn : 2 < n) (hd : p ∣ n)
    (hp : 2 < p) : stepOf p a = stepOf n a := by
  obtain ⟨s, d, odd, _, pass⟩ := h
  have ho := Nat.odd_iff.mpr odd
  rcases pass with one | ⟨r, _, minus⟩
  · have both : ∀ q : ℕ, q ∣ n → StepAt q a 0 := by
      intro q hq
      have e : a ^ d ≡ 1 [MOD n] := one.trans (Nat.mod_eq_of_lt (by omega : 1 < n)).symm
      refine ⟨d, ho, ?_⟩
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (e.of_dvd hq)
    exact ((both p hd).eq hp).trans ((both n dvd_rfl).eq hn).symm
  · have both : ∀ q : ℕ, q ∣ n → StepAt q a (r + 1) := by
      intro q hq
      have e : a ^ (d * 2 ^ r) ≡ n - 1 [MOD n] :=
        minus.trans (Nat.mod_eq_of_lt (by omega : n - 1 < n)).symm
      refine ⟨d, ho, ?_⟩
      have z := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (e.of_dvd hq)
      rw [Nat.cast_pow, Nat.cast_sub (by omega), (ZMod.natCast_eq_zero_iff _ _).mpr hq] at z
      simpa using z
    exact ((both p hd).eq hp).trans ((both n dvd_rfl).eq hn).symm

/-- The code only needs to preserve equality. Collisions merge groups. -/
def code (l : List ℕ) := l.foldl (fun x y => 19 * x + y) 0

noncomputable def signature (p : ℕ) := code (bases.map (stepOf p))

theorem Passes.same (h : Passes n) (hp : p.Prime) (hd : p ∣ n) :
    signature p = signature n := by
  have high := h.large
  have low := h.noSmall hp hd
  exact congrArg code (List.map_congr_left fun _ ha =>
    step_of_strong (h.strong ha) (by omega) hd (by omega))

theorem Passes.fermat (h : Passes n) (ha : a ∈ bases) (hd : p ∣ n) :
    (a : ZMod p) ^ (n - 1) = 1 := by
  have high := h.large
  obtain ⟨s, d, _, decomp, pass⟩ := h.strong ha
  rw [decomp]
  rcases pass with one | ⟨r, lt, minus⟩
  · have e : a ^ d ≡ 1 [MOD n] := one.trans (Nat.mod_eq_of_lt (by omega : 1 < n)).symm
    rw [pow_mul, ← Nat.cast_pow, (ZMod.natCast_eq_natCast_iff _ _ _).mpr (e.of_dvd hd),
      Nat.cast_one, one_pow]
  · have e : a ^ (d * 2 ^ r) ≡ n - 1 [MOD n] :=
      minus.trans (Nat.mod_eq_of_lt (by omega : n - 1 < n)).symm
    have z := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (e.of_dvd hd)
    rw [Nat.cast_pow, Nat.cast_sub (by omega), (ZMod.natCast_eq_zero_iff _ _).mpr hd,
      Nat.cast_one, zero_sub] at z
    rw [show s = (r + 1) + (s - (r + 1)) by omega, pow_add, pow_succ, ← mul_assoc,
      ← mul_assoc, pow_mul, pow_mul, z, neg_one_sq, one_pow]

theorem Passes.not_dvd (h : Passes n) (ha : a ∈ bases) (hp : p.Prime) (hd : p ∣ n) :
    ¬ p ∣ a := by
  have high := h.large
  have : Fact p.Prime := ⟨hp⟩
  intro bad
  have e := h.fermat ha hd
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr bad, zero_pow (by omega)] at e
  exact zero_ne_one e

theorem Passes.square (h : Passes n) (ha : a ∈ bases) (hp : p.Prime) (hd : p ^ 2 ∣ n) :
    (a % (p * p)) ^ (p - 1) % (p * p) = 1 := by
  have high := h.large
  have dp : p ∣ n := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd
  have cp := (hp.coprime_iff_not_dvd.mpr (h.not_dvd ha hp dp)).symm
  have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient (cp.pow_right 2))
  rw [Nat.totient_prime_pow hp (by decide), Nat.cast_pow, Nat.cast_one, pow_one] at e
  let k := orderOf (a : ZMod (p ^ 2))
  have hk : k ∣ n - 1 := orderOf_dvd_of_pow_eq_one (h.fermat ha hd)
  have cop : k.Coprime p := ((Nat.coprime_self_sub_left (show 1 ≤ n by omega)).mpr
    (Nat.coprime_one_left n)).of_dvd_left hk |>.of_dvd_right dp
  have step : (a : ZMod (p ^ 2)) ^ (p - 1) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (cop.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one e))
  have low := hp.two_le
  have modEq : (a % (p ^ 2)) ^ (p - 1) ≡ 1 [MOD p ^ 2] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [Nat.cast_pow, ZMod.natCast_mod, Nat.cast_one, step])
  rw [← sq p]
  exact Eq.trans modEq (Nat.mod_eq_of_lt (by nlinarith : 1 < p ^ 2))

end PQZcash.Hinoki.Bitz.Fingerprint
