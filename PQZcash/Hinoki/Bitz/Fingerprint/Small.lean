module

public import PQZcash.Hinoki.Bitz.Fingerprint.Signature

@[expose] public section

/-!
# The contribution of prime factors below 8192

Each such factor occurs at most once in a passing candidate. Among distinct
small factors with a common signature, replacing each by 8192 increases the
product by at most 2^26. The kernel checks both finite calculations.

The sieve only needs to include each possible small prime. A partition by
bits of the signature lets the kernel check a product bound for each group.
Splitting stops as soon as the whole group satisfies the requested bound.
The divisor count also uses this partition with a separate size check.
-/

namespace PQZcash.Hinoki.Bitz.Fingerprint

def sieve : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]

def possible (p : ℕ) : Bool :=
  decide (37 < p) && ! (sieve.any fun a => decide (a < p) && p % a == 0)

def smallFactors : List ℕ :=
  ((List.range 8192).filter possible).filter fun p => ! bases.any (fun a => a % p == 0)

variable {n p a : ℕ}

theorem Passes.mem (h : Passes n) (hp : p.Prime) (hd : p ∣ n) (lt : p < 8192) :
    p ∈ smallFactors := by
  simp only [smallFactors, List.mem_filter, List.mem_range, possible, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
  refine ⟨⟨lt, h.noSmall hp hd, ?_⟩, fun b hb e => h.not_dvd hb hp hd (Nat.dvd_of_mod_eq_zero e)⟩
  rintro b hb ⟨hlt, he⟩
  have one := (Nat.prime_def_lt.mp hp).2 b hlt (Nat.dvd_of_mod_eq_zero he)
  subst b
  exact absurd hb (by decide)

def search (p x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if x == 1 then 0 else if x == p - 1 then 1 else search p (x * x % p) i + 1

def oddPart (p : ℕ) := (p - 1) >>> trailingZeros 16 (p - 1)

def step (p a : ℕ) := search p ((a % p) ^ oddPart p % p) 14

def key (p : ℕ) := code (bases.map (step p))

def checkStep (p a : ℕ) : Bool :=
  let d := oddPart p
  let j := step p a
  decide (d % 2 = 1) && if j == 0 then (a % p) ^ d % p == 1
    else ((a % p) ^ d % p) ^ (2 ^ (j - 1)) % p == p - 1

def checkFactor (p : ℕ) : Bool :=
  bases.all (checkStep p) && [2, 325].any fun a => (a % (p * p)) ^ (p - 1) % (p * p) != 1

theorem factors_checked : smallFactors.all checkFactor = true := by decide +kernel

theorem step_eq (hp : 2 < p) (ok : checkStep p a = true) : stepOf p a = step p a := by
  simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  refine StepAt.eq hp ⟨oddPart p, Nat.odd_iff.mpr ok.1, ?_⟩
  have h := ok.2
  split at h
  · rename_i hj
    rw [ite_eq_left hj]
    have z := congrArg (fun k : ℕ => (k : ZMod p)) (beq_iff_eq.mp h)
    simpa only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one] using z
  · rename_i hj
    rw [ite_eq_right hj, pow_mul]
    have z := congrArg (fun k : ℕ => (k : ZMod p)) (beq_iff_eq.mp h)
    simpa only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ p),
      ZMod.natCast_self, Nat.cast_one, zero_sub] using z

theorem key_eq (hm : p ∈ smallFactors) : key p = signature p := by
  have low := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp
    (List.mem_filter.mp (List.mem_filter.mp hm).1).2).1
  have ok := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp factors_checked p hm)).1
  exact congrArg code (List.map_congr_left fun a ha =>
    (step_eq (by omega) (List.all_eq_true.mp ok a ha)).symm)

theorem Passes.squareFreeBelow (h : Passes n) (hp : p.Prime) (lt : p < 8192) : ¬ p ^ 2 ∣ n := by
  intro hd
  have hm := h.mem hp (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd) lt
  have e := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp factors_checked p hm)).2
  obtain ⟨a, ha, bad⟩ := List.any_eq_true.mp e
  have mem : a ∈ bases := List.mem_append_left [9375,28178,450775,9780504,1795265022] ha
  exact (bne_iff_ne.mp bad) (h.square mem hp hd)

def enough (l : List ℕ) : Bool := decide (8192 ^ l.length ≤ 2 ^ 26 * l.prod)

/-- Split on bits of the signature until each list passes the check.
Equal signatures always take the same branch. -/
def checkPartition (test : List ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, l => test l
  | i + 1, l => if test l then true else
      let f := fun p => (key p).testBit i
      checkPartition test i (l.filter f) && checkPartition test i (l.filter fun p => !(f p))

theorem group_of_check {test : List ℕ → Bool} {i : ℕ} {l : List ℕ}
    (ok : checkPartition test i l = true) (k : ℕ) :
    ∃ g : List ℕ, test g = true ∧ g ⊆ l ∧ ∀ p ∈ l, key p = k → p ∈ g := by
  induction i generalizing l with
  | zero => exact ⟨l, ok, List.Subset.refl _, fun _ hp _ => hp⟩
  | succ i ih =>
    rw [checkPartition] at ok
    split at ok
    · exact ⟨l, by assumption, List.Subset.refl _, fun _ hp _ => hp⟩
    obtain ⟨left, right⟩ := Bool.and_eq_true _ _ |>.mp ok
    cases e : k.testBit i
    · obtain ⟨g, yes, sub, all⟩ := ih right
      exact ⟨g, yes, (fun _ h => (List.mem_filter.mp (sub h)).1), fun p hp eq =>
        all p (List.mem_filter.mpr ⟨hp, by simp [eq, e]⟩) eq⟩
    · obtain ⟨g, yes, sub, all⟩ := ih left
      exact ⟨g, yes, (fun _ h => (List.mem_filter.mp (sub h)).1), fun p hp eq =>
        all p (List.mem_filter.mpr ⟨hp, by simp [eq, e]⟩) eq⟩

def checkGroups := checkPartition enough

theorem groups_checked : checkGroups 16 smallFactors = true := by decide +kernel

theorem enough_subset {l : List ℕ} (le : ∀ p ∈ l, p ≤ 8192) (ok : enough l = true)
    (s : Finset ℕ) (sub : ∀ p ∈ s, p ∈ l) :
    8192 ^ s.card ≤ 2 ^ 26 * ∏ p ∈ s, p := by
  obtain ⟨t, perm, hl⟩ := List.subperm_iff.mp
    (s.nodup_toList.subperm (fun _ hp => sub _ (Finset.mem_toList.mp hp)))
  have aux : ∀ {u v : List ℕ}, u.Sublist v → (∀ p ∈ v, p ≤ 8192) →
      8192 ^ u.length * v.prod ≤ 8192 ^ v.length * u.prod := by
    intro u v huv
    induction huv with
    | slnil => simp
    | @cons l₁ l₂ a h ih =>
      intro hle
      rw [List.prod_cons, List.length_cons, pow_succ]
      have ha := hle a List.mem_cons_self
      have ht := ih (fun p hp => hle p (List.mem_cons_of_mem _ hp))
      calc
        _ = a * (8192 ^ l₁.length * l₂.prod) := by ring
        _ ≤ 8192 * (8192 ^ l₂.length * l₁.prod) := Nat.mul_le_mul ha ht
        _ = _ := by ring
    | @cons_cons l₁ l₂ a h ih =>
      intro hle
      simp only [List.prod_cons, List.length_cons, pow_succ]
      have ht := ih (fun p hp => hle p (List.mem_cons_of_mem _ hp))
      calc
        _ = 8192 * a * (8192 ^ l₁.length * l₂.prod) := by ring
        _ ≤ 8192 * a * (8192 ^ l₂.length * l₁.prod) := Nat.mul_le_mul_left _ ht
        _ = _ := by ring
  have hh := aux hl fun p h => le p (perm.mem_iff.mp h)
  rw [perm.prod_eq, perm.length_eq, Finset.length_toList, Finset.prod_toList] at hh
  have bound : 8192 ^ l.length ≤ 2 ^ 26 * l.prod := of_decide_eq_true ok
  have pos : 0 < l.prod := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at bound
    exact absurd bound (not_le_of_gt (by positivity))
  apply Nat.le_of_mul_le_mul_right _ pos
  exact hh.trans ((Nat.mul_le_mul_right _ bound).trans_eq (by ring))

theorem of_check {i : ℕ} {l : List ℕ} (le : ∀ p ∈ l, p ≤ 8192)
    (ok : checkGroups i l = true) (s : Finset ℕ) (sub : ∀ p ∈ s, p ∈ l)
    (k : ℕ) (same : ∀ p ∈ s, key p = k) : 8192 ^ s.card ≤ 2 ^ 26 * ∏ p ∈ s, p := by
  obtain ⟨g, ok, subset, all⟩ := group_of_check ok k
  exact enough_subset (fun p hp => le p (subset hp)) ok s fun p hp =>
    all p (sub p hp) (same p hp)

theorem small_product (s : Finset ℕ) (sub : ∀ p ∈ s, p ∈ smallFactors)
    (k : ℕ) (same : ∀ p ∈ s, signature p = k) :
    8192 ^ s.card ≤ 2 ^ 26 * ∏ p ∈ s, p :=
  of_check (l := smallFactors) (i := 16)
    (fun _ h => (List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp h).1).1).le)
    groups_checked s sub k (fun p h => (key_eq (sub p h)).trans (same p h))

end PQZcash.Hinoki.Bitz.Fingerprint
