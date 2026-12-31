module

public import Mathlib.Combinatorics.SetFamily.LYM
public import PQZcash.Hinoki.Bitz.Fingerprint.Factors

@[expose] public section

/-!
# Counting factor sets under a product limit

Each branch fixes which small factors a divisor uses. Including a factor
reduces the remaining product limit. At a leaf all factors are at least
8192, so the limit bounds the size of a subset. The subsets form an
antichain and the LYM inequality bounds their number.

The list of possible small factors can include primes absent from the
residual. When the position budget is full, an absent prime can stand in
for a larger factor. This only increases the number the check allows.
-/

namespace PQZcash.Hinoki.Bitz.Fingerprint

open Finset

theorem antichain_bound {α : Type} [Fintype α] {A : Finset (Finset α)} {c : ℕ}
    (anti : IsAntichain (· ⊆ ·) (A : Set (Finset α))) (pos : 0 < c)
    (le : ∀ u ∈ A, (Fintype.card α).choose u.card ≤ c) : A.card ≤ c := by
  have h := calc
    ∑ _u ∈ A, (c : ℚ)⁻¹
        ≤ ∑ u ∈ A, ((Fintype.card α).choose u.card : ℚ)⁻¹ := by
          gcongr with u hu
          · exact_mod_cast Nat.choose_pos u.card_le_univ
          · exact_mod_cast le u hu
    _ ≤ 1 := lubell_yamamoto_meshalkin_inequality_sum_inv_choose anti
  have hc : 0 < (c : ℚ) := by exact_mod_cast pos
  simpa [mul_inv_le_iff₀ hc] using h

/-- The indices in `t` label incomparable subsets of `s`. -/
def Incomparable (t : Finset ℕ) (f : ℕ → Finset Position) : Prop :=
  ∀ a ∈ t, ∀ b ∈ t, f a ⊆ f b → a = b

variable {s : Finset Position} {t : Finset ℕ} {f : ℕ → Finset Position}

theorem count_layers (sub : ∀ n ∈ t, f n ⊆ s) (anti : Incomparable t f)
    {c : ℕ} (pos : 0 < c) (layers : ∀ n ∈ t, s.card.choose (f n).card ≤ c) :
    t.card ≤ c := by
  let select := fun n => s.attach.filter fun x => x.val ∈ f n
  have image (n : ℕ) (hn : n ∈ t) : (select n).image Subtype.val = f n := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hy).2
    · intro hx
      exact mem_image.mpr ⟨⟨x, sub n hn hx⟩, mem_filter.mpr ⟨mem_attach _ _, hx⟩, rfl⟩
  have comparable : ∀ a ∈ t, ∀ b ∈ t, select a ⊆ select b → a = b := by
    intro a ha b hb h
    apply anti a ha b hb
    rw [← image a ha, ← image b hb]
    exact image_mono _ h
  have inj : Set.InjOn select (t : Set ℕ) :=
    fun a ha b hb eq => comparable a ha b hb (le_of_eq eq)
  rw [← card_image_of_injOn inj]
  apply antichain_bound _ pos
  · intro u hu
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    have eq : (select a).card = (f a).card :=
      (card_image_of_injective _ Subtype.val_injective).symm.trans
        (congrArg Finset.card (image a ha))
    rw [Fintype.card_coe, eq]
    exact layers a ha
  · intro u hu v hv ne h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
    exact ne (congrArg select (comparable a ha b hb h))

/-- Branch on the small prime positions, then bound the remaining layer.
A zero limit rules out even the empty product. -/
def branches : List ℕ → ℕ → ℕ → ℕ
  | [], m, limit => if limit = 0 then 0 else m.choose (Nat.log 8192 limit)
  | p :: ps, m, limit =>
    branches ps (m - 1) limit + branches ps (m - 1) (limit / p)

def Covers (ps : List ℕ) (s : Finset Position) : Prop :=
  ∀ x ∈ s, x.1 < 8192 → x.2 = 0 ∧ x.1 ∈ ps

private theorem choose_mono_left_half {i j m : ℕ} (le : i ≤ j) (hi : j ≤ m / 2) :
    m.choose i ≤ m.choose j := by
  induction le using Nat.decreasingInduction with
  | self => rfl
  | of_succ k hk ih => exact (Nat.choose_le_succ_of_lt_half_left (hk.trans_le hi)).trans ih

theorem large_count {m limit : ℕ} (room : 8 ≤ m) (size : s.card ≤ m)
    (large : Covers [] s) (hi : limit < 2 ^ 64)
    (sub : ∀ n ∈ t, f n ⊆ s) (anti : Incomparable t f)
    (cap : ∀ n ∈ t, weight (f n) ≤ limit) :
    t.card ≤ branches [] m limit := by
  have pow : ∀ n ∈ t, 8192 ^ (f n).card ≤ limit := by
    intro n hn
    refine le_trans ?_ (cap n hn)
    rw [← prod_const]
    exact prod_le_prod fun x hx => le_of_not_gt fun h =>
      List.not_mem_nil ((large x (sub n hn hx) h).2)
  obtain empty | ⟨a, ha⟩ := t.eq_empty_or_nonempty
  · simp [empty]
  have pos : 0 < limit := lt_of_lt_of_le (by positivity) (pow a ha)
  have bound : Nat.log 8192 limit ≤ 4 := by
    have lt := (Nat.pow_log_le_self 8192 pos.ne').trans_lt hi
    exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by decide : 1 < 8192)).mp
      (lt.trans_le (by decide : 2 ^ 64 ≤ 8192 ^ 5)))
  rw [branches, ite_eq_right pos.ne']
  refine count_layers sub anti (Nat.choose_pos (by omega)) fun n hn => ?_
  exact (Nat.choose_le_choose _ size).trans (choose_mono_left_half
    (Nat.le_log_of_pow_le (by decide) (pow n hn)) (by omega))

/-- Consume one position for the head of the list. If it is absent and
all positions are in use, some large position can take its place. -/
theorem Covers.next {p m : ℕ} {ps : List ℕ} (h : Covers (p :: ps) s)
    (le : p ≤ 8192) (room : (p :: ps).length < m) (size : s.card ≤ m) :
    ∃ x : Position, p ≤ x.1 ∧ (s.erase x).card ≤ m - 1 ∧ Covers ps (s.erase x) := by
  obtain ⟨x, lower, smaller, head⟩ : ∃ x : Position, p ≤ x.1 ∧
      (s.erase x).card ≤ m - 1 ∧ ((p, 0) ∈ s → (p, 0) = x) := by
    by_cases hp : (p, 0) ∈ s
    · exact ⟨(p, 0), le_rfl, by rw [card_erase_of_mem hp]; omega, fun _ => rfl⟩
    by_cases spare : s.card < m
    · exact ⟨(p, 0), le_rfl, by rw [erase_eq_of_notMem hp]; omega, fun _ => rfl⟩
    have big : ∃ x ∈ s, 8192 ≤ x.1 := by
      by_contra! small
      let l := (p :: ps).map fun q => (q, 0)
      have sub : s ⊆ l.toFinset := by
        intro x hx
        obtain ⟨eq, mem⟩ := h x hx (small x hx)
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x.1, mem, Prod.ext rfl eq.symm⟩)
      have bound := (card_le_card sub).trans l.toFinset_card_le
      simp only [l, List.length_map] at bound
      omega
    obtain ⟨x, hx, big⟩ := big
    exact ⟨x, le.trans big, by rw [card_erase_of_mem hx]; omega, fun e => (hp e).elim⟩
  refine ⟨x, lower, smaller, ?_⟩
  intro y hy lt
  obtain ⟨ne, mem⟩ := mem_erase.mp hy
  obtain ⟨eq, rest⟩ := h y mem lt
  refine ⟨eq, (List.mem_cons.mp rest).resolve_left fun e => ?_⟩
  have same : y = (p, 0) := Prod.ext e eq
  exact ne (same.trans (head (same ▸ mem)))

/-- Splitting on one position preserves incomparability in each branch.
The include branch removes that position and divides the remaining limit
by a lower bound on its weight. -/
theorem count_branches {ps : List ℕ} {m limit : ℕ}
    (valid : ∀ p ∈ ps, 0 < p ∧ p ≤ 8192) (room : ps.length + 8 ≤ m)
    (size : s.card ≤ m) (cover : Covers ps s) (hi : limit < 2 ^ 64)
    (sub : ∀ n ∈ t, f n ⊆ s) (anti : Incomparable t f)
    (cap : ∀ n ∈ t, weight (f n) ≤ limit) :
    t.card ≤ branches ps m limit := by
  induction ps generalizing m limit s t f with
  | nil => exact large_count room size cover hi sub anti cap
  | cons p ps ih =>
    obtain ⟨pos, le⟩ := valid p List.mem_cons_self
    obtain ⟨x, lower, smaller, rest⟩ := cover.next le (by omega) size
    have tail : ∀ q ∈ ps, 0 < q ∧ q ≤ 8192 := fun q hq => valid q (List.mem_cons_of_mem _ hq)
    have room' : ps.length + 8 ≤ m - 1 := by simp only [List.length_cons] at room; omega
    rw [branches, ← card_filter_add_card_filter_not (fun n => x ∈ f n), add_comm]
    apply Nat.add_le_add
    · refine ih (f := f) tail room' smaller rest hi ?_ ?_ ?_
      · intro a ha
        obtain ⟨mem, absent⟩ := mem_filter.mp ha
        exact subset_erase.mpr ⟨sub a mem, absent⟩
      · exact fun a ha b hb => anti a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
      · exact fun a ha => cap a (mem_filter.mp ha).1
    · refine ih (f := fun n => (f n).erase x) tail room' smaller rest
        ((Nat.div_le_self _ _).trans_lt hi) ?_ ?_ ?_
      · exact fun a ha => erase_subset_erase x (sub a (mem_filter.mp ha).1)
      · intro a ha b hb h
        obtain ⟨ma, _⟩ := mem_filter.mp ha
        obtain ⟨mb, xb⟩ := mem_filter.mp hb
        refine anti a ma b mb fun y hy => ?_
        by_cases eq : y = x
        · exact eq.symm ▸ xb
        · exact mem_of_mem_erase (h (mem_erase.mpr ⟨eq, hy⟩))
      · intro a ha
        obtain ⟨ma, xa⟩ := mem_filter.mp ha
        apply (Nat.le_div_iff_mul_le pos).mpr
        rw [Nat.mul_comm]
        refine (Nat.mul_le_mul_right _ lower).trans ?_
        unfold weight
        rw [mul_prod_erase _ _ xa]
        exact cap a ma

/-- Upper bound on passing divisors for the S1 fingerprint proof. -/
def divisorBound : ℕ := 32373

/-- With at most ten small factors, the 23-position calculation leaves
at least thirteen positions. The leaf bound only needs eight. -/
def fits (l : List ℕ) : Bool :=
  decide (l.length ≤ 10) && decide (branches l 23 (2 ^ 64 - 1) ≤ divisorBound)

theorem branches_checked : checkPartition fits 16 smallFactors = true := by
  decide +kernel

end PQZcash.Hinoki.Bitz.Fingerprint
