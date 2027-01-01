module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Set.Card
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The Johnson bound

If any two words of a code agree at few positions, then few of its words agree with one word at
many positions. With `n` positions, any two words agreeing at no more than `a` of them, and
`t * t > n * a`, at most `n * (t - a) / (t * t - n * a)` words of the code agree with any one
word at `t` positions or more. This is the Johnson bound, in the form with agreements.

## Codes

A word is a function from the positions, of which there are finitely many, to an alphabet. A
code is a set of words, and nothing more is asked of it: no field, and no linearity.

* `agreement u v` is the number of positions at which two words agree. With the Hamming distance
  it adds up to the number of positions (`agreement_add_hammingDist`).
* `Overlap C a` says that any two different words of `C` agree at no more than `a` positions.
* `ListDecodable C t L` says that, for every word, at most `L` words of `C` agree with it at `t`
  positions or more. The bound is on the number of elements of a set, so it says that they are
  finitely many. `listDecodable_iff` is the same for finite lists.

## The argument

Take a list of `L` words that each agree with `w` at `t` positions or more, and for each of them
`t` of those positions. Two different words of the list share at most `a` of their positions,
because they agree with each other wherever both agree with `w`. Count, for each position, the
words of the list that hold it. These counts sum to `L * t`, and their squares sum to the number
of pairs of words with a position that both hold, which is at most `L * t + L * (L - 1) * a`.
The square of a sum of `n` numbers is at most `n` times the sum of their squares, so
`(L * t) ^ 2 ≤ n * (L * t + L * (L - 1) * a)`, which is `L * (t * t - n * a) ≤ n * (t - a)`.

## What is proved

* `card_mul_sq_le_of_inter` is the count, for sets of `t` positions any two of which share at
  most `a`.
* `Overlap.card_mul_le` is the bound on a list, in natural numbers and without division.
* `Overlap.listDecodable` is the Johnson bound: a code with the overlap `a` is list decodable
  at every agreement `t` with `t * t > n * a`, and the bound is the quotient rounded down.
* `Overlap.of_map` gives the overlap of a code whose symbols hold symbols of another, such as
  an interleaved code.
* `ListDecodable.encard_messages_le` counts messages in place of words, for an encoder that is
  injective.

Nothing here is about a particular code. `PQZcash/Coding/ReedSolomon.lean` has the overlap of
Reed–Solomon codes.
-/

namespace PQZcash.Coding

open Finset

variable {ι κ α β : Type*} [Fintype ι] [DecidableEq α] [DecidableEq β]

/-! ## Agreement -/

/-- The number of positions at which two words agree. -/
def agreement (u v : ι → α) : ℕ := #{i | u i = v i}

/-- The positions at which two words agree and those at which they differ are all the
positions. -/
theorem agreement_add_hammingDist (u v : ι → α) :
    agreement u v + hammingDist u v = Fintype.card ι := by
  rw [agreement, hammingDist, ← card_univ]
  exact card_filter_add_card_filter_not _

/-- Two words agree at no more positions than there are. -/
theorem agreement_le_card (u v : ι → α) : agreement u v ≤ Fintype.card ι := by
  have h := agreement_add_hammingDist u v
  omega

/-- Two words agree at every position exactly if they are the same word. -/
theorem agreement_eq_card_iff {u v : ι → α} : agreement u v = Fintype.card ι ↔ u = v := by
  have h := agreement_add_hammingDist u v
  rw [← hammingDist_eq_zero]
  omega

/-- Words whose symbols are mapped agree wherever they agreed. -/
theorem agreement_le_agreement_comp (f : α → β) (u v : ι → α) :
    agreement u v ≤ agreement (f ∘ u) (f ∘ v) := by
  refine card_le_card fun i hi => ?_
  rw [mem_filter] at hi ⊢
  exact ⟨hi.1, congrArg f hi.2⟩

/-! ## Overlap -/

/-- Any two different words of the code `C` agree at no more than `a` positions. -/
def Overlap (C : Set (ι → α)) (a : ℕ) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → agreement u v ≤ a

/-- **A code whose symbols hold symbols of `C`.** If any two different words of `D` are different
words of `C` under some map of the symbols, then `D` has the overlap of `C`: the two agree only
where their images do. An interleaved code is such a `D`, with the maps that read one lane. -/
theorem Overlap.of_map {C : Set (ι → α)} {a : ℕ} (hC : Overlap C a) {D : Set (ι → β)}
    (h : ∀ u ∈ D, ∀ v ∈ D, u ≠ v → ∃ f : β → α, f ∘ u ∈ C ∧ f ∘ v ∈ C ∧ f ∘ u ≠ f ∘ v) :
    Overlap D a := by
  intro u hu v hv hne
  obtain ⟨f, hfu, hfv, hfne⟩ := h u hu v hv hne
  exact (agreement_le_agreement_comp f u v).trans (hC _ hfu _ hfv hfne)

/-! ## List decodability -/

/-- The words of `C` that agree with the word `w` at `t` positions or more. -/
def near (C : Set (ι → α)) (w : ι → α) (t : ℕ) : Set (ι → α) := {c ∈ C | t ≤ agreement c w}

/-- **List decodability, by agreements.** For every word, the words of `C` that agree with it at
`t` positions or more number at most `L`. -/
def ListDecodable (C : Set (ι → α)) (t L : ℕ) : Prop := ∀ w : ι → α, (near C w t).encard ≤ L

/-- A set has at most `L` elements if each of its finite parts has. -/
theorem encard_le_of_forall_finset {γ : Type*} {s : Set γ} {L : ℕ}
    (h : ∀ S : Finset γ, (S : Set γ) ⊆ s → #S ≤ L) : s.encard ≤ L := by
  by_contra hlt
  rw [not_le] at hlt
  -- Otherwise the set has a part of `L + 1` elements.
  obtain ⟨t, hts, ht⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  have hfin : t.Finite := Set.finite_of_encard_eq_coe (k := L + 1) (by exact_mod_cast ht)
  have hcard := h hfin.toFinset (by simpa using hts)
  rw [hfin.encard_eq_coe_toFinset_card] at ht
  have : hfin.toFinset.card = L + 1 := by exact_mod_cast ht
  omega

/-- A code is list decodable exactly if every finite list of its words that each agree with one
word at `t` positions or more has at most `L` of them. -/
theorem listDecodable_iff {C : Set (ι → α)} {t L : ℕ} :
    ListDecodable C t L
      ↔ ∀ (w : ι → α) (S : Finset (ι → α)), (∀ c ∈ S, c ∈ C ∧ t ≤ agreement c w) → #S ≤ L := by
  constructor
  · intro h w S hS
    have hsub : (S : Set (ι → α)) ⊆ near C w t := fun c hc => hS c hc
    have hle := (Set.encard_le_encard hsub).trans (h w)
    rw [Set.encard_coe_eq_coe_finsetCard] at hle
    exact_mod_cast hle
  · intro h w
    exact encard_le_of_forall_finset fun S hS => h w S fun c hc => hS hc

/-- A part of a list decodable code is list decodable, at every agreement from `t` on and with
every bound from `L` on. -/
theorem ListDecodable.mono {C D : Set (ι → α)} {t t' L L' : ℕ} (h : ListDecodable C t L)
    (hD : D ⊆ C) (ht : t ≤ t') (hL : L ≤ L') : ListDecodable D t' L' := by
  intro w
  have hsub : near D w t' ⊆ near C w t := fun c hc => ⟨hD hc.1, ht.trans hc.2⟩
  exact (Set.encard_le_encard hsub).trans ((h w).trans (by exact_mod_cast hL))

/-- **The messages of a list.** If the words that an encoder gives are list decodable, and the
encoder is injective on a set of messages, then for every word at most `L` messages of the set
have a codeword that agrees with it at `t` positions or more. -/
theorem ListDecodable.encard_messages_le {μ : Type*} {encode : μ → ι → α} {t L : ℕ}
    (h : ListDecodable (Set.range encode) t L) {M : Set μ} (hM : Set.InjOn encode M)
    (w : ι → α) : {m ∈ M | t ≤ agreement (encode m) w}.encard ≤ L := by
  have hinj : Set.InjOn encode {m ∈ M | t ≤ agreement (encode m) w} :=
    hM.mono fun m hm => hm.1
  have hsub : encode '' {m ∈ M | t ≤ agreement (encode m) w} ⊆ near (Set.range encode) w t := by
    rintro c ⟨m, hm, rfl⟩
    exact ⟨Set.mem_range_self m, hm.2⟩
  rw [← hinj.encard_image]
  exact (Set.encard_le_encard hsub).trans (h w)

/-! ## The Johnson bound -/

/-- **Sets that share little are few.** For a list of sets of `t` positions each, any two of
which share at most `a`: the number of sets times `t * t` is at most the number of positions
times `t + (L - 1) * a`, with `L` the number of sets. -/
theorem card_mul_sq_le_of_inter [DecidableEq ι] {S : Finset κ} {A : κ → Finset ι} {t a : ℕ}
    (hcard : ∀ c ∈ S, #(A c) = t)
    (hinter : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → #(A c ∩ A c') ≤ a) :
    #S * (t * t) ≤ Fintype.card ι * (t + (#S - 1) * a) := by
  classical
  -- The number of the sets that hold a position.
  let m : ι → ℕ := fun i => ∑ c ∈ S, if i ∈ A c then 1 else 0
  -- Summed over the positions, these numbers are the sizes of the sets.
  have hsum : ∑ i, m i = #S * t := by
    calc ∑ i, m i = ∑ c ∈ S, ∑ i, (if i ∈ A c then 1 else 0) := sum_comm
      _ = ∑ c ∈ S, #(A c) := by
          refine sum_congr rfl fun c _ => ?_
          rw [← card_filter, filter_univ_mem]
      _ = #S * t := by rw [sum_congr rfl hcard, sum_const, smul_eq_mul]
  -- Their squares count the pairs of sets with a position that both hold.
  have hsq : ∑ i, m i ^ 2 = ∑ c ∈ S, ∑ c' ∈ S, #(A c ∩ A c') := by
    have hpair : ∀ i, m i ^ 2 = ∑ c ∈ S, ∑ c' ∈ S, if i ∈ A c ∩ A c' then 1 else 0 := by
      intro i
      rw [sq, sum_mul_sum]
      refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => ?_
      by_cases h : i ∈ A c <;> by_cases h' : i ∈ A c' <;> simp [h, h']
    simp_rw [hpair]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun c' _ => ?_
    rw [← card_filter, filter_univ_mem]
  -- A set shares all of its positions with itself, and at most `a` with each other set.
  have hpairs : ∑ c ∈ S, ∑ c' ∈ S, #(A c ∩ A c') ≤ #S * (t + (#S - 1) * a) := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun c hc => ?_
    rw [← add_sum_erase S _ hc, inter_self, hcard c hc]
    refine Nat.add_le_add_left ?_ t
    calc ∑ c' ∈ S.erase c, #(A c ∩ A c') ≤ ∑ _c' ∈ S.erase c, a :=
          sum_le_sum fun c' hc' =>
            hinter c hc c' (mem_of_mem_erase hc') (ne_of_mem_erase hc').symm
      _ = (#S - 1) * a := by rw [sum_const, card_erase_of_mem hc, smul_eq_mul]
  -- The square of a sum is at most the number of terms times the sum of the squares.
  have hcs : (∑ i, m i) ^ 2 ≤ Fintype.card ι * ∑ i, m i ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := m)
    simpa using h
  rw [hsum, hsq] at hcs
  rcases Nat.eq_zero_or_pos #S with hzero | hpos
  · simp [hzero]
  · refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc #S * (#S * (t * t)) = (#S * t) ^ 2 := by ring
      _ ≤ Fintype.card ι * ∑ c ∈ S, ∑ c' ∈ S, #(A c ∩ A c') := hcs
      _ ≤ Fintype.card ι * (#S * (t + (#S - 1) * a)) := Nat.mul_le_mul_left _ hpairs
      _ = #S * (Fintype.card ι * (t + (#S - 1) * a)) := by ring

/-- **The Johnson bound, on a list.** In a code of `n` positions any two words of which agree at
no more than `a`, a list of `L` words that each agree with one word at `t` positions or more has
`L * (t * t - n * a) ≤ n * (t - a)`. -/
theorem Overlap.card_mul_le {C : Set (ι → α)} {a : ℕ} (hC : Overlap C a) (w : ι → α) {t : ℕ}
    {S : Finset (ι → α)} (hS : ∀ c ∈ S, c ∈ C ∧ t ≤ agreement c w) :
    #S * (t * t - Fintype.card ι * a) ≤ Fintype.card ι * (t - a) := by
  classical
  -- Each word of the list keeps `t` of the positions at which it agrees with `w`.
  choose! A hsub hcard using fun c (hc : c ∈ S) => exists_subset_card_eq (hS c hc).2
  -- Two different words agree with each other wherever both agree with `w`.
  have hinter : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → #(A c ∩ A c') ≤ a := by
    intro c hc c' hc' hne
    refine (card_le_card fun i hi => ?_).trans (hC c (hS c hc).1 c' (hS c' hc').1 hne)
    rw [mem_inter] at hi
    have h := mem_filter.mp (hsub c hc hi.1)
    have h' := mem_filter.mp (hsub c' hc' hi.2)
    exact mem_filter.mpr ⟨mem_univ i, h.2.trans h'.2.symm⟩
  have hcount := card_mul_sq_le_of_inter hcard hinter
  rcases Nat.eq_zero_or_pos #S with hzero | hpos
  · simp [hzero]
  -- A word of the list holds `t` positions, so `t` is at most their number.
  obtain ⟨c, hc⟩ := card_pos.mp hpos
  have htn : t ≤ Fintype.card ι := (hS c hc).2.trans (agreement_le_card c w)
  rcases Nat.lt_or_ge (Fintype.card ι * a) (t * t) with hlt | hge
  · have hat : a ≤ t := by
      by_contra hat
      rw [not_le] at hat
      have : t * t ≤ Fintype.card ι * a := Nat.mul_le_mul htn hat.le
      omega
    zify [hlt.le, hat, hpos] at hcount ⊢
    nlinarith [hcount]
  · rw [Nat.sub_eq_zero_of_le hge]
    simp

/-- **The Johnson bound.** In a code of `n` positions any two words of which agree at no more
than `a`, the words that agree with any one word at `t` positions or more, where
`t * t > n * a`, number at most `n * (t - a) / (t * t - n * a)`, rounded down. -/
theorem Overlap.listDecodable {C : Set (ι → α)} {a : ℕ} (hC : Overlap C a) {t : ℕ}
    (ht : Fintype.card ι * a < t * t) :
    ListDecodable C t (Fintype.card ι * (t - a) / (t * t - Fintype.card ι * a)) :=
  listDecodable_iff.mpr fun w _ hS =>
    (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt ht)).mpr (hC.card_mul_le w hS)

end PQZcash.Coding
