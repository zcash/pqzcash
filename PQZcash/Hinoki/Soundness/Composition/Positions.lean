module

public import PQZcash.Hinoki.Soundness.Composition.WorkTest

@[expose] public section

/-!
# The positions of a level's queries

The verifier samples the positions of a level's queries one after another, each from the low
bits of a field element, until it has `count` distinct ones (`Beep.positions`). The number of
samples is not fixed: the answers decide it. So the positions are not a block of a fixed
number of field elements, and a reduction bounds a set of positions, not a set of blocks.

* `positionsTest accept modulus count attempts found s` is the verifier's own sampling as a
  test: from the state `s`, with the positions `found` so far, it samples until it has `count`
  distinct positions below `modulus`, within `attempts` samples, and then says whether
  `accept` holds of them. It says no if the samples run out, as the verifier refuses.
* `chance_positionsTest_le`: against fresh answers, if `accept` holds only of positions that
  are all in one set of `a` positions at most, the test passes with probability at most
  `a (a - 1) … (a - count + 1) / (modulus (modulus - 1) … (modulus - count + 1))`. That is the
  chance that `count` distinct uniform positions are all in the set, whatever the bound on the
  samples. The modulus has to divide `2 ^ 128`, so that the low bits are uniform.
* `Way.ofWorkPositions` is the class of the formula: the test behind a proof of work
  (`WorkTestHit`), with the term `a.descFactorial count / (modulus.descFactorial count *
  2 ^ bits)`. `Way.ofWorkPositions_le` bounds its chance.

## How the chance is proved

By induction on the samples that are left, with `f` positions found, all in the set: the
chance times `(modulus - f) … (modulus - count + 1)` is at most `(a - f) … (a - count + 1)`.
One more sample is a position that was found, with chance `f / modulus`, or a new one in the
set, with chance `(a - f) / modulus` at most, or one outside the set, and then the test says
no. The two products satisfy the same recurrence, so the bound is kept.

## What is proved, and what is not

The bound, for every modulus that divides `2 ^ 128`, every count and every bound on the
samples. With more positions asked for than there are, the term is 0, and so is the chance:
the test never passes (`runTables_positionsTest_of_lt`). That a run of the verifier is the
test, and which set a reduction gives, is not proved here.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Beep (insertPosition mem_insertPosition insertPosition_of_mem pairwise_insertPosition)
open Beep (length_insertPosition_of_notMem lt_of_mem_insertPosition length_le_of_pairwise
  length_lt_of_pairwise)
open scoped ENNReal

/-! ## The position of a sample -/

/-- The position that the answer to a sample gives: the integer of its first 16 bytes, modulo
the number of positions. -/
def positionOf (modulus : ℕ) (block : Block) : ℕ :=
  ofListLE (firstBytes 16 (by decide) block).toList % modulus

/-- The position of a sample, by its bytes. -/
theorem positionOf_eq (modulus : ℕ) (block : Block) :
    positionOf modulus block = ofListLE (firstBytes 16 (by decide) block).toList % modulus :=
  rfl

/-- A position is below the modulus. -/
theorem positionOf_lt {modulus : ℕ} (h : 0 < modulus) (block : Block) :
    positionOf modulus block < modulus :=
  Nat.mod_lt _ h

-- The bytes of a position are never needed past the two facts above and the next one, and a
-- comparison of positions must not open them.
attribute [irreducible] positionOf

/-- **A position is uniform**: for a modulus that divides `2 ^ 128`, a uniform answer gives
each position with probability `1 / modulus` at most. -/
theorem uniform_positionOf_le {modulus : ℕ} (hdvd : modulus ∣ 2 ^ 128) (x : ℕ) :
    (uniform Block).toOuterMeasure {b | positionOf modulus b = x} ≤ (modulus : ℝ≥0∞)⁻¹ := by
  obtain ⟨k, hk⟩ := hdvd
  have hmod : modulus ≠ 0 := by
    rintro rfl
    simp at hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
  -- The 16 bytes with the position `x` are `k` at most: their quotients by the modulus differ.
  have hT : {v : Vector UInt8 16 | ofListLE v.toList % modulus = x}.ncard ≤ k := by
    have hinj : Set.InjOn (fun v : Vector UInt8 16 => ofListLE v.toList / modulus)
        {v : Vector UInt8 16 | ofListLE v.toList % modulus = x} := by
      intro v hv w hw hdiv
      have hv' := toListLE_ofListLE v.toList
      have hw' := toListLE_ofListLE w.toList
      rw [Vector.length_toList] at hv' hw'
      have heq : ofListLE v.toList = ofListLE w.toList := by
        rw [← Nat.div_add_mod (ofListLE v.toList) modulus,
          ← Nat.div_add_mod (ofListLE w.toList) modulus,
          show ofListLE v.toList % modulus = x from hv,
          show ofListLE w.toList % modulus = x from hw,
          show ofListLE v.toList / modulus = ofListLE w.toList / modulus from hdiv]
      exact Vector.toList_inj.mp (by rw [← hv', ← hw', heq])
    have hmaps : ∀ v ∈ {v : Vector UInt8 16 | ofListLE v.toList % modulus = x},
        ofListLE v.toList / modulus ∈ ((Finset.range k : Finset ℕ) : Set ℕ) := by
      intro v _
      have hlt := ofListLE_lt v.toList
      rw [Vector.length_toList] at hlt
      refine Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.div_lt_of_lt_mul ?_))
      calc ofListLE v.toList < 256 ^ 16 := hlt
        _ = modulus * k := by
          rw [← hk]
          norm_num
    have hcard := Set.ncard_le_ncard_of_injOn _ hmaps hinj (Finset.finite_toSet _)
    rwa [Set.ncard_coe_finset, Finset.card_range] at hcard
  have h := uniform_preimage_le_div (firstBytes 16 (by decide)) (m := 256 ^ 48) (k := 2 ^ 128)
    (fun c _ => ncard_firstBytes_fibre_le 16 (by decide) c) hT
    (by rw [card_block]; norm_num) (by norm_num)
  simp only [positionOf_eq]
  refine (show (uniform Block).toOuterMeasure
      {b | ofListLE (firstBytes 16 (by decide) b).toList % modulus = x}
      ≤ (k : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) from h).trans_eq ?_
  have hk' : ((k : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk0
  rw [hk, Nat.cast_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top k)) (Or.inr hk'), mul_assoc,
    ENNReal.inv_mul_cancel hk' (ENNReal.natCast_ne_top k), mul_one]

/-! ## The test -/

/-- **The test of the positions of a level's queries**: the verifier's sampling
(`Beep.positions`), from the state `s` with the positions `found` so far. Sample 16 bytes at a
time until there are `count` distinct positions below `modulus`, within `attempts` samples,
and say whether `accept` holds of them. The test says no if the samples run out first. -/
def positionsTest (accept : List ℕ → Bool) (modulus count : ℕ) :
    ℕ → List ℕ → Transcript → Blake3Comp Bool
  | 0, found, _ => .pure (decide (count ≤ found.length) && accept found)
  | attempts + 1, found, s =>
    if count ≤ found.length then .pure (accept found)
    else
      .query .transcript (s.sampleQuery 16) fun block =>
        positionsTest accept modulus count attempts
          (insertPosition (positionOf modulus block) found) (afterSample s block)

/-- With enough positions the test says whether `accept` holds of them. -/
theorem positionsTest_of_le {accept : List ℕ → Bool} {modulus count : ℕ} {found : List ℕ}
    (h : count ≤ found.length) (attempts : ℕ) (s : Transcript) :
    positionsTest accept modulus count attempts found s = .pure (accept found) := by
  cases attempts with
  | zero => simp only [positionsTest, h, decide_true, Bool.true_and]
  | succ attempts => simp only [positionsTest, h, ↓reduceIte]

/-- With too few positions and no sample left the test says no. -/
theorem positionsTest_zero_of_lt {accept : List ℕ → Bool} {modulus count : ℕ} {found : List ℕ}
    (h : ¬count ≤ found.length) (s : Transcript) :
    positionsTest accept modulus count 0 found s = .pure false := by
  simp only [positionsTest, h, decide_false, Bool.false_and]

/-- With too few positions the test samples one more. -/
theorem positionsTest_succ_of_lt {accept : List ℕ → Bool} {modulus count : ℕ} {found : List ℕ}
    (h : ¬count ≤ found.length) (attempts : ℕ) (s : Transcript) :
    positionsTest accept modulus count (attempts + 1) found s
      = .query .transcript (s.sampleQuery 16) fun block =>
        positionsTest accept modulus count attempts
          (insertPosition (positionOf modulus block) found) (afterSample s block) := by
  simp only [positionsTest, h, ↓reduceIte]

/-- A query that the test can make is one of the first `attempts` samples from its state. -/
theorem inBlock_of_reaches_positionsTest {accept : List ℕ → Bool} {modulus count attempts : ℕ}
    {found : List ℕ} {s : Transcript} {x : blake3.Query}
    (h : (positionsTest accept modulus count attempts found s).Reaches x) :
    InBlock attempts s x := by
  induction attempts generalizing found s with
  | zero =>
    by_cases hle : count ≤ found.length
    · rw [positionsTest_of_le hle] at h
      exact absurd h (not_reaches_pure _ _)
    · rw [positionsTest_zero_of_lt hle] at h
      exact absurd h (not_reaches_pure _ _)
  | succ attempts ih =>
    by_cases hle : count ≤ found.length
    · rw [positionsTest_of_le hle] at h
      exact absurd h (not_reaches_pure _ _)
    · rw [positionsTest_succ_of_lt hle] at h
      rcases reaches_query_iff.mp h with rfl | ⟨block, h⟩
      · exact ⟨[], Nat.succ_pos _, rfl⟩
      · obtain ⟨blocks, hlength, hx⟩ := ih h
        exact ⟨block :: blocks, Nat.succ_lt_succ hlength, hx⟩

/-- **With more positions asked for than there are, the test never passes.** -/
theorem runTables_positionsTest_of_lt {accept : List ℕ → Bool} {modulus count : ℕ}
    (hmod : 0 < modulus) (hlt : modulus < count) (O : blake3.Tables) (attempts : ℕ)
    (found : List ℕ) (s : Transcript) (hsorted : found.Pairwise (· < ·))
    (hbelow : ∀ x ∈ found, x < modulus) :
    (positionsTest accept modulus count attempts found s).runTables O = false := by
  induction attempts generalizing found s with
  | zero =>
    have hfew : ¬count ≤ found.length := by
      have := length_le_of_pairwise hsorted hbelow
      omega
    rw [positionsTest_zero_of_lt hfew]
    rfl
  | succ attempts ih =>
    have hfew : ¬count ≤ found.length := by
      have := length_le_of_pairwise hsorted hbelow
      omega
    rw [positionsTest_succ_of_lt hfew]
    exact ih (insertPosition (positionOf modulus (O .transcript (s.sampleQuery 16))) found)
      (afterSample s (O .transcript (s.sampleQuery 16))) (pairwise_insertPosition hsorted)
      (lt_of_mem_insertPosition (positionOf_lt hmod _) hbelow)

/-- A sample that the test asked is not asked again: the chance of what follows it is the
chance against fresh answers. -/
theorem chance_positionsTest_fresh {accept : List ℕ → Bool} {modulus count attempts : ℕ}
    {found : List ℕ} {s : Transcript} (hs : s.Valid) (block : Block) :
    chance (positionsTest accept modulus count attempts found (afterSample s block))
        [⟨⟨.transcript, s.sampleQuery 16⟩, block⟩]
      = chance (positionsTest accept modulus count attempts found (afterSample s block)) [] := by
  refine chance_of_untouched _ [] _ fun e he hreach => ?_
  rw [List.mem_singleton.mp he] at hreach
  obtain ⟨blocks, -, hx⟩ := inBlock_of_reaches_positionsTest hreach
  have hstate := (Transcript.sampleQuery_inj hs
    (valid_afterSamples (valid_afterSample hs block) blocks) (by norm_num) (by norm_num)
    (eq_of_heq (Sigma.mk.inj hx).2)).1
  have hhistory := congrArg Transcript.history hstate
  rw [history_afterSamples] at hhistory
  have hlength := congrArg List.length hhistory
  simp [afterSample] at hlength

/-! ## The chance of the test -/

/-- A falling product, by its first factor. -/
theorem descFactorial_succ_eq (n k : ℕ) :
    n.descFactorial (k + 1) = n * (n - 1).descFactorial k := by
  cases n with
  | zero => rw [Nat.zero_descFactorial_succ, Nat.zero_mul]
  | succ n => exact Nat.succ_descFactorial_succ n k

/-- What the positions `found` weigh in the bound: the ways to go on to `count` distinct
positions that stay among `a`, if they are all in the set `S`, and nothing if not. -/
def positionsWeight (S : Finset ℕ) (a count : ℕ) (found : List ℕ) : ℕ :=
  if ∀ x ∈ found, x ∈ S then (a - found.length).descFactorial (count - found.length) else 0

/-- What a sample that gives the position `x` weighs: the weight of the positions, if `x` was
found before, and the weight of the positions with `x`, for each way to take one more of the
`modulus`, if not. -/
def sampleWeight (S : Finset ℕ) (a count modulus : ℕ) (found : List ℕ) (x : ℕ) : ℕ :=
  if x ∈ found then positionsWeight S a count found
  else positionsWeight S a count (insertPosition x found) * (modulus - found.length)

/-- Positions that are all in the set weigh the falling product from `a - f`. -/
theorem positionsWeight_of_subset {S : Finset ℕ} {a count : ℕ} {found : List ℕ}
    (h : ∀ x ∈ found, x ∈ S) :
    positionsWeight S a count found
      = (a - found.length).descFactorial (count - found.length) :=
  ite_eq_left h

/-- Positions that are not all in the set weigh nothing. -/
theorem positionsWeight_of_not {S : Finset ℕ} {a count : ℕ} {found : List ℕ}
    (h : ¬∀ x ∈ found, x ∈ S) : positionsWeight S a count found = 0 :=
  ite_eq_right h

/-- A sample of a position that was found weighs what the positions weigh. -/
theorem sampleWeight_of_mem {S : Finset ℕ} {a count modulus : ℕ} {found : List ℕ} {x : ℕ}
    (h : x ∈ found) :
    sampleWeight S a count modulus found x = positionsWeight S a count found :=
  ite_eq_left h

/-- A sample of a new position weighs what the positions with it weigh, for each way to take
one more. -/
theorem sampleWeight_of_notMem {S : Finset ℕ} {a count modulus : ℕ} {found : List ℕ} {x : ℕ}
    (h : x ∉ found) :
    sampleWeight S a count modulus found x
      = positionsWeight S a count (insertPosition x found) * (modulus - found.length) :=
  ite_eq_right h

/-- The count of one more sample. With fewer than `count` positions found, the samples of one
more position weigh `modulus` times the weight of the positions at most, together. A position
that was found keeps the weight, a new one in the set takes one factor from each falling
product, and one outside the set weighs nothing. -/
theorem sum_sampleWeight_le {S : Finset ℕ} {a count modulus : ℕ} (hS : S.card ≤ a)
    {found : List ℕ} (hnodup : found.Nodup) (hcount : found.length < count)
    (hmodulus : found.length ≤ modulus) :
    ∑ x ∈ Finset.range modulus, sampleWeight S a count modulus found x
      ≤ modulus * positionsWeight S a count found := by
  by_cases hsub : ∀ x ∈ found, x ∈ S
  · have hweight := positionsWeight_of_subset (a := a) (count := count) hsub
    have hstep : (a - found.length).descFactorial (count - found.length)
        = (a - found.length)
          * (a - (found.length + 1)).descFactorial (count - (found.length + 1)) := by
      rw [show count - found.length = count - (found.length + 1) + 1 by omega,
        descFactorial_succ_eq, show a - found.length - 1 = a - (found.length + 1) by omega]
    have hfound : found.toFinset.card = found.length := List.toFinset_card_of_nodup hnodup
    have hrest : (S \ found.toFinset).card ≤ a - found.length := by
      rw [Finset.card_sdiff_of_subset fun x hx => hsub x (List.mem_toFinset.mp hx), hfound]
      omega
    -- A sample weighs as a position that was found, or as a new one in the set.
    have hterm : ∀ x, sampleWeight S a count modulus found x
        = (if x ∈ found.toFinset then positionsWeight S a count found else 0)
          + if x ∈ S \ found.toFinset then
            (a - (found.length + 1)).descFactorial (count - (found.length + 1))
              * (modulus - found.length) else 0 := by
      intro x
      by_cases hx : x ∈ found
      · rw [sampleWeight_of_mem hx, ite_eq_left (List.mem_toFinset.mpr hx),
          ite_eq_right fun h => (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr hx),
          Nat.add_zero]
      · rw [sampleWeight_of_notMem hx, ite_eq_right fun h => hx (List.mem_toFinset.mp h),
          Nat.zero_add]
        by_cases hxS : x ∈ S
        · rw [positionsWeight_of_subset fun y hy => by
              rcases mem_insertPosition.mp hy with rfl | hy
              · exact hxS
              · exact hsub y hy,
            length_insertPosition_of_notMem hx,
            ite_eq_left (Finset.mem_sdiff.mpr ⟨hxS, fun h => hx (List.mem_toFinset.mp h)⟩)]
        · rw [positionsWeight_of_not fun h => hxS (h x (mem_insertPosition.mpr (Or.inl rfl))),
            ite_eq_right fun h => hxS (Finset.mem_sdiff.mp h).1, Nat.zero_mul]
    calc ∑ x ∈ Finset.range modulus, sampleWeight S a count modulus found x
        = ∑ _x ∈ Finset.range modulus ∩ found.toFinset, positionsWeight S a count found
          + ∑ _x ∈ Finset.range modulus ∩ (S \ found.toFinset),
            (a - (found.length + 1)).descFactorial (count - (found.length + 1))
              * (modulus - found.length) := by
          rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_add_distrib,
            Finset.sum_ite_mem, Finset.sum_ite_mem]
      _ ≤ found.length * positionsWeight S a count found
          + (a - found.length)
            * ((a - (found.length + 1)).descFactorial (count - (found.length + 1))
              * (modulus - found.length)) := by
          rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
          exact Nat.add_le_add
            (Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.inter_subset_right).trans_eq
              hfound))
            (Nat.mul_le_mul_right _
              ((Finset.card_le_card Finset.inter_subset_right).trans hrest))
      _ = (found.length + (modulus - found.length)) * positionsWeight S a count found := by
          rw [hweight, hstep]
          ring
      _ = modulus * positionsWeight S a count found := by
          rw [Nat.add_sub_cancel' hmodulus]
  · refine (le_of_eq (Finset.sum_eq_zero fun x _ => ?_)).trans (Nat.zero_le _)
    by_cases hx : x ∈ found
    · rw [sampleWeight_of_mem hx, positionsWeight_of_not hsub]
    · rw [sampleWeight_of_notMem hx, positionsWeight_of_not fun h =>
        hsub fun y hy => h y (mem_insertPosition.mpr (Or.inr hy)), Nat.zero_mul]

/-- The chance after one more sample, by the position that it gives: times the falling product
from `modulus - f`, it is at most the weight of the sample, if it is so one sample later. -/
theorem chance_mul_le_sampleWeight {S : Finset ℕ} {a count modulus : ℕ} {found : List ℕ}
    {position : ℕ} {c : ℝ≥0∞} (hsorted : found.Pairwise (· < ·))
    (hbelow : ∀ x ∈ found, x < modulus) (hposition : position < modulus)
    (hcount : found.length < count)
    (hnext : c * (((modulus - (insertPosition position found).length).descFactorial
        (count - (insertPosition position found).length) : ℕ) : ℝ≥0∞)
      ≤ ((positionsWeight S a count (insertPosition position found) : ℕ) : ℝ≥0∞)) :
    c * (((modulus - found.length).descFactorial (count - found.length) : ℕ) : ℝ≥0∞)
      ≤ ((sampleWeight S a count modulus found position : ℕ) : ℝ≥0∞) := by
  by_cases hmem : position ∈ found
  · rw [insertPosition_of_mem hsorted hmem] at hnext
    rw [sampleWeight_of_mem hmem]
    exact hnext
  · have hlength := length_insertPosition_of_notMem hmem
    have hroom := length_lt_of_pairwise hsorted hbelow hposition hmem
    rw [hlength] at hnext
    have hspace : (modulus - found.length).descFactorial (count - found.length)
        = (modulus - (found.length + 1)).descFactorial (count - (found.length + 1))
          * (modulus - found.length) := by
      rw [show count - found.length = count - (found.length + 1) + 1 by omega,
        descFactorial_succ_eq, show modulus - found.length - 1 = modulus - (found.length + 1)
          by omega, Nat.mul_comm]
    rw [sampleWeight_of_notMem hmem, hspace, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_left hnext _

/-- **The chance of the positions, with `f` of them found.** Against fresh answers, from a
valid state and with positions below the modulus in increasing order, the test passes with a
chance that, times the falling product from `modulus - f`, is at most the falling product from
`a - f`: if `accept` holds only of positions that are all in a set of `a` positions at most.
The chance is 0 if a position that was found is not in the set. -/
theorem chance_positionsTest_mul_le {accept : List ℕ → Bool} {modulus count a : ℕ}
    {S : Finset ℕ} (hdvd : modulus ∣ 2 ^ 128)
    (haccept : ∀ found, accept found = true → ∀ x ∈ found, x ∈ S) (hS : S.card ≤ a)
    (attempts : ℕ) (found : List ℕ) (s : Transcript) (hs : s.Valid)
    (hsorted : found.Pairwise (· < ·)) (hbelow : ∀ x ∈ found, x < modulus) :
    chance (positionsTest accept modulus count attempts found s) []
        * (((modulus - found.length).descFactorial (count - found.length) : ℕ) : ℝ≥0∞)
      ≤ ((positionsWeight S a count found : ℕ) : ℝ≥0∞) := by
  have hmod : 0 < modulus := Nat.pos_of_dvd_of_pos hdvd (by positivity)
  -- With enough positions the test says what `accept` says, and both products are 1.
  have hdone : ∀ found : List ℕ, count ≤ found.length →
      chance (MultiOracleComp.pure (accept found) : Blake3Comp Bool) []
          * (((modulus - found.length).descFactorial (count - found.length) : ℕ) : ℝ≥0∞)
        ≤ ((positionsWeight S a count found : ℕ) : ℝ≥0∞) := by
    intro found hle
    rw [chance_pure, Nat.sub_eq_zero_of_le hle, Nat.descFactorial_zero, Nat.cast_one, mul_one]
    by_cases hacc : accept found = true
    · rw [ite_eq_left hacc, positionsWeight_of_subset (haccept found hacc),
        Nat.sub_eq_zero_of_le hle, Nat.descFactorial_zero, Nat.cast_one]
    · rw [ite_eq_right hacc]
      exact zero_le
  induction attempts generalizing found s with
  | zero =>
    by_cases hle : count ≤ found.length
    · rw [positionsTest_of_le hle]
      exact hdone found hle
    · rw [positionsTest_zero_of_lt hle, chance_pure, ite_eq_right Bool.false_ne_true, zero_mul]
      exact zero_le
  | succ attempts ih =>
    by_cases hle : count ≤ found.length
    · rw [positionsTest_of_le hle]
      exact hdone found hle
    rw [positionsTest_succ_of_lt hle]
    have hnodup : found.Nodup := hsorted.imp fun h => Nat.ne_of_lt h
    have hne : ((modulus : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hmod.ne'
    -- The chance after one sample, by the position that it gives.
    have hblock : ∀ block : Block,
        chance (positionsTest accept modulus count attempts
            (insertPosition (positionOf modulus block) found) (afterSample s block)) []
            * (((modulus - found.length).descFactorial (count - found.length) : ℕ) : ℝ≥0∞)
          ≤ ((sampleWeight S a count modulus found (positionOf modulus block) : ℕ) : ℝ≥0∞) :=
      fun block => chance_mul_le_sampleWeight hsorted hbelow (positionOf_lt hmod block)
        (by omega)
        (ih (insertPosition (positionOf modulus block) found) (afterSample s block)
          (valid_afterSample hs block) (pairwise_insertPosition hsorted)
          (lt_of_mem_insertPosition (positionOf_lt hmod block) hbelow))
    calc chance (MultiOracleComp.query (spec := blake3) .transcript (s.sampleQuery 16)
            fun block => positionsTest accept modulus count attempts
              (insertPosition (positionOf modulus block) found) (afterSample s block)) []
          * (((modulus - found.length).descFactorial (count - found.length) : ℕ) : ℝ≥0∞)
        = ∑ block, uniform Block block
            * (chance (positionsTest accept modulus count attempts
                (insertPosition (positionOf modulus block) found) (afterSample s block)) []
              * (((modulus - found.length).descFactorial (count - found.length) : ℕ)
                : ℝ≥0∞)) := by
          rw [chance_query_of_none (spec := blake3) (i := .transcript) (t := s.sampleQuery 16) _
            (log := []) rfl, Finset.sum_mul]
          exact Finset.sum_congr rfl fun block _ => (mul_assoc _ _ _).trans
            (congrArg (fun c => uniform Block block * (c * _))
              (chance_positionsTest_fresh hs block))
      _ ≤ ∑ block, uniform Block block
            * (fun x : Fin modulus =>
                ((sampleWeight S a count modulus found x : ℕ) : ℝ≥0∞))
              ⟨positionOf modulus block, positionOf_lt hmod block⟩ :=
          Finset.sum_le_sum fun block _ => mul_le_mul_right (hblock block) _
      _ ≤ (modulus : ℝ≥0∞)⁻¹ * ∑ x : Fin modulus,
            ((sampleWeight S a count modulus found x : ℕ) : ℝ≥0∞) := by
          refine sum_uniform_comp_le
            (fun block : Block => (⟨positionOf modulus block, positionOf_lt hmod block⟩ :
              Fin modulus))
            (fun x : Fin modulus => ((sampleWeight S a count modulus found x : ℕ) : ℝ≥0∞))
            fun x => ?_
          have hset : {block : Block |
              (⟨positionOf modulus block, positionOf_lt hmod block⟩ : Fin modulus) = x}
              = {block | positionOf modulus block = x} :=
            Set.ext fun block => Fin.ext_iff
          rw [hset]
          exact uniform_positionOf_le hdvd x
      _ = (modulus : ℝ≥0∞)⁻¹
            * ((∑ x ∈ Finset.range modulus, sampleWeight S a count modulus found x : ℕ)
              : ℝ≥0∞) := by
          rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range
            fun x => ((sampleWeight S a count modulus found x : ℕ) : ℝ≥0∞)]
      _ ≤ (modulus : ℝ≥0∞)⁻¹ * ((modulus * positionsWeight S a count found : ℕ) : ℝ≥0∞) := by
          have hsum := sum_sampleWeight_le (count := count) (modulus := modulus) hS hnodup
            (by omega) (length_le_of_pairwise hsorted hbelow)
          gcongr
      _ = ((positionsWeight S a count found : ℕ) : ℝ≥0∞) := by
          rw [Nat.cast_mul, ← mul_assoc,
            ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top modulus), one_mul]

/-- **The chance of the positions.** Against fresh answers and from a valid state, the test
passes with probability at most the share of the ways to sample `count` distinct positions
that stay among `a`: if `accept` holds only of positions that are all in a set of `a`
positions at most, the modulus divides `2 ^ 128`, and there are `count` positions. -/
theorem chance_positionsTest_le {accept : List ℕ → Bool} {modulus count a : ℕ} {S : Finset ℕ}
    (hdvd : modulus ∣ 2 ^ 128) (hcount : count ≤ modulus)
    (haccept : ∀ found, accept found = true → ∀ x ∈ found, x ∈ S) (hS : S.card ≤ a)
    (attempts : ℕ) {s : Transcript} (hs : s.Valid) :
    chance (positionsTest accept modulus count attempts [] s) []
      ≤ ((a.descFactorial count : ℕ) : ℝ≥0∞) / ((modulus.descFactorial count : ℕ) : ℝ≥0∞) := by
  have h := chance_positionsTest_mul_le (count := count) hdvd haccept hS attempts [] s hs
    List.Pairwise.nil fun x hx => by cases hx
  have hspace : modulus.descFactorial count ≠ 0 := fun hzero =>
    absurd (Nat.descFactorial_eq_zero_iff_lt.mp hzero) (by omega)
  refine (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hspace))
    (Or.inl (ENNReal.natCast_ne_top _))).mpr ?_
  rw [positionsWeight_of_subset fun x hx => by cases hx] at h
  exact h

/-! ## The class of the formula -/

/-- **The class of the positions of a level's queries behind a proof of work.** The run goes
wrong when the work of `bits` bits passes and the test of the positions passes behind it, for
the set that `accept` gives the log before the test was touched and the state after the nonce,
and no two digests agree in their first 32 bytes. Its term is the share of the ways to sample
`count` distinct positions of `modulus` that stay among `a`, with the work. -/
def Way.ofWorkPositions (accept : blake3.Log → Transcript → List ℕ → Bool)
    (bits modulus count attempts a : ℕ) : Way :=
  ⟨fun log => WorkTestHit
      (fun before s => positionsTest (accept before s) modulus count attempts [] s) bits attempts
      log
    ∧ ¬log.HasProjCollision .transcript Transcript.half,
    ⟨a.descFactorial count, modulus.descFactorial count, bits⟩⟩

/-- **The chance of the class of the positions behind a proof of work.** Suppose that, for each
log and state, `accept` holds only of positions that are all in one set of `a` positions at
most, that the modulus divides `2 ^ 128`, and that the work has 64 bits at most. A computation
with `q i` queries to each oracle `i` goes wrong in the class with probability at most the
number of its queries times the term of the class,
`a.descFactorial count / (modulus.descFactorial count * 2 ^ bits)`. -/
theorem Way.ofWorkPositions_le {α : Type} {accept : blake3.Log → Transcript → List ℕ → Bool}
    {bits modulus count attempts a : ℕ} (hbits : bits ≤ 64) (hdvd : modulus ∣ 2 ^ 128)
    (hset : ∀ before s, ∃ S : Finset ℕ, S.card ≤ a
      ∧ ∀ found, accept before s found = true → ∀ x ∈ found, x ∈ S)
    {G : Blake3Comp α} {q : Blake3Oracle → ℕ} (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure
        {y | (Way.ofWorkPositions accept bits modulus count attempts a).Bad y.2}
      ≤ bound ((∑ i, q i : ℕ)
        * (Way.ofWorkPositions accept bits modulus count attempts a).term.error) := by
  have hmod : 0 < modulus := Nat.pos_of_dvd_of_pos hdvd (by positivity)
  by_cases hcount : count ≤ modulus
  · have hspace : modulus.descFactorial count ≠ 0 := fun hzero =>
      absurd (Nat.descFactorial_eq_zero_iff_lt.mp hzero) (by omega)
    refine (workTestHit_prob_le hbits
      (fun _ _ _ hreach => inBlock_of_reaches_positionsTest hreach)
      (fun before s hs => by
        obtain ⟨S, hS, haccept⟩ := hset before s
        exact chance_positionsTest_le hdvd hcount haccept hS attempts hs) hq).trans_eq ?_
    rw [bound_mul, bound_natCast, bound_error _ hspace]
    change _ = _ * (((a.descFactorial count : ℕ) : ℝ≥0∞)
      / ((modulus.descFactorial count * 2 ^ bits : ℕ) : ℝ≥0∞))
    have hne : ((modulus.descFactorial count : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hspace
    rw [Nat.cast_mul, Nat.cast_pow 2 bits, Nat.cast_ofNat, div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl hne) (Or.inl (ENNReal.natCast_ne_top _))]
    ring
  · -- More positions are asked for than there are: the test never passes.
    refine (le_of_eq ?_).trans zero_le
    rw [show {y : α × blake3.Log |
        (Way.ofWorkPositions accept bits modulus count attempts a).Bad y.2} = ∅ from
      Set.eq_empty_of_forall_notMem ?_, MeasureTheory.measure_empty]
    rintro y ⟨⟨t, nonce, O, after, e, before, -, -, -, -, -, -, -, -, -, -, -, hpass⟩, -⟩
    rw [runTables_positionsTest_of_lt hmod (by omega) O attempts [] _ List.Pairwise.nil
      fun x hx => by cases hx] at hpass
    exact absurd hpass (by decide)

end PQZcash.Hinoki.Composition
