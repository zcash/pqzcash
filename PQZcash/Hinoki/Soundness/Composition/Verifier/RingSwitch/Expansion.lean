module

public import PQZcash.Hinoki.RingSwitch
public import PQZcash.Hinoki.Soundness.Composition.Challenges
public import PQZcash.Oracle.Preamble

@[expose] public section

/-!
# The keyed expansion of a seed: weights in a hyperplane

The weights of the bound bits are answers of the keyed oracle: the transcript samples a seed,
and weight `k` is 16 bytes of the answer to the seed and the number `k / 4`. An answer has 64
bytes, so it holds four weights.

This file bounds the chance that the weights of a seed are in a hyperplane, when the log has no
answer for that seed.

* `weightAt O seed k`: weight `k` of the expansion of `seed`, against the functions `O`.
  `getD_weightsFrom` and `queries_weightsFrom`: the verifier's `weightsFrom` gives these weights,
  and asks for the answer that holds each.
* `ncard_le_of_chunk`: a set of answers has at most `256 ^ 48` elements, if two of its answers
  that agree outside one of the four parts of 16 bytes are equal.
* `chance_weightsFrom_le`: take a test that asks for the weights of a seed, and passes only if
  they are on a hyperplane: values `d`, not all zero, and a target, such that the weights times
  the values add up to the target. Given a log with no answer for the seed, its chance is
  `1 / 2 ^ 128` at most.

## Why one answer decides

Some value `d t` is not zero. Whatever the other answers are, and the three other weights of
the answer that holds weight `t`, the sum fixes weight `t`: so it fixes 16 of the 64 bytes of
that answer. The test asks for the answers in the order of the weights, and the answer that
holds weight `t` need not be the last. `chance_le_of_last` (`PQZcash/Oracle/Preamble.lean`)
is the bound for a test with one such answer.

## What is proved

The bound, for every seed, every number of weights and every hyperplane, given every log with
no answer for the seed. It is not proved here which hyperplane a run has.
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open CompPoly CompPoly.Bytes
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch
open scoped ENNReal

/-! ## The weights, against fixed functions -/

/-- One of the four parts of 16 bytes of an answer, as an element of the field. -/
def chunkField (block : Block) (c : Fin 4) : F128 :=
  Bitz.fieldOfBytes
    (Vector.ofFn fun i : Fin 16 =>
      block[16 * c.val + i.val]'(by have := c.isLt; have := i.isLt; omega)).toList

/-- Weight `k` of the keyed expansion of `seed`, against fixed functions: part `k % 4` of the
answer to the seed and `k / 4`. -/
def weightAt (O : blake3.Tables) (seed : Digest) (k : ℕ) : F128 :=
  chunkField (O .bindingWeights (seed, k / 4)) ⟨k % 4, Nat.mod_lt _ (by decide)⟩

/-- The verifier's weights are these, after those that it had found. -/
theorem toList_weightsFrom (O : blake3.Tables) (seed : Digest) (count index : ℕ)
    (found : Array F128) :
    ((weightsFrom seed count index found).runTables O).toList
      = found.toList ++ (List.range count).map fun k => weightAt O seed (index + k) := by
  induction count generalizing index found with
  | zero =>
    rw [List.range_zero, List.map_nil, List.append_nil]
    rfl
  | succ count ih =>
    have hstep : (weightsFrom seed (count + 1) index found).runTables O
        = (weightsFrom seed count (index + 1) (found.push (weightAt O seed index))).runTables O :=
      rfl
    rw [hstep, ih, Array.toList_push, List.append_assoc, List.singleton_append,
      List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    refine congrArg _ (congrArg _ (List.map_congr_left fun k _ => ?_))
    show weightAt O seed (index + 1 + k) = weightAt O seed (index + (k + 1))
    rw [Nat.add_assoc, Nat.add_comm 1 k]

/-- **The verifier's weight `t` is `weightAt`**, for the weights of `count` bound bits. -/
theorem getD_weightsFrom (O : blake3.Tables) (seed : Digest) {count t : ℕ} (ht : t < count) :
    ((weightsFrom seed count 0 (Array.mkEmpty count)).runTables O).getD t 0
      = weightAt O seed t := by
  have hlist := toList_weightsFrom O seed count 0 (Array.mkEmpty count)
  have hget : ((weightsFrom seed count 0 (Array.mkEmpty count)).runTables O).getD t 0
      = ((weightsFrom seed count 0 (Array.mkEmpty count)).runTables O).toList.getD t 0 := by
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  rw [hget, hlist]
  simp [List.getD_eq_getElem?_getD, ht]

/-- The verifier asks for the answer that holds each weight. -/
theorem queries_weightsFrom (O : blake3.Tables) (seed : Digest) (count index : ℕ)
    (found : Array F128) :
    (weightsFrom seed count index found).queries O
      = (List.range count).map fun k =>
        (⟨.bindingWeights, (seed, (index + k) / 4)⟩ : blake3.Query) := by
  induction count generalizing index found with
  | zero => rfl
  | succ count ih =>
    have hstep : (weightsFrom seed (count + 1) index found).queries O
        = (⟨.bindingWeights, (seed, index / 4)⟩ : blake3.Query)
          :: (weightsFrom seed count (index + 1)
            (found.push (weightAt O seed index))).queries O := rfl
    rw [hstep, ih, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    refine congrArg _ (List.map_congr_left fun k _ => ?_)
    show (⟨.bindingWeights, (seed, (index + 1 + k) / 4)⟩ : blake3.Query)
      = ⟨.bindingWeights, (seed, (index + (k + 1)) / 4)⟩
    rw [Nat.add_assoc, Nat.add_comm 1 k]

/-- A weight, against functions with another answer for one number of the seed: a part of that
answer, if it holds the weight, and the weight as it was if not. -/
theorem weightAt_patched (O : blake3.Tables) (seed : Digest) (j : ℕ) (r : Block) (k : ℕ) :
    weightAt (patched [(⟨⟨.bindingWeights, (seed, j)⟩, r⟩
        : Σ x : blake3.Query, blake3.range x.1)] O) seed k
      = if k / 4 = j then chunkField r ⟨k % 4, Nat.mod_lt _ (by decide)⟩
        else weightAt O seed k := by
  unfold weightAt
  split
  · next h =>
    subst h
    exact congrArg (chunkField · _) (patched_singleton_self
      (⟨.bindingWeights, (seed, k / 4)⟩ : blake3.Query) r O)
  · next h =>
    refine congrArg (chunkField · _)
      (patched_singleton_ne (x := (⟨.bindingWeights, (seed, j)⟩ : blake3.Query)) r O
        (i := .bindingWeights) (t := (seed, k / 4)) fun heq => h ?_)
    have hpair := eq_of_heq (Sigma.mk.inj heq).2
    exact (Prod.mk.inj hpair).2

/-! ## Answers that one part fixes -/

/-- **Few answers, if a part is fixed by the others.** A set of answers has at most `256 ^ 48`
elements, if two of its answers that agree outside one of the four parts of 16 bytes are
equal. -/
theorem ncard_le_of_chunk (c : Fin 4) {S : Set Block}
    (h : ∀ r ∈ S, ∀ r' ∈ S,
      (∀ i : Fin 64, i.val / 16 ≠ c.val → r[i.val] = r'[i.val]) → r = r') :
    S.ncard ≤ 256 ^ 48 := by
  have hc := c.isLt
  let g : Block → Vector UInt8 48 := fun b =>
    Vector.ofFn fun i : Fin 48 =>
      b[if i.val < 16 * c.val then i.val else i.val + 16]'(by
        have := i.isLt
        split <;> omega)
  have hinj : Set.InjOn g S := by
    intro r hr r' hr' hg
    refine h r hr r' hr' fun i hi => ?_
    have hi64 := i.isLt
    by_cases hlow : i.val < 16 * c.val
    · have h1 := congrArg (fun v : Vector UInt8 48 => v[i.val]'(by omega)) hg
      simp only [g, Vector.getElem_ofFn, hlow, ite_true] at h1
      exact h1
    · have hhigh : 16 * c.val + 16 ≤ i.val := by omega
      have h2 := congrArg (fun v : Vector UInt8 48 => v[i.val - 16]'(by omega)) hg
      have hnot : ¬i.val - 16 < 16 * c.val := by omega
      simp only [g, Vector.getElem_ofFn, hnot, ite_false] at h2
      have hb : r[i.val] = r[i.val - 16 + 16]'(by omega) := by congr 1; omega
      have hb' : r'[i.val] = r'[i.val - 16 + 16]'(by omega) := by congr 1; omega
      rw [hb, hb', h2]
  calc S.ncard ≤ (Set.univ : Set (Vector UInt8 48)).ncard :=
        Set.ncard_le_ncard_of_injOn g (fun _ _ => Set.mem_univ _) hinj
    _ = 256 ^ 48 := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_vector_uint8]

/-! ## The chance of weights on a hyperplane -/

/-- **The chance that the weights of a seed are on a hyperplane.** Take a test that asks for
the weights of `count` bound bits of a seed, and passes only if the weights times the values
`d`, which are not all zero, add up to a target. Given a log in which no query is twice, with
no answer of the keyed oracle for the seed, its chance is `1 / 2 ^ 128` at most. -/
theorem chance_weightsFrom_le (seed : Digest) (count : ℕ) (pass : Array F128 → Bool)
    (d : Fin count → F128) (target : F128)
    (hpass : ∀ w, pass w = true → d ≠ 0 ∧ ∑ i, w.getD i.val 0 * d i = target)
    {log : blake3.Log} (hnodup : log.NodupKeys)
    (hfresh : ∀ k, (⟨.bindingWeights, (seed, k)⟩ : blake3.Query) ∉ log.keys) :
    chance (weightsFrom seed count 0 (Array.mkEmpty count) >>= fun w =>
        (Pure.pure (pass w) : Blake3Comp Bool)) log
      ≤ ((1 : ℕ) : ℝ≥0∞) / (2 ^ 128 : ℕ) := by
  by_cases hd : d = 0
  · -- No weights pass.
    refine chance_bind_le _ _ log fun w rest _ => ?_
    have hfalse : pass w = false := by
      by_contra hw
      exact (hpass w (by simpa using hw)).1 hd
    rw [hfalse]
    exact (chance_pure false _).le.trans (by simp)
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hd
  have hzero : (0 : Fin count → F128) t = 0 := rfl
  rw [hzero] at ht
  -- The answer that holds weight `t` decides.
  refine chance_le_of_last _ (⟨.bindingWeights, (seed, t.val / 4)⟩ : blake3.Query)
    ((List.range count).map fun k => (⟨.bindingWeights, (seed, (0 + k) / 4)⟩ : blake3.Query))
    hnodup (hfresh _) (fun O y hy => ?_) fun O => ?_
  · rw [queries_bind, queries_weightsFrom] at hy
    exact (List.mem_append.mp hy).elim id fun h => absurd h (List.not_mem_nil)
  · -- The answers for which the weights are on the hyperplane.
    let S : Set Block := {r | ∑ i : Fin count,
      weightAt (patched [(⟨⟨.bindingWeights, (seed, t.val / 4)⟩, r⟩
        : Σ x : blake3.Query, blake3.range x.1)] O) seed i.val * d i = target}
    have hsub : {r : Block | ((weightsFrom seed count 0 (Array.mkEmpty count) >>= fun w =>
        (Pure.pure (pass w) : Blake3Comp Bool)).runTables
          (patched [(⟨⟨.bindingWeights, (seed, t.val / 4)⟩, r⟩
            : Σ x : blake3.Query, blake3.range x.1)] O)) = true} ⊆ S := by
      intro r hr
      rw [Set.mem_ofPred_eq, runTables_bind] at hr
      have hsum := (hpass _ hr).2
      show ∑ i : Fin count, _ = target
      rw [← hsum]
      exact Finset.sum_congr rfl fun i _ => by rw [getD_weightsFrom _ _ i.isLt]
    have hcard : S.ncard ≤ 256 ^ 48 := by
      refine ncard_le_of_chunk ⟨t.val % 4, Nat.mod_lt _ (by decide)⟩ fun r hr r' hr' hagree => ?_
      -- The other weights are the same for the two answers.
      have hother : ∀ i : Fin count, i ≠ t →
          weightAt (patched [(⟨⟨.bindingWeights, (seed, t.val / 4)⟩, r⟩
              : Σ x : blake3.Query, blake3.range x.1)] O) seed i.val
            = weightAt (patched [(⟨⟨.bindingWeights, (seed, t.val / 4)⟩, r'⟩
              : Σ x : blake3.Query, blake3.range x.1)] O) seed i.val := by
        intro i hi
        rw [weightAt_patched, weightAt_patched]
        split
        · next hblock =>
          have hpart : i.val % 4 ≠ t.val % 4 := fun hmod => hi (Fin.ext (by omega))
          unfold chunkField
          refine congrArg Bitz.fieldOfBytes (congrArg Vector.toList (Vector.ext fun j hj => ?_))
          rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
          have hlt : 16 * (i.val % 4) + j < 64 := by omega
          exact hagree ⟨16 * (i.val % 4) + j, hlt⟩ (by
            show (16 * (i.val % 4) + j) / 16 ≠ t.val % 4
            omega)
        · rfl
      -- So weight `t` is the same, and with it the part that holds it.
      have hdiff : ∑ i : Fin count,
          (weightAt (patched [(⟨⟨.bindingWeights, (seed, t.val / 4)⟩, r⟩
              : Σ x : blake3.Query, blake3.range x.1)] O) seed i.val
            - weightAt (patched [(⟨⟨.bindingWeights, (seed, t.val / 4)⟩, r'⟩
              : Σ x : blake3.Query, blake3.range x.1)] O) seed i.val) * d i = 0 := by
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib, show (∑ i : Fin count, _ * d i) = target from hr,
          show (∑ i : Fin count, _ * d i) = target from hr', sub_self]
      rw [Finset.sum_eq_single t (fun i _ hi => by rw [hother i hi, sub_self, zero_mul])
        (fun h => absurd (Finset.mem_univ t) h)] at hdiff
      have hweight := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right ht)
      rw [weightAt_patched, weightAt_patched, ite_eq_left rfl, ite_eq_left rfl] at hweight
      have hpart := fieldOfBytes_injective hweight
      refine Vector.ext fun i hi => ?_
      by_cases hin : i / 16 = t.val % 4
      · have hbyte := congrArg (fun v : Vector UInt8 16 => v[i % 16]'(Nat.mod_lt _ (by decide)))
          hpart
        simp only [Vector.getElem_ofFn] at hbyte
        have hr1 : r[i] = r[16 * (t.val % 4) + i % 16]'(by omega) := by congr 1; omega
        have hr2 : r'[i] = r'[16 * (t.val % 4) + i % 16]'(by omega) := by congr 1; omega
        rw [hr1, hr2]
        exact hbyte
      · exact hagree ⟨i, hi⟩ hin
    refine (MeasureTheory.measure_mono hsub).trans ?_
    show (uniform Block).toOuterMeasure S ≤ _
    have hblock : Fintype.card Block = 2 ^ 128 * 256 ^ 48 := by
      rw [card_block]
      norm_num
    rw [uniform_apply_set, hblock, Nat.cast_mul]
    calc (S.ncard : ℝ≥0∞) / (((2 ^ 128 : ℕ) : ℝ≥0∞) * ((256 ^ 48 : ℕ) : ℝ≥0∞))
        ≤ ((256 ^ 48 : ℕ) : ℝ≥0∞) / (((2 ^ 128 : ℕ) : ℝ≥0∞) * ((256 ^ 48 : ℕ) : ℝ≥0∞)) :=
          ENNReal.div_le_div_right (by exact_mod_cast hcard) _
      _ = ((1 : ℕ) : ℝ≥0∞) / (2 ^ 128 : ℕ) := by
          rw [Nat.cast_one]
          nth_rewrite 1 [← one_mul ((256 ^ 48 : ℕ) : ℝ≥0∞)]
          exact ENNReal.mul_div_mul_right _ _ (by norm_num) (ENNReal.natCast_ne_top _)

end PQZcash.Hinoki.Composition.RingSwitchTie
