module

public import PQZcash.Hinoki.ZK.PallasSpecCoeffs
public import PQZcash.Hinoki.ZK.RelationGate

@[expose] public section

/-!
# The weights of the equations in the specification are the equality polynomial of the model

`PallasRun.equality point` is the table of weights that the specification gives the
equations, from the challenges of the equation point. `equality_cast` shows that entry `i`,
cast to a ring in which the modulus of the specification is zero, is the product over the
coordinates `k` of the challenge `k` where bit `k` of `i` is set and of one minus it where it
is not. `weights_eqWeight` writes this as `RelationModel.eqWeight` of the model, for the
table cut to the number of equations as `pallasProjection` cuts it.

## What is not claimed

* Nothing about where the challenges come from: the point is an argument.
* Nothing past the entries below `2 ^ point.size` and below the cut: there the table of the
  specification has no entry (its default is zero), and `eqWeight` is not zero in general.

## How

The loop of `equality` over the entries of the table is named (`eqStep`) and the loop over
the point is `equality_eq`. `eqStep_cast` is an invariant over the entries; `equality_cast`
is an invariant over the coordinates, with the bit lemmas of `Nat.testBit`.
-/

namespace PQZcash.Hinoki.ZK.PallasSpec

open PQZcash.Hinoki.Spec.FieldRelation (modulus)
open PQZcash.Hinoki.ZK.RelationModel Checks Finset

/-- One coordinate of `PallasRun.equality`: entry `i` of the table becomes the entry times
one minus the challenge, and the entry times the challenge is added at the end. -/
def eqStep (eq : Array ℕ) (r : ℕ) : Array ℕ :=
  forIn (m := Id) (List.range' 0 eq.size) eq fun i s =>
    ForInStep.yield ((s.set! i (Spec.PallasRun.minus s[i]! (Spec.PallasRun.mul s[i]! r))).push
      (Spec.PallasRun.mul s[i]! r))

/-- `PallasRun.equality` is the loop of `eqStep` over the point. -/
theorem equality_eq (point : Array ℕ) :
    Spec.PallasRun.equality point =
      (forIn (m := Id) point.toList #[1] fun r eq => ForInStep.yield (eqStep eq r)) := by
  unfold Spec.PallasRun.equality
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', ReadPair.range_size, ← Array.forIn_toList]
  rfl

/-- A product of the specification is below the modulus. -/
theorem mul_lt (a b : ℕ) : Spec.PallasRun.mul a b < modulus := by
  unfold Spec.PallasRun.mul Spec.PallasRun.q
  exact Nat.mod_lt _ modulus_pos

/-- An entry of an array with one more entry. -/
theorem getD_push (s : Array ℕ) (x : ℕ) (i : ℕ) :
    (s.push x).getD i 0 = if i = s.size then x else s.getD i 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  by_cases h : i = s.size <;> simp only [h, ↓reduceIte, Option.getD_some]

/-- **One coordinate, entry by entry.** The table doubles: the first half is `a - a r` and the
second half `a r`, for the entries `a` of the table before. -/
theorem eqStep_spec (eq : Array ℕ) (r : ℕ) :
    (eqStep eq r).size = eq.size + eq.size ∧
      (∀ i, i < eq.size → (eqStep eq r).getD i 0 =
        Spec.PallasRun.minus (eq.getD i 0) (Spec.PallasRun.mul (eq.getD i 0) r)) ∧
      ∀ i, i < eq.size → (eqStep eq r).getD (eq.size + i) 0 =
        Spec.PallasRun.mul (eq.getD i 0) r := by
  obtain ⟨h1, h2, -, h4⟩ := range_id_inv
    (fun t (s : Array ℕ) => s.size = eq.size + t ∧
      (∀ i, i < t → s.getD i 0 =
        Spec.PallasRun.minus (eq.getD i 0) (Spec.PallasRun.mul (eq.getD i 0) r)) ∧
      (∀ i, t ≤ i → i < eq.size → s.getD i 0 = eq.getD i 0) ∧
      ∀ i, i < t → s.getD (eq.size + i) 0 = Spec.PallasRun.mul (eq.getD i 0) r)
    (fun i s => ForInStep.yield
      ((s.set! i (Spec.PallasRun.minus s[i]! (Spec.PallasRun.mul s[i]! r))).push
        (Spec.PallasRun.mul s[i]! r)))
    0 eq.size 1 eq
    ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ _ => rfl,
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    (fun t ht s ⟨hs, ha, hb, hc⟩ => by
      have e : 0 + 1 * t = t := by omega
      have hst : s[t]! = eq.getD t 0 := by rw [getBang]; exact hb t (Nat.le_refl t) ht
      have hsz : (s.set! t (Spec.PallasRun.minus (eq.getD t 0)
          (Spec.PallasRun.mul (eq.getD t 0) r))).size = eq.size + t := by
        rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
        exact hs
      refine ⟨_, rfl, ?_, fun i hi => ?_, fun i hi hi' => ?_, fun i hi => ?_⟩
      · rw [e, hst, Array.size_push, hsz, Nat.add_assoc]
      · rw [e, hst, getD_push, hsz, ifNeg (by omega), getD_set]
        by_cases hit : t = i
        · rw [ifPos ⟨hit, by omega⟩, hit]
        · rw [ifNeg (fun h => hit h.1)]
          exact ha i (by omega)
      · rw [e, hst, getD_push, hsz, ifNeg (by omega), getD_set, ifNeg (fun h => by omega)]
        exact hb i (by omega) hi'
      · rw [e, hst, getD_push, hsz]
        by_cases hit : i = t
        · rw [ifPos (by rw [hit]), hit]
        · rw [ifNeg (by omega), getD_set, ifNeg (fun h => by omega)]
          exact hc i (by omega))
  unfold eqStep
  exact ⟨h1, h2, h4⟩

section Cast

variable {K : Type} [CommRing K] (hp : ((modulus : ℕ) : K) = 0)
include hp

/-- **The weights of the specification, cast.** Entry `i` below `2 ^ point.size` of
`PallasRun.equality point` is, in a ring in which the modulus is zero, the product over the
coordinates `k` of challenge `k` if bit `k` of `i` is set, and of one minus it otherwise. -/
theorem equality_cast (point : Array ℕ) :
    (Spec.PallasRun.equality point).size = 2 ^ point.size ∧
      ∀ i, i < 2 ^ point.size → (((Spec.PallasRun.equality point).getD i 0 : ℕ) : K) =
        ∏ k ∈ range point.size, if i.testBit k then ((point.getD k 0 : ℕ) : K)
          else 1 - ((point.getD k 0 : ℕ) : K) := by
  rw [equality_eq, ← Array.length_toList]
  refine list_id_inv (fun n (s : Array ℕ) => s.size = 2 ^ n ∧
      ∀ i, i < 2 ^ n → ((s.getD i 0 : ℕ) : K) =
        ∏ k ∈ range n, if i.testBit k then ((point.getD k 0 : ℕ) : K)
          else 1 - ((point.getD k 0 : ℕ) : K))
    (fun r eq => ForInStep.yield (eqStep eq r)) point.toList #[1]
    ⟨rfl, fun i _ => by
      rw [prod_range_zero]
      have h0 : i = 0 := by omega
      subst h0
      exact Nat.cast_one⟩
    (fun n hn s ⟨hs, hc⟩ => ?_)
  obtain ⟨h1, h2, h3⟩ := eqStep_spec s point.toList[n]
  have hr : point.getD n 0 = point.toList[n] := by
    rw [Array.length_toList] at hn
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hn, Option.getD_some,
      Array.getElem_toList]
  refine ⟨_, rfl, by rw [h1, hs, pow_succ]; omega, fun i hi => ?_⟩
  rw [prod_range_succ, hr]
  by_cases hlt : i < 2 ^ n
  · rw [h2 i (hs ▸ hlt), minus_cast hp _ (Nat.le_of_lt (mul_lt _ _)),
      mul_cast' hp, hc i hlt, Nat.testBit_lt_two_pow hlt]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  · obtain ⟨i', rfl⟩ : ∃ i', i = 2 ^ n + i' := ⟨i - 2 ^ n, by omega⟩
    have hi' : i' < 2 ^ n := by rw [pow_succ] at hi; omega
    have h3' := h3 i' (hs ▸ hi')
    rw [hs] at h3'
    rw [h3', mul_cast' hp, hc i' hi', Nat.testBit_two_pow_add_eq,
      Nat.testBit_lt_two_pow hi']
    simp only [Bool.not_false, ↓reduceIte]
    refine congrArg (· * _) (prod_congr rfl fun k hk => ?_)
    rw [Nat.testBit_two_pow_add_gt (mem_range.mp hk)]

/-- **The weights of the specification are the equality polynomial of the model.** For a
point of `m` challenges and the equation point `e` of their casts, entry `i` of the table of
`PallasRun.equality`, cut to `nEq` entries as `pallasProjection` cuts it, is
`RelationModel.eqWeight e i`, for `i` below the cut and below `2 ^ m`. -/
theorem weights_eqWeight (point : Array ℕ) {m : ℕ} (hm : point.size = m) (e : Fin m → K)
    (he : ∀ k : Fin m, e k = ((point.getD k 0 : ℕ) : K)) (nEq i : ℕ) (hi : i < nEq)
    (hi2 : i < 2 ^ m) :
    ((((Spec.PallasRun.equality point).extract 0 nEq).getD i 0 : ℕ) : K) = eqWeight e i := by
  subst hm
  obtain ⟨hsize, hc⟩ := equality_cast hp point
  have hget : ((Spec.PallasRun.equality point).extract 0 nEq).getD i 0 =
      (Spec.PallasRun.equality point).getD i 0 := by
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_extract,
      ifPos (by rw [hsize]; omega), Nat.zero_add]
  rw [hget, hc i hi2]
  unfold eqWeight
  rw [← Fin.prod_univ_eq_prod_range]
  exact Fintype.prod_congr _ _ fun k => by rw [he k]

end Cast

end PQZcash.Hinoki.ZK.PallasSpec
