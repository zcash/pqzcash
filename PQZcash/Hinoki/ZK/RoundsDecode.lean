module

public import PQZcash.Hinoki.ZK.Rounds

@[expose] public section

/-!
# Challenges that are decoded from oracle answers

The interactive games state their coins as field elements and positions. The hashed protocol
draws whole oracle answers and decodes them. A view of the hashed protocol holds the answers, so
a simulator of the interactive game, which produces decoded coins, must draw answers that decode
to them. This file proves that it can: an answer drawn uniformly and then decoded has the law of
a decoded value followed by a uniform answer in its fibre.

## Results

* `map_uniform_fibre`: for every `f : α → κ`, drawing `a` uniformly is drawing `k` from the law
  of `f a` and then `a` uniformly from the fibre of `k`. It holds for every `f`. The law of
  `f a` need not be uniform.
* `Prover.coinsFirst_pass_of_decoded`: let another game be stated coins first, and let the kept view
  in rounds be a public function of its kept view and of the challenges. The simulator draws the
  challenges from the fibre of the coins that the kept view of the other game records.
* `Prover.coinsFirst_pass_decoded_error_bound`: the same when the decoded challenges are only
  close to the coins of the other game. The cost is the distance of the two laws of the coins,
  once for each attempt.

## The decodings of the implementation

* A field element is the first 16 bytes of the answer, read by `F128::from_bytes`
  (`transcript/mod.rs:75-79`). This is a bijection on 16 bytes, so the element is exactly uniform.
* A position is `field().bits() & (positions - 1)` (`pcs/beep/mod.rs:690`). The number of
  positions is a power of two, so each draw is exactly uniform: `reduceLaw_two_pow_eq_uniform`
  of `Sampling.lean`. No term like `reduceLaw_error_bound` arises.
* The opened positions are the first `count` distinct draws, kept as a sorted set
  (`pcs/beep/mod.rs:687-693`). The set is exactly uniform among the sets of `count` positions,
  but the number of draws is random. A protocol with a fixed number of rounds does not have this
  loop.
-/

namespace PQZcash.Hinoki.ZK.Rounds

open PQZcash.Oracle
open scoped ENNReal

section Fibre

variable {α κ γ : Type*} [Fintype α] [Nonempty α]

open Classical in
/-- The uniform law on the fibre of `k` under `f`. Outside the range of `f` it is the uniform
law, which no statement reads. -/
noncomputable def fibreLaw (f : α → κ) (k : κ) : PMF α :=
  if h : ∃ a, f a = k then
    PMF.ofFintype
      (fun a => if f a = k then ((Finset.univ.filter fun b => f b = k).card : ℝ≥0∞)⁻¹ else 0) <| by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel]
        · exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr
            (h.elim fun a ha => ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩))
        · exact ENNReal.natCast_ne_top _
  else uniform α

open Classical in
/-- The fibre law of `f a'` gives each point of the fibre the weight one over the size of the
fibre and every other point the weight zero. `eq_of_mem_support_fibreLaw` and
`bind_fibreLaw` unfold it with this. -/
theorem fibreLaw_apply (f : α → κ) (a a' : α) :
    fibreLaw f (f a') a =
      if f a = f a' then ((Finset.univ.filter fun b => f b = f a').card : ℝ≥0∞)⁻¹ else 0 := by
  have h : ∃ a, f a = f a' := ⟨a', rfl⟩
  simp only [fibreLaw, h, ↓reduceDIte, PMF.ofFintype_apply]

/-- A draw from the fibre of `f a'` has the value `f a'`. -/
theorem eq_of_mem_support_fibreLaw {f : α → κ} {a a' : α}
    (h : a ∈ (fibreLaw f (f a')).support) : f a = f a' := by
  classical
  rw [PMF.mem_support_iff, fibreLaw_apply] at h
  by_contra hne
  simp only [hne, ↓reduceIte, ne_eq, not_true_eq_false] at h

/-- Drawing `a'` uniformly and then `a` from the fibre of `f a'` is drawing `a` uniformly. -/
theorem bind_fibreLaw (f : α → κ) :
    ((uniform α).bind fun a' => fibreLaw f (f a')) = uniform α := by
  classical
  refine PMF.ext fun a => ?_
  rw [PMF.bind_apply, tsum_fintype]
  simp only [uniform_apply, fibreLaw_apply]
  have hterm : ∀ a' : α,
      ((Fintype.card α : ℝ≥0∞)⁻¹ *
        if f a = f a' then ((Finset.univ.filter fun b => f b = f a').card : ℝ≥0∞)⁻¹ else 0) =
      if a' ∈ Finset.univ.filter (fun b => f b = f a) then
        (Fintype.card α : ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun b => f b = f a).card : ℝ≥0∞)⁻¹
      else 0 := by
    intro a'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : f a' = f a
    · simp only [h, ↓reduceIte]
    · have h' : ¬f a = f a' := fun e => h e.symm
      simp only [h, h', ↓reduceIte, mul_zero]
  simp only [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    mul_comm _ (Fintype.card α : ℝ≥0∞)⁻¹, mul_assoc, ENNReal.mul_inv_cancel, mul_one]
  · exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩)
  · exact ENNReal.natCast_ne_top _

/-- **Decoding, then drawing again in the fibre.** For every `f : α → κ` and every `g`, the law
of `g (f a) a` for a uniform `a` is that of `g k a` for `k` from the law of `f a` and `a` uniform
in the fibre of `k`. -/
theorem map_uniform_fibre (f : α → κ) (g : κ → α → γ) :
    (uniform α).map (fun a => g (f a) a) =
      ((uniform α).map f).bind fun k => (fibreLaw f k).map (g k) := by
  rw [PMF.bind_map]
  have h : ∀ a' : α, ((fun k => (fibreLaw f k).map (g k)) ∘ f) a' =
      (fibreLaw f (f a')).map fun a => g (f a) a := by
    intro a'
    change (fibreLaw f (f a')).map (g (f a')) = _
    rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    refine bind_congr_of_support fun a ha => ?_
    simp only [Function.comp_apply, eq_of_mem_support_fibreLaw ha]
  rw [funext h]
  conv_lhs => rw [← bind_fibreLaw f]
  rw [PMF.map_bind]

end Fibre

section Decoded

variable {Ω C M Z : Type*} [Fintype C] [Nonempty C] {K W₀ : Type*}

/-- From what is kept of an attempt on decoded coins to what is kept of the view in rounds. If
the attempt kept `v`, draw the challenges uniformly among those that decode to the coins
`coinsOf v`, and rearrange `v` and the challenges by `lift`. It reads no private state. -/
noncomputable def resample {n : ℕ} (dec : (Fin n → C) → K) (coinsOf : W₀ → K)
    (lift : W₀ → (Fin n → C) → View M C Z) : Option W₀ → PMF (Option (View M C Z))
  | none => PMF.pure none
  | some v => (fibreLaw dec (coinsOf v)).map fun cs => some (lift v cs)

/-- **A coins-first attempt on decoded coins, laid out in rounds.** Let `attempt ω k` be what is
kept of some attempt with the private state `ω` and the coins `k`, and let the coins be `dec` of
the `n` challenges. Suppose that a kept view records its coins (`hrec`), and that on the same
randomness what is kept of the view in rounds is `lift` of what is kept of the attempt and of the
challenges (`hid`). Then what is kept of the coins-first game in rounds has the law of the
attempt on coins `dec` of uniform challenges, followed by `resample`. -/
theorem Prover.coinsFirst_pass_of_decoded (G : Prover Ω C M Z) (good : View M C Z → Bool)
    (n : ℕ) (μ : PMF Ω) (dec : (Fin n → C) → K) (attempt : Ω → K → Option W₀)
    (coinsOf : W₀ → K) (lift : W₀ → (Fin n → C) → View M C Z)
    (hrec : ∀ ω ∈ μ.support, ∀ k v, attempt ω k = some v → coinsOf v = k)
    (hid : ∀ ω ∈ μ.support, ∀ cs,
      pass good (G.view ω (List.ofFn cs)) = (attempt ω (dec cs)).map fun v => lift v cs) :
    (G.coinsFirst n μ).map (pass good) =
      (μ.bind fun ω => ((uniform (Fin n → C)).map dec).map (attempt ω)).bind
        (resample dec coinsOf lift) := by
  rw [coinsFirst, PMF.map_bind, PMF.bind_bind]
  refine bind_congr_of_support fun ω hω => ?_
  rw [PMF.map_comp]
  have h1 : (pass good ∘ fun cs : Fin n → C => G.view ω (List.ofFn cs)) =
      fun cs => (fun k cs => (attempt ω k).map fun v => lift v cs) (dec cs) cs :=
    funext (hid ω hω)
  rw [h1]
  refine (map_uniform_fibre dec fun k cs => (attempt ω k).map fun v => lift v cs).trans ?_
  refine Eq.trans ?_ (PMF.bind_map _ _ _).symm
  refine congrArg _ (funext fun k => ?_)
  change _ = resample dec coinsOf lift (attempt ω k)
  cases hk : attempt ω k with
  | none => exact PMF.map_const _ _
  | some v => simp only [Option.map_some, resample, hrec ω hω k v hk]

/-- **The same, when the decoded challenges are only close to the coins of the attempt.** Let
`ν` be the law of the coins in the other game, and let `dec` of uniform challenges be within `ε`
of `ν` on every event. Then what is kept of the coins-first game in rounds is within `ε` of the
attempt on coins from `ν`, followed by `resample`. -/
theorem Prover.coinsFirst_pass_decoded_error_bound (G : Prover Ω C M Z)
    (good : View M C Z → Bool) (n : ℕ) (μ : PMF Ω) (dec : (Fin n → C) → K)
    (attempt : Ω → K → Option W₀) (coinsOf : W₀ → K) (lift : W₀ → (Fin n → C) → View M C Z)
    (hrec : ∀ ω ∈ μ.support, ∀ k v, attempt ω k = some v → coinsOf v = k)
    (hid : ∀ ω ∈ μ.support, ∀ cs,
      pass good (G.view ω (List.ofFn cs)) = (attempt ω (dec cs)).map fun v => lift v cs)
    {ν : PMF K} {ε : ℝ≥0∞} (hν : EventClose ((uniform (Fin n → C)).map dec) ν ε) :
    EventClose ((G.coinsFirst n μ).map (pass good))
      ((μ.bind fun ω => ν.map (attempt ω)).bind (resample dec coinsOf lift)) ε := by
  rw [G.coinsFirst_pass_of_decoded good n μ dec attempt coinsOf lift hrec hid]
  refine Retry.eventClose_bind_kernel ?_ _
  have hswap : ∀ κ : PMF K, (μ.bind fun ω => κ.map (attempt ω)) =
      κ.bind fun k => μ.map fun ω => attempt ω k := by
    intro κ
    have e1 : ∀ ω, κ.map (attempt ω) = κ.bind fun k => PMF.pure (attempt ω k) :=
      fun ω => (PMF.bind_pure_comp _ _).symm
    have e2 : ∀ k, (μ.map fun ω => attempt ω k) = μ.bind fun ω => PMF.pure (attempt ω k) :=
      fun k => (PMF.bind_pure_comp _ _).symm
    simp only [e1, e2]
    exact PMF.bind_comm _ _ _
  rw [hswap, hswap]
  exact Retry.eventClose_bind_kernel hν _

end Decoded

end PQZcash.Hinoki.ZK.Rounds
