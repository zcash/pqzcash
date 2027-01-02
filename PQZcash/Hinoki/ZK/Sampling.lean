module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Data.Int.CardIntervalMod
public import CompElliptic.Fields.Pasta
public import PQZcash.Hinoki.ZK.Prefix
public import PQZcash.Hinoki.ZK.Retry

@[expose] public section

/-!
# Pads reduced from uniform bytes

The Rust prover derives each Pallas pad from 64 uniform bytes: it reads them as a little-endian
integer below `N = 2 ^ 512` and reduces it modulo the Pallas base modulus `p`. The pad is close to
uniform on the field but not equal to it. This file prices that gap exactly, as a sampling error
term, and carries it through Hinoki's schedule. The perfect ideal-game theorem of
`Prefix.lean` becomes a statistical one, with error `129 * pallasError ≤ 2 ^ -253` for Recovery.

## One draw

`reduceLaw N p` is the law of a uniform element of `Fin N` reduced modulo `p`. Let `r = N % p`.
A residue below `r` has `N / p + 1` preimages, and every other residue has `N / p`.

* `reduceLaw_error_bound`: every event moves by at most `sampleError N p = r (p - r) / (p N)`.
* `sampleError_le`: the cruder bound `p / (4 N)`.
* `castLaw_error_bound`: the same bound in any field of characteristic `p` with `p` elements.

The counting is done once, for any map whose fibres have two sizes
(`map_uniform_error_bound_of_fibres`).

## At Pallas

The remainder `2 ^ 512 % p` is about `2 ^ 251.24`. The error of one pad, `pallasError`, is about
`2 ^ -260.993`. The crude bound `p / (4 N)` is slightly above `2 ^ -260`, so it gives only
`2 ^ -259`.

## Many draws

* `sampledProverLaw` is `Schedule.proverLaw` with each field element of a pad in the field `φ`
  drawn from a law `σ φ`. `sampledTapes` are the tapes of the schedule with this prover's tape.

## The samplers of the Rust prover

The citations are to `common/crates/hinoki/src` of zakura-core at `aebabca8`. The prover's private
randomness comes from `beep::random_fields` (`pcs/beep/mod.rs:444-471`). A fresh 32-byte system seed
keys a stream of the hash (`suite::masks` at `8fd5d966`), and each `F128` word is 16 bytes of its
output, read little-endian (`binary_field.rs:25-27`).

* **Pallas pads** (`pcs/bitz/mod.rs:179-189`). Four words give 64 bytes, and
  `Fp::from_uniform_bytes` reduces the 512-bit little-endian integer modulo `p`
  (`pasta_curves/src/fields/fp.rs:1308-1320`). Close to uniform, as this file proves. The layout has
  143 words (`notes/schedule.md`). `masked_pallas.rs:81-95` overwrites the third word of each of the
  14 triples with a product, and the 129 independent draws left are the Pallas pads of the schedule.
* **Bit pads** of the folds, the column sums and the quotients, and the unused committed bits
  (`pcs/bitz/mod.rs:157-162`). These are raw bits of the stream, of which the low `w` are used. They
  are exactly uniform (`reduceLaw_two_pow_eq_uniform`).
* **Binary masks** (`BinaryMasks::sample`, `pcs/mod.rs:234-243`). Each `F128` word is read from 16
  bytes by a bijection, so it is exactly uniform (`map_uniform_equiv`). The product words and the
  square of the blind are derived.
* **`Fq2` round pads** (`pcs/bitz/mod.rs:163-178`), by rejection sampling. A 16-byte candidate is
  accepted when both of its little-endian 64-bit halves are below `q = 2 ^ 64 - 59`
  (`fp64_field.rs:116-122`). Otherwise the prover draws a new candidate from a fresh seed. The loop
  has no cap. An accepted pad is exactly uniform, and the loop stops with probability one, since a
  candidate is rejected with probability `1 - (q / 2 ^ 64) ^ 2 < 2 ^ -57`. A model that stopped
  after `k` candidates would add `εfuel = (1 - (q / 2 ^ 64) ^ 2) ^ k`. This is not formalized, and
  the schedule takes these pads uniform.

The verifier's coins are not pads. They include the rejection-sampled `Fq2` challenges
(`fp64_field.rs:124-133`) and the three distinct 64-bit primes
(`pcs/bitz/prime_fingerprints.rs:14-29`). They enter through `Laws.coin`, whose law is a parameter,
so the theorems hold for their true sampling rules.

## Scope

The output of the stream is taken to be uniform bytes. Replacing the keyed stream by uniform bytes
is the separate hybrid `εsecret`. The schedule's own assumptions are those of `Schedule.lean` and
`Prefix.lean`, apart from the uniform Pallas pads, which this file removes.
-/

namespace PQZcash.Hinoki.ZK.Sampling

open PQZcash.Oracle
open scoped ENNReal

/-! ## A map with fibres of two sizes -/

section Fibres

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- The preimage of a set under a map whose fibre over `b` has `q` elements, plus one when `b` is
in `A`, has `q |S| + |S ∩ A|` elements. -/
theorem ncard_preimage_of_fibres {f : α → β} {A : Finset β} {q : ℕ}
    (hf : ∀ b, (f ⁻¹' {b}).ncard = q + if b ∈ A then 1 else 0) (S : Set β) :
    (f ⁻¹' S).ncard = q * S.ncard + (S ∩ ↑A).ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card',
    Set.toFinset_inter, Finset.toFinset_coe,
    Finset.card_eq_sum_card_fiberwise (f := f) (t := S.toFinset) fun a ha => by simpa using ha]
  have hfib : ∀ b ∈ S.toFinset,
      ({a ∈ (f ⁻¹' S).toFinset | f a = b} : Finset α).card = q + if b ∈ A then 1 else 0 := by
    intro b hb
    rw [← hf b, Set.ncard_eq_toFinset_card']
    congr 1
    ext a
    simp only [Finset.mem_filter, Set.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h ▸ Set.mem_toFinset.mp hb, h⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    Finset.sum_boole, Finset.filter_mem_eq_inter, Nat.cast_id, mul_comm]

/-- The size of `α` under the hypothesis of `ncard_preimage_of_fibres`. -/
theorem card_of_fibres {f : α → β} {A : Finset β} {q : ℕ}
    (hf : ∀ b, (f ⁻¹' {b}).ncard = q + if b ∈ A then 1 else 0) :
    Fintype.card α = q * Fintype.card β + A.card := by
  have h := ncard_preimage_of_fibres hf Set.univ
  rwa [Set.preimage_univ, Set.ncard_univ, Set.ncard_univ, Set.univ_inter,
    Set.ncard_coe_finset, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h

variable [Nonempty α]

/-- The image law of a uniform element under such a map gives `S` the probability
`(q |S| + |S ∩ A|) / |α|`. -/
theorem map_uniform_toOuterMeasure_of_fibres {f : α → β} {A : Finset β} {q : ℕ}
    (hf : ∀ b, (f ⁻¹' {b}).ncard = q + if b ∈ A then 1 else 0) (S : Set β) :
    ((uniform α).map f).toOuterMeasure S =
      ((q * S.ncard + (S ∩ ↑A).ncard : ℕ) : ℝ≥0∞) / Fintype.card α := by
  rw [PMF.toOuterMeasure_map_apply, uniform_apply_set, ncard_preimage_of_fibres hf]

variable [Nonempty β]

/-- Two fractions over one denominator, compared by their numerators. -/
theorem natCast_div_le_add {a b d c : ℕ} (h : a ≤ b + d) :
    (a : ℝ≥0∞) / c ≤ (b : ℝ≥0∞) / c + (d : ℝ≥0∞) / c := by
  rw [ENNReal.div_add_div_same]
  exact ENNReal.div_le_div_right (by exact_mod_cast h) _

/-- A fraction keeps its value when both parts are multiplied by a nonzero natural number. -/
theorem natCast_div_eq_mul {a b c : ℕ} (hc : c ≠ 0) :
    (a : ℝ≥0∞) / b = ((c * a : ℕ) : ℝ≥0∞) / ((c * b : ℕ) : ℝ≥0∞) := by
  rw [Nat.cast_mul, Nat.cast_mul, ENNReal.mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hc)
    (ENNReal.natCast_ne_top c)]

/-- The error of a map whose fibres have `q` or `q + 1` elements, with `r` of size `q + 1`, from
a set of size `N` onto a set of size `p`: `r (p - r) / (p N)`. -/
noncomputable def fibreError (N p r : ℕ) : ℝ≥0∞ := ((r * (p - r) : ℕ) : ℝ≥0∞) / ((p * N : ℕ) : ℝ≥0∞)

/-- **A map with fibres of two sizes is close to uniform.** If the fibre of `f` over `b` has `q`
elements, plus one when `b ∈ A`, the image of a uniform element is within
`fibreError |α| |β| |A|` of uniform on every event. -/
theorem map_uniform_error_bound_of_fibres {f : α → β} {A : Finset β} {q : ℕ}
    (hf : ∀ b, (f ⁻¹' {b}).ncard = q + if b ∈ A then 1 else 0) :
    EventClose ((uniform α).map f) (uniform β)
      (fibreError (Fintype.card α) (Fintype.card β) A.card) := by
  have hN := card_of_fibres hf
  have hp0 : Fintype.card β ≠ 0 := Fintype.card_ne_zero
  have hN0 : Fintype.card α ≠ 0 := Fintype.card_ne_zero
  have hrp : A.card ≤ Fintype.card β := Finset.card_le_univ A
  intro S
  -- `s = |S|` and `t = |S ∩ A|`, with `t ≤ s`, `t ≤ |A|` and `s - t ≤ |β| - |A|`.
  have hts : (S ∩ ↑A).ncard ≤ S.ncard := Set.ncard_le_ncard Set.inter_subset_left
  have htr : (S ∩ ↑A).ncard ≤ A.card :=
    (Set.ncard_le_ncard Set.inter_subset_right).trans (Set.ncard_coe_finset A).le
  have hst : S.ncard ≤ (S ∩ ↑A).ncard + (Fintype.card β - A.card) := by
    classical
    rw [← Set.ncard_inter_add_ncard_sdiff_eq_ncard S ↑A, ← Finset.card_compl,
      ← Set.ncard_coe_finset, Finset.coe_compl]
    exact Nat.add_le_add_left (Set.ncard_le_ncard fun x hx => hx.2) _
  rw [map_uniform_toOuterMeasure_of_fibres hf, uniform_apply_set, fibreError,
    natCast_div_eq_mul (c := Fintype.card β) hp0, mul_comm (Fintype.card β) (Fintype.card α),
    natCast_div_eq_mul (a := S.ncard) (b := Fintype.card β) (c := Fintype.card α) hN0]
  -- Both inequalities are between numerators over `|β| |α|`.
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hrp
  rw [hm, Nat.add_sub_cancel_left] at hst ⊢
  rw [hm] at hN
  rw [hN]
  constructor
  · refine natCast_div_le_add ?_
    nlinarith [Nat.mul_le_mul_left A.card hts, Nat.mul_le_mul_left m htr]
  · refine natCast_div_le_add ?_
    nlinarith [Nat.mul_le_mul_left A.card hst]

end Fibres

/-! ## Reduction modulo `p` -/

section Reduce

variable (N p : ℕ) [NeZero p]

/-- The residue of `x` modulo `p`. -/
def reduce (x : Fin N) : Fin p := ⟨x.val % p, Nat.mod_lt _ (NeZero.pos p)⟩

/-- The residues below `N % p`. Each has one more preimage under `reduce` than the others. -/
def low : Finset (Fin p) := {b | b.val < N % p}

/-- The statistical error of reducing a uniform element of `Fin N` modulo `p`:
`r (p - r) / (p N)` with `r = N % p`. -/
noncomputable def sampleError : ℝ≥0∞ := fibreError N p (N % p)

/-- There are `N % p` residues below `N % p`. -/
theorem card_low : (low N p).card = N % p := by
  rw [low, Fin.card_filter_val_lt, min_eq_right (Nat.mod_lt _ (NeZero.pos p)).le]

/-- A residue `b` has `N / p` preimages under `reduce`, and one more if `b < N % p`. -/
theorem ncard_reduce_fibre (b : Fin p) :
    (reduce N p ⁻¹' {b}).ncard = N / p + if b ∈ low N p then 1 else 0 := by
  classical
  have hb : b.val % p = b.val := Nat.mod_eq_of_lt b.isLt
  have hcard : (reduce N p ⁻¹' {b}).ncard = {x ∈ Finset.range N | x ≡ b.val [MOD p]}.card := by
    rw [Set.ncard_eq_toFinset_card']
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Set.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, reduce,
        Fin.ext_iff] at hx
      simp only [Finset.mem_filter, Finset.mem_range, Nat.ModEq, hb]
      exact ⟨x.isLt, hx⟩
    · intro x _ y _ h
      exact Fin.ext h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_range, Nat.ModEq, hb] at hy
      refine ⟨⟨y, hy.1⟩, ?_, rfl⟩
      simp only [Set.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, reduce, Fin.ext_iff]
      exact hy.2
  rw [hcard, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ (NeZero.pos p), hb]
  simp [low]

variable [NeZero N]

/-- The law of a uniform element of `Fin N` reduced modulo `p`. -/
noncomputable def reduceLaw : PMF (Fin p) := (uniform (Fin N)).map (reduce N p)

/-- **Reduction modulo `p` is close to uniform.** A uniform element of `Fin N` reduced modulo `p`
is within `sampleError N p = r (p - r) / (p N)` of uniform on `Fin p` on every event, where
`r = N % p`. -/
theorem reduceLaw_error_bound :
    EventClose (reduceLaw N p) (uniform (Fin p)) (sampleError N p) := by
  have h := map_uniform_error_bound_of_fibres (ncard_reduce_fibre N p)
  rwa [card_low, Fintype.card_fin, Fintype.card_fin] at h

/-- When `p` divides `N`, reduction modulo `p` is exactly uniform. -/
theorem reduceLaw_eq_uniform_of_dvd (h : p ∣ N) : reduceLaw N p = uniform (Fin p) := by
  refine eventClose_zero_iff.mp ?_
  have h0 : sampleError N p = 0 := by
    rw [sampleError, fibreError, Nat.mod_eq_zero_of_dvd h, zero_mul, Nat.cast_zero,
      ENNReal.zero_div]
  exact h0 ▸ reduceLaw_error_bound N p

omit [NeZero N] in
/-- The cruder bound `p / (4 N)`, from `r (p - r) ≤ p² / 4`. -/
theorem sampleError_le : sampleError N p ≤ (p : ℝ≥0∞) / (4 * N) := by
  have hp0 : p ≠ 0 := NeZero.ne p
  have hr : N % p ≤ p := (Nat.mod_lt N (NeZero.pos p)).le
  have hnat : 4 * (N % p * (p - N % p)) ≤ p * p := by
    generalize N % p = r at hr ⊢
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [Nat.add_sub_cancel_left]
    zify
    nlinarith [sq_nonneg ((r : ℤ) - m)]
  have hrhs : (p : ℝ≥0∞) / (4 * N) = ((p * p : ℕ) : ℝ≥0∞) / ((4 * (p * N) : ℕ) : ℝ≥0∞) := by
    rw [show (4 * N : ℝ≥0∞) = ((4 * N : ℕ) : ℝ≥0∞) by push_cast; rfl,
      natCast_div_eq_mul (c := p) hp0, show p * (4 * N) = 4 * (p * N) by ring]
  rw [sampleError, fibreError, natCast_div_eq_mul (c := 4) four_ne_zero, hrhs]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr hnat) _

/-- **The low bits of uniform bits are uniform.** Reducing a uniform element of `Fin (2 ^ n)`
modulo `2 ^ w`, for `w ≤ n`, gives the uniform law. -/
theorem reduceLaw_two_pow_eq_uniform {w n : ℕ} (h : w ≤ n) :
    reduceLaw (2 ^ n) (2 ^ w) = uniform (Fin (2 ^ w)) :=
  reduceLaw_eq_uniform_of_dvd _ _ (Nat.pow_dvd_pow 2 h)

end Reduce

/-! ## Reduction into a prime field -/

section Cast

variable (N : ℕ) [NeZero N] (K : Type*) [AddGroupWithOne K] [Fintype K]

/-- The law of the image in `K` of a uniform element of `Fin N`, by the cast of natural numbers.
For `K` of characteristic `p` with `p` elements this is reduction modulo `p`. -/
noncomputable def castLaw : PMF K := (uniform (Fin N)).map fun x => (x.val : K)

/-- **Reduction into a field with `p` elements is close to uniform.** If `K` has characteristic `p`
and `p` elements, `castLaw N K` is within `sampleError N p` of uniform on every event. -/
theorem castLaw_error_bound (p : ℕ) [NeZero p] [CharP K p] (hK : Fintype.card K = p) :
    EventClose (castLaw N K) (uniform K) (sampleError N p) := by
  -- The cast is reduction modulo `p` followed by the bijection `Fin p → K`.
  let e : Fin p → K := fun b => (b.val : K)
  have he : Function.Bijective e := by
    refine (Fintype.bijective_iff_injective_and_card e).mpr ⟨fun a b hab => ?_, by simp [hK]⟩
    have h := (CharP.natCast_eq_natCast K p).mp hab
    rw [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h
    exact Fin.ext h
  have hcast : castLaw N K = (reduceLaw N p).map e := by
    rw [castLaw, reduceLaw, PMF.map_comp]
    congr 1
    funext x
    exact CharP.natCast_eq_natCast_mod K p x.val
  have hunif : (uniform (Fin p)).map e = uniform K := map_uniform_equiv (Equiv.ofBijective e he)
  rw [hcast, ← hunif]
  exact (reduceLaw_error_bound N p).map e

end Cast

/-! ## The Pallas base field -/

section Pallas

open CompElliptic.Fields.Pasta

/-- The law of a Pallas pad in the Rust prover: 64 uniform bytes, read as a little-endian integer
below `2 ^ 512`, reduced modulo the Pallas base modulus. -/
noncomputable def pallasPadLaw : PMF PallasBaseField := castLaw (2 ^ 512) PallasBaseField

/-- The statistical error of one Pallas pad, `r (p - r) / (p 2 ^ 512)` with `r = 2 ^ 512 % p`. -/
noncomputable def pallasError : ℝ≥0∞ := sampleError (2 ^ 512) PALLAS_BASE_CARD

/-- **One Pallas pad is close to uniform.** -/
theorem pallasPadLaw_error_bound :
    EventClose pallasPadLaw (uniform PallasBaseField) pallasError :=
  castLaw_error_bound _ _ PALLAS_BASE_CARD (ZMod.card _)

/-- A fraction of natural numbers is at most `2 ^ -k` when its numerator times `2 ^ k` is at
most its denominator. -/
theorem natCast_div_le_inv_two_pow {a b k : ℕ} (hb : b ≠ 0) (h : a * 2 ^ k ≤ b) :
    (a : ℝ≥0∞) / b ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  rw [ENNReal.div_le_iff (Nat.cast_ne_zero.mpr hb) (ENNReal.natCast_ne_top b),
    ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ two_ne_zero))
      (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]
  exact_mod_cast h

end Pallas

/-! ## Reduced pads in a schedule -/

section Schedule

open Schedule

variable {Φ Γ : Type} {𝔖 : Sorts Φ Γ} [𝔖.Finite]

/-- The law of the draws of one step when each field element of a pad in the field `φ` has the
law `σ φ`. Pads of bits and the pads of trace packing stay uniform. -/
noncomputable def sampledPadLaw (σ : (φ : Φ) → PMF (𝔖.El φ)) :
    (k : Kind Φ Γ) → PMF (k.Pad 𝔖)
  | .coins _ => PMF.pure ()
  | .free _ w => uniform (Xor.Words w)
  | .mask φ n _ => piLaw n fun _ => σ φ
  | .xor _ w _ => uniform (Xor.Words w)
  | .triple φ _ => prodLaw (prodLaw (σ φ) (σ φ)) (prodLaw (σ φ) (σ φ))
  | .trace n _ _ => uniform ((Fin n → 𝔖.B) × 𝔖.B)

/-- The error of one step: `δ φ` for each field element of a pad in the field `φ`. -/
noncomputable def padError (δ : Φ → ℝ≥0∞) : Kind Φ Γ → ℝ≥0∞
  | .mask φ n _ => n * δ φ
  | .triple φ _ => 4 * δ φ
  | _ => 0

/-- The draws of one step are within `padError δ k` of uniform when each field law `σ φ` is
within `δ φ` of uniform. -/
theorem sampledPadLaw_error_bound {σ : (φ : Φ) → PMF (𝔖.El φ)} {δ : Φ → ℝ≥0∞}
    (hσ : ∀ φ, EventClose (σ φ) (uniform (𝔖.El φ)) (δ φ)) :
    ∀ k : Kind Φ Γ, EventClose (sampledPadLaw σ k) (k.padLaw 𝔖) (padError δ k)
  | .coins _ => EventClose.refl _
  | .free _ _ => EventClose.refl _
  | .mask φ n _ => by
    have h := Retry.eventClose_piLaw n (μ := fun _ => σ φ) (ν := fun _ => uniform (𝔖.El φ))
      fun _ => hσ φ
    rw [piLaw_uniform, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h
  | .xor _ _ _ => EventClose.refl _
  | .triple φ _ => by
    have h := Retry.eventClose_prodLaw (Retry.eventClose_prodLaw (hσ φ) (hσ φ))
      (Retry.eventClose_prodLaw (hσ φ) (hσ φ))
    simp only [prodLaw_uniform] at h
    refine h.mono (le_of_eq ?_)
    simp only [padError]
    ring
  | .trace _ _ _ => EventClose.refl _

variable {L : Type} {kind : L → Kind Φ Γ}

variable (kind) in
/-- The law of the prover's tape when the draws of each step have the law `sampledPadLaw σ`. -/
noncomputable def sampledProverLaw (σ : (φ : Φ) → PMF (𝔖.El φ)) :
    (sch : List L) → PMF (ProverTape 𝔖 kind sch)
  | [] => PMF.pure ()
  | l :: r => prodLaw (sampledPadLaw σ (kind l)) (sampledProverLaw σ r)

/-- **The tape of a schedule with reduced pads.** It is within the sum of `padError δ` over the
steps of the uniform tape of `Schedule.proverLaw`. -/
theorem sampledProverLaw_error_bound {σ : (φ : Φ) → PMF (𝔖.El φ)} {δ : Φ → ℝ≥0∞}
    (hσ : ∀ φ, EventClose (σ φ) (uniform (𝔖.El φ)) (δ φ)) :
    ∀ sch : List L, EventClose (sampledProverLaw kind σ sch) (proverLaw 𝔖 kind sch)
      ((sch.map fun l => padError δ (kind l)).sum)
  | [] => EventClose.refl _
  | l :: r => by
    rw [List.map_cons, List.sum_cons]
    exact Retry.eventClose_prodLaw (sampledPadLaw_error_bound hσ _)
      (sampledProverLaw_error_bound hσ r)

variable {HC : Type}

variable (kind) in
/-- The tapes of a schedule with the prover's tape of `sampledProverLaw σ`. The other three laws
are those of `Schedule.tapes`. -/
noncomputable def sampledTapes (ν : Laws 𝔖 HC) (sch : List L) (σ : (φ : Φ) → PMF (𝔖.El φ)) :
    Tapes HC (ProverTape 𝔖 kind sch) (VerifierTape 𝔖 kind sch) (SimTape 𝔖 kind sch) :=
  ⟨ν.header, sampledProverLaw kind σ sch, verifierLaw ν sch, simLaw ν sch⟩

end Schedule

/-! ## Recovery -/

section Recovery

open Schedule Recovery CompElliptic.Fields.Pasta PQZcash.Fields

/-- The number of Pallas field elements among the draws of a step of Hinoki's schedule. -/
def pallasPads : Kind FieldCode CoinCode → ℕ
  | .mask .pallas n _ => n
  | .triple .pallas _ => 4
  | _ => 0

/-- The number of Pallas field elements among the prover's draws for the profile `p`. -/
def pallasPadCount (p : Profile) : ℕ := ((schedule p).map fun l => pallasPads (kind p l)).sum

/-- The error that charges `e` to each Pallas field element and nothing to the other fields. -/
noncomputable def pallasOnly (e : ℝ≥0∞) : FieldCode → ℝ≥0∞
  | .pallas => e
  | _ => 0

/-- With `pallasOnly e`, a step costs `e` for each of its Pallas field elements. -/
theorem padError_pallasOnly (e : ℝ≥0∞) (k : Kind FieldCode CoinCode) :
    padError (pallasOnly e) k = pallasPads k * e := by
  cases k with
  | mask φ n c => cases φ <;> simp [padError, pallasPads, pallasOnly]
  | triple φ c => cases φ <;> simp [padError, pallasPads, pallasOnly]
  | _ => simp [padError, pallasPads]

/-- A list of steps costs `e` for each of its Pallas field elements. -/
theorem sum_padError_pallasOnly (e : ℝ≥0∞) (p : Profile) :
    ∀ steps : List Label, (steps.map fun l => padError (pallasOnly e) (kind p l)).sum =
      ((steps.map fun l => pallasPads (kind p l)).sum : ℕ) * e
  | [] => by simp
  | l :: r => by
    rw [List.map_cons, List.sum_cons, sum_padError_pallasOnly e p r, padError_pallasOnly,
      List.map_cons, List.sum_cons, Nat.cast_add, add_mul]

/-- The unused committed bits draw no Pallas field element. -/
theorem pallasPadCount_slackBits (p : Profile) (s : ℕ) :
    pallasPadCount { p with slackBits := s } = pallasPadCount p := by
  have hs : schedule { p with slackBits := s } = schedule p := rfl
  have hk : ∀ l, pallasPads (kind { p with slackBits := s } l) = pallasPads (kind p l) := by
    intro l
    cases l <;> rfl
  simp only [pallasPadCount, hs, hk]

/-- **Recovery draws 129 Pallas field elements**, for the gate groups `[2, 3, 4, 5, 3]` and any
number of unused committed bits. The Rust samples 143 words, and overwrites the 14 products of
its triples (`masked_pallas.rs:81-95`). -/
theorem recovery_pallasPadCount (slackBits : ℕ) :
    pallasPadCount (Profile.recovery [2, 3, 4, 5, 3] slackBits) = 129 := by
  rw [show Profile.recovery [2, 3, 4, 5, 3] slackBits =
      { Profile.recovery [2, 3, 4, 5, 3] 0 with slackBits := slackBits } from rfl,
    pallasPadCount_slackBits]
  decide +kernel

variable (Fq2 : Type) [Field Fq2] [Fintype Fq2] [DecidableEq Fq2]

/-- The laws of the field elements of the Rust prover's pads: `pallasPadLaw` for the Pallas base
field and uniform for the two others. -/
noncomputable def recoverySampler :
    (φ : FieldCode) → PMF ((sorts PallasBaseField Fq2).El φ)
  | .pallas => pallasPadLaw
  | .fq2 => uniform Fq2
  | .f128 => uniform F128

variable {Fq2} {Stmt Wit HC Hd Pins Why Data : Type} [AddCommGroup Data] [Module F128 Data]
  {p : Profile} {M : ProverModel (sorts PallasBaseField Fq2) (kind p) Stmt Wit Hd Pins Data}
  {R : Replay (sorts PallasBaseField Fq2) (kind p) Stmt HC Hd Pins Why Data}
  {ν : Laws (sorts PallasBaseField Fq2) HC} {Satisfies : Stmt → Wit → Prop}

/-- **The sampling error of Recovery is below `2 ^ -253`.** It is `129 * pallasError`. -/
theorem recovery_sampling_prob_le (slackBits : ℕ) :
    (pallasPadCount (Profile.recovery [2, 3, 4, 5, 3] slackBits) : ℝ≥0∞) * pallasError ≤
      ((2 : ℝ≥0∞) ^ 253)⁻¹ := by
  rw [recovery_pallasPadCount, pallasError, sampleError, fibreError, ← mul_div_assoc,
    ← Nat.cast_mul]
  exact natCast_div_le_inv_two_pow (by decide +kernel) (by decide +kernel)

end Recovery

end PQZcash.Hinoki.ZK.Sampling
