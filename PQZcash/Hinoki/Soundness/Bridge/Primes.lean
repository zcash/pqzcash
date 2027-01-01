module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Set.Card
public import PQZcash.Hinoki.Bitz.Primality
public import PQZcash.Hinoki.Soundness.Bridge.Layout
public import PQZcash.Hinoki.Soundness.Bridge.Pallas

@[expose] public section

/-!
# The BitZ bridge: the three primes

The Pallas bridge is an equation between integers: the sum of the set bits, among the terms of
`Bitz.pallasBridge`, is the target plus the Pallas modulus times a quotient. The prover sends
the quotient masked, and the verifier does not check the equation. It samples three primes of 64
bits after the quotient, and checks the equation modulo each: the three fingerprints
(`Bitz.fingerprints`).

This file proves the soundness of that step, in the form of
`PQZcash/Polynomial/Agreement.lean`. If the three fingerprints hold, then *either* the equation
of the bridge holds, *or* each of the three primes is in a set that is fixed before the primes
are sampled, of at most four elements.

## The residual

`residual` is the difference of the two sides of the equation, for the bits of the committed
message and the quotient that its mask hides. It is fixed once the masked quotient is read,
which is before the primes are sampled.

* A fingerprint that holds says that its prime divides the residual
  (`dvd_residual_of_fingerprint`).
* The residual is below `2 ^ 280` in absolute value (`abs_residual_lt`). The terms of the bridge
  are residues of the Pallas modulus, there are fewer than `2 ^ 26` of them, since the
  congruences fit a product tree of at most `2 ^ 25` rows, and the quotient has 24 bits.
* `primeSet` is the set: the primes of at least `2 ^ 63` that divide the residual, if it is not
  zero. Five of them would multiply to `2 ^ 315` at least, so there are at most four
  (`ncard_primeSet_le`).

## What it rests on

The verifier takes a prime by a test of primality on seven bases, which are not proved to be enough
(`Bitz.BasesSuffice` in `PQZcash/Hinoki/Bitz/Primality.lean`). The theorems that say that a prime of
the stage is in the set take that as a hypothesis. That each of the three divides the residual needs
no hypothesis (`dvd_residual_of_fingerprints`).

How a prime comes out of the candidates that the transcript gives, and so the chance that three
of them are in a set of four, is not stated here.
-/

namespace PQZcash.Hinoki.Bitz.Bridge

open Finset

/-! ## The residual -/

/-- **The residual of the bridge**, for the bits of the committed message: the sum of the set
bits, among the terms of the equation, less the target and less the Pallas modulus times the
quotient that the mask at `pad` hides in `masked`. The equation of the bridge says that it is
zero. -/
def residual (bit : ℕ → Bool) (bridge : Equation) (pad masked : ℕ) : ℤ :=
  (setSum bit bridge.terms.toList : ℤ)
    - ((bridge.target + pallasModulus * unmasked bit pad 24 masked : ℕ) : ℤ)

/-- The residual is zero exactly if the equation of the bridge holds between the integers. -/
theorem residual_eq_zero_iff (bit : ℕ → Bool) (bridge : Equation) (pad masked : ℕ) :
    residual bit bridge pad masked = 0
      ↔ setSum bit bridge.terms.toList
        = bridge.target + pallasModulus * unmasked bit pad 24 masked := by
  rw [residual, sub_eq_zero, Nat.cast_inj]

/-- The Pallas modulus is below `2 ^ 254 + 2 ^ 126`. -/
theorem pallasModulus_le : pallasModulus ≤ 2 ^ 254 + 2 ^ 126 := by
  unfold pallasModulus
  norm_num

/-- **The residual is below `2 ^ 280` in absolute value**, for an equation of fewer than
`2 ^ 26 - 48` terms whose coefficients and target are residues of the Pallas modulus. The sum of
the set bits is below `(2 ^ 26 - 49) (2 ^ 254 + 2 ^ 126)`, and the other side is below
`2 ^ 24 (2 ^ 254 + 2 ^ 126)`. -/
theorem abs_residual_lt (bit : ℕ → Bool) {bridge : Equation} (pad masked : ℕ)
    (hterms : ∀ term ∈ bridge.terms, term.coefficient < pallasModulus)
    (htarget : bridge.target < pallasModulus) (hsize : bridge.terms.size + 49 ≤ 2 ^ 26) :
    |residual bit bridge pad masked| < 2 ^ 280 := by
  have hmodulus := pallasModulus_le
  have hsum : setSum bit bridge.terms.toList ≤ (2 ^ 26 - 49) * (2 ^ 254 + 2 ^ 126) := by
    refine (setSum_le bit (bound := pallasModulus) fun term hterm => ?_).trans ?_
    · exact Nat.le_of_lt (hterms term (Array.mem_toList_iff.mp hterm))
    · rw [Array.length_toList]
      exact Nat.mul_le_mul (by omega) hmodulus
  have hquotient : unmasked bit pad 24 masked < 2 ^ 24 := ofBits_lt _ _
  have hright : bridge.target + pallasModulus * unmasked bit pad 24 masked
      ≤ 2 ^ 24 * (2 ^ 254 + 2 ^ 126) := by
    have hproduct : pallasModulus * unmasked bit pad 24 masked
        ≤ (2 ^ 254 + 2 ^ 126) * (2 ^ 24 - 1) :=
      Nat.mul_le_mul hmodulus (by omega)
    have hsplit : 2 ^ 24 * (2 ^ 254 + 2 ^ 126)
        = (2 ^ 254 + 2 ^ 126) + (2 ^ 254 + 2 ^ 126) * (2 ^ 24 - 1) := by norm_num
    omega
  -- Both sides are below `2 ^ 280`, so their difference is, in absolute value.
  have hleft : (2 ^ 26 - 49) * (2 ^ 254 + 2 ^ 126) < 2 ^ 280 := by
    have h280 : (2 : ℕ) ^ 280 = 2 ^ 26 * 2 ^ 254 := by rw [← pow_add]
    rw [h280]
    norm_num
  have hother : 2 ^ 24 * (2 ^ 254 + 2 ^ 126) < 2 ^ 280 := by
    have h280 : (2 : ℕ) ^ 280 = 2 ^ 26 * 2 ^ 254 := by rw [← pow_add]
    rw [h280]
    norm_num
  have hbound : ((2 ^ 280 : ℕ) : ℤ) = 2 ^ 280 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [residual, abs_lt, ← hbound]
  generalize (2 : ℕ) ^ 280 = bound at hleft hother ⊢
  generalize (2 ^ 26 - 49) * (2 ^ 254 + 2 ^ 126) = first at hsum hleft
  generalize 2 ^ 24 * (2 ^ 254 + 2 ^ 126) = second at hright hother
  omega

/-! ## A fingerprint -/

/-- The terms of an equation with their coefficients reduced modulo `q` have the same sum of set
bits modulo `q`. -/
theorem cast_setSum_map_mod (bit : ℕ → Bool) (q : ℕ) (terms : List BitTerm) :
    ((setSum bit (terms.map fun term =>
        ({ term with coefficient := term.coefficient % q } : BitTerm)) : ℕ) : ZMod q)
      = (setSum bit terms : ℕ) := by
  induction terms with
  | nil => rfl
  | cons term terms ih =>
    rw [List.map_cons, setSum_cons, setSum_cons, Nat.cast_add, Nat.cast_add, ih]
    split <;> simp

/-- **A fingerprint that holds says that its prime divides the residual.** The fingerprint of
the bridge at `prime` is the equation of the bridge modulo `prime`, with a quotient of its own:
whatever that quotient is, if the fingerprint's equation holds between the integers, then
`prime` divides the residual of the bridge. The masked quotient of the bridge has to be an
integer of 24 bits. -/
theorem dvd_residual_of_fingerprint (bit : ℕ → Bool) (bridge : Equation)
    {pad announced prime quotient : ℕ} (hprime : 0 < prime) (hannounced : announced < 2 ^ 24)
    (h : setSum bit (fingerprintTerms bridge pad announced prime).toList
      = (bridge.target % prime + pallasModulus % prime * announced) % prime + prime * quotient) :
    (prime : ℤ) ∣ residual bit bridge pad announced := by
  -- The terms of the mask of the bridge's quotient add `-p` times what the pad adds.
  have hmask := cast_setSum_maskTerms (R := ZMod prime) bit pad 24 announced
    (fun j => if announced.testBit j then (pallasModulus % prime) <<< j % prime
      else (prime - (pallasModulus % prime) <<< j % prime) % prime)
    (-(pallasModulus : ZMod prime)) (by
      intro j _
      have hle : (pallasModulus % prime) <<< j % prime ≤ prime :=
        Nat.le_of_lt (Nat.mod_lt _ hprime)
      split
      · rw [ZMod.natCast_mod, Nat.shiftLeft_eq, Nat.cast_mul, ZMod.natCast_mod]
        push_cast
        ring
      · rw [ZMod.natCast_mod, Nat.cast_sub hle, ZMod.natCast_self, ZMod.natCast_mod,
          Nat.shiftLeft_eq, Nat.cast_mul, ZMod.natCast_mod]
        push_cast
        ring)
  have hcast := congrArg (Nat.cast : ℕ → ZMod prime) h
  rw [fingerprintTerms, Array.toList_append, Array.toList_map, Array.toList_map,
    Array.toList_range, setSum_append, Nat.cast_add, cast_setSum_map_mod, hmask] at hcast
  rw [← CharP.intCast_eq_zero_iff (ZMod prime) prime, residual]
  have hhidden := cast_unmasked (R := ZMod prime) bit pad hannounced
  rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_mul,
    ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at hcast
  push_cast
  rw [hhidden]
  linear_combination hcast

/-! ## The set of a prime -/

/-- **The set of a prime**, for a residual `r`: the primes of at least `2 ^ 63` that divide
`r`, if `r` is not zero. If `r` is zero the set is empty. -/
def primeSet (r : ℤ) : Set ℕ := {q | r ≠ 0 ∧ q.Prime ∧ 2 ^ 63 ≤ q ∧ (q : ℤ) ∣ r}

/-- The set of a prime lies among the prime factors of the residual. -/
theorem primeSet_subset (r : ℤ) :
    primeSet r ⊆ ↑(r.natAbs.primeFactors.filter fun q => 2 ^ 63 ≤ q) := by
  rintro q ⟨hne, hprime, hlarge, hdvd⟩
  rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_primeFactors]
  exact ⟨⟨hprime, Int.natCast_dvd.mp hdvd, Int.natAbs_ne_zero.mpr hne⟩, hlarge⟩

/-- The set of a prime is finite. -/
theorem finite_primeSet (r : ℤ) : (primeSet r).Finite :=
  (Finset.finite_toSet _).subset (primeSet_subset r)

/-- **The set of a prime is small.** A residual below `2 ^ (63 (n + 1))` in absolute value has
at most `n` prime factors of at least `2 ^ 63`: the product of `n + 1` of them would divide it,
and is no smaller. -/
theorem ncard_primeSet_le {r : ℤ} {n : ℕ} (h : |r| < 2 ^ (63 * (n + 1))) :
    (primeSet r).ncard ≤ n := by
  by_cases hzero : r = 0
  · have hempty : primeSet r = ∅ := Set.eq_empty_of_forall_notMem fun q hq => hq.1 hzero
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le n
  set s := r.natAbs.primeFactors.filter fun q => 2 ^ 63 ≤ q with hs
  have hpos : 0 < r.natAbs := Int.natAbs_pos.mpr hzero
  have hprod : (2 ^ 63) ^ #s ≤ r.natAbs :=
    calc (2 ^ 63) ^ #s = ∏ _q ∈ s, 2 ^ 63 := (Finset.prod_const _).symm
      _ ≤ ∏ q ∈ s, q := Finset.prod_le_prod fun q hq => (Finset.mem_filter.mp hq).2
      _ ≤ ∏ q ∈ r.natAbs.primeFactors, q :=
        Nat.le_of_dvd (Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
          (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
      _ ≤ r.natAbs := Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd _)
  have hlt : r.natAbs < 2 ^ (63 * (n + 1)) := by
    have hcast : ((r.natAbs : ℕ) : ℤ) < ((2 ^ (63 * (n + 1)) : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      exact_mod_cast h
    exact_mod_cast hcast
  have hcard : #s ≤ n := by
    rw [← pow_mul] at hprod
    have hpow := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt hprod hlt)
    omega
  calc (primeSet r).ncard ≤ (↑s : Set ℕ).ncard :=
        Set.ncard_le_ncard (primeSet_subset r) (Finset.finite_toSet s)
    _ = #s := Set.ncard_coe_finset s
    _ ≤ n := hcard

/-! ## In an accepted stage

The residual of an accepted stage is that of the bridge that the verifier computes, with the
masked quotient that it read: `Bitz.pallasBridge` on the inputs of the stage, the mask at the
first bit of the quotients' pads, and `bridgeQuotient`. -/

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-- **The bit sumcheck refuses a column that is not below its bound.** The columns of a proof
that the fp64 bit sumcheck accepted are below `2 ^ columnBits`, for the bits that the key derives
for a column of the bridge. -/
theorem columns_lt_of_bitSumcheckWithin {O : blake3.Tables} {key : Key} {attempts : ℕ}
    {words : Array CompElliptic.Fields.Pasta.PallasBaseField} {proof : Proof} {t : Transcript}
    {output : BitSumcheck.Output}
    (h : (key.bitSumcheckWithin attempts words proof t).runTables O = .ok output) :
    ∀ column ∈ proof.bits.columns.toList, column.toNat < 2 ^ key.relation.columnBits := by
  rw [Key.runTables_bitSumcheckWithin] at h
  cases hexchange : (BitSumcheck.exchange attempts key.relation.columnBits key.logBits
      proof.bits).result O t with
  | error stopped =>
    rw [hexchange] at h
    exact absurd h (by simp [Except.map])
  | ok left =>
    unfold BitSumcheck.exchange at hexchange
    split at hexchange
    · rw [Step.result_refuse] at hexchange
      exact absurd hexchange (by simp)
    · rename_i hany
      intro column hcolumn
      by_contra hlt
      exact hany (List.any_eq_true.mpr ⟨column, hcolumn, by simpa using hlt⟩)

/-- **The three primes of an accepted stage divide the residual**, if the leaves of each of the
three fingerprints multiply to 1. This needs nothing of the test of primality. -/
theorem dvd_residual_of_fingerprints {O : blake3.Tables} {key : Key} {attempts : ℕ}
    {pallas : Pallas.Claim} {terminal : BitSumcheck.Terminal} {proof : Proof}
    {circuit : Transcript} {layout : BitzLayout} {reduction : Bitz.Reduction}
    (hlayout : key.bitz? = some layout)
    (h : (key.bitzReductionWithin attempts pallas terminal proof circuit).runTables O
      = some (.ok reduction))
    (bit : ℕ → Bool)
    (hleaves : ∀ leaves ∈ fingerprints (· * ·) (Powers.new (· * ·)) layout
        (Inputs.of layout.grid pallas terminal proof.bits) reduction.exchange.messages,
      (leaves.toList.map (·.value bit)).prod = 1) :
    ∀ prime ∈ reduction.exchange.messages.primes,
      (prime : ℤ) ∣ residual bit
        (pallasBridge layout (Inputs.of layout.grid pallas terminal proof.bits))
        layout.quotientStart reduction.exchange.messages.bridgeQuotient := by
  intro prime hprime
  obtain ⟨hread, -⟩ := Key.of_bitzReductionWithin hlayout h
  obtain ⟨index, hindex⟩ := List.mem_iff_getElem?.mp hprime
  have hrows : layout.grid.logRows ≤ 32 :=
    Nat.le_trans (keyLayout_of_bitz? hlayout).logRows_le (by norm_num)
  have hmem : congruence (· * ·) (Powers.new (· * ·))
      (fingerprintTerms
        (pallasBridge layout (Inputs.of layout.grid pallas terminal proof.bits))
        layout.quotientStart reduction.exchange.messages.bridgeQuotient prime)
      (((pallasBridge layout (Inputs.of layout.grid pallas terminal proof.bits)).target % prime
        + pallasModulus % prime * reduction.exchange.messages.bridgeQuotient) % prime)
      prime (layout.quotientStart + 64 * (1 + index))
      (reduction.exchange.messages.quotients.getD index 0)
      ∈ fingerprints (· * ·) (Powers.new (· * ·)) layout
        (Inputs.of layout.grid pallas terminal proof.bits) reduction.exchange.messages := by
    simp only [fingerprints, List.mem_toArray, List.mem_map, Prod.exists]
    exact ⟨prime, index, List.mem_zipIdx_iff_getElem?.mpr hindex, rfl⟩
  have hequation :=
    (Key.fingerprint_of_bitzReductionWithin hlayout hrows h bit hindex).mp (hleaves _ hmem)
  exact dvd_residual_of_fingerprint bit _
    (Nat.lt_of_lt_of_le (by norm_num) (hread.primes prime hprime).2.1) hread.bridgeQuotient_lt
    hequation

/-- The residual bound uses the size of the grid and the terms of the
bridge, independently of how fingerprint moduli are sampled. -/
theorem abs_residual_lt_of_bitz {O : blake3.Tables} {key : Key} {attempts : ℕ}
    {pallas : Pallas.Claim} {terminal : BitSumcheck.Terminal} {proof : Proof}
    {circuit : Transcript} {layout : BitzLayout} {reduction : Bitz.Reduction}
    (hlayout : key.bitz? = some layout)
    (h : (key.bitzReductionWithin attempts pallas terminal proof circuit).runTables O
      = some (.ok reduction))
    (bit : ℕ → Bool) (masked : ℕ) :
    |residual bit
      (pallasBridge layout (Inputs.of layout.grid pallas terminal proof.bits))
      layout.quotientStart masked| < 2 ^ 280 := by
  obtain ⟨hread, -⟩ := Key.of_bitzReductionWithin hlayout h
  have hfits := hread.fits
  simp only [fits, leafCounts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at hfits
  have hrows := (keyLayout_of_bitz? hlayout).rows_le
  have hsize : (pallasBridge layout
      (Inputs.of layout.grid pallas terminal proof.bits)).terms.size + 49 ≤ 2 ^ 26 := by
    have h1 := hfits.1
    norm_num at hrows ⊢
    omega
  exact abs_residual_lt bit _ masked
    (fun term hterm => coefficient_lt_of_mem_pallasBridge layout _ hterm)
    (target_pallasBridge_lt layout _) hsize

/-- **The set of a prime of an accepted stage has at most four elements**, whatever masked
quotient the residual is taken with. The terms of the bridge are residues of the Pallas modulus,
and the stage refuses a bridge that does not fit two lanes of a product tree of at most
`2 ^ 25` rows, so the residual is below `2 ^ 280` in absolute value. -/
theorem ncard_primeSet_residual_le {O : blake3.Tables} {key : Key} {attempts : ℕ}
    {pallas : Pallas.Claim} {terminal : BitSumcheck.Terminal} {proof : Proof}
    {circuit : Transcript} {layout : BitzLayout} {reduction : Bitz.Reduction}
    (hlayout : key.bitz? = some layout)
    (h : (key.bitzReductionWithin attempts pallas terminal proof circuit).runTables O
      = some (.ok reduction))
    (bit : ℕ → Bool) (masked : ℕ) :
    (primeSet (residual bit
      (pallasBridge layout (Inputs.of layout.grid pallas terminal proof.bits))
      layout.quotientStart masked)).ncard ≤ 4 := by
  refine ncard_primeSet_le (lt_of_lt_of_le (abs_residual_lt_of_bitz hlayout h bit masked) ?_)
  exact pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- **The three primes: the fingerprints of an accepted stage.** Suppose that the seven bases of the
test of primality are enough (`BasesSuffice`), and that the leaves of each of the three fingerprints
multiply to 1. Then *either* the residual is zero, so the equation of the bridge holds between the
integers, *or* each of the three primes is in `primeSet` of the residual. The residual is fixed
before the primes are sampled, and the set has at most four elements (`ncard_primeSet_residual_le`).
-/
theorem residual_eq_zero_or_mem_primeSet (htest : BasesSuffice) {O : blake3.Tables}
    {key : Key} {attempts : ℕ} {pallas : Pallas.Claim} {terminal : BitSumcheck.Terminal}
    {proof : Proof} {circuit : Transcript} {layout : BitzLayout} {reduction : Bitz.Reduction}
    (hlayout : key.bitz? = some layout)
    (h : (key.bitzReductionWithin attempts pallas terminal proof circuit).runTables O
      = some (.ok reduction))
    (bit : ℕ → Bool)
    (hleaves : ∀ leaves ∈ fingerprints (· * ·) (Powers.new (· * ·)) layout
        (Inputs.of layout.grid pallas terminal proof.bits) reduction.exchange.messages,
      (leaves.toList.map (·.value bit)).prod = 1) :
    residual bit (pallasBridge layout (Inputs.of layout.grid pallas terminal proof.bits))
        layout.quotientStart reduction.exchange.messages.bridgeQuotient = 0
      ∨ ∀ prime ∈ reduction.exchange.messages.primes,
        prime ∈ primeSet (residual bit
          (pallasBridge layout (Inputs.of layout.grid pallas terminal proof.bits))
          layout.quotientStart reduction.exchange.messages.bridgeQuotient) := by
  by_cases hzero : residual bit
      (pallasBridge layout (Inputs.of layout.grid pallas terminal proof.bits))
      layout.quotientStart reduction.exchange.messages.bridgeQuotient = 0
  · exact Or.inl hzero
  · obtain ⟨hread, -⟩ := Key.of_bitzReductionWithin hlayout h
    refine Or.inr fun prime hprime => ?_
    obtain ⟨hpasses, hlarge, hlt⟩ := hread.primes prime hprime
    exact ⟨hzero, prime_of_isPrime htest hlarge hlt hpasses, hlarge,
      dvd_residual_of_fingerprints hlayout h bit hleaves prime hprime⟩

/-- **The three primes, in the form of the reductions.** Under the hypotheses of
`residual_eq_zero_or_mem_primeSet`, and for a proof whose columns the bit sumcheck took,
*either* the hidden columns recompose the Pallas claim (`Recomposes`), which is the claim that
the bridge is for, *or* each of the three primes is in `primeSet` of the residual. -/
theorem recomposes_or_mem_primeSet (htest : BasesSuffice) {O : blake3.Tables}
    {key : Key} {attempts : ℕ} {pallas : Pallas.Claim} {terminal : BitSumcheck.Terminal}
    {proof : Proof} {circuit : Transcript} {layout : BitzLayout} {reduction : Bitz.Reduction}
    (hlayout : key.bitz? = some layout)
    (h : (key.bitzReductionWithin attempts pallas terminal proof circuit).runTables O
      = some (.ok reduction))
    (bit : ℕ → Bool)
    (hcolumns : ∀ column ∈ proof.bits.columns.toList, column.toNat < 2 ^ layout.columnBits)
    (hleaves : ∀ leaves ∈ fingerprints (· * ·) (Powers.new (· * ·)) layout
        (Inputs.of layout.grid pallas terminal proof.bits) reduction.exchange.messages,
      (leaves.toList.map (·.value bit)).prod = 1) :
    Recomposes layout bit pallas (proof.bits.columns.toList.map (·.toNat))
      ∨ ∀ prime ∈ reduction.exchange.messages.primes,
        prime ∈ primeSet (residual bit
          (pallasBridge layout (Inputs.of layout.grid pallas terminal proof.bits))
          layout.quotientStart reduction.exchange.messages.bridgeQuotient) :=
  (residual_eq_zero_or_mem_primeSet htest hlayout h bit hleaves).imp_left fun hzero =>
    recomposes_of_bridge layout layout.grid pallas terminal proof.bits bit _ hcolumns
      ((residual_eq_zero_iff bit _ _ _).mp hzero)

end PQZcash.Hinoki.Bitz.Bridge
