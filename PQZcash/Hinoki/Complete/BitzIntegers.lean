module

public import PQZcash.Hinoki.Complete.BitSumcheck
public import PQZcash.Hinoki.Soundness.ProductTree

@[expose] public section

/-!
# Completeness of the BitZ reduction: the integers

The BitZ reduction (`Key.bitzReduction`) reads masked integer folds of the witness's columns and
masked quotients of five congruences, and turns them into leaves of a product tree. This file
gives the integers that an honest prover sends, and proves that the products of the leaves are
then what the verifier takes them to be (`ProductTree.Products`), which is what the product tree
checks.

* `honestFolds`: each fold of the committed bits (`Bitz.Bridge.foldSum`), masked by its pad.
* `honestBridgeQuotient` and `honestQuotients`: the quotient of each congruence's sum of set bits
  by its modulus, masked by its pad.
* `products_of_key`: for a key with a layout, claims with no more weights than the layout has
  pads for (`ProductTree.Sized`), and what the reduction takes holding of the committed message
  (`Bitz.Join.BitSumcheckClaim`), the products of the leaves are what the verifier takes them to
  be, for any three primes of at most 64 bits.
* `fits_honest`: the honest folds fit the product tree (`Bitz.fits`), which the exchange tests.

The bounds that an honest prover needs (a congruence of at most `2 ^ 24` terms, so that its
quotient has 24 bits, and of no more leaves than two lanes hold) are not a new condition: the
layout of a key has them (`maxLeaves_of_bitz?`), because `Key.bitz?` returns a layout only if
`Layout::new` takes it, and `Layout::new` tests both (`pcs/bitz/mod.rs` lines 76 to 86).

The steps are the converses of the soundness lemmas of `PQZcash/Hinoki/Soundness/Bridge/`:
`setSum_pallasBridge_honest` of `recomposes_of_bridge`, `cast_setSum_fingerprint` of
`dvd_residual_of_fingerprint`, `termsValue_honest` of `terminal_eq_of_congruences`, and
`terminalHolds_of_holds` of `holds_of_terminalHolds`.

## What is not proved here

The product tree, the exchange and the claim that the stage leaves are not in this file.
-/

namespace PQZcash.Hinoki.Complete
open Finset PQZcash.Hinoki.Bitz PQZcash.Fields.Fp64

/-- **The leaves of a congruence multiply to 1 for the honest quotient.** For terms whose
coefficients are residues of a modulus of at most 64 bits, at most `2 ^ 24` of them, and a sum
of the set bits that is the target modulo the modulus: the quotient of the sum by the modulus,
masked by its pad, makes the congruence's product 1 (`Bitz.prod_congruence_eq_one_iff`). -/
theorem prod_congruence_honest (bit : ℕ → Bool) {terms : Array BitTerm}
    {target modulus pad : ℕ} (hmodulus : 0 < modulus) (hsmall : modulus ≤ 2 ^ 64)
    (hcoefficients : ∀ term ∈ terms, term.coefficient < modulus)
    (hsize : terms.size ≤ 2 ^ 24) (htarget : target < modulus)
    (hsum : ((Bridge.setSum bit terms.toList : ℕ) : ZMod modulus) = target) :
    ((congruence (· * ·) (Powers.new (· * ·)) terms target modulus pad
        (unmasked bit pad 24 (Bridge.setSum bit terms.toList / modulus))).toList.map
        (·.value bit)).prod = 1 := by
  set S := Bridge.setSum bit terms.toList with hS
  have hmod : S % modulus = target := by
    have := (ZMod.natCast_eq_natCast_iff' S target modulus).mp (by rw [hsum])
    rw [this, Nat.mod_eq_of_lt htarget]
  have hle : S ≤ terms.size * (modulus - 1) := by
    have := Bridge.setSum_le bit (bound := modulus - 1) (terms := terms.toList) fun term hterm => by
      have := hcoefficients term (Array.mem_toList_iff.mp hterm)
      omega
    rwa [Array.length_toList] at this
  have hq : S / modulus < 2 ^ 24 := by
    rw [Nat.div_lt_iff_lt_mul hmodulus]
    calc S ≤ terms.size * (modulus - 1) := hle
      _ < 2 ^ 24 * modulus := by
        rcases Nat.eq_zero_or_pos terms.size with h0 | hpos
        · rw [h0, Nat.zero_mul]; positivity
        · calc terms.size * (modulus - 1) < terms.size * modulus :=
                Nat.mul_lt_mul_of_pos_left (by omega) hpos
            _ ≤ 2 ^ 24 * modulus := Nat.mul_le_mul_right _ hsize
  have hcoef64 : ∀ term ∈ terms, term.coefficient < 2 ^ 64 := fun term h =>
    lt_of_lt_of_le (hcoefficients term h) hsmall
  have hsumc : (terms.toList.map (·.coefficient)).sum ≤ terms.size * 2 ^ 64 := by
    have hle := List.sum_le_length_nsmul (terms.toList.map (·.coefficient)) (2 ^ 64)
      fun c hc => by
        obtain ⟨term, hterm, rfl⟩ := List.mem_map.mp hc
        exact Nat.le_of_lt (hcoef64 term (Array.mem_toList_iff.mp hterm))
    rwa [List.length_map, Array.length_toList, smul_eq_mul] at hle
  have hbig : terms.size * 2 ^ 64 ≤ 2 ^ 24 * 2 ^ 64 := Nat.mul_le_mul_right _ hsize
  have hmul : modulus * 2 ^ 24 ≤ 2 ^ 64 * 2 ^ 24 := Nat.mul_le_mul_right _ hsmall
  refine (prod_congruence_eq_one_iff bit hcoef64 ?_ ?_ (ofBits_lt _ _)).mpr ?_
  · have : (2 : ℕ) ^ 24 * 2 ^ 64 + 2 ^ 64 * 2 ^ 24 < 2 ^ 128 - 1 := by norm_num
    omega
  · have : (2 : ℕ) ^ 64 + 2 * (2 ^ 64 * 2 ^ 24) < 2 ^ 128 - 1 := by norm_num
    omega
  · have hu : unmasked bit pad 24 (ofBits (fun i => (S / modulus).testBit i != bit (pad + i)) 24)
        = S / modulus := unmasked_unmasked bit pad hq
    rw [hu]
    show S = target + modulus * (S / modulus)
    rw [← hmod]
    exact (Nat.mod_add_div S modulus).symm

local notation "Fp" => CompElliptic.Fields.Pasta.PallasBaseField

/-- **The bridge's equation holds of the integers**, with the quotient of the sum of the set
bits by the Pallas modulus, when the hidden columns recompose the Pallas claim
(`Bitz.Bridge.Recomposes`). The converse of `Bitz.Bridge.recomposes_of_bridge`. -/
theorem setSum_pallasBridge_honest (layout : BitzLayout) (grid : Grid) (pallas : Pallas.Claim)
    (terminal : BitSumcheck.Terminal) (bits : BitSumcheckProof) (bit : ℕ → Bool)
    (hcolumns : ∀ column ∈ bits.columns.toList, column.toNat < 2 ^ layout.columnBits)
    (h : Bridge.Recomposes layout bit pallas (bits.columns.toList.map (·.toNat))) :
    Bridge.setSum bit (pallasBridge layout (Inputs.of grid pallas terminal bits)).terms.toList
      = (pallasBridge layout (Inputs.of grid pallas terminal bits)).target
        + pallasModulus * (Bridge.setSum bit
          (pallasBridge layout (Inputs.of grid pallas terminal bits)).terms.toList
            / pallasModulus) := by
  set x := Inputs.of grid pallas terminal bits
  have hcast := Bridge.cast_pallasBridge layout x bit (by
    intro masked hmasked
    obtain ⟨column, hcolumn, rfl⟩ := List.mem_map.mp hmasked
    exact hcolumns column hcolumn)
  have hlength : x.announcedColumns.length = 25 := by
    show (bits.columns.toList.map (·.toNat)).length = 25
    simp
  have hw : ∀ i, (x.pallasWeights.getD i 0 : Fp) = pallas.weights.getD i 0 := by
    intro i
    show (((pallas.weights.toList.map (·.val)).getD i 0 : ℕ) : Fp) = _
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      Array.getD_eq_getD_getElem?, Array.getElem?_toList]
    cases pallas.weights[i]? <;> simp
  have hweights : ∀ i ∈ range x.pallasWeights.length,
      (x.pallasWeights.getD i 0 : Fp) * Bridge.pallasPad layout bit i
        = pallas.weights.getD i 0 * Bridge.pallasPad layout bit i := fun i _ => by rw [hw]
  rw [hlength, Finset.sum_congr rfl hweights] at hcast
  have hsize : x.pallasWeights.length = pallas.weights.size := by
    show (pallas.weights.toList.map (·.val)).length = _
    simp
  have hannounced : (x.pallasTarget : Fp) = pallas.announced := by
    show ((pallas.announced.val : ℕ) : Fp) = _
    simp
  rw [hsize, hannounced] at hcast
  unfold Bridge.Recomposes at h
  have hx : x.announcedColumns = bits.columns.toList.map (·.toNat) := rfl
  rw [hx] at hcast
  rw [h] at hcast
  have heq : ((Bridge.setSum bit (pallasBridge layout x).terms.toList : ℕ) : Fp)
      = (((pallasBridge layout x).target : ℕ) : Fp) := by
    rw [← sub_eq_zero, hcast, Pallas.Claim.eval, sub_self]
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp heq
  have htl := Bridge.target_pallasBridge_lt layout x
  unfold pallasModulus at htl
  rw [Nat.mod_eq_of_lt htl] at hmod
  conv_lhs => rw [← Nat.mod_add_div (Bridge.setSum bit (pallasBridge layout x).terms.toList)
    pallasModulus]
  unfold pallasModulus
  rw [hmod]

/-- **A fingerprint holds modulo its prime** when the bridge's equation holds with the quotient
that the mask hides. The converse of `Bitz.Bridge.dvd_residual_of_fingerprint`. -/
theorem cast_setSum_fingerprint (bit : ℕ → Bool) (bridge : Equation)
    {pad announced prime : ℕ} (hprime : 0 < prime) (hannounced : announced < 2 ^ 24)
    (hbridge : Bridge.setSum bit bridge.terms.toList
      = bridge.target + pallasModulus * unmasked bit pad 24 announced) :
    ((Bridge.setSum bit (fingerprintTerms bridge pad announced prime).toList : ℕ) : ZMod prime)
      = (((bridge.target % prime + pallasModulus % prime * announced) % prime : ℕ)
          : ZMod prime) := by
  have hmask := Bridge.cast_setSum_maskTerms (R := ZMod prime) bit pad 24 announced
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
  rw [fingerprintTerms, Array.toList_append, Array.toList_map, Array.toList_map,
    Array.toList_range, Bridge.setSum_append, Nat.cast_add, Bridge.cast_setSum_map_mod, hmask,
    hbridge]
  have hhidden := Bridge.cast_unmasked (R := ZMod prime) bit pad hannounced
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, hhidden]
  ring

/-- A fingerprint has the bridge's terms and 24 more. -/
theorem size_fingerprintTerms (bridge : Equation) (pad announced prime : ℕ) :
    (fingerprintTerms bridge pad announced prime).size = bridge.terms.size + 24 := by
  simp [fingerprintTerms]

local notation "Fq2" => BitWeights.Coordinates

/-- **The fold that the honest prover announces**: the fold of the committed bits
(`Bitz.Bridge.foldSum`), masked by the fold's pad. -/
def honestFold (layout : BitzLayout) (x : Inputs) (bit : ℕ → Bool) (index : ℕ) : ℕ :=
  unmasked bit (layout.firstBit + 128 * index) layout.foldBits (Bridge.foldSum layout x bit index)

/-- The folds that the honest prover announces, one for each active column and coordinate. -/
def honestFolds (layout : BitzLayout) (x : Inputs) (bit : ℕ → Bool) : List ℕ :=
  (List.range layout.folds).map (honestFold layout x bit)

/-- An announced fold is the honest fold of its index. -/
theorem getD_honestFolds (layout : BitzLayout) (x : Inputs) (bit : ℕ → Bool) {i : ℕ}
    (hi : i < layout.folds) : (honestFolds layout x bit).getD i 0 = honestFold layout x bit i := by
  rw [honestFolds, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]

/-- A fold of the committed bits has the bits of a fold. -/
theorem foldSum_lt_foldBits (layout : BitzLayout) (x : Inputs) (bit : ℕ → Bool) (index : ℕ)
    (hexponents : ∀ row, Bridge.rowExponent layout x index row < 2 ^ 64) :
    Bridge.foldSum layout x bit index < 2 ^ layout.foldBits := by
  have hle : Bridge.foldSum layout x bit index ≤ layout.grid.rows * (2 ^ 64 - 1) := by
    rw [Bridge.foldSum]
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ 64 - 1) fun row _ => ?_).trans
      (by rw [Finset.card_range, smul_eq_mul])
    split
    · have := hexponents row
      omega
    · exact Nat.zero_le _
  have hpos : 0 < layout.grid.rows := by unfold Grid.rows; positivity
  calc Bridge.foldSum layout x bit index ≤ layout.grid.rows * (2 ^ 64 - 1) := hle
    _ < layout.grid.rows * 2 ^ 64 := Nat.mul_lt_mul_of_pos_left (by norm_num) hpos
    _ = 2 ^ layout.foldBits := by
      unfold Grid.rows BitzLayout.foldBits
      rw [← pow_add, Nat.add_comm]

/-- **The pad of an honest fold hides the fold of the committed bits.** -/
theorem unmasked_honestFold (layout : BitzLayout) (x : Inputs) (bit : ℕ → Bool) (index : ℕ)
    (hexponents : ∀ row, Bridge.rowExponent layout x index row < 2 ^ 64) :
    unmasked bit (layout.firstBit + 128 * index) layout.foldBits (honestFold layout x bit index)
      = Bridge.foldSum layout x bit index :=
  unmasked_unmasked bit _ (foldSum_lt_foldBits layout x bit index hexponents)

/-- **The terminal's equation holds of the honest folds**: when the terminal holds of the
committed message (`Bitz.Bridge.TerminalHolds`), the terms of its equation have the value of
its target. -/
theorem termsValue_honest (layout : BitzLayout) (pallas : Pallas.Claim)
    (terminal : BitSumcheck.Terminal) (bits : BitSumcheckProof) (bit : ℕ → Bool)
    (hcolumns : ∀ column ∈ bits.columns.toList, column.toNat < 2 ^ layout.columnBits)
    (hterminal : Bridge.TerminalHolds layout bit terminal (bits.columns.toList.map (·.toNat))) :
    Bridge.termsValue bit (fp64Equation layout (Inputs.of layout.grid pallas terminal bits)
        (honestFolds layout (Inputs.of layout.grid pallas terminal bits) bit)).terms
      = (fp64Equation layout (Inputs.of layout.grid pallas terminal bits)
        (honestFolds layout (Inputs.of layout.grid pallas terminal bits) bit)).target.toField := by
  set x := Inputs.of layout.grid pallas terminal bits with hx
  set folds := honestFolds layout x bit with hfoldsDef
  have hlen : folds.length = layout.activeColumns * 2 := by
    simp [folds, honestFolds, BitzLayout.folds]
  have hexp : ∀ index row, Bridge.rowExponent layout x index row < 2 ^ 64 :=
    Bridge.rowExponent_of_lt layout layout.grid pallas terminal bits
  have hfolds_lt : ∀ i < folds.length, folds.getD i 0 < 2 ^ layout.foldBits := by
    intro i hi
    rw [hlen] at hi
    rw [getD_honestFolds layout x bit (by rw [BitzLayout.folds]; exact hi)]
    exact ofBits_lt _ _
  -- the folds that the honest masks hide are the folds of the bits
  have hfoldSum : ∑ i ∈ range folds.length, (Bridge.foldWeight layout x i).toField
      * ((unmasked bit (layout.firstBit + 128 * i) layout.foldBits (folds.getD i 0) : ℕ) : _)
      = terminal.weight * Bridge.dataAt layout bit terminal.point := by
    rw [← Bridge.sum_folds_of layout pallas terminal bits bit, hlen]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [getD_honestFolds layout x bit (by
      rw [BitzLayout.folds]; exact Finset.mem_range.mp hi), unmasked_honestFold layout x bit i
      (hexp i)]
  have hrounds : ∑ j ∈ range x.roundWeights.length,
      (x.roundWeights.getD j { constant := 0, root := 0 }).toField * Bridge.roundPad layout bit j
      = ∑ j ∈ range terminal.roundWeights.length,
        terminal.roundWeights.getD j 0 * Bridge.roundPad layout bit j := by
    show ∑ j ∈ range (terminal.roundWeights.map BitWeights.Coordinates.ofField).length,
      ((terminal.roundWeights.map BitWeights.Coordinates.ofField).getD j
        { constant := 0, root := 0 }).toField * Bridge.roundPad layout bit j = _
    rw [List.length_map]
    exact Finset.sum_congr rfl fun j _ => by rw [Bridge.toField_getD_map_ofField]
  have hbridge : ∑ k ∈ range (x.bridgeWeights.zip x.announcedColumns).length,
      ((x.bridgeWeights.zip x.announcedColumns).getD k ({ constant := 0, root := 0 }, 0)).1.toField
        * (((unmasked bit (layout.columnStart + 64 * k) layout.columnBits
          ((x.bridgeWeights.zip x.announcedColumns).getD k ({ constant := 0, root := 0 }, 0)).2
            : ℕ) : _)
          - ((((x.bridgeWeights.zip x.announcedColumns).getD k
            ({ constant := 0, root := 0 }, 0)).2 : ℕ) : _))
      = ∑ k ∈ range (min terminal.bridgeWeights.length
          (bits.columns.toList.map (·.toNat)).length),
        terminal.bridgeWeights.getD k 0
          * (((Bridge.hiddenColumn layout bit (bits.columns.toList.map (·.toNat)) k : ℕ) : _)
            - (((bits.columns.toList.map (·.toNat)).getD k 0 : ℕ) : _)) := by
    show ∑ k ∈ range ((terminal.bridgeWeights.map BitWeights.Coordinates.ofField).zip
      (bits.columns.toList.map (·.toNat))).length,
      (((terminal.bridgeWeights.map BitWeights.Coordinates.ofField).zip
          (bits.columns.toList.map (·.toNat))).getD k ({ constant := 0, root := 0 }, 0)).1.toField
        * (((unmasked bit (layout.columnStart + 64 * k) layout.columnBits
          (((terminal.bridgeWeights.map BitWeights.Coordinates.ofField).zip
            (bits.columns.toList.map (·.toNat))).getD k ({ constant := 0, root := 0 }, 0)).2
            : ℕ) : _)
          - (((((terminal.bridgeWeights.map BitWeights.Coordinates.ofField).zip
            (bits.columns.toList.map (·.toNat))).getD k
            ({ constant := 0, root := 0 }, 0)).2 : ℕ) : _)) = _
    rw [List.length_zip, List.length_map]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Bridge.getD_zip _ _ (by
      rw [List.length_zip, List.length_map]
      exact Finset.mem_range.mp hk), Bridge.toField_getD_map_ofField, Bridge.hiddenColumn]
  have hterm : x.terminal.toField = terminal.value := BitWeights.Coordinates.toField_ofField _
  have hsent := Bridge.sum_mul_unmasked bit (fun i => (Bridge.foldWeight layout x i).toField)
    (fun i => layout.firstBit + 128 * i) (fun i => folds.getD i 0) layout.foldBits
    folds.length hfolds_lt
  have hall : ∀ p ∈ x.bridgeWeights.zip x.announcedColumns, p.2 < 2 ^ layout.columnBits := by
    intro p hp
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp (List.of_mem_zip hp).2
    rw [← hce]
    exact hcolumns c hc
  have hcorr := Bridge.sum_mul_unmasked_sub bit
    (fun k => ((x.bridgeWeights.zip x.announcedColumns).getD k
      ({ constant := 0, root := 0 }, 0)).1.toField)
    (fun k => layout.columnStart + 64 * k)
    (fun k => ((x.bridgeWeights.zip x.announcedColumns).getD k
      ({ constant := 0, root := 0 }, 0)).2) layout.columnBits
    (x.bridgeWeights.zip x.announcedColumns).length fun k hk => hall _ (Bridge.getD_mem hk _)
  rw [Bridge.termsValue_fp64Equation, Bridge.toField_target_fp64Equation]
  unfold Bridge.TerminalHolds at hterminal
  rw [hterm, hterminal, ← hfoldSum, ← hrounds, ← hbridge]
  linear_combination -hsent - hcorr

/-- Two elements of the fp64 extension that are equal have equal coordinates. -/
theorem coordinates_of_ofCoordinates_eq {a b c d : Fq} (h : ofCoordinates a b = ofCoordinates c d) :
    a = c ∧ b = d := by
  have h0 := congrArg (fun z : PQZcash.Fields.Fp64.Fq2 => z.coeff ⟨0, by decide⟩) h
  have h1 := congrArg (fun z : PQZcash.Fields.Fp64.Fq2 => z.coeff ⟨1, by decide⟩) h
  simp only [ofCoordinates, CompPoly.Extension.Ext.coeff_ofFn] at h0 h1
  exact ⟨by simpa using h0, by simpa using h1⟩

/-- **The quotient of the bridge that the honest prover announces**: the sum of the set bits
of the bridge by the Pallas modulus, masked by its pad. -/
def honestBridgeQuotient (layout : BitzLayout) (x : Inputs) (bit : ℕ → Bool) : ℕ :=
  unmasked bit layout.quotientStart 24
    (Bridge.setSum bit (pallasBridge layout x).terms.toList / pallasModulus)

/-- The quotient of the fingerprint at `prime` that the honest prover announces, for the
`index`-th prime: the sum of the set bits of the fingerprint by the prime, masked by its pad. -/
def fingerprintQuotient (layout : BitzLayout) (x : Inputs) (bit : ℕ → Bool) (prime index : ℕ) :
    ℕ :=
  unmasked bit (layout.quotientStart + 64 * (1 + index)) 24
    (Bridge.setSum bit (fingerprintTerms (pallasBridge layout x) layout.quotientStart
      (honestBridgeQuotient layout x bit) prime).toList / prime)

/-- **The five quotients that the honest prover announces**: one for each prime, and one for
each coordinate of the terminal's equation, each the sum of its set bits by its modulus,
masked. -/
def honestQuotients (layout : BitzLayout) (x : Inputs) (bit : ℕ → Bool) (primes : List ℕ) :
    List ℕ :=
  (primes.zipIdx.map fun (prime, index) => fingerprintQuotient layout x bit prime index)
    ++ [unmasked bit (layout.quotientStart + 64 * 4) 24
          (Bridge.setSum bit (fp64Equation layout x (honestFolds layout x bit)).terms.constant.toList
            / fp64Modulus),
        unmasked bit (layout.quotientStart + 64 * 5) 24
          (Bridge.setSum bit (fp64Equation layout x (honestFolds layout x bit)).terms.root.toList
            / fp64Modulus)]

/-- The quotient of a sum of at most `2 ^ 24` residues by their modulus is below `2 ^ 24`. -/
theorem div_lt_of_terms {bit : ℕ → Bool} {terms : List BitTerm} {modulus : ℕ}
    (hmodulus : 0 < modulus) (hcoefficients : ∀ term ∈ terms, term.coefficient < modulus)
    (hsize : terms.length ≤ 2 ^ 24) : Bridge.setSum bit terms / modulus < 2 ^ 24 := by
  have hle : Bridge.setSum bit terms ≤ terms.length * (modulus - 1) :=
    Bridge.setSum_le bit fun term hterm => by
      have := hcoefficients term hterm
      omega
  rw [Nat.div_lt_iff_lt_mul hmodulus]
  rcases Nat.eq_zero_or_pos terms.length with h0 | hpos
  · rw [h0, Nat.zero_mul] at hle
    have : 0 < 2 ^ 24 * modulus := by positivity
    omega
  · calc Bridge.setSum bit terms ≤ terms.length * (modulus - 1) := hle
      _ < terms.length * modulus := Nat.mul_lt_mul_of_pos_left (by omega) hpos
      _ ≤ 2 ^ 24 * modulus := Nat.mul_le_mul_right _ hsize

/-- The quotient of the `index`-th prime is that prime's fingerprint quotient. -/
theorem getD_honestQuotients_of_lt {layout : BitzLayout} {x : Inputs} {bit : ℕ → Bool}
    {primes : List ℕ} {prime index : ℕ} (h : primes[index]? = some prime) :
    (honestQuotients layout x bit primes).getD index 0
      = fingerprintQuotient layout x bit prime index := by
  have hlt : index < primes.length := (List.getElem?_eq_some_iff.mp h).1
  have hzip : (primes.zipIdx)[index]? = some (prime, index) := by
    rw [List.getElem?_zipIdx, h]
    simp
  rw [honestQuotients, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hlt),
    List.getElem?_map, hzip]
  rfl

/-- **The products of the leaves are what the verifier takes them to be, for the honest
integers** (`ProductTree.Products`): for the honest folds and quotients, any three primes of at
most 64 bits, a committed message whose hidden columns recompose the Pallas claim and whose
terminal holds, and congruences of at most `2 ^ 24` terms. -/
theorem products_honest (layout : BitzLayout) (pallas : Pallas.Claim)
    (terminal : BitSumcheck.Terminal) (bits : BitSumcheckProof) (bit : ℕ → Bool) (m : Messages)
    (hlog : layout.grid.logRows ≤ 25)
    (hcolumns : ∀ column ∈ bits.columns.toList, column.toNat < 2 ^ layout.columnBits)
    (hrecomposes : Bridge.Recomposes layout bit pallas (bits.columns.toList.map (·.toNat)))
    (hterminal : Bridge.TerminalHolds layout bit terminal (bits.columns.toList.map (·.toNat)))
    (hfolds : m.folds = honestFolds layout (Inputs.of layout.grid pallas terminal bits) bit)
    (hbridge : m.bridgeQuotient
      = honestBridgeQuotient layout (Inputs.of layout.grid pallas terminal bits) bit)
    (hquotients : m.quotients
      = honestQuotients layout (Inputs.of layout.grid pallas terminal bits) bit m.primes)
    (hprimes : m.primes.length = 3)
    (hprimeBound : ∀ prime ∈ m.primes, 0 < prime ∧ prime ≤ 2 ^ 64)
    (hbridgeSize : (pallasBridge layout (Inputs.of layout.grid pallas terminal bits)).terms.size
      + 24 ≤ 2 ^ 24)
    (hconstantSize : (fp64Equation layout (Inputs.of layout.grid pallas terminal bits)
      (honestFolds layout (Inputs.of layout.grid pallas terminal bits) bit)).terms.constant.size
        ≤ 2 ^ 24)
    (hrootSize : (fp64Equation layout (Inputs.of layout.grid pallas terminal bits)
      (honestFolds layout (Inputs.of layout.grid pallas terminal bits) bit)).terms.root.size
        ≤ 2 ^ 24) :
    ProductTree.Products (Powers.new (· * ·)) layout (Inputs.of layout.grid pallas terminal bits)
      m bit := by
  set x := Inputs.of layout.grid pallas terminal bits with hx
  have hexp : ∀ index row, Bridge.rowExponent layout x index row < 2 ^ 64 :=
    Bridge.rowExponent_of_lt layout layout.grid pallas terminal bits
  have hrows : layout.grid.rows ≤ 2 ^ 25 := by
    unfold Grid.rows
    exact Nat.pow_le_pow_right (by norm_num) hlog
  -- the bridge's equation, with the honest quotient
  set bridge := pallasBridge layout x with hbridgeDef
  have hbq : Bridge.setSum bit bridge.terms.toList / pallasModulus < 2 ^ 24 :=
    div_lt_of_terms (by unfold pallasModulus; exact Bridge.pallasModulus_pos)
      (fun term hterm => Bridge.coefficient_lt_of_mem_pallasBridge layout x
        (Array.mem_toList_iff.mp hterm)) (by rw [Array.length_toList]; omega)
  have hbridgeEq : Bridge.setSum bit bridge.terms.toList
      = bridge.target + pallasModulus * unmasked bit layout.quotientStart 24
        (honestBridgeQuotient layout x bit) := by
    rw [honestBridgeQuotient, unmasked_unmasked bit _ hbq]
    exact setSum_pallasBridge_honest layout layout.grid pallas terminal bits bit hcolumns
      hrecomposes
  -- the terminal's equation, coordinate by coordinate
  have hvalue := termsValue_honest layout pallas terminal bits bit hcolumns hterminal
  rw [Bridge.termsValue, BitWeights.Coordinates.toField] at hvalue
  obtain ⟨hcvalue, hrvalue⟩ := coordinates_of_ofCoordinates_eq hvalue
  obtain ⟨hcsmall, hrsmall⟩ := Bridge.small_fp64Equation layout x (honestFolds layout x bit)
  have hfp : 0 < fp64Modulus := by unfold fp64Modulus modulus; norm_num
  have hfp64 : fp64Modulus ≤ 2 ^ 64 := by unfold fp64Modulus modulus; norm_num
  refine ⟨fun index hindex => ?_, fun leaves hleaves => ?_⟩
  · -- the lane of a fold
    have hlen : m.folds.length = layout.folds := by simp [hfolds, honestFolds]
    rw [hlen] at hindex
    rw [hfolds, getD_honestFolds layout x bit hindex]
    have hprod := Bridge.prod_witnessLeaves layout x bit index (hexp index)
    have hbits : layout.foldBits < 128 := by unfold BitzLayout.foldBits; omega
    have hmasked : honestFold layout x bit index < 2 ^ layout.foldBits := ofBits_lt _ _
    have hlt128 : honestFold layout x bit index < 2 ^ 128 :=
      lt_of_lt_of_le hmasked (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Powers.power_eq hlt128]
    have := (fold_mul_prod_eq_iff bit hbits hmasked
      (Bridge.foldSum_lt layout x bit index hrows (hexp index))).mpr
      (unmasked_honestFold layout x bit index (hexp index)).symm
    rw [← this, ← hprod]
    rfl
  · rcases Array.mem_append.mp hleaves with hfinger | hfp64'
    · -- a fingerprint of the bridge
      simp only [fingerprints, List.mem_toArray, List.mem_map] at hfinger
      obtain ⟨⟨prime, index⟩, hmem, rfl⟩ := hfinger
      have hget := List.mem_zipIdx_iff_getElem?.mp hmem
      obtain ⟨hpos, hle⟩ := hprimeBound prime (List.mem_of_getElem? hget)
      dsimp only
      rw [hbridge, hquotients, getD_honestQuotients_of_lt hget, fingerprintQuotient]
      exact prod_congruence_honest bit hpos hle
        (fun _ hterm => Bitz.coefficient_lt_of_mem_fingerprintTerms hpos hterm)
        (by rw [size_fingerprintTerms]; exact hbridgeSize) (Nat.mod_lt _ hpos)
        (cast_setSum_fingerprint bit bridge hpos (ofBits_lt _ _) hbridgeEq)
    · -- the two congruences of the terminal
      have hget3 : m.quotients.getD 3 0 = unmasked bit (layout.quotientStart + 64 * 4) 24
          (Bridge.setSum bit (fp64Equation layout x (honestFolds layout x bit)).terms.constant.toList
            / fp64Modulus) := by
        rw [hquotients, honestQuotients, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp [hprimes])]
        simp [hprimes]
      have hget4 : m.quotients.getD 4 0 = unmasked bit (layout.quotientStart + 64 * 5) 24
          (Bridge.setSum bit (fp64Equation layout x (honestFolds layout x bit)).terms.root.toList
            / fp64Modulus) := by
        rw [hquotients, honestQuotients, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp [hprimes])]
        simp [hprimes]
      simp only [fp64Congruences, List.mem_toArray, List.mem_cons, List.not_mem_nil,
        or_false] at hfp64'
      rw [hfolds] at hfp64'
      rcases hfp64' with rfl | rfl
      · rw [hget3]
        refine prod_congruence_honest bit hfp hfp64 hcsmall hconstantSize
          (ZMod.val_lt _) ?_
        exact hcvalue.trans (ZMod.natCast_zmod_val _).symm
      · rw [hget4]
        refine prod_congruence_honest bit hfp hfp64 hrsmall hrootSize
          (ZMod.val_lt _) ?_
        exact hrvalue.trans (ZMod.natCast_zmod_val _).symm

/-- The terminal of the bit sumcheck holds as the bridge states it, when it holds as the bit
sumcheck states it. The converse of `Bitz.Join.holds_of_terminalHolds`. -/
theorem terminalHolds_of_holds {layout : BitzLayout} {bit : ℕ → Bool}
    {t : BitSumcheck.Terminal} {columns : List UInt64} (h : t.Holds layout bit columns)
    (hpoint : t.point.length = layout.grid.logBits)
    (hactive : layout.activeColumns ≤ layout.grid.columns)
    (hrounds : t.roundWeights.length ≤ 2 * layout.grid.logBits) :
    Bridge.TerminalHolds layout bit t (columns.map (·.toNat)) := by
  unfold BitSumcheck.Terminal.Holds at h
  rw [Join.dot_roundPads layout bit _ hrounds, Join.differences_eq, Join.dot_map_range] at h
  rw [Bridge.TerminalHolds, Bridge.dataAt_eq_eval layout bit t.point hpoint hactive]
  rw [List.length_map]
  exact h

/-- `CoordinateTerms.append` adds at most `width` terms to each coordinate. -/
theorem size_append_le (t : CoordinateTerms) (bit width : ℕ) (weight : Fq2) (complemented : ℕ) :
    (t.append bit width weight complemented).constant.size ≤ t.constant.size + width
      ∧ (t.append bit width weight complemented).root.size ≤ t.root.size + width := by
  rw [ProductTree.append_eq]
  have h := ProductTree.foldl_invariant
    (fun i (st : ProductTree.AppendState) =>
      st.constant.size ≤ t.constant.size + i ∧ st.root.size ≤ t.root.size + i)
    (ProductTree.appendStep bit complemented) (List.range' 0 width)
    { constant := t.constant, root := t.root, current := weight }
    ⟨le_refl _, le_refl _⟩ (fun i _ st offset _ hst => by
      unfold ProductTree.appendStep
      dsimp only
      constructor <;> split_ifs <;> (try simp only [Array.size_push]) <;> omega)
  rw [List.length_range'] at h
  exact h

/-- The terminal's equation has at most a term for each bit of the folds, of the rounds' pads
and of the columns' pads, in each coordinate. -/
theorem size_fp64Equation_le (layout : BitzLayout) (x : Inputs) (folds : List ℕ) :
    (fp64Equation layout x folds).terms.constant.size
        ≤ folds.length * layout.foldBits + x.roundWeights.length * 128
          + (x.bridgeWeights.zip x.announcedColumns).length * layout.columnBits
      ∧ (fp64Equation layout x folds).terms.root.size
        ≤ folds.length * layout.foldBits + x.roundWeights.length * 128
          + (x.bridgeWeights.zip x.announcedColumns).length * layout.columnBits := by
  rw [ProductTree.terms_fp64Equation]
  have h1 := ProductTree.foldl_invariant
    (fun i (st : ProductTree.FoldState) =>
      st.terms.constant.size ≤ i * layout.foldBits ∧ st.terms.root.size ≤ i * layout.foldBits)
    (ProductTree.foldStep layout x) folds
    { target := x.terminal, terms := { constant := #[], root := #[] }, index := 0 }
    ⟨by simp, by simp⟩ (fun i _ st masked _ hst => by
      unfold ProductTree.foldStep
      dsimp only
      refine ⟨le_trans (size_append_le _ _ _ _ _).1 ?_, le_trans (size_append_le _ _ _ _ _).2 ?_⟩
        <;> rw [Nat.succ_mul] <;> omega)
  have h2 := ProductTree.foldl_invariant
    (fun i (st : CoordinateTerms × ℕ) =>
      st.1.constant.size ≤ folds.length * layout.foldBits + i * 128
        ∧ st.1.root.size ≤ folds.length * layout.foldBits + i * 128)
    (ProductTree.roundStep layout) x.roundWeights
    ((folds.foldl (ProductTree.foldStep layout x)
      { target := x.terminal, terms := { constant := #[], root := #[] }, index := 0 }).terms, 0)
    ⟨by simpa using h1.1, by simpa using h1.2⟩
    (fun i _ st weight _ hst => by
      unfold ProductTree.roundStep
      dsimp only
      refine ⟨le_trans (size_append_le _ _ _ _ _).1
          ((Nat.add_le_add_right (size_append_le _ _ _ _ _).1 64).trans ?_),
        le_trans (size_append_le _ _ _ _ _).2
          ((Nat.add_le_add_right (size_append_le _ _ _ _ _).2 64).trans ?_)⟩
        <;> rw [Nat.succ_mul] <;> omega)
  have h3 := ProductTree.foldl_invariant
    (fun i (st : CoordinateTerms × ℕ) =>
      st.1.constant.size ≤ folds.length * layout.foldBits + x.roundWeights.length * 128
          + i * layout.columnBits
        ∧ st.1.root.size ≤ folds.length * layout.foldBits + x.roundWeights.length * 128
          + i * layout.columnBits)
    (Bridge.bridgeStep layout) (x.bridgeWeights.zip x.announcedColumns)
    ((x.roundWeights.foldl (ProductTree.roundStep layout)
      ((folds.foldl (ProductTree.foldStep layout x)
        { target := x.terminal, terms := { constant := #[], root := #[] },
          index := 0 }).terms, 0)).1, 0)
    ⟨by simpa using h2.1, by simpa using h2.2⟩
    (fun i _ st pair _ hst => by
      unfold Bridge.bridgeStep
      dsimp only
      refine ⟨le_trans (size_append_le _ _ _ _ _).1 ?_, le_trans (size_append_le _ _ _ _ _).2 ?_⟩
        <;> rw [Nat.succ_mul] <;> omega)
  exact h3

/-- The bridge has at most a term for each bit of the columns' pads and of the Pallas pads. -/
theorem size_pallasBridge_le (layout : BitzLayout) (x : Inputs) :
    (pallasBridge layout x).terms.size
      ≤ x.announcedColumns.length * layout.columnBits + x.pallasWeights.length * 256 := by
  rw [ProductTree.terms_pallasBridge]
  have h1 := ProductTree.foldl_invariant
    (fun i (st : ProductTree.BridgeColumnState) => st.terms.size ≤ i * layout.columnBits)
    (ProductTree.bridgeColumnStep layout) x.announcedColumns
    { terms := #[], target := x.pallasTarget % pallasModulus, weight := 1, index := 0 } (by simp)
    (fun i _ st masked _ hst => by
      unfold ProductTree.bridgeColumnStep
      dsimp only
      have hinner := ProductTree.foldl_invariant
        (fun j (inner : Array BitTerm × ℕ) => inner.1.size ≤ st.terms.size + j)
        (Bridge.columnStep (layout.columnStart + 64 * st.index) masked)
        (List.range' 0 layout.columnBits) (st.terms, st.weight) (by simp)
        (fun j _ inner k _ h => by
          unfold Bridge.columnStep
          dsimp only
          rw [Array.size_push]
          omega)
      rw [List.length_range'] at hinner
      have hm : (i + 1) * layout.columnBits = i * layout.columnBits + layout.columnBits :=
        Nat.succ_mul _ _
      omega)
  have h2 := ProductTree.foldl_invariant
    (fun i (st : Array BitTerm × ℕ) =>
      st.1.size ≤ x.announcedColumns.length * layout.columnBits + i * 256)
    (ProductTree.bridgePadStep layout) x.pallasWeights
    ((x.announcedColumns.foldl (ProductTree.bridgeColumnStep layout)
      { terms := #[], target := x.pallasTarget % pallasModulus, weight := 1,
        index := 0 }).terms, 0) (by simpa using h1)
    (fun i _ st w _ hst => by
      unfold ProductTree.bridgePadStep
      dsimp only
      split
      · have hinner := ProductTree.foldl_invariant
          (fun j (inner : Array BitTerm × ℕ) => inner.1.size ≤ st.1.size + j)
          (Bridge.padStep (layout.pallasStart + 256 * st.2))
          (List.range' 0 256) (st.1, (pallasModulus - w % pallasModulus) % pallasModulus)
          (by simp) (fun j _ inner k _ h => by
            unfold Bridge.padStep
            dsimp only
            rw [Array.size_push]
            omega)
        rw [List.length_range'] at hinner
        have hm : (i + 1) * 256 = i * 256 + 256 := Nat.succ_mul _ _
        omega
      · have hm : (i + 1) * 256 = i * 256 + 256 := Nat.succ_mul _ _
        refine hst.trans ?_
        rw [hm]
        omega)
  exact h2

/-- **The bound on the leaves of a congruence**, from the numbers of a layout (`Layout::new`,
`pcs/bitz/mod.rs` lines 76 to 86): the terms of the bridge and of the terminal's equation, and
the 25 leaves of a quotient. -/
def maxLeaves (layout : BitzLayout) : ℕ :=
  max (25 * layout.columnBits + layout.pallas.words * 256 + 24)
    (layout.folds * layout.foldBits + layout.grid.logBits * 2 * 128 + 25 * layout.columnBits)
    + 24 + 1

/-- **The layout of a key bounds the leaves**: `Key.bitz?` returns a layout only if the bound
is at most twice the rows and below `2 ^ 24` (`BitzLayout.new?`, the last test of
`Layout::new`). So an honest prover's congruences fit, and its quotients have 24 bits. -/
theorem maxLeaves_of_bitz? {key : Key} {layout : BitzLayout} (h : key.bitz? = some layout) :
    maxLeaves layout ≤ 2 * layout.grid.rows ∧ maxLeaves layout < 2 ^ 24 := by
  have hkey := Bridge.keyLayout_of_bitz? h
  unfold Key.bitz? at h
  dsimp only at h
  split at h
  · obtain ⟨hbind, -⟩ := Option.filter_eq_some_iff.mp h
    obtain ⟨grid, -, hnew⟩ := Option.bind_eq_some_iff.mp hbind
    unfold BitzLayout.new? at hnew
    obtain ⟨-, hfilter⟩ := Option.filter_eq_some_iff.mp hnew
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfilter
    rw [maxLeaves, hkey.columnBits_eq, hkey.pallas_eq]
    exact ⟨hfilter.1.2, hfilter.2⟩
  · exact absurd h (by simp)

/-- The congruences of an honest prover are within the bound of the layout, for claims with no
more weights than the layout has pads for (`ProductTree.Sized`). -/
theorem sizes_honest {key : Key} {layout : BitzLayout} (hlayout : key.bitz? = some layout)
    (pallas : Pallas.Claim) (terminal : BitSumcheck.Terminal) (bits : BitSumcheckProof)
    (bit : ℕ → Bool) (hsized : ProductTree.Sized layout pallas terminal) :
    (pallasBridge layout (Inputs.of layout.grid pallas terminal bits)).terms.size + 49
        ≤ 2 * layout.grid.rows
      ∧ (pallasBridge layout (Inputs.of layout.grid pallas terminal bits)).terms.size + 24
        ≤ 2 ^ 24
      ∧ (fp64Equation layout (Inputs.of layout.grid pallas terminal bits)
          (honestFolds layout (Inputs.of layout.grid pallas terminal bits) bit)).terms.constant.size
          + 25 ≤ 2 * layout.grid.rows
      ∧ (fp64Equation layout (Inputs.of layout.grid pallas terminal bits)
          (honestFolds layout (Inputs.of layout.grid pallas terminal bits) bit)).terms.root.size
          + 25 ≤ 2 * layout.grid.rows
      ∧ (fp64Equation layout (Inputs.of layout.grid pallas terminal bits)
          (honestFolds layout (Inputs.of layout.grid pallas terminal bits) bit)).terms.constant.size
          ≤ 2 ^ 24
      ∧ (fp64Equation layout (Inputs.of layout.grid pallas terminal bits)
          (honestFolds layout (Inputs.of layout.grid pallas terminal bits) bit)).terms.root.size
          ≤ 2 ^ 24 := by
  obtain ⟨hrows, hlimit⟩ := maxLeaves_of_bitz? hlayout
  have hbridge := size_pallasBridge_le layout (Inputs.of layout.grid pallas terminal bits)
  have hcols : (Inputs.of layout.grid pallas terminal bits).announcedColumns.length = 25 := by
    show (bits.columns.toList.map (·.toNat)).length = 25
    simp
  have hweights : (Inputs.of layout.grid pallas terminal bits).pallasWeights.length
      = pallas.weights.size := by
    show (pallas.weights.toList.map (·.val)).length = _
    simp
  rw [hcols, hweights] at hbridge
  have hw := hsized.weights
  have hrw := hsized.rounds
  obtain ⟨hc, hr⟩ := size_fp64Equation_le layout (Inputs.of layout.grid pallas terminal bits)
    (honestFolds layout (Inputs.of layout.grid pallas terminal bits) bit)
  have hfl : (honestFolds layout (Inputs.of layout.grid pallas terminal bits) bit).length
      = layout.folds := by simp [honestFolds]
  have hrl : (Inputs.of layout.grid pallas terminal bits).roundWeights.length
      = terminal.roundWeights.length := by
    show (terminal.roundWeights.map BitWeights.Coordinates.ofField).length = _
    simp
  have hzl : ((Inputs.of layout.grid pallas terminal bits).bridgeWeights.zip
      (Inputs.of layout.grid pallas terminal bits).announcedColumns).length ≤ 25 := by
    rw [List.length_zip, hcols]
    exact Nat.min_le_right _ _
  rw [hfl, hrl] at hc hr
  have hzc := Nat.mul_le_mul_right layout.columnBits hzl
  have hrc := Nat.mul_le_mul_right 128 hrw
  have hwc := Nat.mul_le_mul_right 256 hw
  unfold maxLeaves at hrows hlimit
  have hm1 := le_max_left (25 * layout.columnBits + layout.pallas.words * 256 + 24)
    (layout.folds * layout.foldBits + layout.grid.logBits * 2 * 128 + 25 * layout.columnBits)
  have hm2 := le_max_right (25 * layout.columnBits + layout.pallas.words * 256 + 24)
    (layout.folds * layout.foldBits + layout.grid.logBits * 2 * 128 + 25 * layout.columnBits)
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- **The honest folds fit the product tree** (`Bitz.fits`). -/
theorem fits_honest {key : Key} {layout : BitzLayout} (hlayout : key.bitz? = some layout)
    (pallas : Pallas.Claim) (terminal : BitSumcheck.Terminal) (bits : BitSumcheckProof)
    (bit : ℕ → Bool) (hsized : ProductTree.Sized layout pallas terminal) :
    fits layout (Inputs.of layout.grid pallas terminal bits)
      (honestFolds layout (Inputs.of layout.grid pallas terminal bits) bit) = true := by
  obtain ⟨h1, -, h3, h4, -, -⟩ := sizes_honest hlayout pallas terminal bits bit hsized
  simp only [fits, leafCounts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨by omega, by omega, by omega, h3, h4⟩

/-- **The products of the leaves, for the honest integers and a key with a layout.** If what
the BitZ reduction takes holds of the committed message (`Bitz.Join.BitSumcheckClaim`), the
products of the leaves are what the verifier takes them to be, for the honest folds and
quotients and any three primes of at most 64 bits. -/
theorem products_of_key {key : Key} {layout : BitzLayout} (hlayout : key.bitz? = some layout)
    (pallas : Pallas.Claim) (terminal : BitSumcheck.Terminal) (bits : BitSumcheckProof)
    (bit : ℕ → Bool) (m : Messages) (hsized : ProductTree.Sized layout pallas terminal)
    (hpoint : terminal.point.length = layout.grid.logBits)
    (hcolumns : ∀ column ∈ bits.columns.toList, column.toNat < 2 ^ layout.columnBits)
    (hclaim : Join.BitSumcheckClaim layout pallas terminal bits.columns.toList bit)
    (hfolds : m.folds = honestFolds layout (Inputs.of layout.grid pallas terminal bits) bit)
    (hbridge : m.bridgeQuotient
      = honestBridgeQuotient layout (Inputs.of layout.grid pallas terminal bits) bit)
    (hquotients : m.quotients
      = honestQuotients layout (Inputs.of layout.grid pallas terminal bits) bit m.primes)
    (hprimes : m.primes.length = 3)
    (hprimeBound : ∀ prime ∈ m.primes, 0 < prime ∧ prime ≤ 2 ^ 64) :
    ProductTree.Products (Powers.new (· * ·)) layout (Inputs.of layout.grid pallas terminal bits)
      m bit := by
  have hkey := Bridge.keyLayout_of_bitz? hlayout
  obtain ⟨-, h2, -, -, h5, h6⟩ := sizes_honest hlayout pallas terminal bits bit hsized
  have hrounds : terminal.roundWeights.length ≤ 2 * layout.grid.logBits := by
    have := hsized.rounds
    omega
  exact products_honest layout pallas terminal bits bit m hkey.logRows_le hcolumns
    hclaim.recomposes
    (terminalHolds_of_holds hclaim.terminal hpoint hkey.activeColumns_le hrounds)
    hfolds hbridge hquotients hprimes hprimeBound h2 h5 h6

end PQZcash.Hinoki.Complete
