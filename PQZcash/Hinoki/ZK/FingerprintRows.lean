module

public import Mathlib.Data.ZMod.Basic
public import PQZcash.Hinoki.ZK.RootRows

@[expose] public section

/-!
# The fingerprint congruences of row 16, from the Pallas congruence of row 15

`RecoveryBase` leaves the three congruences of the prime fingerprints as a free field of `Rows`,
and `Rows.Incoming` assumes that they hold before row 16 of `notes/schedule.md`. This file
defines them from the Pallas congruence as `fingerprint_bridge` does (`pcs/bitz/mod.rs:351-406`),
and proves that they hold. The source is `zakura-core/common` at `aebabca8`.

## Objects

* `primeOf c` is the modulus of a sampled 64-bit word `c`: the word with its top and its low bit
  set (`pcs/bitz/prime_fingerprints.rs:20`).
* `Cong.fingerprint c ℓ s m` is the congruence modulo `ℓ` of the congruence `c` with the masked
  quotient `m`, whose pad bits are at `s + j`: the terms of `c` with their weights reduced modulo
  `ℓ`, the pad bit `j` with the weight `p * 2 ^ j mod ℓ` if bit `j` of `m` is set and its
  negative modulo `ℓ` otherwise, where `p` is the modulus of `c`, and the target
  `(target mod ℓ + (p mod ℓ) * m) mod ℓ` (`pcs/bitz/mod.rs:379-394`).
* `pallasRecord evs` is the last record of a log when it is that of row 15, and
  `fingerprintOf c s evs i` the congruence of prime `i` of that record.
* `Rows.FingerprintDerived H s` says that the fingerprint congruences of `H` are those of its Pallas
  congruence.
* `QuotientLayout P H s` says that the witness words keep the pad bits of the Pallas quotient at
  `s + j`, and that the draw of row 15 leaves the bits of the Pallas terms.

## Results

* `Cong.fingerprint_holds`: if `c` holds and its quotient fits `w` bits, the fingerprint of `c`
  for the masked quotient holds, for every positive `ℓ`. This is integer arithmetic.
* `Cong.fingerprint_weight`, `Cong.fingerprint_length`: each weight is below `ℓ`, and there are
  `w` more terms than in `c`.
* `Rows.fingerprint_before`: on a reachable state before row 16, the three fingerprint
  congruences hold. Conditional on `Rows.FingerprintDerived`, the public bounds `Rows.Shape` and
  `QuotientLayout`. No hypothesis is about a reachable state: that the Pallas congruence held is
  read from the fact that row 15 was completed.

## What is not modelled

The Rust keeps a sampled word only if it is prime and differs from the earlier ones
(`prime_fingerprints.rs:21`). The law of the three words is a parameter of the schedule, and no
proof here uses that `ℓ` is prime. That `Cong.fingerprint` is what the Rust builds is the reading
of the cited lines, and no theorem compares the model with the Rust.
-/

namespace PQZcash.Hinoki.ZK.Checks

/-! ## Sums of bits in a ring -/

/-- A weighted sum of bits in a semiring: each set bit adds its weight. -/
theorem cast_termSum {R : Type*} [Semiring R] (b : ℕ → Bool) (terms : List (ℕ × ℕ)) :
    ((termSum b terms : ℕ) : R) = (terms.map fun t => if b t.1 then (t.2 : R) else 0).sum := by
  induction terms with
  | nil => simp [termSum]
  | cons t ts ih =>
    simp only [termSum, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
    rw [ih]
    split <;> simp

/-- Reducing the weights modulo `ℓ` keeps the sum modulo `ℓ`. -/
theorem cast_termSum_residues (ℓ : ℕ) (b : ℕ → Bool) (terms : List (ℕ × ℕ)) :
    ((termSum b (terms.map fun t => (t.1, t.2 % ℓ)) : ℕ) : ZMod ℓ) =
      ((termSum b terms : ℕ) : ZMod ℓ) := by
  rw [cast_termSum, cast_termSum, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp]
  split
  · exact ZMod.natCast_mod _ _
  · rfl

/-! ## The modulus of a sampled word -/

/-- The modulus of a sampled 64-bit word: the word with its top and its low bit set
(`pcs/bitz/prime_fingerprints.rs:20`). For a word that has these two bits it is the word. -/
def primeOf (c : BitVec 64) : ℕ :=
  c.toNat ||| (2 ^ 63 + 1)

/-- The modulus of a sampled word is above `2 ^ 63`. -/
theorem lt_primeOf (c : BitVec 64) : 2 ^ 63 < primeOf c :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) Nat.right_le_or

/-- The modulus of a sampled word is positive. -/
theorem primeOf_pos (c : BitVec 64) : 0 < primeOf c :=
  (Nat.zero_le _).trans_lt (lt_primeOf c)

/-! ## The fingerprint of a congruence -/

namespace Cong

/-- The weight of pad bit `j` of the quotient in the congruence modulo `ℓ`, for the modulus `p`
of the lifted congruence: `p * 2 ^ j mod ℓ` if bit `j` of the masked quotient is set (`a`), and
its negative modulo `ℓ` otherwise (`pcs/bitz/mod.rs:386-394`). -/
def quotientWeight (p ℓ : ℕ) (a : Bool) (j : ℕ) : ℕ :=
  if a then p % ℓ * 2 ^ j % ℓ else (ℓ - p % ℓ * 2 ^ j % ℓ) % ℓ

/-- The terms of the pad bits of the quotient in the congruence modulo `ℓ`. -/
def quotientTerms (p ℓ s : ℕ) {w : ℕ} (m : BitVec w) : List (ℕ × ℕ) :=
  List.ofFn fun j : Fin w => (s + j, quotientWeight p ℓ (m.getLsbD j) j)

/-- The congruence modulo `ℓ` of the congruence `c` with the masked quotient `m`, whose pad bits
are at `s + j` (`pcs/bitz/mod.rs:379-394`). -/
def fingerprint (c : Cong) (ℓ s : ℕ) {w : ℕ} (m : BitVec w) : Cong where
  terms := (c.terms.map fun t => (t.1, t.2 % ℓ)) ++ quotientTerms c.modulus ℓ s m
  modulus := ℓ
  target := (c.target % ℓ + c.modulus % ℓ * m.toNat) % ℓ

/-- The weight of a pad bit is below `ℓ`. -/
theorem quotientWeight_lt (p : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) (a : Bool) (j : ℕ) :
    quotientWeight p ℓ a j < ℓ := by
  unfold quotientWeight
  split <;> exact Nat.mod_lt _ hℓ

/-- **Each weight of a fingerprint is below its modulus**, for a positive modulus. -/
theorem fingerprint_weight (c : Cong) {ℓ : ℕ} (hℓ : 0 < ℓ) (s : ℕ) {w : ℕ} (m : BitVec w) :
    ∀ t ∈ (c.fingerprint ℓ s m).terms, t.2 < ℓ := by
  intro t ht
  simp only [fingerprint, quotientTerms, List.mem_append, List.mem_map, List.mem_ofFn] at ht
  rcases ht with ⟨t', -, rfl⟩ | ⟨j, rfl⟩
  · exact Nat.mod_lt _ hℓ
  · exact quotientWeight_lt _ hℓ _ _

/-- A fingerprint has the terms of its congruence and one term for each bit of the quotient. -/
theorem fingerprint_length (c : Cong) (ℓ s : ℕ) {w : ℕ} (m : BitVec w) :
    (c.fingerprint ℓ s m).terms.length = c.terms.length + w := by
  simp [fingerprint, quotientTerms]

/-- The addresses of a fingerprint are those of its congruence and the pad bits of the
quotient. -/
theorem fingerprint_address (c : Cong) (ℓ s : ℕ) {w : ℕ} (m : BitVec w) {B : ℕ}
    (h : ∀ t ∈ c.terms, t.1 < B) (hs : s + w ≤ B) :
    ∀ t ∈ (c.fingerprint ℓ s m).terms, t.1 < B := by
  intro t ht
  simp only [fingerprint, quotientTerms, List.mem_append, List.mem_map, List.mem_ofFn] at ht
  rcases ht with ⟨t', ht', rfl⟩ | ⟨j, rfl⟩
  · exact h t' ht'
  · have := j.isLt
    change s + j < B
    omega

/-- The weight of a pad bit in `ZMod ℓ`: minus `p` times the public coefficient of the bit. -/
theorem cast_quotientWeight (p : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) {w : ℕ} (m : BitVec w) (j : Fin w) :
    ((quotientWeight p ℓ (m.getLsbD j) j : ℕ) : ZMod ℓ) =
      -((p : ZMod ℓ) * Xor.coeff (ZMod ℓ) m j) := by
  have hr : ((p % ℓ * 2 ^ (j : ℕ) % ℓ : ℕ) : ZMod ℓ) = (p : ZMod ℓ) * 2 ^ (j : ℕ) := by
    rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]
  unfold quotientWeight Xor.coeff Xor.bit
  cases m.getLsbD j
  · have hle : p % ℓ * 2 ^ (j : ℕ) % ℓ ≤ ℓ := (Nat.mod_lt _ hℓ).le
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ZMod.natCast_mod, Nat.cast_sub hle, ZMod.natCast_self, hr]
    simp
  · simp only [↓reduceIte]
    rw [hr]
    simp
    ring

/-- The pad bits of the quotient in `ZMod ℓ`, when the bits at `s + j` are those of `pad`. -/
theorem cast_termSum_quotientTerms (p : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) (b : ℕ → Bool) (s : ℕ) {w : ℕ}
    (m pad : BitVec w) (hb : ∀ j : Fin w, b (s + j) = pad.getLsbD j) :
    ((termSum b (quotientTerms p ℓ s m) : ℕ) : ZMod ℓ) =
      -((p : ZMod ℓ) * ∑ j : Fin w, Xor.coeff (ZMod ℓ) m j * Xor.bit (ZMod ℓ) pad j) := by
  rw [cast_termSum, quotientTerms, List.map_ofFn, List.sum_ofFn, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp, hb j, Xor.bit]
  cases pad.getLsbD j
  · simp
  · simp only [↓reduceIte]
    rw [cast_quotientWeight p hℓ m j]
    simp

/-- **The fingerprint of a congruence that holds, holds.** Let `c` hold on the bits `b₀` (`h`)
with a quotient that fits `w` bits (`hfit`), and let the row send that quotient under `pad`. On
bits `b` that agree with `b₀` at the terms of `c` (`hterms`) and hold `pad` at `s + j` (`hb`),
the congruence modulo every positive `ℓ` holds.

The proof reduces `sum = target + p * quotient` modulo `ℓ` and writes the quotient as its masked
word plus the signed pad bits (`Xor.cast_clear_eq`). -/
theorem fingerprint_holds (c : Cong) (b b₀ : ℕ → Bool) {ℓ : ℕ} (hℓ : 0 < ℓ) (s : ℕ) {w : ℕ}
    (pad : BitVec w) (h : c.Holds b₀) (hfit : c.quotient b₀ < 2 ^ w)
    (hterms : ∀ t ∈ c.terms, b t.1 = b₀ t.1) (hb : ∀ j : Fin w, b (s + j) = pad.getLsbD j) :
    (c.fingerprint ℓ s (BitVec.ofNat w (c.quotient b₀) ^^^ pad)).Holds b := by
  have hsum : ((termSum b c.terms : ℕ) : ZMod ℓ) =
      (c.target : ZMod ℓ) + (c.modulus : ZMod ℓ) * (c.quotient b₀ : ZMod ℓ) := by
    rw [termSum_congr hterms, sum_eq h]
    push_cast
    rfl
  have hclear := Xor.cast_clear_eq (ZMod ℓ) hfit pad
  have key : ((termSum b (c.fingerprint ℓ s (BitVec.ofNat w (c.quotient b₀) ^^^ pad)).terms : ℕ) :
      ZMod ℓ) = ((c.target % ℓ + c.modulus % ℓ *
        (BitVec.ofNat w (c.quotient b₀) ^^^ pad).toNat : ℕ) : ZMod ℓ) := by
    rw [fingerprint, termSum_append, Nat.cast_add, cast_termSum_residues,
      cast_termSum_quotientTerms c.modulus hℓ b s _ pad hb, hsum, hclear]
    push_cast
    rw [ZMod.natCast_mod, ZMod.natCast_mod]
    ring
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp key

end Cong

end PQZcash.Hinoki.ZK.Checks

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Oracle PQZcash.Fields Schedule Checks

/-! ## The rows of the schedule before row 11 -/

/-- Rows 1 to 10 of `notes/schedule.md`: the masked Pallas reduction. -/
def PallasRow : Label → Prop
  | .headerWork | .pallasLinear | .pallasRound _ | .terminalFactor _ _ | .productOperands _ _
  | .projection | .batchMix | .batchRound _ | .batchTerminal | .pallasFinal => True
  | _ => False

/-- The steps of the gate groups are rows of the Pallas reduction. -/
theorem pallasRow_terminalSteps (g : ℕ) (ds : List ℕ) :
    ∀ l ∈ terminalSteps g ds, PallasRow l := by
  induction ds generalizing g with
  | nil => simp [terminalSteps]
  | cons d ds ih =>
    intro l hl
    simp only [terminalSteps, groupSteps, List.mem_append, List.mem_cons, List.mem_flatMap,
      List.mem_range, List.not_mem_nil, or_false] at hl
    rcases hl with (rfl | ⟨j, -, rfl | rfl⟩) | hl
    · trivial
    · trivial
    · trivial
    · exact ih _ l hl

/-- The steps of the masked Pallas reduction are rows 1 to 10. -/
theorem pallasRow_pallasSteps (p : Profile) : ∀ l ∈ pallasSteps p, PallasRow l := by
  intro l hl
  simp only [pallasSteps, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hl
  rcases hl with (((((rfl | rfl) | ⟨t, -, rfl⟩) | hl) | rfl) | hl) | rfl
  · trivial
  · trivial
  · trivial
  · exact pallasRow_terminalSteps _ _ l hl
  · trivial
  · split at hl
    · simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil,
        or_false] at hl
      rcases hl with (rfl | ⟨t, -, rfl⟩) | rfl <;> trivial
    · cases hl
  · trivial

section Position

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Pins Why Data : Type} [AddCommGroup Data] [Module F128 Data]
  {p : Profile}
  {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins Data}
  {R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why Data}
  {ν : Laws (sorts Fp Fq2) HC} {Satisfies : Stmt → Wit → Prop}

/-- The steps of the schedule after row 16. -/
def afterFingerprints (p : Profile) : List Label :=
  Label.coordinateQuotients :: ((List.range (p.rowsLog + 1)).flatMap (layerSteps p) ++
    (treeClose p ++ ((if 0 < p.gateLog then [Label.gateBatch] else []) ++
      (Label.gateClaim :: ((List.range p.productLog).map Label.gateRound ++
        (Label.gateChildren :: Label.gateEta :: Label.gateFinish :: Label.bindingSeed ::
          Label.batchBeta :: ((List.range p.logBits).map Label.openingRound ++
            [Label.trace])))))))

/-- No step after row 16 is one of rows 1 to 16. -/
theorem not_early_afterFingerprints (p : Profile) : ∀ l ∈ afterFingerprints p, ¬Early l := by
  intro l hl
  simp only [afterFingerprints, layerSteps, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | ⟨e, -, ⟨t, -, rfl⟩ | rfl | rfl⟩ | hl | hl
  · exact id
  · exact id
  · split <;> exact id
  · exact id
  · unfold treeClose at hl
    split at hl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> exact id
    · obtain rfl := List.mem_singleton.mp hl
      exact id
  · rcases hl with hl | rfl | ⟨t, -, rfl⟩ | rfl | rfl | rfl | rfl | rfl | ⟨t, -, rfl⟩ | rfl
    · split at hl
      · obtain rfl := List.mem_singleton.mp hl
        exact id
      · cases hl
    all_goals exact id

/-- The step before row 16 is row 15. A reachable state before the step `fingerprintQuotients`
has the schedule as the steps done, of which the last is `pallasQuotient`, and the steps that
remain. The step occurs once in the schedule, so its position is fixed. -/
theorem schedule_before_fingerprints {r : List Label}
    {q : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins} {t : Sec (sorts Fp Fq2) (kind p) Wit}
    (h : Reach M R ν Satisfies (schedule p) (.fingerprintQuotients :: r) q t) :
    schedule p = (Label.slack :: (pallasSteps p ++ bridgeSteps p ++ [Label.folds])) ++
      .pallasQuotient :: .fingerprintQuotients :: r := by
  obtain ⟨hq, -⟩ := reach_labels h
  have htail : schedule p = (Label.slack :: (pallasSteps p ++ bridgeSteps p ++
      [Label.folds, Label.pallasQuotient])) ++ .fingerprintQuotients :: afterFingerprints p := by
    rw [schedule_eq_tail, afterFingerprints]
    simp
  have hX : Label.fingerprintQuotients ∉ Label.slack :: (pallasSteps p ++ bridgeSteps p ++
      [Label.folds, Label.pallasQuotient]) := by
    intro hmem
    simp only [bridgeSteps, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false, reduceCtorEq, false_or, and_false, exists_false] at hmem
    exact pallasRow_pallasSteps p _ hmem
  have hZ : Label.fingerprintQuotients ∉ afterFingerprints p :=
    fun hmem => not_early_afterFingerprints p _ hmem trivial
  obtain ⟨-, -, hr⟩ := (List.append_cons_inj_of_notMem hX hZ).mp (htail.symm.trans hq.symm)
  rw [htail, hr]
  simp

end Position

/-! ## The fingerprints of a prover's Pallas congruence -/

section Derived

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt Wit HC Hd Pins Why : Type} {p : Profile}

/-- The last record of a log, when it is that of row 15: the masked Pallas quotient and the
three sampled words. It is zero otherwise. -/
def pallasRecord (evs : List (Event p Fp Fq2)) :
    (Xor.Words fun _ : Fin 1 => p.quotientBits) × (Fin 3 → BitVec 64) :=
  match evs.getLast? with
  | some ⟨.pallasQuotient, rec⟩ => rec
  | _ => (fun _ => 0, fun _ => 0)

/-- The record of row 15 of a log that ends with it. -/
theorem pallasRecord_concat (evs : List (Event p Fp Fq2))
    (rec : (kind p .pallasQuotient).Record (sorts Fp Fq2)) :
    pallasRecord (evs ++ [⟨.pallasQuotient, rec⟩]) = rec := by
  rw [pallasRecord, List.getLast?_concat]

/-- The congruence of prime `i` for the congruence `c`, from a log that ends with the record of
row 15: the modulus is that of sampled word `i`, and the masked quotient is that of the record.
`s` is the address of the first pad bit of the quotient. -/
def fingerprintOf (c : Cong) (s : ℕ) (evs : List (Event p Fp Fq2)) (i : Fin 3) : Cong :=
  c.fingerprint (primeOf ((pallasRecord evs).2 i)) s ((pallasRecord evs).1 0)

/-- The fingerprint congruences of `H` are those of its Pallas congruence: before row 16 they
read the Pallas congruence of the log before row 15 and the record of row 15. -/
def Rows.FingerprintDerived {words : ℕ} (H : Rows p words Fp Fq2 Stmt Wit Hd Pins) (s : ℕ) :
    Prop :=
  ∀ ctx evs i, H.fingerprint ctx evs i = fingerprintOf (H.pallas ctx evs.dropLast) s evs i

/-- **The public bounds of derived fingerprints.** Each weight is below its modulus, and a
fingerprint has `quotientBits` more terms than the Pallas congruence. So the two fields of
`Rows.Shape` for row 16 follow from the count of the Pallas terms. -/
theorem Rows.fingerprint_shape {words : ℕ} {H : Rows p words Fp Fq2 Stmt Wit Hd Pins} {s : ℕ}
    (hfp : H.FingerprintDerived s)
    (hcount : ∀ ctx evs, (H.pallas ctx evs).terms.length + p.quotientBits < 2 ^ p.quotientBits)
    (ctx : Ctx Stmt Hd Pins) (evs : List (Event p Fp Fq2)) (i : Fin 3) :
    (∀ t ∈ (H.fingerprint ctx evs i).terms, t.2 ≤ (H.fingerprint ctx evs i).modulus) ∧
      (H.fingerprint ctx evs i).terms.length < 2 ^ p.quotientBits := by
  rw [hfp]
  exact ⟨fun t ht => (Cong.fingerprint_weight _ (primeOf_pos _) _ _ t ht).le,
    (Cong.fingerprint_length ..).trans_lt (hcount ctx _)⟩

/-- Where the witness words keep the pad bits of the Pallas quotient of row 15, and that the draw
of row 15 leaves the bits that the Pallas congruence reads. This is a statement about the
prover's packing of its witness (`pcs/bitz/mod.rs:256-266`, `370-373`), and holds no equation of
the relation. -/
structure QuotientLayout (P : Compiled p Fp Fq2 Stmt Hd Pins)
    (H : Rows p P.witnessWords Fp Fq2 Stmt Wit Hd Pins) (s : ℕ) : Prop where
  /-- The pad bits of the Pallas quotient are at `s + j`. -/
  pad : ∀ x w pads (u₁₅ : (kind p .pallasQuotient).Pad (sorts Fp Fq2)) (j : Fin p.quotientBits),
    H.bits P x w (pads ++ [⟨.pallasQuotient, u₁₅⟩]) (s + j) = (u₁₅ 0).getLsbD j
  /-- The draw of row 15 leaves the bits of the terms of the Pallas congruence. -/
  terms : ∀ ctx evs x w pads (u₁₅ : (kind p .pallasQuotient).Pad (sorts Fp Fq2)),
    ∀ t ∈ (H.pallas ctx evs).terms,
      H.bits P x w (pads ++ [⟨.pallasQuotient, u₁₅⟩]) t.1 = H.bits P x w pads t.1

end Derived

section Reachable

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Pins Why : Type} {p : Profile}
  {P : Compiled p Fp Fq2 Stmt Hd Pins} {Src : Source p Fp Fq2 Stmt Hd Pins}
  {H : Rows p P.witnessWords Fp Fq2 Stmt Wit Hd Pins}
  {ν : Laws (sorts Fp Fq2) HC} {Satisfies : Stmt → Wit → Prop} {header : Stmt → HC → Hd}

/-- **The fingerprint congruences hold before row 16.** For the prover `Rows.model` whose
fingerprint congruences are those of its Pallas congruence (`hfp`): on every reachable state
before row 16, each of the three congruences holds for the committed bits.

Conditional on the public bounds `S` and on the layout `L` of the pad bits of the Pallas
quotient. No hypothesis is about a reachable state. Row 15 was completed, so its congruence held
and it sent its quotient under its pad, and `Cong.fingerprint_holds` applies. This is the field
`fingerprint` of `Rows.Incoming`. -/
theorem Rows.fingerprint_before {s : ℕ} (hfp : H.FingerprintDerived s) (S : H.Shape)
    (L : QuotientLayout P H s) {r : List Label}
    {q : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins} {t : Sec (sorts Fp Fq2) (kind p) Wit}
    (h : Reach (tableModel P H.committed Src (H.model P)) (replay (Why := Why) P header) ν
      Satisfies (schedule p) (.fingerprintQuotients :: r) q t) (i : Fin 3) :
    (H.fingerprint q.reg q.events i).Holds (H.bits P q.reg.stmt t.wit t.pads) := by
  obtain ⟨q₁, t₁, v₁, c₁, e₁, h₁, hv₁, hs₁, rfl, rfl⟩ :=
    reach_prev (schedule_before_fingerprints h) h
  obtain ⟨hc₁, hq₁⟩ := quotients_eq_some
    (hv₁ : quotients (fun _ => H.pallas _ _) (H.bits P _ _ _) = some v₁)
  obtain rfl : v₁ = fun _ => (H.pallas _ _).quotient (H.bits P _ _ _) := funext hq₁
  obtain ⟨-, he₁⟩ := hs₁
  simp only [Log.push, Priv.push]
  rw [hfp, fingerprintOf, List.dropLast_concat, pallasRecord_concat, he₁]
  exact Cong.fingerprint_holds _ _ (H.bits P q₁.reg.stmt t₁.wit t₁.pads) (primeOf_pos _) s
    (c₁.1 0) (hc₁ 0) (S.pallas_lt _ _ _) (L.terms _ _ _ _ _ c₁.1) (L.pad _ _ _ c₁.1)

end Reachable

end PQZcash.Hinoki.ZK.Recovery
