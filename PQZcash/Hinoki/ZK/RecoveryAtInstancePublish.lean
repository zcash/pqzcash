module

public import PQZcash.Hinoki.ZK.RecoveryAtInstance
public import PQZcash.Hinoki.ZK.RecoveryFinalCompleteTier2

@[expose] public section

/-!
# The artificial instance at the geometry of Recovery publishes

`RecoveryAtInstance.lean` proves every hypothesis of the numeric final corollary at once for an
artificial key at the geometry `Geometry.recovery`. Closeness of two games says nothing if both
games publish no proof. This file shows that the real game of that instance publishes: it
applies the completeness bound `recovery_final_rom_exhaustion_tier2_numeral_prob_le`
(`RecoveryFinalCompleteTier2.lean`) to the same key. The prover of both files runs the pruned
public check `Prune.goodCheckPruned` and the reject of a zero coin.

It is a consistency check, like the instance itself. The key is artificial in every way listed
at `FinalInstance.FinalInstanceStatement`, and there is one witness, so there is nothing to
hide. The point is only that the two games of the final corollary are not both silent at the
real geometry. The completeness bound has no mathematical hypothesis; the remaining hypotheses
are those of the final corollary, proved here as in `RecoveryAtInstance.lean`, and the size and
characteristic of the Pallas base field.

## Results

* `FinalInstance.recovery_final_instance_exhaustion_tier2_prob_le`: with `c` attempts, the real
  game of the instance publishes no proof with probability at most `(7 / 10 ^ 4) ^ c` plus
  the distance of the final corollary in closed form.
* `FinalInstance.recovery_final_instance_one_attempt_silent_prob_le`: with one attempt and an
  observer that asks nothing before the proof, that probability is at most
  `7 / 10 ^ 4 + 1 / 2 ^ 197`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

namespace FinalInstance

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  CompElliptic.Fields.Pasta
open scoped ENNReal

section Instance

variable (basis dual : Fin 128 → F128) (rho : F128) {Aux : Type}

local notation "𝔯" => (finalRealGame (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit)
  (slackBits := 0) (pointsReading (Stmt := Unit) Geometry.recovery) (fun _ => 0) Unit 3703040
  29853 7 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 (fun _ _ _ => false)
  pallasCanon 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩)
  (fun _ => emptyCircuit) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => [])
  (fun _ => []) (fun _ => []) [] [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
  (fun _ => []))

/-- **The real game of the artificial instance publishes.** In the real game `finalRealGame` at
the key of `FinalInstanceStatement`, for an observer that asks each oracle at most `Q₁` times
before the proof and reports whether it got one, the prover with `c` attempts publishes no
proof with probability at most `(7 / 10 ^ 4) ^ c + c * X * (2 ^ 21 + 8 * T) / 2 ^ 256`. Here
`T = 3 * 2 + 193465618` and `X = Q₁ + c * (T + 2 ^ 19)`, where `2` is the number of header samples
of `pointsReading`; the second term is the distance of the final corollary in closed form.

It is `recovery_final_rom_exhaustion_tier2_numeral_prob_le` at that key, which has no
mathematical hypothesis. The other hypotheses are proved as in
`recovery_final_instance_rom_numeric_successOnly_finite_security`, and the size
`PALLAS_BASE_CARD` of the Pallas base field is between `2 ^ 128` and `2 ^ 256`. -/
theorem recovery_final_instance_exhaustion_tier2_prob_le
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) (c Q₁ : ℕ)
    {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux} (hpre : pre.QueryBound q₁)
    (hq₁ : ∀ j, q₁ j ≤ Q₁) (hX : Q₁ + 0 + c * (3 * 2 + 193465618 + 2 ^ 19) ≤ 2 ^ 238) :
    (𝔯 (fun _ _ => True) le_rfl () () c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (7 / 10 ^ 4) ^ c +
        ((c * (Q₁ + 0 + c * (3 * 2 + 193465618 + 2 ^ 19)) *
          (2 ^ 21 + 8 * (3 * 2 + 193465618)) : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
  have Ft := recovery_fits_fixture (groups := [2, 3, 4, 5, 3]) (slackBits := 0) (W := 3703040)
    (by norm_num) (by norm_num)
  have hend : (recoveryAddresses 3703040).endBit ≤ 29853 * 2 ^ 7 := by
    rw [recoveryAddresses_endWord 3703040 (by norm_num) (by norm_num)]
    norm_num
  -- The size of the Pallas base field is `PALLAS_BASE_CARD`, between `2 ^ 128` and `2 ^ 256`.
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact recovery_final_rom_exhaustion_tier2_numeral_prob_le
    (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit) (slackBits := 0)
    (pointsReading (Stmt := Unit) Geometry.recovery) (fun _ => 0) Unit 3703040 29853 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 (fun _ _ _ => false) pallasCanon 0
    (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (fun _ => []) [] [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (Satisfies := fun _ _ => True) le_rfl D (by norm_num) (by norm_num) hend Ft
    (by decide +kernel) (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit], by simp [emptyCircuit],
      by simp [emptyCircuit]⟩)
    (fun _ _ _ _ _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (by
      intro cx w _ e
      simp [gateSum, Gate.table, Gate.linear, Finset.sum_range_succ])
    (pointsReading_hall Geometry.recovery) (by simp) (by simp) (by decide) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (x := ()) (w := ()) trivial
    PALLAS_BASE_CARD (ZMod.card _) (by decide +kernel) (by decide +kernel) c Q₁ hpre hq₁ hX

/-- **One attempt and a silent observer: no proof with probability at most
`7 / 10 ^ 4 + 1 / 2 ^ 197`.** For one attempt and an observer that asks no oracle before the
proof, the real game of the instance publishes no proof with at most that probability, which
is below `1 / 10 ^ 3`.
It is `recovery_final_instance_exhaustion_tier2_prob_le` at `c = 1` and `Q₁ = 0`; the distance
is `N / 2 ^ 256` with `N = 193989912 * 1549822144 ≤ 2 ^ 59`. -/
theorem recovery_final_instance_one_attempt_silent_prob_le
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho)
    {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux} (hpre : pre.QueryBound q₁)
    (hq₁ : ∀ j, q₁ j = 0) :
    (𝔯 (fun _ _ => True) le_rfl () () 1 pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      7 / 10 ^ 4 + 1 / 2 ^ 197 := by
  -- The product of the closed form at `c = 1`, `Q₁ = 0` is about `2 ^ 58.1`.
  have hmul : 1 * (0 + 0 + 1 * (3 * 2 + 193465618 + 2 ^ 19)) * (2 ^ 21 + 8 * (3 * 2 + 193465618)) ≤
      2 ^ 59 := by
    norm_num
  have h0 : ((2 : ℝ≥0∞) ^ 59) ≠ 0 := by positivity
  have ht : ((2 : ℝ≥0∞) ^ 59) ≠ ⊤ := by finiteness
  have hε : ((1 * (0 + 0 + 1 * (3 * 2 + 193465618 + 2 ^ 19)) * (2 ^ 21 + 8 * (3 * 2 + 193465618)) :
      ℕ) : ℝ≥0∞) / 2 ^ 256 ≤ 1 / 2 ^ 197 :=
    calc ((1 * (0 + 0 + 1 * (3 * 2 + 193465618 + 2 ^ 19)) * (2 ^ 21 + 8 * (3 * 2 + 193465618)) :
            ℕ) : ℝ≥0∞) / 2 ^ 256 ≤ ((2 ^ 59 : ℕ) : ℝ≥0∞) / 2 ^ 256 := by gcongr
      _ = 2 ^ 59 * 1 / (2 ^ 59 * 2 ^ 197) := by
        rw [← pow_add, mul_one]
        norm_num
      _ = 1 / 2 ^ 197 := ENNReal.mul_div_mul_left _ _ h0 ht
  refine (recovery_final_instance_exhaustion_tier2_prob_le basis dual rho D 1 0 hpre
    (fun j => (hq₁ j).le) (by norm_num)).trans ?_
  rw [pow_one]
  exact add_le_add le_rfl hε

end Instance

end FinalInstance

end Recovery

end PQZcash.Hinoki.ZK
