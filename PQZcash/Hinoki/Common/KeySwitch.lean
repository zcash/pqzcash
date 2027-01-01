module

public import PQZcash.Hinoki.Common.Concrete

@[expose] public section

/-!
# KeySwitch proof bounds for S1

The Rust verifier checks a single authorization proof, at least one
Ironwood validity proof and any Orchard recovery proofs. First certify
the three profiles individually. For a joint distribution we also give
a union bound conditional on the corresponding marginal bounds.
-/

namespace PQZcash.Hinoki.Common

open Beep PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Hinoki.Composition
open scoped NNRat ENNReal

/-- Measured on the pinned keys at common a71b2fe4. -/
inductive SwitchPart | authorization | validity | orchard

def SwitchPart.schedule? : SwitchPart → Option Schedule
  | .authorization => Common.schedule? 13 3692 #v[0xed, 13, 4, 0x54, 3, 0x37]
  | .validity => Common.schedule? 17 115377 #v[0xf1, 18, 4, 0x76, 4, 0x38]
  | .orchard => Common.schedule? 17 125201 #v[0xf1, 18, 4, 0x76, 3, 0x38]

def SwitchPart.counts (part : SwitchPart) (s : Schedule) : Counts :=
  match part with
  | .authorization => ⟨1220, 11, 2 * 2^129, 1, 2, ⟨14, 6⟩, some ⟨132733, 92947, true⟩, s.policy⟩
  | .validity => ⟨70012, 17, 5 * 2^129, 12, 17, ⟨16, 8⟩, some ⟨6309941, 6091746, true⟩, s.policy⟩
  | .orchard => ⟨82540, 17, 5 * 2^129, 12, 17, ⟨16, 8⟩, some ⟨6686935, 6582079, true⟩, s.policy⟩

def SwitchPart.rateBits : SwitchPart → ℕ
  | .authorization => 121
  | .validity | .orchard => 122

/-- The BEEP opening sets the largest rate for all three profiles. -/
theorem switch_budget_checks (part : SwitchPart) :
    part.schedule?.any (fun s =>
      let c := part.counts s
      s.permitsRaise 0 &&
      decide (bitzUnits c < s.openingUnits ∧
        verifierUnits c s = s.openingUnits + 3 * units ⟨1, s.term .binding⟩) &&
      checkRates c s part.rateBits) = true := by
  cases part <;> decide +kernel

/-- Each component uses the full prover and verifier query limit. -/
theorem switch_soundness_prob_le (part : SwitchPart) {params : Parameters}
    {key : Key} {A : Adversary} {q : Blake3Oracle → ℕ} {k : ℕ} (hk : k ∈ checkedQueryLogs)
    (P : StageParts key) (hp : parameters? key = some params)
    (hd : key.header.domain.length < 2 ^ 64)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (hs : part.schedule? = some params.schedule) (hc : P.counts = part.counts params.schedule)
    (hq : (game key A).QueryBound q) (budget : (∑ i, q i) ≤ 2^k) :
    ((game key A).runRandom []).toOuterMeasure
      {y | y.1.accepted = true ∧ ¬ ∃ msg, Satisfies key y.1.statement msg} ≤
      bound (1 / 2 ^ (part.rateBits - k)) := by
  have h := switch_budget_checks part
  rw [hs, Option.any_some, Bool.and_eq_true] at h
  have check : checkBudget P.counts params.schedule (part.rateBits - k) (2^k) = true := by
    rw [hc]
    exact checkBudget_of_rates h.2 hk
  exact (soundness_prob_le P hp hd hkey hrange (checkBudget_iff.mp check).1 hq).trans
    (verifier_error_bound check budget)

variable {β : Type*} {k : ℕ} {p : PMF β} {auth : Set β} {others : List (Set β)}

/-- Probability of any false component being accepted. The events may
be correlated. Applying the component games to a joint experiment is a
premise, as are the individual keys and query bounds in those games. -/
theorem switch_bundle_prob_le
    (ha : p.toOuterMeasure auth ≤ bound (1 / 2 ^ (121 - k)))
    (ho : ∀ e ∈ others, p.toOuterMeasure e ≤ bound (1 / 2 ^ (122 - k))) :
    p.toOuterMeasure (auth ∪ {b | ∃ e ∈ others, b ∈ e}) ≤
      bound (1 / 2 ^ (121 - k) + others.length * (1 / 2 ^ (122 - k))) := by
  have h := toOuterMeasure_exists_mem_le p others id (fun _ => bound (1 / 2 ^ (122 - k))) ho
  refine (MeasureTheory.measure_union_le _ _).trans ((add_le_add ha h).trans ?_)
  rw [bound_add, bound_mul, bound_natCast]
  simp [List.map_const', List.sum_replicate, nsmul_eq_mul]

/-- One authorization and one validity proof, optionally with one
Orchard proof. The same whole-bit bound works for either case. -/
theorem switch_single_join_split_prob_le (hk : k ∈ checkedQueryLogs)
    (ha : p.toOuterMeasure auth ≤ bound (1 / 2 ^ (121 - k)))
    (ho : ∀ e ∈ others, p.toOuterMeasure e ≤ bound (1 / 2 ^ (122 - k)))
    (hn : others.length ≤ 2) :
    p.toOuterMeasure (auth ∪ {b | ∃ e ∈ others, b ∈ e}) ≤ bound (1 / 2 ^ (120 - k)) := by
  apply (switch_bundle_prob_le ha ho).trans
  apply bound_mono
  have h : (1 : ℚ≥0) / 2 ^ (121 - k) + 2 * (1 / 2 ^ (122 - k)) = 1 / 2 ^ (120 - k) := by
    have le : k ≤ 120 := by
      simp only [checkedQueryLogs, List.mem_cons, List.not_mem_nil, or_false] at hk
      omega
    rw [show 122 - k = (120 - k) + 2 by omega, show 121 - k = (120 - k) + 1 by omega,
      pow_add, pow_add]
    field_simp
    ring
  rw [← h]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity))

end PQZcash.Hinoki.Common
