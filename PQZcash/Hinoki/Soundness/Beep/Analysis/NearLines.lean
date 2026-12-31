module

public import PQZcash.Coding.NearLines
public import PQZcash.Hinoki.Soundness.Beep.Analysis.Deep

@[expose] public section

/-!
# A second list bound for the DEEP sampling step

Use the Johnson bound one row below the threshold, when available,
to count lines with two nearby endpoints. This auxiliary list enters
only the counting argument. The encoder, actual agreement threshold,
and the set of fold challenges charged by the verifier stay the same.
-/

namespace PQZcash.Hinoki.Beep.Analysis.Setting

open CompPoly PQZcash.Fields BF128Ghash PQZcash.Coding
open RingSwitch.Packing (wordOf)

variable {s : Setting}

def nearbyBound (s : Setting) : ℕ :=
  let n := s.code.positions
  let a := s.agreement - 1
  let d := Johnson.dimension s.code - 1
  n * (a - d) / (a * a - n * d)

theorem Valid.encard_closeMessages_le (h : s.Valid) (K : ℕ) (u : s.Word)
    (hj : s.code.positions * (Johnson.dimension s.code - 1) <
      (s.agreement - 1) * (s.agreement - 1)) :
    (closeMessages (s.encLinear K) (sequences (2 ^ s.rank * K)) u (s.agreement - 1)).encard
      ≤ s.nearbyBound := by
  classical
  have overlap : Overlap (interleaved (Johnson.laneCode s.code) ℕ)
      (Johnson.dimension s.code - 1) :=
    (overlap_reedSolomon (Johnson.fieldOfNat_injective h.range.positions_le) _).interleaved
  have dec := overlap.listDecodable (t := s.agreement - 1) (by rw [Fintype.card_fin]; exact hj)
  rw [Fintype.card_fin] at dec
  have list : ListDecodable (Set.range (s.encLinear K)) (s.agreement - 1) s.nearbyBound :=
    dec.mono (by rintro _ ⟨c, rfl⟩; exact s.encFn_mem K c) le_rfl le_rfl
  have inj : Set.InjOn (s.encLinear K) (sequences (2 ^ s.rank * K) : Set (ℕ → F128)) := by
    intro c hc d hd eq
    have same : ofFn (2 ^ s.rank * K) c = ofFn (2 ^ s.rank * K) d := by
      apply h.enc_injOn K (length_ofFn _ _) (length_ofFn _ _)
      change s.encFn K (wordOf _) = s.encFn K (wordOf _)
      rw [wordOf_ofFn hc, wordOf_ofFn hd]
      exact eq
    rw [← wordOf_ofFn hc, ← wordOf_ofFn hd, same]
  refine (Set.encard_le_encard ?_).trans (list.encard_messages_le inj u)
  exact fun _ hc => ⟨hc.1, le_agreement_iff.mpr hc.2⟩

/-- The minimum of the original triple count and the refined count.
Fall back to the original if the extra list or positive denominator
is unavailable. N bounds the number of challenges with a pretender. -/
def pointBound (s : Setting) (N log m : ℕ) : ℕ :=
  let n := s.code.positions
  let a := s.agreement - 1
  let T := s.outside + 2
  let P := N * s.bound
  let E := (2 ^ log - 1) ^ m
  let base := P ^ 3 * E / (s.outside + 1) ^ 2
  if n * (Johnson.dimension s.code - 1) < a * a ∧ n / 2 < T then
    min base (s.nearbyBound ^ 2 * P * E + P ^ 3 * E / ((T * T - T) * (T - n / 2)))
  else base

theorem pointBound_le (s : Setting) (N log m : ℕ) :
    s.pointBound N log m ≤ (N * s.bound) ^ 3 * (2 ^ log - 1) ^ m / (s.outside + 1) ^ 2 := by
  unfold pointBound
  dsimp only
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem Valid.encard_pointsSet_le_pointBound (h : s.Valid) {K log : ℕ} (u : s.Word)
    {row : F128 → List F128} (hevader : ZeroEvader row log)
    (hK : 2 ^ s.rank * K = 2 ^ log) (m : ℕ) {N : ℕ}
    (hsupport : {α | ∃ c, PQZcash.Coding.Pretender (s.encLinear K) (sequences (2 ^ s.rank * K))
      (s.evenLanes K u) (s.oddLanes K u) s.agreement α c}.encard ≤ N) :
    (s.pointsSet K u row m).encard ≤ s.pointBound N log m := by
  have base := h.encard_pointsSet_le_of_support u hevader hK m hsupport
  unfold pointBound
  dsimp only
  split
  case isFalse => exact base
  rename_i available
  have mono : Monotone (Nat.cast : ℕ → ℕ∞) := fun _ _ h => Nat.cast_le.mpr h
  rw [mono.map_min]
  refine le_min base (encard_le_of_forall_finset fun Zt hZt => ?_)
  have count := card_le_of_close_lists (s.encLinear K) (sequences (2 ^ s.rank * K))
    (s.evenLanes K u) (s.oddLanes K u) s.agreement (h.encard_pretenders_le K u) hsupport
    (h.encard_closeMessages_le K _ available.1) (h.encard_closeMessages_le K _ available.1)
    (fun z => samples row (2 ^ s.rank * K) z) {z : List F128 | z.length = m}
    (E := (2 ^ log - 1) ^ m)
    (fun c hc hne => by
      rw [hK] at hc ⊢
      exact encard_samples_eq_zero_le hevader hc hne m)
    (T := s.outside + 2)
    (by rw [Fintype.card_fin, agreement]; omega)
    (by rw [Fintype.card_fin]; exact available.2)
    Zt (fun z hz => by
      obtain ⟨hlength, evaluations, hlarge⟩ := hZt hz
      exact ⟨hlength, evenEvaluations evaluations, oddEvaluations evaluations,
        hlarge.trans (Set.encard_le_encard (s.deepSet_subset K u row z evaluations))⟩)
  rw [Fintype.card_fin] at count
  exact count

end PQZcash.Hinoki.Beep.Analysis.Setting
