module

public import ArkLib.Data.CodingTheory.GuruswamiSudan.Correctness
public import PQZcash.Hinoki.Common.Decode.Basis
public import PQZcash.Hinoki.Common.Decode.Field

@[expose] public section

/-!
# Decoding one lane at the verifier's threshold

The integer Johnson gap is strictly positive. Choose the multiplicity
from that gap and the weighted degree one below the agreement product.
This avoids a search for parameters or a stronger real-valued threshold.
-/

namespace PQZcash.Hinoki.Common.Decode

open PQZcash.Fields PQZcash.Coding Beep Beep.Analysis
open GuruswamiSudan

def multiplicity (n k a : ℕ) : ℕ :=
  let x := n * (k - 1)
  x / (a * a - x) + 2

def params (n k e : ℕ) : CompPoly.GuruswamiSudan.GSExecParams :=
  let m := multiplicity n k (n - e)
  execParamsOfMultiplicityAndDegree k e m (m * (n - e) - 1)

theorem capacity {x a m : ℕ} (gap : x < a * a)
    (hm : m = x / (a * a - x) + 2) :
    x * m * (m + 1) < (m * a - 1) * (m * a - 1 + 2) := by
  have pos : 0 < a := Nat.pos_of_ne_zero fun h => by simp [h] at gap
  have two : 2 ≤ m := by rw [hm]; exact Nat.le_add_left ..
  have ha : 1 ≤ m * a := Nat.mul_pos (by omega) pos
  have more : x + 1 ≤ m * (a * a - x) := by
    have h := Nat.lt_div_mul_add (a := x) (by omega : 0 < a * a - x)
    rw [hm, add_mul]
    omega
  have lower := Nat.mul_le_mul_left m more
  have high : m * a * (m * a) + m * x = x * m * (m + 1) + m * (m * (a * a - x)) := by
    rw [show m * a * (m * a) = m * m * (a * a) by ring]
    conv_lhs => rw [← Nat.sub_add_cancel gap.le]
    ring
  have succ : m * a = m * a - 1 + 1 := by omega
  have eq : m * a * (m * a) = (m * a - 1) * (m * a - 1 + 2) + 1 := by
    conv_lhs => rw [succ]
    ring
  rw [Nat.mul_add, mul_one] at lower
  omega

theorem cert {n k e : ℕ} (hk : 1 < k) (gap : n * (k - 1) < (n - e) * (n - e)) :
    GSParamCert k n e (params n k e) := by
  let m := multiplicity n k (n - e)
  let D := m * (n - e) - 1
  have hm : 0 < m := Nat.succ_pos _
  have ha : 0 < n - e := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at gap; omega
  refine ⟨rfl, rfl, hm, numVars_gt_numConstraints_of_mul_lt hk ?_, Nat.sub_lt
    (Nat.mul_pos hm ha) (by decide)⟩
  change ((k : ℝ) - 1) * n * m * (m + 1) < (D : ℝ) * (D + 2)
  rw [← show ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 by rw [Nat.cast_sub hk.le, Nat.cast_one], mul_comm _ (n : ℝ)]
  exact_mod_cast (show n * (k - 1) * m * (m + 1) < D * (D + 2) from capacity gap rfl)

variable (s : Setting)

def received (u : Fin s.code.positions → F128) : CompPoly.GuruswamiSudan.GSReceivedWord F128 :=
  ⟨Array.ofFn fun i => (fieldOfNat i, u i)⟩

def decode (u : Fin s.code.positions → F128) : List Poly :=
  (CompPoly.GuruswamiSudan.decodeWithParams context
    (params s.code.positions (2 ^ s.rank) s.outside) (received s u)).toList.dedup

variable {s}

theorem lane_complete (h : s.Valid) (hk : 1 < 2 ^ s.rank)
    {u : Fin s.code.positions → F128} {a : ℕ → F128}
    (near : ∃ S : Finset (Fin s.code.positions), s.agreement ≤ S.card ∧
      ∀ i ∈ S, s.lane a i = u i) :
    ∃ p ∈ decode s u, coefficients (basis s) (2 ^ s.rank) p =
      (List.range (2 ^ s.rank)).map a := by
  let xs : Fin s.code.positions ↪ F128 := ⟨_, Johnson.fieldOfNat_injective h.range.positions_le⟩
  have gap := h.overlap_lt
  rw [Johnson.dimension_eq] at gap
  have certificate := cert (n := s.code.positions) (e := s.outside) hk gap
  have rep : RepresentsArkInput (received s u) xs u := rfl
  have deg := degree_combination_lt (Johnson.degree_basisPolynomial_lt s.basis s.rank)
    (fun i => a i)
  have ha := agreement_card_add_hammingDist (ωs := xs) (f := u) (lanePolynomial s a)
  obtain ⟨S, hs, hz⟩ := near
  have count : S.card ≤ (Finset.univ.filter fun i => u i = (lanePolynomial s a).eval (xs i)).card :=
    Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hz i hi).symm⟩
  unfold Setting.agreement at hs
  obtain ⟨p, mem, eq⟩ := (mem_decodeWithParams_iff_degree_and_distance context _ certificate rep
    (p := lanePolynomial s a)).mpr ⟨deg, by omega⟩
  exact ⟨p, List.mem_dedup.mpr mem, recover h a p eq⟩

/-- The list bound also controls the number of conversions from the
monomial basis, before the joint row checks start. -/
theorem length_decode (h : s.Valid) (hk : 1 < 2 ^ s.rank)
    (u : Fin s.code.positions → F128) : (decode s u).length ≤ s.bound := by
  let xs : Fin s.code.positions ↪ F128 := ⟨_, Johnson.fieldOfNat_injective h.range.positions_le⟩
  have gap := h.overlap_lt
  rw [Johnson.dimension_eq] at gap
  have certificate := cert (n := s.code.positions) (e := s.outside) hk gap
  have rep : RepresentsArkInput (received s u) xs u := rfl
  let f := fun p : Poly => evaluation xs p.toPoly
  have good (p : Poly) (hp : p ∈ decode s u) :
      p.toPoly.degree < (Johnson.dimension s.code : WithBot ℕ) ∧
      s.agreement ≤ agreement (f p) u := by
    obtain ⟨deg, dist⟩ := (mem_decodeWithParams_iff_degree_and_distance context _
      certificate rep (p := p.toPoly)).mp ⟨p, List.mem_dedup.mp hp, rfl⟩
    refine ⟨by rw [Johnson.dimension_eq]; exact deg, ?_⟩
    have total := agreement_card_add_hammingDist (ωs := xs) (f := u) p.toPoly
    have eq : agreement (f p) u = (Finset.univ.filter fun i => u i = p.toPoly.eval (xs i)).card :=
      congrArg Finset.card (Finset.filter_congr fun _ _ => eq_comm)
    rw [eq, Setting.agreement]
    omega
  have dim : Johnson.dimension s.code ≤ Fintype.card (Fin s.code.positions) := by
    rw [Fintype.card_fin, Johnson.dimension_eq]
    have lt := h.rank_lt_agreement
    change 2 ^ s.rank ≤ s.code.positions
    unfold Setting.agreement at lt
    omega
  have nodup : ((decode s u).map f).Nodup := by
    apply (show (decode s u).Nodup from List.nodup_dedup _).map_on
    intro p hp q hq eq
    exact CompPoly.CPolynomial.toPoly_inj.mp
      (evaluation_injOn xs.injective dim (good p hp).1 (good q hq).1 eq)
  have dec := Johnson.listDecodable_threshold (Fintype.card_fin s.code.positions)
    (overlap_reedSolomon xs.injective (Johnson.dimension s.code)) h.range
  have bound := listDecodable_iff.mp dec u ((decode s u).map f).toFinset
  rw [List.toFinset_card_of_nodup nodup, List.length_map] at bound
  apply bound
  intro y hy
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  exact ⟨⟨p.toPoly, (good p hp).1, rfl⟩, (good p hp).2⟩

end PQZcash.Hinoki.Common.Decode
