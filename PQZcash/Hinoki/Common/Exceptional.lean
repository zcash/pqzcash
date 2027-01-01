module

public import PQZcash.Hinoki.Common.Policy
public import PQZcash.Hinoki.Common.JohnsonAgreement
public import PQZcash.Hinoki.Soundness.Beep.Analysis
public import PQZcash.Hinoki.Soundness.Beep.Analysis.NearLines

@[expose] public section

/-!
# The exceptional challenges needed by the shorter S1 sampling schedule

The code in the extraction argument permits a full padded message. Its
dimension and agreement threshold can differ from those used for choosing
the work and sample counts. Use the former for the support estimate.

Apply the interleaved Johnson theorem to the even and odd lanes. Its two
polynomial witnesses give actual messages in the novel basis, contradicting
the lack of correlation required of a pretender. The default profile needs
only the cardinality of the field.
-/

namespace PQZcash.Hinoki.Common

open Beep Beep.Analysis PQZcash.Fields

def exceptionalCount (s : Setting) : ℕ :=
  if s.slack.isSome then
    (dkt26Count s.code.positions (2 ^ s.rank) s.agreement).getD (2 ^ 128)
  else 2 ^ 128

/-- For each level, fold and received word, count the challenges for
which at least one candidate agrees on an uncorrelated set of rows.
This is independent of the prover, transcript, and oracle distribution. -/
def ExceptionalSupport (p : Policy) : Prop :=
  ∀ tier : Tier, let s := setting p tier
    ∀ i < s.code.lanesLog, ∀ word : s.Word, let k := s.widthAt i
      {α | ∃ c, Coding.Pretender (s.encLinear k) (sequences (2 ^ s.rank * k))
        (s.evenLanes k word) (s.oddLanes k word) s.agreement α c}.encard ≤ exceptionalCount s

theorem support_default {p : Policy} (h : p.slackLogs = none) : ExceptionalSupport p := by
  intro tier s i _ word k
  have hs : s.slack = none := by
    cases tier <;> simp [s, setting, Tier.slack, Johnson.firstSlack, Johnson.secondSlack, h]
  exact (Set.encard_le_encard (Set.subset_univ _)).trans (by simp [exceptionalCount, hs, F128.card])

open _root_.Polynomial

/-- The rows given by the lane polynomials are actual encoded rows.
Interleave the coefficients in the novel basis and zero the tail of
the sequence, as required by the definition of a pretender. -/
private theorem rows_of_polynomials {s : Setting} (h : s.Valid) {K : ℕ}
    (P : Fin K → F128[X]) (deg : ∀ l, (P l).degree < ↑(2 ^ s.rank : ℕ))
    (u : s.Word) (zero : ∀ i l, K ≤ l → u i l = 0)
    (S : Finset (Fin s.code.positions))
    (agree : ∀ i ∈ S, ∀ l : Fin K, (P l).eval (fieldOfNat i) = u i l) :
    ∃ c ∈ sequences (2 ^ s.rank * K), ∀ i ∈ S, s.encLinear K c i = u i := by
  let x := fun i : Fin s.code.positions => fieldOfNat i
  let b := Johnson.basisPolynomial s.basis s.rank
  have lane (l : Fin K) : Coding.evaluation x (P l) ∈ Set.range (Coding.encode b x) := by
    rw [show Set.range (Coding.encode b x) = Johnson.laneCode s.code from
      Johnson.range_encode_basisPolynomial s.code h.size_le h.rank_le,
      Johnson.laneCode, Johnson.dimension_eq]
    exact ⟨P l, deg l, rfl⟩
  choose coeff hcoeff using lane
  let c := fun t : ℕ => if ht : t < 2 ^ s.rank * K then
    have hk : 0 < K := Nat.pos_of_ne_zero (fun e => by simp [e] at ht)
    coeff ⟨t % K, Nat.mod_lt _ hk⟩ ⟨t / K, (Nat.div_lt_iff_lt_mul hk).mpr ht⟩
    else 0
  have entry (j : Fin (2 ^ s.rank)) (l : Fin K) : c (j * K + l) = coeff l j := by
    have hk : 0 < K := l.pos
    have lt : j.val * K + l.val < 2 ^ s.rank * K := by
      calc
        _ < j.val * K + K := Nat.add_lt_add_left l.isLt _
        _ = (j.val + 1) * K := (Nat.succ_mul _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ j.isLt
    dsimp only [c]
    rw [dite_eq_left lt]
    congr 1
    · exact Fin.ext (by dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt l.isLt])
    · exact Fin.ext (by dsimp only; rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt l.isLt, Nat.add_zero])
  refine ⟨c, fun t ht => dite_eq_right (not_lt.mpr ht), ?_⟩
  intro i hi
  funext l
  change (if l < K then s.lane (fun j => c (j * K + l)) i else 0) = u i l
  split
  · rename_i hl
    let j : Fin K := ⟨l, hl⟩
    have eq : (fun t : Fin (2 ^ s.rank) => c (t * K + l)) = coeff j := funext (entry · j)
    unfold Setting.lane
    rw [eq]
    exact (congrFun (hcoeff j) i).trans (agree i hi j)
  · exact (zero i l (by omega)).symm

/-- The full padded lane dimension is used for both the candidate
polynomials and the exceptional count. Missing numerical certificates
fall back to the cardinality of the field. -/
theorem support_of_ranges {p : Policy} (hr : Ranges p) : ExceptionalSupport p := by
  intro tier s fold _ word K
  have h : s.Valid := hr.valid tier
  unfold exceptionalCount
  split
  case isFalse =>
    exact (Set.encard_le_encard (Set.subset_univ _)).trans (by simp [F128.card])
  cases cert : dkt26Count s.code.positions (2 ^ s.rank) s.agreement with
  | none => exact (Set.encard_le_encard (Set.subset_univ _)).trans (by simp [F128.card])
  | some count =>
    let x : Fin s.code.positions ↪ F128 :=
      ⟨_, Johnson.fieldOfNat_injective h.range.positions_le⟩
    let u := s.evenLanes K word
    let v := s.oddLanes K word
    have dim : 2 ^ s.rank ≤ s.agreement := by have := h.rank_lt_agreement; omega
    obtain ⟨bad, size, good⟩ := dkt26_interleaved x cert dim
      (fun i (l : Fin K) => u i l) (fun i l => v i l)
    refine (Set.encard_le_encard (t := ↑bad) ?_).trans ?_
    · rintro z ⟨c, _, S, hS, agree, uncorrelated⟩
      by_contra hz
      apply uncorrelated
      let b := Johnson.basisPolynomial s.basis s.rank
      let Q := fun l : Fin K => Coding.combination b
        (fun j : Fin (2 ^ s.rank) => c (j * K + l))
      have deg : ∀ l, (Q l).degree < ↑(2 ^ s.rank : ℕ) :=
        fun l => Coding.degree_combination_lt (Johnson.degree_basisPolynomial_lt _ _) _
      have atRows : ∀ i ∈ S, ∀ l : Fin K,
          (Q l).eval (x i) = u i l + z * (v i l - u i l) := by
        intro i hi l
        have e := congrFun (agree i hi) l
        change (if l.val < K then s.lane (fun j => c (j * K + l)) i else 0) = _ at e
        rw [ite_eq_left l.isLt] at e
        exact e
      obtain ⟨P, R, hP, hR, aP, aR⟩ := good z hz Q deg S hS atRows
      obtain ⟨c₀, h₀, e₀⟩ := rows_of_polynomials h P hP u
        (by intro i l hl; simp [u, Setting.evenLanes, not_lt.mpr hl]) S aP
      obtain ⟨c₁, h₁, e₁⟩ := rows_of_polynomials h R hR v
        (by intro i l hl; simp [v, Setting.oddLanes, not_lt.mpr hl]) S aR
      exact ⟨c₀, h₀, c₁, h₁, e₀, e₁⟩
    · rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast size

def pointCount (s : Setting) (samples i : ℕ) : ℕ :=
  s.pointBound (exceptionalCount s) (s.logAt i) samples

/-- A bound for every state, even before restricting to reachable
histories and the sample sizes in a particular payment schedule. -/
theorem ExceptionalSupport.foldPoints {p : Policy} (hc : ExceptionalSupport p) (hr : Ranges p)
    (tier : Tier) (i samples : ℕ) (hi : i < (setting p tier).code.lanesLog)
    (st : State (setting p tier)) :
    let s := setting p tier
    (s.foldPoints (interleavedOf p tier) i st samples).encard ≤ pointCount s samples i := by
  have h := hr.valid tier
  exact h.encard_pointsSet_le_pointBound st.word
    (h.zeroEvader_deepRow (Setting.lanesAt_le (interleavedOf_le hr tier) i) (h.logAt_le i))
    (h.rank_mul_widthAt hi) samples (hc tier i hi st.word)

theorem ExceptionalSupport.points {p : Policy} (hc : ExceptionalSupport p) (hr : Ranges p)
    (tier : Tier) (i samples : ℕ) (start : State (setting p tier)) (folds : List Fold) :
    let s := setting p tier
    (s.partSet (interleavedOf p tier) samples start folds i .points).encard ≤
      pointCount s samples i := by
  intro s
  by_cases hi : i < s.code.lanesLog
  · exact (Set.encard_le_encard (fun _ hz => hz.2)).trans
      (hc.foldPoints hr tier i samples hi (s.stateAt (interleavedOf p tier) start folds i))
  · have empty : s.partSet (interleavedOf p tier) samples start folds i .points = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hz => hi hz.1.1
    rw [empty, Set.encard_empty]
    exact bot_le

end PQZcash.Hinoki.Common
