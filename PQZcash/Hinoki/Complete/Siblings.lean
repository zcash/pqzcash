module

public import PQZcash.Hinoki.Complete.OpeningStream
public import PQZcash.Hinoki.Soundness.Johnson

@[expose] public section

/-!
# How many siblings a Merkle multiproof carries

The key bounds the length of the opening stream by the number of siblings that the multiproofs of
the two levels carry (`Beep.siblingBounds`, in `Beep.Policy.openingLengths`): for `q` distinct
queried leaves among `2 ^ H`, between `2 + ∑ ⌈q / 2 ^ i⌉ - q` and `2 + ∑ min q (2 ^ H >>> i) - q`,
the sums over the heights `i` from 1 to `H - 1`. This file proves that the siblings that the
verifier's walk reads, as many as the honest prover writes (`Beep.siblingCount`), are within those
bounds (`siblingCount_mem_bounds`), for increasing queried positions below `2 ^ H`.

## The argument

At a height, the nodes that cover the queries come in pairs of siblings or alone, and each alone
needs a sibling from the proof: `unpaired ps + |ps| = 2 |parentPositions ps|`
(`unpaired_add_length`). Summed over the heights, with `a i` the nodes at height `i`, the siblings
are `2 a H + a 1 + … + a (H - 1) - q` (`siblingCount_add_length`), and `a H = 1`. A node at height
`i` covers at most `2 ^ i` leaves and at least one, so `⌈q / 2 ^ i⌉ ≤ a i ≤ q`; and the nodes at a
height are distinct and below `2 ^ (H - i)`, so `a i ≤ 2 ^ (H - i)`.
-/

namespace PQZcash.Hinoki.Complete.Opening

open PQZcash.Hinoki.Beep

/-! ## One height -/

/-- **Each node needs a sibling from the proof unless its sibling is the next node**: the
unpaired nodes and all the nodes are twice the parents. -/
theorem unpaired_add_length (ps : List ℕ) :
    unpaired ps + ps.length = 2 * (parentPositions ps).length := by
  rw [← parentsOf_eq]
  induction ps using parentsOf.induct with
  | case1 => rfl
  | case2 p => rfl
  | case3 p q ps hpair ih =>
    simp only [unpaired, parentsOf, hpair, and_self, ↓reduceIte, List.length_cons]
    omega
  | case4 p q ps hpair ih =>
    simp only [unpaired, parentsOf, hpair, ↓reduceIte, List.length_cons] at ih ⊢
    omega

/-- The unpaired nodes are some of the nodes. -/
theorem unpaired_le_length (ps : List ℕ) : unpaired ps ≤ ps.length := by
  induction ps using parentsOf.induct with
  | case1 => exact le_refl _
  | case2 p => exact le_refl _
  | case3 p q ps hpair ih =>
    simp only [unpaired, hpair, and_self, ↓reduceIte, List.length_cons]
    omega
  | case4 p q ps hpair ih =>
    simp only [unpaired, hpair, ↓reduceIte, List.length_cons] at ih ⊢
    omega

/-! ## All the heights -/

/-- **The siblings over all the heights**: for a tree of height `h + 1`, the siblings and the
queried leaves are twice the nodes at the top, plus the nodes at the heights from 1 to `h`. -/
theorem siblingCount_add_length : ∀ (h : ℕ) (ps : List ℕ),
    siblingCount (h + 1) ps + ps.length
      = 2 * (parentPositions^[h + 1] ps).length
        + ((List.range h).map fun i => (parentPositions^[i + 1] ps).length).sum
  | 0, ps => by
    simp only [siblingCount, List.range_zero, List.map_nil, List.sum_nil,
      Nat.add_zero]
    exact unpaired_add_length ps
  | h + 1, ps => by
    have ih := siblingCount_add_length h (parentPositions ps)
    have hone := unpaired_add_length ps
    rw [siblingCount]
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [Function.comp_def, Function.iterate_succ_apply] at ih ⊢
    simp only [Function.iterate_zero_apply] at ih ⊢
    omega

/-! ## The nodes at a height -/

/-- **The nodes at each height of the walk increase and are below `2 ^ (H - i)`**, for queried
leaves that increase and are below `2 ^ H`. -/
theorem iterate_parentPositions {H : ℕ} {ps : List ℕ} (hinc : ps.Pairwise (· < ·))
    (hlt : ∀ p ∈ ps, p < 2 ^ H) :
    ∀ i ≤ H, (parentPositions^[i] ps).Pairwise (· < ·)
      ∧ ∀ x ∈ parentPositions^[i] ps, x < 2 ^ (H - i)
  | 0, _ => ⟨hinc, by simpa using hlt⟩
  | i + 1, hi => by
    obtain ⟨hinc', hlt'⟩ := iterate_parentPositions hinc hlt i (by omega)
    rw [Function.iterate_succ_apply', ← parentsOf_eq]
    refine ⟨pairwise_parentsOf hinc', fun x hx => ?_⟩
    obtain ⟨p, hp, rfl⟩ := mem_parentsOf hx
    have h := hlt' p hp
    have hpow : 2 ^ (H - i) = 2 * 2 ^ (H - (i + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    omega

/-- **The nodes at a height are at most the queried leaves and at least their share**: a node at
height `i` covers at most `2 ^ i` of them. -/
theorem length_iterate_bounds (ps : List ℕ) :
    ∀ i, (parentPositions^[i] ps).length ≤ ps.length
      ∧ ps.length ≤ (parentPositions^[i] ps).length * 2 ^ i
  | 0 => by simp
  | i + 1 => by
    obtain ⟨hle, hge⟩ := length_iterate_bounds ps i
    have hone := unpaired_add_length (parentPositions^[i] ps)
    have hu := unpaired_le_length (parentPositions^[i] ps)
    rw [Function.iterate_succ_apply', pow_succ]
    have hhalf : (parentPositions^[i] ps).length
        ≤ 2 * (parentPositions (parentPositions^[i] ps)).length := by omega
    refine ⟨by omega, ?_⟩
    calc ps.length ≤ (parentPositions^[i] ps).length * 2 ^ i := hge
      _ ≤ (2 * (parentPositions (parentPositions^[i] ps)).length) * 2 ^ i :=
          Nat.mul_le_mul_right _ hhalf
      _ = (parentPositions (parentPositions^[i] ps)).length * (2 ^ i * 2) := by ring

/-- A walk from a leaf ends at one node. -/
theorem length_iterate_top {H : ℕ} {ps : List ℕ} (hne : ps ≠ []) (hinc : ps.Pairwise (· < ·))
    (hlt : ∀ p ∈ ps, p < 2 ^ H) : (parentPositions^[H] ps).length = 1 := by
  obtain ⟨hinc', hlt'⟩ := iterate_parentPositions hinc hlt H le_rfl
  have hle := length_le_of_pairwise hinc' (n := 1) (fun x hx => by
    have := hlt' x hx
    simpa using this)
  have hne' : parentPositions^[H] ps ≠ [] := by
    clear hinc hlt hinc' hlt' hle
    induction H generalizing ps with
    | zero => simpa using hne
    | succ H ih =>
      rw [Function.iterate_succ_apply]
      exact ih (by rw [← parentsOf_eq]; exact parentsOf_ne_nil hne)
  have hpos := List.length_pos_of_ne_nil hne'
  omega

/-! ## The bounds of the key -/

/-- **The siblings that the walk reads are within the key's bounds** (`Beep.siblingBounds`), for
queried leaves that increase, are below `2 ^ H` with `H ≥ 1`, and are not none. -/
theorem siblingCount_mem_bounds {H : ℕ} (hH : 1 ≤ H) {ps : List ℕ} (hne : ps ≠ [])
    (hinc : ps.Pairwise (· < ·)) (hlt : ∀ p ∈ ps, p < 2 ^ H) :
    (siblingBounds ps.length (2 ^ H)).least ≤ siblingCount H ps
      ∧ siblingCount H ps ≤ (siblingBounds ps.length (2 ^ H)).greatest := by
  obtain ⟨h, rfl⟩ : ∃ h, H = h + 1 := ⟨H - 1, by omega⟩
  have hcount := siblingCount_add_length h ps
  have htop := length_iterate_top hne hinc hlt
  rw [htop] at hcount
  have hlog : (2 ^ (h + 1)).log2 = h + 1 := Nat.log2_two_pow
  simp only [siblingBounds, hlog, Nat.add_sub_cancel, List.map_map]
  have hlower : ((List.range h).map fun i => divCeil ps.length (2 ^ (i + 1))).sum
      ≤ ((List.range h).map fun i => (parentPositions^[i + 1] ps).length).sum := by
    refine List.sum_le_sum (fun i _ => ?_)
    exact Johnson.divCeil_le (Nat.two_pow_pos _) (length_iterate_bounds ps (i + 1)).2
  have hupper : ((List.range h).map fun i => (parentPositions^[i + 1] ps).length).sum
      ≤ ((List.range h).map fun i => min ps.length (2 ^ (h + 1) >>> (i + 1))).sum := by
    refine List.sum_le_sum (fun i hi => ?_)
    rw [List.mem_range] at hi
    refine le_min (length_iterate_bounds ps (i + 1)).1 ?_
    obtain ⟨hinc', hlt'⟩ := iterate_parentPositions hinc hlt (i + 1) (by omega)
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_div (by omega) (by norm_num)]
    exact length_le_of_pairwise hinc' hlt'
  simp only [Function.comp_def]
  omega

end PQZcash.Hinoki.Complete.Opening
