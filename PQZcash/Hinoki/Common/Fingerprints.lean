module

public import PQZcash.Hinoki.Bitz.Fingerprint.Count
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Steps

@[expose] public section

/-!
# The BitZ reduction using all passing divisors

The three fingerprint equations imply divisibility even when the sampled
moduli are composite. Count passing divisors of the residual directly.
The residual is already determined when the masked quotient is absorbed.
-/

namespace PQZcash.Hinoki.Common

open PQZcash.Fields PQZcash.Fields.Fp64 PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open CompElliptic.Fields.Pasta (Fp)
open PQZcash.Hinoki.Composition RingSwitch.Join RingSwitch.Packing
open Bitz Bitz.Join

def target (r : ℤ) (p : ℕ) : Prop :=
  r ≠ 0 ∧ |r| < 2 ^ 280 ∧ Fingerprint.Passes p ∧ (p : ℤ) ∣ r

theorem target_count (r : ℤ) :
    {p : Fin (2 ^ 64) | target r p.val}.ncard ≤ Fingerprint.divisorBound := by
  classical
  let t := Finset.univ.filter fun p : Fin (2 ^ 64) => target r p.val
  have eq : {p : Fin (2 ^ 64) | target r p.val} = (t : Set (Fin (2 ^ 64))) := by
    ext
    simp [t]
  rw [eq, Set.ncard_coe_finset]
  obtain empty | ⟨p, hp⟩ := t.eq_empty_or_nonempty
  · simp [empty]
  obtain ⟨ne, lt, _⟩ := (Finset.mem_filter.mp hp).2
  have small : r.natAbs < 2 ^ 280 := by
    rw [← Int.ofNat_lt, Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat]
    exact lt
  rw [← Finset.card_image_of_injective t Fin.val_injective]
  refine Fingerprint.count (Int.natAbs_ne_zero.mpr ne) small ?_
  intro n hn
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨_, _, pass, dvd⟩ := (Finset.mem_filter.mp hq).2
  exact ⟨pass, Int.natCast_dvd.mp dvd⟩

def bitzHit (layout : BitzLayout) (s : Stages) (bit : ℕ → Bool) (masks : ℕ → F128) : Prop :=
  ProductTree.Hit (ProductTree.forestSets (Powers.new (· * ·)) layout
      s.reduction.exchange.messages masks
      (ProductTree.leafTable (Powers.new (· * ·)) layout
        (Inputs.of layout.grid s.pallas.claim s.bits.terminal s.proof.bits)
        s.reduction.exchange.messages bit))
    ∨ ∀ p ∈ s.reduction.exchange.messages.primes,
      target (Bridge.residual bit
        (pallasBridge layout (Inputs.of layout.grid s.pallas.claim s.bits.terminal s.proof.bits))
        layout.quotientStart s.reduction.exchange.messages.bridgeQuotient) p

/-- The bridge uses only the tests and range checks of the accepted run. -/
theorem bitSumcheckClaim_or_hit {O : blake3.Tables} {key : Key}
    {publicInputs : List (List Fp)} {s : Stages}
    (hrun : s.Reductions O key publicInputs) {layout : BitzLayout}
    (hlayout : key.bitz? = some layout) {message : List F128}
    (hclaim : BitzHolds layout s.reduction.claim message) :
    BitSumcheckClaim layout s.pallas.claim s.bits.terminal s.proof.bits.columns.toList
        (bitOf layout.endWord message)
      ∨ bitzHit layout s (bitOf layout.endWord message)
        (masksOf layout.endWord (wordOf message)) := by
  let bit := bitOf layout.endWord message
  obtain ⟨values, clear, sum⟩ := gridSum_of_bitzHolds hclaim
  have sized := sized_of_runs hlayout hrun.pallas hrun.bits
  rcases leafProducts_or_hit hlayout hrun.reduction bit
      (bitsOf layout.endWord (wordOf message)) (masksOf layout.endWord (wordOf message))
      sized values clear sum with leaves | hit
  swap
  · exact .inr (.inl hit)
  have columns : ∀ col ∈ s.proof.bits.columns.toList, col.toNat < 2 ^ layout.columnBits := by
    rw [(Bridge.keyLayout_of_bitz? hlayout).columnBits_eq]
    exact Bridge.columns_lt_of_bitSumcheckWithin hrun.bits
  let x := Inputs.of layout.grid s.pallas.claim s.bits.terminal s.proof.bits
  let m := s.reduction.exchange.messages
  by_cases eq : Bridge.residual bit (pallasBridge layout x) layout.quotientStart
      m.bridgeQuotient = 0
  · have terminal := Bridge.terminalHolds_of_leafProducts hlayout hrun.reduction bit columns leaves
    refine .inl ⟨holds_of_terminalHolds terminal (length_point_of_bitSumcheckWithin hlayout hrun.bits)
      (Bridge.keyLayout_of_bitz? hlayout).activeColumns_le ?_, ?_⟩
    · rw [Nat.mul_comm]
      exact sized.rounds
    · exact Bridge.recomposes_of_bridge layout layout.grid s.pallas.claim s.bits.terminal
        s.proof.bits bit _ columns ((Bridge.residual_eq_zero_iff bit _ _ _).mp eq)
  refine .inr (.inr fun p hp => ?_)
  obtain ⟨read, _⟩ := Key.of_bitzReductionWithin hlayout hrun.reduction
  obtain ⟨test, lo, hi⟩ := read.primes p hp
  exact ⟨eq, Bridge.abs_residual_lt_of_bitz hlayout hrun.reduction bit _, ⟨lo, hi, test⟩,
    Bridge.dvd_residual_of_fingerprints hlayout hrun.reduction bit
      (fun l hl => leaves.congruences l (Array.mem_append_left _ hl)) p hp⟩

end PQZcash.Hinoki.Common
