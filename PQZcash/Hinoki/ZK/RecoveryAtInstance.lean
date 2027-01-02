module

public import PQZcash.Hinoki.ZK.RecoveryFinal

@[expose] public section

/-!
# The hypotheses of the final corollary hold together at the geometry of Recovery

`Recovery.recovery_final_rom_numeric_successOnly_finite_security` (`RecoveryFinal.lean`) has
hypotheses about the key, the compiled circuit, the header reading and the encodings. This
file gives one choice of all of them, at the geometry `Geometry.recovery`, the profile
`Profile.recovery [2, 3, 4, 5, 3] 0`, the Pallas base field, the schedule
`recoveryWorkChains 128 recoveryBits` and the address `W = 3703040` of the fixture, for which
every hypothesis is proved. So the hypotheses do not contradict each other at these sizes.

The instance is artificial, and it is a consistency check only. The statement and the witness
are `Unit` and the relation is `True`, the circuit constrains nothing, and every encoding is
empty: the docstring of `FinalInstanceStatement` lists each choice. With one witness there is
nothing to hide, so the conclusion carries no information about a secret. The instance does
not show that `hread`, `hcirc` or `hrel` hold for a circuit that constrains anything. That its
real game publishes a proof is in `RecoveryAtInstancePublish.lean`, not here.

## Results

* `FinalInstance.FinalInstanceStatement`: the conclusion of the numeric final corollary at
  the artificial key.
* `FinalInstance.recovery_final_instance_rom_numeric_successOnly_finite_security`: it holds
  for every trace-dual basis; the proof discharges every hypothesis of the corollary.
* `FinalInstance.exists_recovery_final_rom_numeric_successOnly_finite_security`: there is such
  a basis.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

namespace FinalInstance

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  CompElliptic.Fields.Pasta
open scoped ENNReal

/-- The canonical representatives of the Pallas base field: `ZMod.val`. -/
def pallasCanon : Canon PallasBaseField PALLAS_BASE_CARD where
  val := ZMod.val
  val_lt := fun x => ZMod.val_lt x
  cast_val := fun x => ZMod.natCast_zmod_val x
  unique := fun a x h => by subst h; exact (ZMod.val_natCast _ a).symm

/-- The binary circuit with no gate, no product and no binding. It constrains nothing. -/
def emptyCircuit : Circuit F128 where
  gates := 0
  products := 0
  gateOf := id
  linear := fun _ => ⟨0, 0⟩
  left := fun _ => ⟨0, 0⟩
  right := fun _ => ⟨0, 0⟩
  bindings := 0
  binding := fun _ => ⟨0, 0⟩

section Instance

variable (basis dual : Fin 128 → F128) (rho : F128) {Aux γ : Type}

local notation "𝔯" => (finalRealGame (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit)
  (slackBits := 0) (pointsReading (Stmt := Unit) Geometry.recovery) (fun _ => 0) Unit 3703040
  29853 7 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 (fun _ _ _ => false)
  pallasCanon 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩)
  (fun _ => emptyCircuit) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => [])
  (fun _ => []) (fun _ => []) [] [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
  (fun _ => []))

local notation "𝔰" => (finalSimGame (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit)
  (slackBits := 0) (pointsReading (Stmt := Unit) Geometry.recovery) (fun _ => 0) Unit 3703040
  29853 7 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 (fun _ _ _ => false)
  pallasCanon 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩)
  (fun _ => emptyCircuit) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => [])
  (fun _ => []) (fun _ => []) [] [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
  (fun _ => []))

/-- The statement of the artificial instance: the real game and the simulated game of the
final corollary, at the choices below, are within `1 / 2 ^ 150`, for the cap `c` and the
observer `pre`, `post`.

What is that of Recovery: the geometry `Geometry.recovery`, the profile
`Profile.recovery [2, 3, 4, 5, 3] 0`, the placement `recoveryS`, the pivots, the opening, the
schedule `recoveryWorkChains 128 recoveryBits` with its 414 searches, the Pallas base field,
the first pad address `W = 3703040` of the fixture, `29853` witness words and words of
`2 ^ 7` bits.

What is artificial.

* The statement and the witness are `Unit`, and the relation is `True`. There is one witness.
* The binary circuit is `emptyCircuit` for every context, and its weights are zero.
* The Pallas side has no slot and no limb, and its gate is zero at every equation point.
* The bits `data x w` of the witness are all `false`.
* The header reading is `pointsReading`: the header that the final corollary extends by the
  two binding points is itself two field elements read from two blocks, and nothing else.
* The statement bytes, the head (so the order of upstream `main`), the headers of the three
  chains, the framing and the encodings of the messages are empty lists, and so are the Merkle
  paths.
* The quadratic coefficient of the field of the Pallas sum-check is `0`, the generator is
  `1`, and `Why` is `Unit`.
* The basis `basis`, `dual`, `rho` is any trace-dual basis; it is not that of the Rust. -/
def FinalInstanceStatement (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) : Prop :=
  EventClose (𝔯 (fun _ _ => True) le_rfl () () c pre post) (𝔰 le_rfl () c pre post)
    (1 / 2 ^ 150)

/-- **The final corollary at the artificial key, with no hypothesis but the trace-dual basis,
the cap and the budgets of the observer.** For a trace-dual basis, at most `2 ^ 10` attempts
and an observer that asks each oracle at most `2 ^ 64` times in each phase,
`FinalInstanceStatement` holds. The proof applies
`recovery_final_rom_numeric_successOnly_finite_security` and proves each of its other
hypotheses for the choices listed at `FinalInstanceStatement`, so those hypotheses hold
together at the geometry of Recovery.

It is a consistency check. `hread`, `hcirc` and `hrel` hold here because the circuit has no
gate and the Pallas gate is zero; nothing follows for a circuit that constrains its bits. -/
theorem recovery_final_instance_rom_numeric_successOnly_finite_security
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {c : ℕ}
    (hc : c ≤ 2 ^ 10) {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hq₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hq₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    FinalInstanceStatement basis dual rho c pre post := by
  have Ft := recovery_fits_fixture (groups := [2, 3, 4, 5, 3]) (slackBits := 0) (W := 3703040)
    (by norm_num) (by norm_num)
  have hend : (recoveryAddresses 3703040).endBit ≤ 29853 * 2 ^ 7 := by
    rw [recoveryAddresses_endWord 3703040 (by norm_num) (by norm_num)]
    norm_num
  exact recovery_final_rom_numeric_successOnly_finite_security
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
    (by simp) (by simp) (by simp) (by simp) (x := ()) (w := ()) trivial hc hpre hpost hq₁ hq₃

end Instance

/-- **The hypotheses of the final corollary hold together at the geometry of Recovery.**
There is a trace-dual basis for which `FinalInstanceStatement` holds for every cap
`c ≤ 2 ^ 10` and every observer that asks each oracle at most `2 ^ 64` times in each phase.
The basis is that of `Checks.exists_dualBasis`, so it is not computed.

It is a consistency check of the hypotheses of
`recovery_final_rom_numeric_successOnly_finite_security` and nothing more: the key is
artificial in every way listed at `FinalInstanceStatement`, there is one witness, and nothing
is shown about a circuit that constrains its bits. That the real game publishes is
`recovery_final_instance_exhaustion_tier2_prob_le` (`RecoveryAtInstancePublish.lean`). -/
theorem exists_recovery_final_rom_numeric_successOnly_finite_security :
    ∃ (basis dual : Fin 128 → F128) (rho : F128),
      DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho ∧
        ∀ {Aux γ : Type} {c : ℕ}, c ≤ 2 ^ 10 → ∀ {q₁ q₃ : Blake2sOracle → ℕ}
          {pre : Blake2sComp Aux} {post : Option Blake2sProof₃ → Aux → Blake2sComp γ},
          pre.QueryBound q₁ → (∀ o aux, (post o aux).QueryBound q₃) → (∀ j, q₁ j ≤ 2 ^ 64) →
          (∀ j, q₃ j ≤ 2 ^ 64) → FinalInstanceStatement basis dual rho c pre post := by
  obtain ⟨basis, dual, rho, D, -⟩ := exists_dualBasis (B := F128) (n := 128) F128.card
  exact ⟨basis, dual, rho, D, fun hc _ _ _ _ hpre hpost hq₁ hq₃ =>
    recovery_final_instance_rom_numeric_successOnly_finite_security basis dual rho D hc hpre
      hpost hq₁ hq₃⟩

end FinalInstance

end Recovery

end PQZcash.Hinoki.ZK
