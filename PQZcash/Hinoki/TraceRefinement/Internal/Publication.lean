module
public import PQZcash.Hinoki.TraceRefinement.Internal.Seeded
public import PQZcash.Hinoki.ZK.SharedOracle

@[expose] public section

/-!
# From one seeded attempt to the release comparison

First remove the length-one retry loop in the actual definition of the
model game. This leaves independent draws of the state and salt seed,
followed by one computation sharing the observer's oracle cache.

The comparison below quantifies over a second oracle program producing
bytes. It needs matching bytes under a fixed public grouping for every
supported draw and table on which the checked program succeeds. A concrete
capture witnesses this equality at its own effects via `fixed_publication`.
An arbitrary oracle table need not use concrete BLAKE2s. Identifying Rust
and its randomness with such a program is a separate proof obligation.
-/

namespace PQZcash.Hinoki.TraceRefinement.Internal.Fixed
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp ZK Spec
open ZK.Release

variable {h₁ h₂ : ℕ} {lay : Layout₃ h₁ h₂}
  {paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest}
  {Ω Aux γ : Type}
  (P : FSProver₃ (blake2sLayoutFormat₃ lay paths₁ paths₂) Ω)
  (S : OpenRules Ω Block) (good : Blake2sView₃ h₁ h₂ → Bool)
  (μ : PMF Ω) (pre : Blake2sComp Aux)

local notation "F" => blake2sPlainLayoutFormat₃ lay paths₁ paths₂
local notation "checked" => fsPlainSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest)
  plainLeafBytes plainSeedInput (saltBlocks h₂) (plainSaltExpand h₂)
  (plainLayoutProver P) S 1 μ good pre

/-- One attempt in the seeded game has the law of the fixed program on
random tables, with a fresh independent seed and no retry. -/
theorem observe_law (post : Option Blake2sPlainProof₃ → Aux → Blake2sComp γ) :
    checked post = (prodLaw μ (uniform Digest)).bind fun r =>
      ((observe P S good r.1 r.2 pre post).runRandom []).map fun y => some y.1 := by
  simp only [fsPlainSeededGame, seededGame, piLaw, PMF.pure_map, PMF.bind_bind, PMF.pure_bind,
    Fin.cons_zero, prodLaw_bind, retryLoop, twoPhase_eq, ProgComp.run_bind, seededTry,
    ProgComp.run, ProgComp.run_lift, PMF.bind_map, runRandom_bind,
    observe, one, stream, PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun d => congrArg _ (funext fun y =>
    congrArg _ (funext fun bs => congrArg _ (funext fun o => ?_))))
  obtain ⟨_ | v, log⟩ := o <;> simp [ProgComp.run, PMF.pure_bind]

/-- The proposed byte prover uses the same coins as the model. It may make
different queries and has no obligation to perform the public check. -/
def bytesObserver (prover : Ω → Digest → Blake2sComp (Option ByteArray))
    (post : Option ByteArray → Aux → Blake2sComp γ) (r : Ω × Digest) :
    Blake2sComp γ := do
  let a ← pre
  let out ← prover r.1 r.2
  post out a

/-- On each successful script, both programs must publish the same bytes.
The grouping is fixed independently of the draw. Requiring a concrete-hash
capture here would exclude general random-oracle tables. Satisfiability is
not shown: no theorem exhibits a byte prover and a grouping for which this
holds, alone or jointly with a circuit record and `Satisfies x w`. It fails
whenever `encodeObservation` returns `none` on a successful script. -/
def MatchesPublication (prover : Ω → Digest → Blake2sComp (Option ByteArray))
    (g : Grouping) : Prop :=
  ∀ r ∈ (prodLaw μ (uniform Digest)).support, ∀ (O : blake2s.Tables) b₁ b₂ b₃,
    Steps P S good O r.1 (derived O h₂ r.2) b₁ b₂ b₃ →
    ∃ bytes, (prover r.1 r.2).runTables O = some bytes ∧
      encodeObservation (g.apply (projected P O r.1 (derived O h₂ r.2) b₁ b₂ b₃)) = some bytes

/-- An aligned capture supplies precisely the byte equality at its own
fixed effects. This is one instance of the obligation in `MatchesPublication`. -/
theorem capture_bytes (O : blake2s.Tables) (ω : Ω) (seed : Digest)
    {t : KeyTrace} {run : Run} (accepted : checkCapture t run = .ok ())
    {b₁ b₂ b₃} (steps : Steps P S good O ω (derived O h₂ seed) b₁ b₂ b₃)
    (g : Grouping)
    (link : ∀ w v, decodeWire run.wire = .ok w → Public.normalize run.events w = .ok v →
      Aligned g (projected P O ω (derived O h₂ seed) b₁ b₂ b₃) v) :
    encodeObservation (g.apply (projected P O ω (derived O h₂ seed) b₁ b₂ b₃)) =
      some run.result := by
  have h := fixed_publication P S good O ω accepted steps g link
  rw [attempt_eq P S good O ω steps] at h
  exact h

/-- The fixed-table premise suffices for the exact coupling used in the
two one-shot profile bounds. Both observers may query before and after the
proof. The proposed prover is unrestricted on checked rejections. -/
theorem agrees_of_publications (prover : Ω → Digest → Blake2sComp (Option ByteArray))
    (post : Option ByteArray → Aux → Blake2sComp γ) (g : Grouping)
    (matchesWire : MatchesPublication P S good μ prover g) :
    Agrees ((prodLaw μ (uniform Digest)).bind fun r =>
      ((bytesObserver pre prover post r).runRandom []).map fun y => some y.1)
      (checked (mark fun o => post (o.bind fun y => encodeObservation (g.apply y)))) := by
  rw [observe_law]
  apply agrees_of_tables
  intro r hr O
  have h := (observe_history P S good O r.1 r.2 pre
    (mark fun o => post (o.bind fun y => encodeObservation (g.apply y)))).1
  simp only [h, mark, runTables_bind, runTables, bytesObserver]
  cases ho : attempt P S good O r.1 (derived O h₂ r.2) with
  | none => simp
  | some o =>
    obtain ⟨b₁,b₂,b₃,steps,rfl⟩ := (attempt_iff P S good O r.1 _ o).mp ho
    obtain ⟨bytes,out,wire⟩ := matchesWire r hr O b₁ b₂ b₃ steps
    simp [wire, out]

end PQZcash.Hinoki.TraceRefinement.Internal.Fixed
