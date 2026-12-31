module

public import PQZcash.Hinoki.Common.Bitz
public import PQZcash.Hinoki.Common.Pallas
public import PQZcash.Hinoki.Common.StageGame
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Tied

@[expose] public section

/-!
# Sharing the game's queries between transcript contexts

Binding prefetches use their own context. Each other query can be charged
to at most one of the circuit proof, BitZ, ring switch and opening contexts.
Pallas and the fp64 bit sumcheck share the circuit context. Their rates add
inside that context. Only binding and the pair events use the enlarged log.
-/

namespace PQZcash.Hinoki.Common

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Hinoki.Composition
open scoped NNRat ENNReal

variable {key : Key} {A : Adversary} {params : Parameters}

theorem ordered_counted {α : Type} {G : Blake3Comp α} (p : Beep.Policy)
    {q : Blake3Oracle → ℕ} (hq : G.QueryBound q) :
    (ordered p G).ChargeBound Counted (∑ i, q i) := by
  refine ChargeBound.intercept ?_ hq
  rintro ⟨i, input⟩
  cases i
  case transcript =>
    simp only [prefetch]
    split
    · exact ChargeBound.bind (chargeBound_samplePoints 2 rfl) fun _ => ChargeBound.pure () 0
    · exact ChargeBound.pure _ _
  all_goals exact ChargeBound.pure _ _

def sharedRate (c : Counts) (s : Schedule) : ℚ≥0 :=
  max (max (Class.sumError (circuitClasses c)) (bitzRate c))
    (max (Class.sumError (sixthClasses c)) s.openingRate)

def enlargedRate (s : Schedule) : ℚ≥0 := (s.term .binding).error

def wayHit (ways : List Way) (log : blake3.Log) : Prop := ∃ w ∈ ways, w.Bad log

def SharedHit (params : Parameters) (A : Adversary) (P : StageParts key)
    (hd : key.header.domain.length < 2 ^ 64) (log : blake3.Log) : Prop :=
  let M := stageModel params
  (wayHit (circuitWays (M := M) (A := A) P hd).ways log ∨
    wayHit (bitzWays (M := M) (A := A) P hd).ways log) ∨
  (wayHit (RingSwitchTie.sixthWays (M := M) (A := A) P hd).ways log ∨
    BodyHit key params (reader key params) log)

private theorem disjoint_le (a b c d : ℝ≥0∞) (log : blake3.Log) (x : blake3.Query) :
    (stageCharge .circuitProof a log x + stageCharge .fp64Reduction b log x) +
      (stageCharge .ringSwitch c log x + stageCharge .opening d log x) ≤
      max (max a b) (max c d) := by
  cases eq : stageOf log x with
  | none => simp [stageCharge, eq]
  | some k =>
    cases k <;> simp [stageCharge, eq]

theorem shared_prob_le (P : StageParts key) (hd : key.header.domain.length < 2 ^ 64)
    (hp : parameters? key = some params) (hc : params.schedule.workFits = true)
    {q : Blake3Oracle → ℕ} (hq : (game key A).QueryBound q) :
    ((orderedGame key A params).runRandom []).toOuterMeasure
      {y | SharedHit params A P hd y.2} ≤
      bound ((∑ i, q i : ℕ) * sharedRate P.counts params.schedule) := by
  let M := stageModel params
  have circuit := Way.charged_of_ofStage (circuitWays_stage (M := M) (A := A) P hd)
  have bitz := bitzWays_charged (M := M) (A := A) P hd
  have ringSwitch := Way.charged_of_ofStage
    (RingSwitchTie.sixthWays_stage (M := M) (A := A) P hd)
  have opening := body_charged hp (reader key params) hc
  rw [bound_mul, bound_natCast, sharedRate, bound_max, bound_max, bound_max]
  refine ((circuit.or bitz).or (ringSwitch.or opening)).prob_le (P := Counted)
    ?_ ?_ (ordered_counted _ hq)
  · intro log x _ _ _
    rw [(circuitWays (M := M) (A := A) P hd).terms_eq,
      (RingSwitchTie.sixthWays (M := M) (A := A) P hd).terms_eq]
    exact disjoint_le _ _ _ _ _ _
  · intro log x _ _ hx
    simp only [stageCharge, stageOf_of_not_counted hx log, reduceCtorEq,
      Option.some.injEq, ↓reduceIte, add_zero]

end PQZcash.Hinoki.Common
