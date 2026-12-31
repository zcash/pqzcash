module

public import PQZcash.Hinoki.ZK.RecoveryRomWork
public import PQZcash.Hinoki.ZK.SearchTapeComplete

@[expose] public section

/-!
# Completeness of an attempt of Recovery with proofs of work

`SearchTapeComplete.lean` bounds the probability that an attempt with searches fails by that
of the attempt without searches plus the probability that a search reaches its cap. This file
states it for the hashed prover `workProver₃` of Recovery and the prover `fullProver₃`
without searches.

## Results

* `Recovery.recovery_work_sim_fail_prob_le`: the simulator with searches returns no view with
  the probability of `sqSimView₃` plus that of a search at its cap.

## Scope

This is completeness of one attempt of the designed prover, and no part of the
zero-knowledge statements. The probability that an attempt of `fullProver₃` fails is not
bounded here. The sites of the searches are hypotheses on the schedules: no schedule is
shown to be that of the Rust.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open scoped ENNReal

namespace Recovery

open Schedule LayoutS Disclosures Interactive CompactS Checks

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} {k : ℕ}
  (E : Decoder p Fp Fq2 Stmt HC Hd header G (Fin k → Block)) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128))
  (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
  (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
    (Data p P.witnessWords))
  (Sat : Stmt → Wit → Prop) {h₁ h₂ : ℕ} (R R₀ : Rules₃)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  (Kc : ColumnCode F128 G Hd (Fin G.groups → Fin k → Block) (2 ^ h₁) (2 ^ h₂))
  (ws₁ ws₂ ws₃ : List ℕ) (st₁ st₂ st₃ : List (WStep Block))

section Simulator

variable {Kc}

variable [chk : PublicCheck S] in
/-- `recovery_work_sim_fail_prob_le` for the check of a `PublicCheck`: the same statement with
`Decoder.goodChk` in place of `Decoder.good`. `recovery_work_sim_fail_prob_le` is the case
`PublicCheck.pruned`. -/
theorem recovery_work_sim_fail_chk_prob_le
    (Rd : ColumnReader Kc E.frame fun pub => D.extend ((replay (Why := Why) P header).query pub))
    (d₂ d₃ : List Block → Bool) (K₁ K₂ K₃ : ℕ) (x : Stmt) (hn₁ : coinCount st₁ = ws₁.sum)
    (hn₂ : coinCount st₂ = ws₂.sum) (hn₃ : coinCount st₃ = ws₃.sum)
    (hK₁ : searchBlocks st₁ ≤ K₁) (hK₂ : searchBlocks st₂ ≤ K₂)
    (hK₃ : searchBlocks st₃ ≤ K₃) :
    ((uniform (SimRand S E × Tapes₃ Block K₁ K₂ K₃)).map
        (workSimViewChk₃ E Why D piv ser serO ws₁ ws₂ ws₃ st₁ st₂ st₃ Rd d₂ d₃ K₁ K₂ K₃
          x)).toOuterMeasure {none} ≤
      ((uniform (SimRand S E)).map
        (sqSimViewChk₃ E Why D piv ser serO ws₁ ws₂ ws₃ Rd d₂ d₃ x)).toOuterMeasure {none} +
        (overflowBound st₁ + (overflowBound st₂ + overflowBound st₃)) :=
  weaveSim_fail_prob_le st₁ st₂ st₃ hn₁ hn₂ hn₃ K₁ K₂ K₃ hK₁ hK₂ hK₃
    (sqSimViewChk₃ E Why D piv ser serO ws₁ ws₂ ws₃ Rd d₂ d₃ x)

/-- **The simulator of Recovery with searches returns no view with the probability of the
simulator without them, plus that of a search at its cap.** `weaveSim_fail_prob_le` for
`workSimView₃` and `sqSimView₃`, for any column reader. Conditional on `hn₁`, `hn₂`, `hn₃`, the
schedule of a stage has one `coin` round for each of its squeezes; and on `hK₁`, `hK₂`,
`hK₃`, a stage has a block for the digest and every answer of each of its searches. -/
theorem recovery_work_sim_fail_prob_le
    (Rd : ColumnReader Kc E.frame fun pub => D.extend ((replay (Why := Why) P header).query pub))
    (d₂ d₃ : List Block → Bool) (K₁ K₂ K₃ : ℕ) (x : Stmt) (hn₁ : coinCount st₁ = ws₁.sum)
    (hn₂ : coinCount st₂ = ws₂.sum) (hn₃ : coinCount st₃ = ws₃.sum)
    (hK₁ : searchBlocks st₁ ≤ K₁) (hK₂ : searchBlocks st₂ ≤ K₂)
    (hK₃ : searchBlocks st₃ ≤ K₃) :
    ((uniform (SimRand S E × Tapes₃ Block K₁ K₂ K₃)).map
        (workSimView₃ E Why D piv ser serO ws₁ ws₂ ws₃ st₁ st₂ st₃ Rd d₂ d₃ K₁ K₂ K₃
          x)).toOuterMeasure {none} ≤
      ((uniform (SimRand S E)).map
        (sqSimView₃ E Why D piv ser serO ws₁ ws₂ ws₃ Rd d₂ d₃ x)).toOuterMeasure {none} +
        (overflowBound st₁ + (overflowBound st₂ + overflowBound st₃)) :=
  recovery_work_sim_fail_chk_prob_le (chk := PublicCheck.pruned S) E Why D piv ser serO ws₁ ws₂ ws₃
    st₁ st₂ st₃ Rd d₂ d₃ K₁ K₂ K₃ x hn₁ hn₂ hn₃ hK₁ hK₂ hK₃

end Simulator

end Recovery

end PQZcash.Hinoki.ZK
