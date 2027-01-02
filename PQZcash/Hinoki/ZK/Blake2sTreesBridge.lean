module

public import PQZcash.Hinoki.ZK.Blake2sTrees
public import PQZcash.Hinoki.ZK.Blake2sBridge
public import PQZcash.Hinoki.ZK.FiatShamirTreesBridge

@[expose] public section

/-!
# The messages of a game in rounds, cut in two stages

The encoded messages of a prover in rounds, for a transcript whose rounds are cut in stages: the
messages of a later stage are those of the whole run, shifted. `Blake2sOpenBridge.lean` uses this
for the three stages of the format with an early opening. It is the analogue for stages of
`Blake2sBridge.lean`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

section Reading

variable {M Z Ω : Type}

/-- The encoded messages of the rounds of a prover are `msgsFrom`. -/
theorem map_ser_rounds (ser : M → List UInt8) (G : Rounds.Prover Ω Block M Z) (ω : Ω)
    (pre tail : List Block) :
    ((G.rounds ω pre tail).map fun e => ser e.1) =
      msgsFrom (fun bs => ser (G.msg ω bs)) pre tail := by
  induction tail generalizing pre with
  | nil => rfl
  | cons b tail ih => rw [Rounds.Prover.rounds, List.map_cons, msgsFrom, ih]

/-- The messages of rounds after the blocks `b₁`, for messages that read `b₁` first. -/
theorem msgsFrom_shift (msg : List Block → List UInt8) (b₁ pre tail : List Block) :
    msgsFrom (fun bs => msg (b₁ ++ bs)) pre tail = msgsFrom msg (b₁ ++ pre) tail := by
  induction tail generalizing pre with
  | nil => rfl
  | cons b tail ih => rw [msgsFrom, msgsFrom, ih, List.append_assoc]

/-- The encoded messages of the rounds after the blocks `b₁`. -/
theorem map_ser_rounds_shift (ser : M → List UInt8) (G : Rounds.Prover Ω Block M Z) (ω : Ω)
    (b₁ b₂ : List Block) :
    ((G.rounds ω b₁ b₂).map fun e => ser e.1) =
      msgsFrom (fun bs => ser (G.msg ω (b₁ ++ bs))) [] b₂ := by
  rw [map_ser_rounds, msgsFrom_shift (fun bs => ser (G.msg ω bs)) b₁ [] b₂, List.append_nil]

end Reading

end PQZcash.Hinoki.ZK
