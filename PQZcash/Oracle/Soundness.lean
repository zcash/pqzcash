module

public import PQZcash.Oracle.Breaks

@[expose] public section

/-!
# A verifier that takes its challenges from oracles

A verifier that is made non-interactive by Fiat–Shamir samples each challenge by a query to an
oracle. This file has the game that the soundness of such a verifier is a probability of.

## The setting

An adversary is a computation with the oracles that outputs a statement and a proof. The
verifier is a computation with the same oracles that takes the two and decides.
`soundnessGame` runs one after the other, and gives an `Outcome`: the statement, the proof and
the decision. Its budget is the sum of the two budgets (`QueryBound.soundnessGame`).

## What is proved

Against fixed functions the game gives the adversary's output and the verifier's decision on it
(`runTables_soundnessGame`), and it makes the adversary's queries and then the verifier's
(`queries_soundnessGame`). No probability is bounded here.
-/

namespace PQZcash.Oracle

open Finset MeasureTheory
open scoped ENNReal

variable {ι : Type*} {spec : OracleSpec ι}

namespace MultiOracleComp

variable {σ π : Type}

/-! ## The game -/

/-- What a run of the game of soundness gives: what the adversary output, and what the verifier
decided on it. -/
structure Outcome (σ π : Type) where
  /-- The statement that the adversary output. -/
  statement : σ
  /-- The proof that the adversary output. -/
  proof : π
  /-- Whether the verifier accepted the proof for the statement. -/
  accepted : Bool

/-- **The game of soundness.** The adversary outputs a statement and a proof, and the verifier
decides. The result is the statement, the proof and the decision. -/
def soundnessGame (A : MultiOracleComp spec (σ × π)) (V : σ → π → MultiOracleComp spec Bool) :
    MultiOracleComp spec (Outcome σ π) :=
  A >>= fun out => V out.1 out.2 >>= fun accepted => Pure.pure ⟨out.1, out.2, accepted⟩

/-- What the game computes, against fixed functions: the adversary's output, and the verifier's
decision on it. -/
theorem runTables_soundnessGame (O : spec.Tables) (A : MultiOracleComp spec (σ × π))
    (V : σ → π → MultiOracleComp spec Bool) :
    (soundnessGame A V).runTables O
      = ⟨(A.runTables O).1, (A.runTables O).2,
        (V (A.runTables O).1 (A.runTables O).2).runTables O⟩ := by
  simp [soundnessGame]

/-- The game makes the adversary's queries, and then the verifier's. -/
theorem queries_soundnessGame (O : spec.Tables) (A : MultiOracleComp spec (σ × π))
    (V : σ → π → MultiOracleComp spec Bool) :
    (soundnessGame A V).queries O
      = A.queries O ++ (V (A.runTables O).1 (A.runTables O).2).queries O := by
  simp [soundnessGame]

/-- **The budget of the game** is the adversary's and the verifier's together. -/
theorem QueryBound.soundnessGame [DecidableEq ι] {A : MultiOracleComp spec (σ × π)}
    {V : σ → π → MultiOracleComp spec Bool} {qA qV : ι → ℕ} (hA : A.QueryBound qA)
    (hV : ∀ s p, (V s p).QueryBound qV) :
    (MultiOracleComp.soundnessGame A V).QueryBound fun i => qA i + qV i := by
  refine hA.bind fun out => ?_
  exact ((hV out.1 out.2).bind fun accepted =>
    QueryBound.pure (Outcome.mk out.1 out.2 accepted) fun _ => 0).mono fun j =>
      Nat.le_of_eq (Nat.add_zero _)

variable [DecidableEq ι] [Fintype ι] [∀ i, DecidableEq (spec.domain i)]
  [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]

end MultiOracleComp

end PQZcash.Oracle
