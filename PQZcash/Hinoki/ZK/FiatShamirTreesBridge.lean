module

public import PQZcash.Hinoki.ZK.FiatShamirTrees
public import PQZcash.Hinoki.ZK.FiatShamirBridge

@[expose] public section

/-!
# Lemmas on a game in rounds that is cut in stages

The game in rounds is the one of `Rounds.lean`: `n₁ + n₂` rounds on one tape of challenges. A
commitment falls after round `n₁`. This file has what the bridges to a hashed prover with several
commitments use.

* `Rounds.Prover.drop_rounds`: the rounds after a cut are the last entries of the rounds of the
  whole tape.
* `uniform_fin_append`: two uniform tapes, one after the other, are a uniform tape.
* `forgetView_comp`: what is kept of the image of a view in rounds is the image of what is kept.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

/-- The last rounds of a transcript are the transcript of the last challenges after the
first. -/
theorem Rounds.Prover.drop_rounds {Ω C M Z : Type*} (G : Rounds.Prover Ω C M Z) (ω : Ω)
    (pre tail : List C) (i : ℕ) :
    (G.rounds ω pre tail).drop i = G.rounds ω (pre ++ tail.take i) (tail.drop i) := by
  induction tail generalizing pre i with
  | nil => simp [Rounds.Prover.rounds]
  | cons c t ih =>
    cases i with
    | zero => simp [Rounds.Prover.rounds]
    | succ i => simp [Rounds.Prover.rounds, ih, List.append_assoc]

/-- A uniform tape of `n₁ + n₂` blocks is a uniform tape of `n₁` blocks and an independent
uniform tape of `n₂` blocks. -/
theorem uniform_fin_append {C γ : Type*} [Fintype C] [Nonempty C] (n₁ n₂ : ℕ)
    (f : (Fin (n₁ + n₂) → C) → γ) :
    ((uniform (Fin n₁ → C)).bind fun b₁ =>
      (uniform (Fin n₂ → C)).map fun b₂ => f (Fin.append b₁ b₂)) =
      (uniform (Fin (n₁ + n₂) → C)).map f := by
  rw [← prodLaw_map (uniform (Fin n₁ → C)) (uniform (Fin n₂ → C))
    (fun p => f (Fin.append p.1 p.2)), prodLaw_uniform, ← map_uniform_equiv (Fin.appendEquiv n₁ n₂),
    PMF.map_comp]
  rfl

section Bridge

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ : ι}
  {Salt Row V Tr₁ Tr₂ R₁ R₂ Out : Type} {m₁ m₂ : ℕ} {M Z Ω : Type}

variable {F : FSFormat₂ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂}

/-- What `forgetView` keeps of the image of a view in rounds is the image of what `Rounds.pass`
keeps, for a test read through the map. -/
theorem forgetView_comp {C : Type*} (f : Rounds.View M C Z → V) (good : V → Bool)
    (v : Rounds.View M C Z) :
    forgetView good (f v) = (Rounds.pass (fun v => good (f v)) v).map f := by
  simp only [forgetView, Rounds.pass]
  split_ifs <;> rfl

end Bridge

end PQZcash.Hinoki.ZK
