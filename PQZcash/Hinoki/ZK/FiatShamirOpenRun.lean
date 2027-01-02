module

public import PQZcash.Hinoki.ZK.FiatShamirOpenBridge
public import PQZcash.Hinoki.ZK.Blake2sOpen

@[expose] public section

/-!
# The simulated game with an early opening, with the simulator as a function

`fsOpenSimGame` of `FiatShamirOpen.lean` takes a simulated law. This file restates the game for a
simulator that is a function of explicit randomness.

## The simulated game

`fsOpenRunGame F c sim pre post`, for a function `sim : R → Option V` on a finite type `R` of
randomness, is this experiment.

1. Draw `ρ : Fin c → R` uniformly: the randomness of the `c` attempts.
2. Run the first phase `pre` of the observer.
3. Run the program `fsOpenSimProg F c sim ρ`. Attempt `k` evaluates `sim (ρ k)`. If it is
   `none` the attempt is discarded and leaves nothing in the cache. If it is a view,
   `fsForgetSim₃` runs `fsPass₃` on it: for each tree it draws the leaf digests, hashes the
   tree and programs the transcript inputs of its stage; it draws the salts, programs the leaf
   oracle at the salted columns of the first opening, programs the transcript inputs of the third
   stage, which hold these salts, and programs the leaf oracle at the columns that the last
   opening adds.
4. Give the observer the proof of the first attempt that is kept, or `none`.

## Results

* `fsOpenSimGame_map_uniform`: `fsOpenSimGame` on the law `(uniform R).map sim` is this game.

`fsOpenSimProg` is a plain definition: a term of `ProgComp` that takes the randomness as an
argument. Its draws are uniform draws of digests and salts. `fsOpenRunGame` is a law: it holds
the observer and the draw of step 1.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

universe uι ud

section Format

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ : ι}
  {Salt Row V Tr₁ Tr₂ R₁ R₂ Out : Type} {m₁ m₂ : ℕ}
  (F : FSFormat₃ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂)
  [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]

/-- The program of the simulator of a format with an early opening, for the randomness `ρ` of
its `c` attempts and a function `sim` from the randomness of one attempt to a view or `none`.
Attempt `k` runs `fsForgetSim₃` on `sim (ρ k)`, and the loop returns the first attempt that is
kept. -/
def fsOpenSimProg (c : ℕ) {R : Type} (sim : R → Option V) (ρ : Fin c → R) :
    ProgComp spec (Option (Option (LeafOut spec ℓ Salt ((Tr₁ × Tr₂) × V) (m₁ + m₂)))) :=
  retryLoop Option.isSome c fun k => fsForgetSim₃ F (sim (ρ k))

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] {Aux β : Type}

/-- The simulated game with retries and an early opening, for a simulator of one attempt that
is a function `sim` of its randomness. The randomness of the `c` attempts is drawn uniformly.
The first phase of the observer runs, then `fsOpenSimProg`, and the observer gets the proof of
the first attempt that is kept, or `none`. -/
noncomputable def fsOpenRunGame (c : ℕ) {R : Type} [Fintype R] [Nonempty R]
    (sim : R → Option V) (pre : MultiOracleComp spec Aux)
    (post : Option Out → Aux → MultiOracleComp spec β) : PMF (Option β) :=
  (uniform (Fin c → R)).bind fun ρ =>
    twoPhase pre (fsOpenSimProg F c sim ρ) fun r aux => post (r.join.map F.output) aux

/-- **The simulated game on the law of a function is the game that runs the function.** For a
simulated law that is the image of a uniform law under `sim`, `fsOpenSimGame` is
`fsOpenRunGame`: the `c` independent views are `sim` of `c` independent uniform values. -/
theorem fsOpenSimGame_map_uniform (c : ℕ) {R : Type} [Fintype R] [Nonempty R]
    (sim : R → Option V) (pre : MultiOracleComp spec Aux)
    (post : Option Out → Aux → MultiOracleComp spec β) :
    fsOpenSimGame F c ((uniform R).map sim) pre post = fsOpenRunGame F c sim pre post := by
  rw [fsOpenSimGame, fsOpenRunGame, ← Retry.piLaw_const_map sim c (uniform R), PMF.bind_map,
    piLaw_uniform]
  rfl

end Format

end PQZcash.Hinoki.ZK
