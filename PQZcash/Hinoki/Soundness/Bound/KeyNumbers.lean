module

public import PQZcash.Hinoki.RingSwitch.Claim
meta import PQZcash.Hinoki.RingSwitch.Claim

@[expose] public section

/-!
# The numbers that the soundness bound takes from the Recovery key, as a check

The terms of the verifier's soundness error are counted by a few numbers of the key
(`Composition.Counts`, in `PQZcash/Hinoki/Soundness/Composition/Verifier/Terms.lean`): of its
compiled circuit, of the grid and the binary circuit that the sixth stage takes from it, and its
policy. This file has those numbers of the Recovery key, as plain values, and
`Recovery.hasCounts`, a function that compares them with a key.

| Here | The number of the key |
| --- | --- |
| `Recovery.equations` | the equations of the compiled circuit |
| `Recovery.gateRounds`, `Recovery.gateDegree` | the rounds and the degree of the gate sumcheck |
| `Recovery.products` | the products that are left after the gate sumcheck |
| `Recovery.gateFactors` | the sum of the gate degrees (`Relation.gateDegrees`) |
| `Recovery.grid` | the witness grid |
| `Recovery.binaryGates` | the gates of the binary circuit |
| `Recovery.binaryProducts` | the gates of the binary circuit that have a product |
| `Recovery.policy` | the policy of the opening |

The verifier's own queries are counted with one more number
(`PQZcash/Hinoki/Soundness/Bound/OwnQueries.lean`): `Recovery.boundBits`, the bound bits of the
binary circuit, with its own comparison, `Recovery.hasBoundBits`. The bound's terms do not take
it, so `hasCounts` does not compare it.

This file has the numbers and the two functions and no proof, so that a program which runs
them imports none: `PQZcash/Hinoki/Fixtures/KeyCheck.lean` runs them on the Recovery key.
`PQZcash/Hinoki/Soundness/Bound/Recovery.lean` proves that a key which passes has the counts
that the bound is evaluated at (`Recovery.ofKey?_eq_of_hasCounts`).

## What is checked

`#guard` evaluates, when this file is built, that the test key (`Key.testRecoveryKey`) does not
pass. Nothing is proved here.
-/

namespace PQZcash.Hinoki.Composition.Recovery

/-- The number of equations of the Recovery key's compiled circuit. -/
def equations : ℕ := 26696

/-- The number of rounds of its gate sumcheck. -/
def gateRounds : ℕ := 15

/-- The degree of its gate sumcheck. -/
def gateDegree : ℕ := 5

/-- The number of products that are left to check after its gate sumcheck. -/
def products : ℕ := 12

/-- The sum of the degrees of the products that its gate sumcheck ends with
(`Relation.gateDegrees`). -/
def gateFactors : ℕ := 17

/-- Its witness grid: `2 ^ 16` rows and `2 ^ 6` columns. -/
def grid : Grid := { logRows := 16, logColumns := 6 }

/-- The number of gates of its binary circuit. -/
def binaryGates : ℕ := 1049872

/-- The number of those gates that have a product. -/
def binaryProducts : ℕ := 777994

/-- **The policy of the opening of the Recovery key**: a committed message of `2 ^ 15` words, a
first level of 4 folds at the rate `2 ^ -6` with the slack `2 ^ -14`, a second level of 3 folds
at the rate `2 ^ -8` with the slack `2 ^ -10`, 18 bits of work for a query challenge, and 30,231
words of witness and masks. -/
def policy : Beep.Policy where
  packedLog := 15
  first := { lanesLog := 4, inverseRateLog := 6 }
  second := { lanesLog := 3, inverseRateLog := 8 }
  queryWork := 18
  slackLogs := some { first := 14, second := 10 }
  dataWords := 30231

/-- **Whether a key has the numbers of the Recovery key that the soundness bound takes.** Its
compiled circuit has the equations, the rounds and the degree of the gate sumcheck, the products
that are left and the sum of the gate degrees. Its policy is `policy` (`Key.policy?`). What the
sixth stage takes from it (`Key.ringSwitchSetup?`) has the grid, and a binary circuit with the
gates and the products that is placed apart. -/
def hasCounts (key : Key) : Bool :=
  key.relation.equations.size == equations
    && key.relation.gateRounds == gateRounds
    && key.relation.gateBound == gateDegree
    && key.relation.pallasLayout.products == products
    && key.relation.gateDegrees.sum == gateFactors
    && key.policy? == some policy
    && match key.ringSwitchSetup? with
      | some setup =>
        setup.grid == grid
          && match setup.circuit with
            | some circuit =>
              circuit.gates == binaryGates && circuit.products == binaryProducts
                && circuit.placement.isSome
            | none => false
      | none => false

/-- **The number of bound bits of the Recovery key's binary circuit**: the honest Recovery
fixture's stream of binding weights has 267,712 bytes, 16 for each bound bit
(`Capture.bindingsMatch`). -/
def boundBits : ℕ := 16732

/-- **Whether a key's binary circuit has the Recovery key's bound bits**: the sixth stage takes a
binary circuit from the key, and it has `boundBits` bound bits. -/
def hasBoundBits (key : Key) : Bool :=
  match key.ringSwitchSetup? with
  | some setup =>
    match setup.circuit with
    | some c => c.boundBits == boundBits
    | none => false
  | none => false

-- The test key (`Key.testRecoveryKey`) passes neither comparison: the bytes of its binary circuit
-- are empty, so the sixth stage takes nothing from it, and its compiled circuit has no equations.
#guard !hasCounts Key.testRecoveryKey
#guard !hasBoundBits Key.testRecoveryKey

end PQZcash.Hinoki.Composition.Recovery
