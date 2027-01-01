module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Instance
import all Init.Data.String.Defs
import all Init.Data.Array.Basic
import all Init.Data.ByteArray.Extra

@[expose] public section

/-!
# The hypotheses of the verifier's theorem hold of a key, and its event is not empty

`verify_soundness_tied_prob_le` takes hypotheses about a key and about the game. A theorem whose
hypotheses no key meets says nothing, and so does one whose event never happens. This file
exhibits what the build can check of that.

## What is exhibited

* `smallKey`: a key with every part of a compiled circuit (slots, equations, a product, a public
  cell, a bit product, a point selection, and a binary circuit of five gates). It derives its
  three layouts (`smallParts`), its domain is short, it passes the check of the conditions, and
  its indices are in range, each by evaluation in the kernel.
  `smallKey_soundness_prob_le` is the theorem at this key: what is left of its hypotheses is that
  the seven bases of the test of primality are enough, and the bound on the queries.
  `smallKey_extract_prob_le` is the form of it with the message that the extractor reads from
  the log of the game and the proof's bytes (`Beep.Join.messageOfBytes`).
* `falseKey`: such a key whose one equation is `1 = 0`. No message satisfies its relation
  (`falseKey_relation`), so for it the theorem bounds the chance that the verifier accepts at
  all (`falseKey_accepts_prob_le`).
* `exists_queryBound_game`: for every key and every adversary the game has a bound on its
  queries, as the answers of the oracles are finitely many.

## What is not exhibited

Neither key has the Recovery key's numbers (`Recovery.hasCounts`), which a key of 292 MB has:
`PQZcash/Hinoki/Fixtures/KeyCheck.lean` computes that check, and the others, for the Recovery
key itself. `Bitz.BasesSuffice` is not proved. The queries that the bound counts are the
game's, the adversary's with the verifier's own, which are counted from the key
(`Key.ownQueries`, in `PQZcash/Hinoki/Soundness/Composition/Verifier/OwnQueries.lean`).
-/

namespace PQZcash.Oracle.MultiOracleComp

/-- **Every computation has a bound on its queries**, if the answers of each oracle are finitely
many: the largest of the bounds after each answer, and one more for the query. -/
theorem exists_queryBound {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    [∀ i, Fintype (spec.range i)] {α : Type} (A : MultiOracleComp spec α) :
    ∃ q : ι → ℕ, A.QueryBound q := by
  induction A with
  | pure a => exact ⟨fun _ => 0, QueryBound.pure a _⟩
  | query i t k ih =>
    choose q hq using ih
    let Q : ι → ℕ := fun j => Finset.univ.sup fun r => q r j
    have hQ : ∀ r, (k r).QueryBound Q := fun r =>
      (hq r).mono fun j => Finset.le_sup (f := fun r => q r j) (Finset.mem_univ r)
    exact ⟨_, QueryBound.query (t := t) hQ⟩

end PQZcash.Oracle.MultiOracleComp

namespace PQZcash.Hinoki.Composition

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open CompElliptic.Fields.Pasta (Fp)

variable {scales : ℕ}

/-- For every key and every adversary, the game has a bound on its queries. -/
theorem exists_queryBound_game (key : Key) (A : Adversary) :
    ∃ q : Blake3Oracle → ℕ, (game scales key A).QueryBound q :=
  exists_queryBound _

namespace Witness

/-! ## A key that meets the hypotheses -/

/-- The small compiled circuit of `PQZcash/Hinoki/Relation/Bytes.lean`, on 20 witness bits, with
a binary circuit of five gates from the bit 12 on. -/
def smallRelation : Relation :=
  { Relation.testRelation with
    bits := 20
    binary := some ((RingSwitch.Circuit.testCircuit 3 2 5).section 12 false) }

/-- A key for the small circuit: a grid of `2 ^ 14` rows, with the frame that the policy of the
opening writes for it. -/
def smallKey : Key where
  domain := "witness".toUTF8.toList
  circuitDigest := Vector.replicate 32 0
  logRows := 14
  logBits := 20
  frame := #v[205, 18, 4, 118, 3, 56]
  relation := smallRelation

/-- The small key derives its BitZ layout. -/
theorem smallKey_bitz : smallKey.bitz?.isSome = true := by decide +kernel

/-- The small key derives the setup of the sixth stage. -/
theorem smallKey_setup : smallKey.ringSwitchSetup?.isSome = true := by decide +kernel

/-- The small key derives the policy of the opening. -/
theorem smallKey_policy : smallKey.policy?.isSome = true := by decide +kernel

/-- The small key passes the check of the conditions of the soundness lemmas. -/
theorem smallKey_conditions : smallKey.soundnessConditions = true := by decide +kernel

/-- Every index of the small key's compiled circuit is in range. -/
theorem smallKey_inRange : smallKey.relation.inRange = true := by decide +kernel

/-- The domain of the small key is short. -/
theorem smallKey_domain : smallKey.header.domain.length < 2 ^ 64 := by decide +kernel

/-- The three layouts of the small key. -/
def smallParts : KeyParts smallKey where
  layout := smallKey.bitz?.get smallKey_bitz
  setup := smallKey.ringSwitchSetup?.get smallKey_setup
  policy := smallKey.policy?.get smallKey_policy
  layout_eq := (Option.some_get _).symm
  setup_eq := (Option.some_get _).symm
  policy_eq := (Option.some_get _).symm

/-- **The verifier's theorem at the small key.** Every hypothesis about the key holds of it, so
what is left is that the seven bases of the test of primality are enough and the bound on the
queries. -/
theorem smallKey_soundness_prob_le (htest : Bitz.BasesSuffice) {A : Adversary}
    {q : Blake3Oracle → ℕ} (hq : (game scales smallKey A).QueryBound q) :
    ((game scales smallKey A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ ¬(smallKey.relation.acceptsInstance y.1.statement = true
          ∧ ∃ message, relationOf smallKey smallParts y.1.statement message)}
      ≤ bound (verifierError smallKey (∑ i, q i) ((∑ i, q i) + 2 * q .transcript) (pairs + 3)) :=
  verify_soundness_instance_prob_le smallParts smallKey_domain smallKey_conditions
    smallKey_inRange htest hq

/-- **The verifier's soundness with the extractor's message, at the small key.** The form of
`smallKey_soundness_prob_le` with the message given: the adversary gets the verifier to accept
public inputs that the small key does not take, or that the relation does not hold of with the
message that the extractor reads from the log of the game and the proof's bytes
(`Beep.Join.messageOfBytes`), with the same bound. -/
theorem smallKey_extract_prob_le (htest : Bitz.BasesSuffice) {A : Adversary}
    {q : Blake3Oracle → ℕ} (hq : (game scales smallKey A).QueryBound q) :
    ((game scales smallKey A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ ¬(smallKey.relation.acceptsInstance y.1.statement = true
          ∧ relationOf smallKey smallParts y.1.statement
            (Beep.Join.messageOfBytes scales smallKey y.2 y.1.proof))}
      ≤ bound (verifierError smallKey (∑ i, q i) ((∑ i, q i) + 2 * q .transcript) (pairs + 3)) :=
  verify_soundness_instance_extract_prob_le smallParts smallKey_domain smallKey_conditions
    smallKey_inRange htest hq

/-! ## A key whose statement is false -/

/-- The small circuit with the one equation `1 = 0` and nothing else of the arithmetic part. -/
def falseRelation : Relation :=
  { smallRelation with
    equations := #[{ constant := 1, linear := [] }]
    products := #[]
    publicCells := #[]
    bitProducts := #[]
    selections := #[] }

/-- A key for the circuit whose equation is `1 = 0`. -/
def falseKey : Key :=
  { smallKey with relation := falseRelation }

/-- The false key derives its BitZ layout. -/
theorem falseKey_bitz : falseKey.bitz?.isSome = true := by decide +kernel

/-- The false key derives the setup of the sixth stage. -/
theorem falseKey_setup : falseKey.ringSwitchSetup?.isSome = true := by decide +kernel

/-- The false key derives the policy of the opening. -/
theorem falseKey_policy : falseKey.policy?.isSome = true := by decide +kernel

/-- The false key passes the check of the conditions of the soundness lemmas. -/
theorem falseKey_conditions : falseKey.soundnessConditions = true := by decide +kernel

/-- Every index of the false key's compiled circuit is in range. -/
theorem falseKey_inRange : falseKey.relation.inRange = true := by decide +kernel

/-- The domain of the false key is short. -/
theorem falseKey_domain : falseKey.header.domain.length < 2 ^ 64 := by decide +kernel

/-- The three layouts of the false key. -/
def falseParts : KeyParts falseKey where
  layout := falseKey.bitz?.get falseKey_bitz
  setup := falseKey.ringSwitchSetup?.get falseKey_setup
  policy := falseKey.policy?.get falseKey_policy
  layout_eq := (Option.some_get _).symm
  setup_eq := (Option.some_get _).symm
  policy_eq := (Option.some_get _).symm

/-- **No message satisfies the relation of the false key**, whatever the public inputs: its
equation is `1 = 0`. -/
theorem falseKey_relation (publicInputs : List (List Fp)) :
    ¬∃ message, relationOf falseKey falseParts publicInputs message := by
  rintro ⟨message, hequations, -⟩
  have h := hequations 0 (by decide)
  have hvalue : ∀ slots : ℕ → Fp,
      Pallas.equationValue falseKey.relation publicInputs slots 0 = 1 := by
    intro slots
    simp [Pallas.equationValue, falseKey, falseRelation, Pallas.linearValue]
  rw [hvalue] at h
  exact one_ne_zero h

/-- **For the false key the theorem bounds the chance that the verifier accepts.** The event of
the theorem is that the verifier accepts, as the statement is false of every public inputs. So
the event is not one that cannot happen by its second part. -/
theorem falseKey_accepts_prob_le (htest : Bitz.BasesSuffice) {A : Adversary}
    {q : Blake3Oracle → ℕ} (hq : (game scales falseKey A).QueryBound q) :
    ((game scales falseKey A).runRandom []).toOuterMeasure {y | y.1.accepted = true}
      ≤ bound (verifierError falseKey (∑ i, q i) ((∑ i, q i) + 2 * q .transcript) (pairs + 3)) := by
  have h := verify_soundness_tied_prob_le falseParts falseKey_domain falseKey_conditions
    falseKey_inRange htest hq
  simpa only [falseKey_relation, not_false_eq_true, and_true] using h

end Witness

end PQZcash.Hinoki.Composition
