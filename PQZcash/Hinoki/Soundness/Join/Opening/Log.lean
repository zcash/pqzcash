module

public import PQZcash.Hinoki.Soundness.Join.Opening
public import PQZcash.Hinoki.Soundness.Join.Opening.Stable

@[expose] public section

/-!
# The opening, by the log of a run

`packedHolds_or_wrong` reads the message of an opening and the set of the binding points from
one log. A set has to be fixed before its challenge, so that log has to end before the binding
points are sampled. The composition wants the message as a function of the whole log of a run
and of the proof. This file gives it that.

## The message, by a log alone

`messageOfLog policy log root seed values` is the message of an opening for a log and three
things that the proof's bytes hold: the root, the seed of the mixer and the two binding
evaluations. It is `messageOf` at the binding points that the log holds, `pointsOf`: the two
points that the transcript of the witness binding samples for the root and the seed, with the
log's answers. They are the points of the run if the log holds their two queries
(`pointsOf_eq`), and an accepted stage asks them (`mem_queries_beepOpening`).

## The message, by a longer log

`messageOf_append_or_unstable` is for a log in two parts, `new ++ old`: `old` the queries before
the binding points were sampled, and `new` the later ones. *Either* the whole log gives the
message that `old` gives, at the same binding points, *or* the extraction is `Unstable`, so a
later query changed the word.

## What is proved, and what is not

Proved: the statement, for every such pair of logs.

Not proved here: the opening's step with the message of the whole log, and that the queries of
the two Merkle checks are queries of the stage.
`PQZcash/Hinoki/Soundness/Join/Opening/Queries.lean` proves the second, and
`Composition.Opening.opening_or_bad` has the first, under the hypotheses that it names
(`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening.lean`).

Not proved: that the sets of the exchange are fixed before their challenges. They are sets for
the binding points, and the opening's transcript does not absorb those. So a set of the
exchange is fixed before its challenge only if the two queries of the binding points are in
the log before it. Nothing makes an adversary ask them first, and this file does not say what
follows if it does not.
-/

namespace PQZcash.Hinoki.Beep.Join

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Merkle
open RingSwitch (PackedClaim)
open RingSwitch.Packing (PackedHolds)

/-! ## A run against the answers of a log -/

section Oracle

variable {ι : Type*} {spec : OracleSpec ι} [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]

/-- **The answers that a log holds, as oracles**: a query that the log holds gets the log's
answer, and any other query the answer of `fallback`. -/
def answersFrom (fallback : spec.Tables) (log : spec.Log) : spec.Tables :=
  fun i t => (log.dlookup ⟨i, t⟩).getD (fallback i t)

/-- Oracles that answered a log as it says give its answers, at the queries that it holds. -/
theorem answersFrom_eq (O fallback : spec.Tables) {log : spec.Log}
    (hlog : ∀ e ∈ log, O e.1.1 e.1.2 = e.2) {i : ι} {t : spec.domain i}
    (hmem : (⟨i, t⟩ : spec.Query) ∈ log.keys) : answersFrom fallback log i t = O i t := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (List.dlookup_isSome.mpr hmem)
  rw [answersFrom, hr]
  exact (hlog _ (List.of_mem_dlookup hr)).symm

/-- **A run reads no more of the oracles than its queries.** If a log holds every query of a
run, with the oracles' answers, the run against the log's answers gives the same result. -/
theorem runTables_answersFrom {α : Type*} (A : MultiOracleComp spec α) (O fallback : spec.Tables)
    {log : spec.Log} (hlog : ∀ e ∈ log, O e.1.1 e.1.2 = e.2)
    (hqueries : ∀ x ∈ A.queries O, x ∈ log.keys) :
    A.runTables (answersFrom fallback log) = A.runTables O := by
  induction A with
  | pure a => rfl
  | query i t k ih =>
    have hhead : answersFrom fallback log i t = O i t :=
      answersFrom_eq O fallback hlog (hqueries ⟨i, t⟩ (List.mem_cons_self ..))
    change (k (answersFrom fallback log i t)).runTables (answersFrom fallback log)
      = (k (O i t)).runTables O
    rw [hhead]
    exact ih (O i t) fun x hx => hqueries x (List.mem_cons_of_mem _ hx)

end Oracle

/-! ## The binding points, by a log -/

/-- Oracles that answer every query with zeros. `pointsOf` asks them what a log does not
hold. -/
def zeroTables : blake3.Tables
  | .transcript, _ => (Vector.replicate 64 0 : Block)
  | .bindingWeights, _ => (Vector.replicate 64 0 : Block)
  | .merkleLeaf, _ => (Vector.replicate 32 0 : Digest)
  | .merkleSaltedLeaf, _ => (Vector.replicate 32 0 : Digest)
  | .merkleNode, _ => (Vector.replicate 32 0 : Digest)

/-- A packed claim with a root and a seed, and nothing else. The binding points read no more of
a claim. -/
def seededClaim (root seed : Digest) : PackedClaim :=
  { root := root, mixerSeed := seed, bindingValues := Vector.replicate 32 0
    context := Vector.replicate 32 0, weights := #[], target := 0 }

/-- The binding points read no more of a claim than its root and its seed. -/
theorem bindingPoints_seededClaim (p : Policy) (claim : PackedClaim) :
    bindingPoints p (seededClaim claim.root claim.mixerSeed) = bindingPoints p claim := rfl

/-- **The binding points, by a log**: the two points that the transcript of the witness binding
samples for a root and a seed, with the answers that the log holds. -/
def pointsOf (p : Policy) (log : blake3.Log) (root seed : Digest) : List F128 :=
  ((bindingPoints p (seededClaim root seed)).runTables (answersFrom zeroTables log)).points

/-- **The log's binding points are the run's**, for a log that holds the two queries that
sample them, with the oracles' answers. -/
theorem pointsOf_eq {O : blake3.Tables} {log : blake3.Log}
    (hlog : ∀ e ∈ log, O e.1.1 e.1.2 = e.2) (p : Policy) (claim : PackedClaim)
    (hqueries : ∀ x ∈ (bindingPoints p claim).queries O, x ∈ log.keys) :
    pointsOf p log claim.root claim.mixerSeed = ((bindingPoints p claim).runTables O).points := by
  rw [pointsOf, bindingPoints_seededClaim, runTables_answersFrom _ O zeroTables hlog hqueries]

/-- **An accepted stage asks the queries of the binding points.** -/
theorem mem_queries_beepOpening {O : blake3.Tables} {key : Key} {b : Bounds} {policy : Policy}
    (hpolicy : key.policy? = some policy) {claim : PackedClaim} {stream : List UInt8}
    {output : Output} (hrun : (key.beepOpeningWithin b claim stream).runTables O = some (.ok
        output))
    {x : blake3.Query} (hx : x ∈ (bindingPoints policy claim).queries O) :
    x ∈ (key.beepOpeningWithin b claim stream).queries O := by
  obtain ⟨extended, hextend, -, -⟩ :=
    exchange_of_beepOpeningWithin (bounds := b) hpolicy hrun
  unfold Key.beepOpeningWithin
  simp only [hpolicy, queries_bind, queries_pure, List.append_nil]
  rw [F128.mulFast_eq_mul]
  unfold runExchange
  simp only [hextend, queries_bind]
  exact List.mem_append_left _ hx

/-! ## The message, by a log -/

/-- **The message of an opening, by a log alone**: `messageOf` at the binding points that the log
holds, with the mask read within `scales` reads for a scale. It is a function of the log and of the
root, the seed and the two binding evaluations of the proof. -/
def messageOfLog (scales : ℕ) (p : Policy) (log : blake3.Log) (root seed : Digest)
    (values : Vector UInt8 32) : List F128 :=
  messageOf scales p log root seed (pointsOf p log root seed) values

/-- **The message, by a log and by a longer one**: *either* the longer log gives the message
that the log gives, at the same binding points, *or* the extraction is unstable. -/
theorem messageOf_append_or_unstable (O : blake3.Tables) {scales : ℕ} {old new : blake3.Log}
    (hold : ∀ e ∈ old, O e.1.1 e.1.2 = e.2) (hnew : ∀ e ∈ new, O e.1.1 e.1.2 = e.2)
    (p : Policy) (root seed : Digest) (points : List F128) (values : Vector UInt8 32) :
    messageOf scales p (new ++ old) root seed points values
        = messageOf scales p old root seed points values
      ∨ Unstable O old new root := by
  rcases committedWord_append_or_unstable O hold hnew root (Johnson.firstCode p) with
    hword | hunstable
  · refine Or.inl ?_
    unfold messageOf
    rw [hword]
  · exact Or.inr hunstable

end PQZcash.Hinoki.Beep.Join
