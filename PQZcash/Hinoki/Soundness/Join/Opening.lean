module

public import PQZcash.Hinoki.Soundness.Beep.Analysis
public import PQZcash.Hinoki.Soundness.Beep.Binding
public import PQZcash.Hinoki.Soundness.Join.Opening.Data
public import PQZcash.Hinoki.Soundness.Join.Opening.Run

@[expose] public section

/-!
# The opening, joined to an accepted run of the verifier

The verifier's last stage opens the packed claim that the ring switch left. This file says what
that gives, for an accepted run: the packed claim holds of the message that the proof's root
commits to, in the form that the ring switch's lemma takes it
(`RingSwitch.Packing.PackedHolds`), or the run went wrong in one of four named ways. The sets of
the challenges are the explicit sets of the analysis (`Beep.Analysis.sets`), and the round-by-round
soundness is proved for them (`Beep.Analysis.Ranges.holds_or_hit`).

## The message

`messageOf policy log root seed points values` is the message of an opening, as a function of a
log of queries with their answers and of four things that the proof's bytes and the transcript
of the witness binding fix: the root, the seed of the mixer, the two binding points and the two
binding evaluations. The log gives the word that the root commits to (`Beep.committedWord`).
The committed message is the one message near that word with those evaluations at those points
(`Beep.committed`), of `2 ^ packedLog` words, found by a search through every message of that
length. The message is its data words, with the mask
taken off (`dataOf`, in `PQZcash/Hinoki/Soundness/Join/Opening/Data.lean`). It is the empty
list if no message is near the word with those evaluations.

## The ways for the run to go wrong

`packedHolds_or_wrong` is for an accepted run of the stage, `Key.beepOpening`, on a claim and a
stream, and for two logs that the oracles answered as they say: `first` for the word of the
claim's root, and `second` for the word of the root that the exchange read. With `m` the
messages of the run, `output.messages`, the run went wrong in one of these ways:

| The way | The challenge | Its set | The set has at most |
| --- | --- | --- | --- |
| `Beep.bindingSet` | `output.binding.points` | of the first word | `Round.setSize` of `binding` |
| `Beep.Sets.Hit`, a round | `m.challenge round` | `elements round` | `Round.setSize` of `round` |
| `Beep.Sets.Hit`, a level | the positions of `m.rows tier` | `positions tier` | `Tier.agreement` |
| `Broken`, first level | a query of the check, not in `first` | the digests fixed | `1 + 2 q` |
| `Broken`, second level | a query of the check, not in `second` | the digests fixed | `1 + 2 q` |

`setsOf` names the explicit sets of the analysis (`Beep.Analysis.sets`), of which `elements` and
`positions` are the fields: a function of the first word, of the claim's root, binding evaluations
and target, of the extended weights and of the binding points. The opening's transcript absorbs all
of these but the word and the points before its first challenge. The set of a round is taken at what
the exchange read and sampled before the round, and at the second word once the exchange has read
its root (`Beep.seenAt`). The queries of a level are in their set when every position is.
`setsOf_bounded` has the bounds, for a policy within the ranges (`Beep.Analysis.Ranges`), and
`encard_bindingSet_le_of_policy?` the bound of the binding points.

In the last two rows the digests fixed are those of the log and the root
(`Beep.fixedDigests`): the root, and the halves of the log's queries to the node oracle, of
which there are `q`. The check may instead have a collision of two rows or of two inner nodes,
among the queries of the log and its own.

## Where each challenge is sampled

All challenges but the binding points are answers of the oracle `transcript` to the opening's
own transcript, which starts with the header (`Beep.header`). A sample is 16 bytes, read as a
field element. In the order of `Beep.exchange`:

* the binding points: two samples of the transcript of the witness binding, after it absorbs the
  root, the frame, the number of data words and the seed (`Beep.bindingPoints`);
* `batch`: three samples after the header and a proof of work;
* a fold: its `points` at its start, its `challenge` after the fold's evaluations and polynomial
  and a proof of work, and its `batch` after another proof of work;
* `pin`: the samples after the root of the second level;
* the queries of the first level: after the evaluations at the pin points and a proof of work,
  samples until enough positions are distinct, each sample modulo the number of positions;
* `join`: the samples after the first level's rows, siblings and salts, and a proof of work;
* the queries of the second level: after the final message and a proof of work.

The queries of a Merkle check are to the oracles of the leaves and of the inner nodes.

## What is proved, and what is not

Proved: `packedHolds_or_wrong`, for every pair of logs.

The key's policy is within the ranges (`Beep.Analysis.ranges_of_policy?`), and
`PQZcash/Hinoki/Soundness/Beep/Analysis.lean` proves the round-by-round soundness for its sets. That
each challenge is the answer of the query above, which logs to take, and the chance of each way of
going wrong are the composition's. A set is fixed before its challenge only if the words are read
from logs that hold no query after the challenge. `PQZcash/Hinoki/Soundness/Join/Opening/Log.lean`
has the message as a function of the whole log of a run, and relates it to the message that the
queries before the binding points give. `PQZcash/Hinoki/Soundness/Join/Opening/Queries.lean` proves
that the queries of the two Merkle checks are queries of the stage, and
`PQZcash/Hinoki/Soundness/Join/Opening/Verify.lean` has the message as a function of the key, the
log and the proof's bytes.
-/

namespace PQZcash.Hinoki.Beep.Join

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Merkle
open RingSwitch (PackedClaim)
open RingSwitch.Packing (PackedHolds)

/-! ## The sets of the hypothesis -/

/-- The part of a packed claim that the exchange reads: its root, its binding evaluations and
its target. The seed, the context and the weights are not read after the header. -/
def claimOf (root : Digest) (values : Vector UInt8 32) (target : F128) : PackedClaim :=
  { root := root, mixerSeed := Vector.replicate 32 0, bindingValues := values
    context := Vector.replicate 32 0, weights := #[], target := target }

/-- The exchange reads no more of a claim than its root, its binding evaluations and its
target. -/
theorem exchange_claimOf (mul : F128 → F128 → F128) (attempts : ℕ) (p : Policy)
    (first second : Security) (claim : PackedClaim) (extended bindingPoints : List F128) :
    exchange mul attempts p first second (claimOf claim.root claim.bindingValues claim.target)
        extended bindingPoints
      = exchange mul attempts p first second claim extended bindingPoints := rfl

/-- An accepted exchange is one for the part of the claim that it reads. -/
theorem opened_claimOf {p : Policy} {claim : PackedClaim} {extended bindingPoints : List F128}
    {word : Fin (Johnson.firstCode p).positions → List F128}
    {second : Fin (Johnson.secondCode p).positions → List F128} {m : Messages}
    (h : Opened p claim extended bindingPoints word second m) :
    Opened p (claimOf claim.root claim.bindingValues claim.target) extended bindingPoints word
      second m :=
  { run := by
      obtain ⟨O, attempts, e, last, hrun⟩ := h.run
      exact ⟨O, attempts, e, last, by rw [exchange_claimOf]; exact hrun⟩
    second_width := h.second_width
    first_rows := h.first_rows
    second_rows := h.second_rows }

/-- **The sets of the challenges**, by name: for a word of the first level, the root, the binding
evaluations and the target of a claim, its extended weights and the binding points. They are the
explicit sets of the analysis (`Beep.Analysis.sets`), and empty where the conditions on the
word, the weights and the points of `RoundByRound.sound` do not hold. -/
noncomputable def setsOf {p : Policy}
    (word : Fin (Johnson.firstCode p).positions → List F128) (root : Digest)
    (values : Vector UInt8 32) (target : F128) (extended bindingPoints : List F128) : Sets p :=
  if (∀ position, (word position).length = (Johnson.firstCode p).lanes)
      ∧ extended.length = 2 ^ p.packedLog ∧ bindingPoints.length = 2 then
    Analysis.sets p word (claimOf root values target) extended bindingPoints
  else { elements := fun _ _ => ∅, positions := fun _ _ => ∅ }

/-- **The sets are no larger than the errors of the rounds allow**: a set of field elements has
at most `Round.setSize` of them, and a set of positions at most `Tier.agreement`, for a policy
within the ranges (`Analysis.Ranges.sets_bounded`). -/
theorem setsOf_bounded {p : Policy} (hr : Analysis.Ranges p)
    (word : Fin (Johnson.firstCode p).positions → List F128) (root : Digest)
    (values : Vector UInt8 32) (target : F128) (extended bindingPoints : List F128) :
    (setsOf word root values target extended bindingPoints).Bounded := by
  unfold setsOf
  split
  · rename_i h
    exact hr.sets_bounded word _ h.2.1 h.2.2
  · exact ⟨fun _ _ => by simp, fun _ _ => by simp⟩

/-- **The round-by-round soundness, with the sets by name.** For a policy within the ranges and
an accepted exchange whose opened rows are rows of the word and of a second word: *either* a
message of the word's list has the claim's binding evaluations at the binding points and the
packed claim holds of it, *or* a challenge is in its set (`Analysis.Ranges.holds_or_hit`). -/
theorem holds_or_hit {p : Policy} (hr : Analysis.Ranges p)
    {word : Fin (Johnson.firstCode p).positions → List F128}
    (hword : ∀ position, (word position).length = (Johnson.firstCode p).lanes)
    (claim : PackedClaim) {extended bindingPoints : List F128}
    (hextended : extended.length = 2 ^ p.packedLog) (hpoints : bindingPoints.length = 2)
    {second : Fin (Johnson.secondCode p).positions → List F128} {m : Messages}
    (hopened : Opened p claim extended bindingPoints word second m) :
    (∃ message ∈ candidates p word bindingPoints (bindingClaims claim.bindingValues),
        HoldsOf extended claim.target message)
      ∨ (setsOf word claim.root claim.bindingValues claim.target extended
          bindingPoints).Hit second m := by
  unfold setsOf
  split
  · exact hr.holds_or_hit (claim := claimOf claim.root claim.bindingValues claim.target) hword
      hextended (opened_claimOf hopened)
  · rename_i hnot
    exact absurd ⟨hword, hextended, hpoints⟩ hnot

/-! ## The message -/

/-- **The message of an opening**: the data words of the committed message, with the mask read
within `scales` reads for a scale, for a log of queries with their answers, the root and the seed of
the proof, the two binding points and the proof's two binding evaluations. The committed message is
the message near the word that the root commits to, by the log, with those evaluations at those
points (`Beep.committed`). The list is empty if there is none. -/
def messageOf (scales : ℕ) (p : Policy) (log : blake3.Log) (root seed : Digest)
    (points : List F128) (values : Vector UInt8 32) : List F128 :=
  match committed p (committedWord log root (Johnson.firstCode p)) points
      (bindingClaims values) with
  | some full => dataAt scales p seed full
  | none => []

/-! ## The opening of an accepted stage -/

/-- **The opening, for an accepted stage.** Take a key whose policy has the round-by-round
soundness, an accepted run of its opening within any bounds on a claim, and two logs that the
oracles answered as they say. Then *either* the packed claim holds of the message of the opening, by
the first log, *or* the run went wrong: the binding points are in the set of the first word, or a
challenge of the exchange is in its set, or the Merkle extraction is broken at the first level, by
the first log, or at the second, by the second log. -/
theorem packedHolds_or_wrong {O : blake3.Tables} {key : Key} {b : Bounds} {policy : Policy}
    (hpolicy : key.policy? = some policy) {claim : PackedClaim}
    {stream : List UInt8} {output : Output}
    (hrun : (key.beepOpeningWithin b claim stream).runTables O = some (.ok output))
    {first second : blake3.Log} (hfirst : ∀ e ∈ first, O e.1.1 e.1.2 = e.2)
    (hsecond : ∀ e ∈ second, O e.1.1 e.1.2 = e.2) :
    PackedHolds claim.weights claim.target
        (messageOf b.scales policy first claim.root claim.mixerSeed output.binding.points
          claim.bindingValues)
      ∨ output.binding.points
          ∈ bindingSet policy (committedWord first claim.root (Johnson.firstCode policy))
      ∨ (setsOf (committedWord first claim.root (Johnson.firstCode policy)) claim.root
            claim.bindingValues claim.target (extendedOf b.scales policy claim)
            output.binding.points).Hit
          (committedWord second output.messages.folded.root (Johnson.secondCode policy))
          output.messages
      ∨ Broken O first claim.root (Johnson.firstCode policy) output.messages.folded.opening
      ∨ Broken O second output.messages.folded.root (Johnson.secondCode policy)
          output.messages.opening := by
  obtain ⟨extended, hextend, hbinding, hexchange⟩ :=
    exchange_of_beepOpeningWithin (bounds := b) hpolicy hrun
  have hpoints : output.binding.points.length = 2 := by
    rw [hbinding]
    exact length_points_bindingPoints O policy claim
  rw [extendedOf_eq hextend]
  rcases opened_or_broken hexchange hfirst hsecond with hopened | hbroken | hbroken
  · rcases holds_or_hit (Analysis.ranges_of_policy? hpolicy)
        (length_committedWord first claim.root (Johnson.firstCode policy))
        claim (length_toList_of_extend hextend) hpoints hopened with
      ⟨message, hmessage, hholds⟩ | hhit
    · by_cases hset : output.binding.points
          ∈ bindingSet policy (committedWord first claim.root (Johnson.firstCode policy))
      · exact Or.inr (Or.inl hset)
      · refine Or.inl ?_
        rw [messageOf, committed_eq_some hpoints hset hmessage]
        exact (packedHolds_iff_holdsOfAt hextend hmessage.1.1).mpr hholds
    · exact Or.inr (Or.inr (Or.inl hhit))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hbroken)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hbroken)))

/-! ## The bounds of the sets, for a key's policy -/

/-- The policy of a key is read from the key's frame. -/
theorem ofFrame?_of_policy? {key : Key} {policy : Policy} (h : key.policy? = some policy) :
    ∃ logWords dataWords, Policy.ofFrame? logWords dataWords key.frame = some policy := by
  unfold Key.policy? at h
  obtain ⟨layout, -, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨_, _, h⟩

/-- **The set of the binding points is small, for a key's policy**: it has at most
`Round.setSize` of the round `binding`, of the `(2 ^ 128) ^ 2` pairs of points. -/
theorem encard_bindingSet_le_of_policy? {key : Key} {policy : Policy}
    (hyp : RoundByRound policy) (hpolicy : key.policy? = some policy)
    (word : Fin (Johnson.firstCode policy).positions → List F128) :
    (bindingSet policy word).encard ≤ (Round.setSize policy .binding : ℕ) := by
  obtain ⟨logWords, dataWords, h⟩ := ofFrame?_of_policy? hpolicy
  exact hyp.encard_bindingSet_le h word

end PQZcash.Hinoki.Beep.Join
