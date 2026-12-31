module

public import PQZcash.Hinoki.Beep.Opening
public import PQZcash.Hinoki.Soundness.Beep.Committed
public import PQZcash.Hinoki.Soundness.Beep.Rounds
public import PQZcash.Hinoki.Soundness.Beep.Search

@[expose] public section

/-!
# The soundness of the BEEP opening, with the paper's theorem as a hypothesis

An accepted opening shows that the packed claim holds of a message that the root commits to,
unless the prover broke the Merkle tree or a challenge fell in a small set. This file says that
exactly. The part about the Merkle tree is proved (`PQZcash/Hinoki/Soundness/Beep/Committed.lean`,
`opensWord_or_break`). The part about the challenges is the round-by-round soundness of the BEEP
paper (Bloemen–Garreta, Theorem 4.6). Here it is the named hypothesis `RoundByRound`, with the
errors of `PQZcash/Hinoki/Soundness/Beep/Rounds.lean`, and
`PQZcash/Hinoki/Soundness/Beep/Analysis.lean` proves it for the policies of keys.

## The word, and the messages of its list

A root commits to a word: a row of field elements at each position. `committedWord` reads it
from the prover's queries, with the zero row where the queries hold no row of the right width.
The word need not be a codeword. The opening only shows that it is near one, so the code is
list decoded: `listOf p word` is the messages of `2 ^ packedLog` words whose codeword agrees
with the word at all positions but those that the first level's threshold leaves outside.
There are at most as many as the level's list bound (`Johnson.encard_messages_first_le`), and
there can be more than one.

## Which message the claim holds of

The proof's header has two binding evaluations, of the committed message at two points that the
transcript of the witness binding gives for the root. `candidates p word points values` is the
messages of the list with those evaluations at those points, and `bindingSet p word` is the
pairs of points at which two messages of the list have the same evaluations. The set is small
(`encard_bindingSet_le` in `PQZcash/Hinoki/Soundness/Beep/Binding.lean`). For points outside
it there is one candidate at most (`subsingleton_candidates`), and `committed` is that
message. The specification returns the first candidate in the order of
`findMessage`. The S1 extractor uses a list decoder with the same tie breaking
(`Common.Decode.select_eq`). So the committed message is fixed when the word, the
points and the evaluations are: by the prover's queries before the root is hashed, the root, and
the header of the proof. The circuit's challenges come after all three.

`HoldsOf extended target message` says that the packed claim holds of a message: the sum of the
extended weights times the words of the message is the target. With `Mask.dot_extend` that is
the sum of the claim's own weights times the data words that the message hides, which is the
claim that the ring switch leaves.

## The hypothesis

`RoundByRound p` has two fields, for what is taken from the paper.

* `evader`: a message that is not zero has the binding evaluation zero at no more than
  `2 ^ packedLog - 1` points (the paper's Lemma 2.5, for the weights that the verifier
  computes).
* `sound`: for a word, a claim and two binding points there is a set for each challenge of the
  exchange, no larger than `Round.setSize` allows. Each set is a function of what the exchange
  read and sampled before the challenge (`Seen`, `Messages.before`), so it is fixed before the
  challenge is sampled. If the exchange accepts and the rows that it opened are rows of the
  word, and of a word for the second root, then *either* the packed claim holds of a candidate,
  *or* a challenge is in its set (`Sets.Hit`).

What the paper's theorem takes, and where each comes from here:

| The paper | Here |
|---|---|
| the field `F`, and `M` | the field of `2 ^ 128` elements, and `M = 2 ^ 128` |
| the codes, their `n` and `δ n` | `Tier.code`, `Tier.positions`, `Tier.outside` |
| the list bounds `L_j`, `L'` | `Tier.list`, proved in `PQZcash/Hinoki/Soundness/Johnson.lean` |
| the evaders' errors `ε_j`, `ε'` | `(2 ^ h - 1) / 2 ^ 128` a point: `evader`, and in `sound` |
| the numbers `m`, `m'`, `Q` | `Tier.samples`, `pinSamples`, `Tier.queries` |

The theorem also asks that `δ` is positive and below the relative distance of the code. That is
`0 < Tier.outside` and `Tier.outside ≤ Tier.positions - 2 ^ (Tier.log - Tier.folds)`, which a
policy decides, and which is not proved here for the policies of keys.

## What is proved, and what is not

Proved: an accepted Merkle check opens rows of the committed word, or the prover has a collision
or a hit (`opensWord_or_break`). At most one candidate has the binding evaluations, outside the
set of the binding points (`subsingleton_candidates`, `committed_eq_some`). The final test says
that the last claim holds of the final message (`holdsOf_final`). Two rounds are counted from
the list bound: the binding points (`PQZcash/Hinoki/Soundness/Beep/Binding.lean`) and the first
batch (`PQZcash/Hinoki/Soundness/Beep/Batch.lean`).

Not proved in this file: `RoundByRound`, in both fields.
`PQZcash/Hinoki/Soundness/Beep/Analysis.lean` proves both for the policies of keys, of the
verifier's own exchange, which differs from the paper's Construction 4.5 in the three ways that
`PQZcash/Hinoki/Soundness/Beep/Rounds.lean` lists. Nothing here is about chance:
how a challenge is read from an
oracle's answer, what a proof of work costs, and how the positions of the queries are sampled
belong to the composition of the stages.
-/

namespace PQZcash.Hinoki.Beep

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Coding
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Merkle
open RingSwitch (PackedClaim)

/-! ## The word that a root commits to -/

/-- **The word that a root commits to**, for a code and the prover's queries so far: at each
position the row that the queries hold for it (`committedRow`), and the zero row where they hold
none, or one that has not a field element for each lane. -/
def committedWord (log : blake3.Log) (root : Digest) (code : Code) :
    Fin code.positions → List F128 :=
  fun position =>
    match committedRow log root code.positions.log2 position with
    | some opened =>
      if opened.row.length = code.lanes then opened.row else List.replicate code.lanes 0
    | none => List.replicate code.lanes 0

/-- A row of the committed word has a field element for each lane. -/
theorem length_committedWord (log : blake3.Log) (root : Digest) (code : Code)
    (position : Fin code.positions) :
    (committedWord log root code position).length = code.lanes := by
  unfold committedWord
  split
  · split
    · assumption
    · simp
  · simp

/-- The rows that an opening opened are rows of a word, at their positions. -/
def OpensWord {n : ℕ} (word : Fin n → List F128) (opening : Merkle.Opening) : Prop :=
  ∀ opened ∈ opening.rows, ∃ h : opened.position < n, word ⟨opened.position, h⟩ = opened.row

/-- Rows that the queries hold, of the right width, are rows of the committed word. -/
theorem opensWord_committedWord {log : blake3.Log} {root : Digest} {code : Code}
    {opening : Merkle.Opening}
    (hrows : ∀ opened ∈ opening.rows,
      committedRow log root code.positions.log2 opened.position = some opened)
    (hwidth : ∀ opened ∈ opening.rows, opened.row.length = code.lanes) :
    OpensWord (committedWord log root code) opening := by
  intro opened hmem
  have hrow := hrows opened hmem
  have hlt : opened.position < code.positions := by
    have hpositions : 2 ^ code.positions.log2 = code.positions := by
      rw [Code.positions, Nat.log2_two_pow]
    rw [← hpositions]
    by_contra hnot
    simp only [committedRow, hnot, ↓reduceIte] at hrow
    exact absurd hrow (by simp)
  refine ⟨hlt, ?_⟩
  simp only [committedWord, hrow, hwidth opened hmem, ↓reduceIte]

/-- **An accepted Merkle check opens rows of the committed word, or the prover has a break.**
For oracles that answer as a log says, and rows of the right width: if the check of an opening
against a root accepts, then *either* the opened rows are rows of the word that the root commits
to in the log, *or* there is a collision of two leaves or of two nodes, or a hit: a query that
the log has not, answered with a digest that the log had fixed (`breakOfOpening`, which computes
the break). The conclusion says that a break exists: what takes it is an event of the log, and the
break that the top theorem returns as data is found again in the log by `Composition.breakOf`. -/
theorem opensWord_or_break (O : blake3.Tables) {log : blake3.Log}
    (hlog : ∀ e ∈ log, O e.1.1 e.1.2 = e.2) {root : Digest} {code : Code}
    {opening : Merkle.Opening}
    (h : (opening.verify root code.positions.log2).runTables O = true)
    (hwidth : ∀ opened ∈ opening.rows, opened.row.length = code.lanes) :
    OpensWord (committedWord log root code) opening
      ∨ Nonempty
        (Collision O .merkleSaltedLeaf
            (log.keys ++ (opening.verify root code.positions.log2).queries O)
          ⊕ Collision O .merkleNode
              (log.keys ++ (opening.verify root code.positions.log2).queries O)
            ⊕ Hit O (digestTargets (fixedDigests log root)) log.keys
              ((opening.verify root code.positions.log2).queries O)) := by
  by_cases hrows : ∀ opened ∈ opening.rows,
      committedRow log root code.positions.log2 opened.position = some opened
  · exact Or.inl (opensWord_committedWord hrows hwidth)
  · push Not at hrows
    obtain ⟨opened, hmem, hne⟩ := hrows
    exact Or.inr ⟨breakOfOpening O hlog h hmem hne⟩

/-! ## The messages of a word's list, and the one that the binding evaluations pin -/

/-- **The list of a word**, at the first level of a policy: the messages of `2 ^ packedLog`
words whose codeword, with the verifier's basis, agrees with the word at all positions but as
many as the level's threshold leaves outside, or at more. It has at most as many messages as the
level's list bound (`Johnson.encard_messages_first_le`). -/
def listOf (p : Policy) (word : Fin (Johnson.firstCode p).positions → List F128) :
    Set (List F128) :=
  {message ∈ {message : List F128 | message.length = 2 ^ p.packedLog}
    | (Johnson.firstCode p).positions
        - (Johnson.threshold (Johnson.firstCode p) (Johnson.firstSlack p)).outside
      ≤ agreement (Johnson.codeword (NovelBasis.new (· * ·) p.packedLog) (Johnson.firstCode p)
          message) word}

/-- **The binding evaluations of a message** at points: for each point, the sum of the message
with the weights of one evaluation of the whole message there (`interleavedWeights`), which are
the weights that the first batch joins to the claim's (`Folded.weights`). -/
def evaluationsAt (p : Policy) (points message : List F128) : List F128 :=
  points.map fun z =>
    dot (· * ·)
      (interleavedWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
        p.first.lanesLog z)
      message

/-- **The candidates**: the messages of a word's list that have given evaluations at given
points. -/
def candidates (p : Policy) (word : Fin (Johnson.firstCode p).positions → List F128)
    (points values : List F128) : Set (List F128) :=
  {message ∈ listOf p word | evaluationsAt p points message = values}

/-- **The set of the binding points** of a word: the pairs of points at which two different
messages of the word's list have the same evaluations. It is fixed by the word. -/
def bindingSet (p : Policy) (word : Fin (Johnson.firstCode p).positions → List F128) :
    Set (List F128) :=
  {points | points.length = 2 ∧ ∃ message ∈ listOf p word, ∃ other ∈ listOf p word,
    message ≠ other ∧ evaluationsAt p points message = evaluationsAt p points other}

/-- **The binding evaluations pin one candidate.** For two points outside the set of the binding
points, at most one message of the word's list has given evaluations there. -/
theorem subsingleton_candidates {p : Policy}
    {word : Fin (Johnson.firstCode p).positions → List F128} {points : List F128}
    (hpoints : points.length = 2) (hset : points ∉ bindingSet p word) (values : List F128) :
    (candidates p word points values).Subsingleton := by
  intro message hmessage other hother
  by_contra hne
  exact hset ⟨hpoints, message, hmessage.1, other, hother.1, hne, hmessage.2.trans hother.2.symm⟩

/-- **The agreement of two words, counted**: the positions at which they agree, counted along
the list of the positions. `agreement` counts a `Finset`, whose proofs take `Classical.choice`;
this is the same number (`countAgreement_eq`), with none. -/
def countAgreement {n : ℕ} {α : Type} [DecidableEq α] (u v : Fin n → α) : ℕ :=
  (List.finRange n).countP fun i => u i = v i

/-- The counted agreement is the agreement. -/
theorem countAgreement_eq {n : ℕ} {α : Type} [DecidableEq α] (u v : Fin n → α) :
    countAgreement u v = agreement u v := by
  simp [countAgreement, agreement, Fin.univ_def, Finset.card, List.countP_eq_length_filter]

/-- **Whether a message is a candidate**, computed: it has `2 ^ packedLog` words, its codeword
agrees with the word at enough positions, and its evaluations at the points are the values
(`isCandidate_iff`). -/
def isCandidate (p : Policy) (word : Fin (Johnson.firstCode p).positions → List F128)
    (points values message : List F128) : Bool :=
  decide (message.length = 2 ^ p.packedLog
    ∧ (Johnson.firstCode p).positions
        - (Johnson.threshold (Johnson.firstCode p) (Johnson.firstSlack p)).outside
      ≤ countAgreement
          (Johnson.codeword (NovelBasis.new (· * ·) p.packedLog) (Johnson.firstCode p) message)
          word
    ∧ evaluationsAt p points message = values)

/-- The computed test is membership in the candidates. -/
theorem isCandidate_iff {p : Policy} {word : Fin (Johnson.firstCode p).positions → List F128}
    {points values message : List F128} :
    isCandidate p word points values message = true
      ↔ message ∈ candidates p word points values := by
  simp only [isCandidate, decide_eq_true_eq, countAgreement_eq, candidates, listOf,
    Set.mem_ofPred_eq, and_assoc]

/-- **The committed message**: a message of the word's list that has the given evaluations at
the given points, if there is one. For points outside the set of the binding points it is the
only one (`committed_eq_some`). It is a function of the word, the points and the evaluations,
and of nothing that is sampled after them.

The legacy extractor searches through messages of `2 ^ packedLog` words by
`findMessage` and returns the first that passes `isCandidate`. The S1
extractor decodes the lanes at the first level's threshold and checks both
binding evaluations. `Common.Decode.select_eq` proves that the two choices
agree even when there are multiple candidates. The word itself, the
points and the data words are read from the log by functions
(`committedWord`, `Join.pointsOf`, `Join.dataAt`). -/
def committed (p : Policy)
    (word : Fin (Johnson.firstCode p).positions → List F128) (points values : List F128) :
    Option (List F128) :=
  findMessage (isCandidate p word points values) (2 ^ p.packedLog)

/-- What the search returns as the committed message is a candidate. -/
theorem mem_candidates_of_committed {p : Policy}
    {word : Fin (Johnson.firstCode p).positions → List F128} {points values message : List F128}
    (h : committed p word points values = some message) :
    message ∈ candidates p word points values :=
  isCandidate_iff.1 (findMessage_spec h).2

/-- If there is a candidate, the search returns one as the committed message. -/
theorem isSome_committed {p : Policy}
    {word : Fin (Johnson.firstCode p).positions → List F128} {points values message : List F128}
    (hmessage : message ∈ candidates p word points values) :
    (committed p word points values).isSome :=
  isSome_findMessage hmessage.1.1 (isCandidate_iff.2 hmessage)

/-- For two points outside the set of the binding points, a candidate is the committed
message. -/
theorem committed_eq_some {p : Policy}
    {word : Fin (Johnson.firstCode p).positions → List F128} {points values message : List F128}
    (hpoints : points.length = 2) (hset : points ∉ bindingSet p word)
    (hmessage : message ∈ candidates p word points values) :
    committed p word points values = some message := by
  obtain ⟨found, hfound⟩ := Option.isSome_iff_exists.1 (isSome_committed hmessage)
  rw [hfound]
  exact congrArg some
    (subsingleton_candidates hpoints hset values (mem_candidates_of_committed hfound) hmessage)

/-- **The packed claim holds of a message**: the sum of the extended weights times the words of
the message is the target. The weights are the claim's, extended to the committed message
(`Mask.extend`), so this is the claim that the ring switch leaves, about the data words that the
message hides (`Mask.dot_extend`). -/
def HoldsOf (extended : List F128) (target : F128) (message : List F128) : Prop :=
  dot (· * ·) extended message = target

/-- **The final test opens the last claim for the final message.** In an accepted exchange, the
claim that the second level ends with holds of the final message, with the weights that the
opening computes. -/
theorem holdsOf_final {O : blake3.Tables} {p : Policy} {first second : Security}
    {claim : PackedClaim} {extended bindingPoints : List F128} {m : Messages}
    (h : Read (· * ·) O p first second claim extended bindingPoints m) :
    HoldsOf (m.folded.weights (· * ·) p extended bindingPoints)
      (m.folded.secondClaim (· * ·) claim.target claim.bindingValues) m.folded.final := by
  have hopens := h.opens
  rw [Folded.opens, beq_iff_eq] at hopens
  exact hopens

/-! ## What is fixed before a challenge -/

/-- A fold as far as one of its challenges: what the fold read and sampled before it. -/
def Fold.before (fold : Fold) : Part → Fold
  | .points =>
    { points := [], evaluations := [], constant := 0, leading := 0, challenge := 0, batch := [] }
  | .challenge => { fold with challenge := 0, batch := [] }
  | .batch => { fold with batch := [] }

/-- The folds of a level as far as a challenge of the fold `index`: the folds before that one,
and that one as far as the challenge. -/
def foldsBefore (index : ℕ) (part : Part) (folds : List Fold) : List Fold :=
  folds.take index ++ (folds[index]?.map (·.before part)).toList

/-- An opening with no rows. -/
def noRows : Merkle.Opening := { rows := [], siblings := [] }

/-- What the opening reads and samples, with nothing read yet. -/
def Folded.blank : Folded where
  batch := []
  first := []
  root := Vector.replicate 32 0
  pinPoints := []
  pinClaims := []
  opening := noRows
  join := []
  second := []
  final := []

/-- **What an exchange read and sampled before a challenge**, in the order of `Beep.exchange`:
the messages with the challenge and everything after it left out. The rows of a level's queries
come after their positions, and the final message before the positions of the second level. -/
def Messages.before (m : Messages) : Round → Messages
  | .binding | .batch => { folded := Folded.blank, opening := noRows }
  | .fold .first index part =>
    { folded := { Folded.blank with
        batch := m.folded.batch, first := foldsBefore index part m.folded.first }
      opening := noRows }
  | .pin =>
    { folded := { Folded.blank with
        batch := m.folded.batch, first := m.folded.first, root := m.folded.root }
      opening := noRows }
  | .queries .first =>
    { folded := { m.folded with opening := noRows, join := [], second := [], final := [] }
      opening := noRows }
  | .join =>
    { folded := { m.folded with join := [], second := [], final := [] }, opening := noRows }
  | .fold .second index part =>
    { folded := { m.folded with
        second := foldsBefore index part m.folded.second, final := [] }
      opening := noRows }
  | .queries .second => { folded := m.folded, opening := noRows }

/-- Whether a challenge is sampled after the exchange read the root of the second level. -/
def Round.afterRoot : Round → Bool
  | .binding | .batch | .fold .first _ _ => false
  | .pin | .queries _ | .join | .fold .second _ _ => true

/-- **What is fixed when a challenge of the exchange is sampled**, apart from the word of the
first level, the claim and the binding points, which are fixed before the exchange starts. -/
structure Seen (p : Policy) where
  /-- What the exchange read and sampled before the challenge. -/
  messages : Messages
  /-- The word that the root of the second level commits to, once the exchange has read the
  root. -/
  second : Option (Fin (Johnson.secondCode p).positions → List F128)

/-- What is fixed when a challenge is sampled, in an exchange that read and sampled `m`, with
the word `second` for the root of the second level. -/
def seenAt (p : Policy) (round : Round)
    (second : Fin (Johnson.secondCode p).positions → List F128) (m : Messages) : Seen p where
  messages := m.before round
  second := if round.afterRoot then some second else none

/-- The field elements that one of a fold's challenges is. -/
def Fold.part (fold : Fold) : Part → List F128
  | .points => fold.points
  | .challenge => [fold.challenge]
  | .batch => fold.batch

/-- The folds of a level that an exchange read. -/
def Messages.folds (m : Messages) : Tier → List Fold
  | .first => m.folded.first
  | .second => m.folded.second

/-- **The field elements that a challenge of the exchange is**, in what the exchange read and
sampled. There are none for the binding points, which are sampled before the exchange, and for
the positions of a level's queries, which are not field elements (`Messages.rows`). -/
def Messages.challenge (m : Messages) : Round → Option (List F128)
  | .binding => none
  | .batch => some m.folded.batch
  | .fold tier index part => (m.folds tier)[index]?.map (·.part part)
  | .pin => some m.folded.pinPoints
  | .queries _ => none
  | .join => some m.folded.join

/-- The rows that the queries of a level opened, each with its position. -/
def Messages.rows (m : Messages) : Tier → List Merkle.OpenedRow
  | .first => m.folded.opening.rows
  | .second => m.opening.rows

/-! ## The sets of the challenges -/

/-- **A set for each challenge of the exchange**, as a function of what is fixed when the
challenge is sampled. -/
structure Sets (p : Policy) where
  /-- The set of a challenge of field elements. -/
  elements : Round → Seen p → Set (List F128)
  /-- For the positions of a level's queries: a set of positions. The queries are in their set
  when every one of them is at a position of this set. -/
  positions : Tier → Seen p → Finset ℕ

/-- **The sets are no larger than the errors of the rounds allow.** A set of field elements has
at most `Round.setSize` of them. A set of positions has at most as many as the positions at
which a word of the level's list agrees with its codeword, so that at most `Round.setSize` of
the ways to sample the level's distinct positions stay in it. -/
def Sets.Bounded {p : Policy} (sets : Sets p) : Prop :=
  (∀ round seen, (sets.elements round seen).encard ≤ (round.setSize p : ℕ))
    ∧ ∀ tier seen, (sets.positions tier seen).card ≤ tier.agreement p

/-- **A challenge of an exchange is in its set**: one of the challenges of field elements, or
all the positions of a level's queries. -/
def Sets.Hit {p : Policy} (sets : Sets p)
    (second : Fin (Johnson.secondCode p).positions → List F128) (m : Messages) : Prop :=
  (∃ round ∈ rounds p, ∃ challenge, m.challenge round = some challenge
      ∧ challenge ∈ sets.elements round (seenAt p round second m))
    ∨ ∃ tier, ∀ opened ∈ m.rows tier,
      opened.position ∈ sets.positions tier (seenAt p (.queries tier) second m)

/-! ## The hypothesis -/

/-- **A zero evader of one point** (the paper's Definition 2.2, with the error of its Lemma
2.5): weights for each point, with which a message of `2 ^ log` words that is not zero has the
sum zero at no more than `2 ^ log - 1` points. -/
def ZeroEvader (weights : F128 → List F128) (log : ℕ) : Prop :=
  ∀ message : List F128, message.length = 2 ^ log → (∃ word ∈ message, word ≠ 0) →
    {z : F128 | dot (· * ·) (weights z) message = 0}.encard ≤ (2 ^ log - 1 : ℕ)

/-- **An exchange that the verifier accepted, with a word for each of its two roots.** -/
structure Opened (p : Policy) (claim : PackedClaim) (extended bindingPoints : List F128)
    (word : Fin (Johnson.firstCode p).positions → List F128)
    (second : Fin (Johnson.secondCode p).positions → List F128) (m : Messages) : Prop where
  /-- The verifier's exchange accepted and read `m`: against some oracles, from some state of
  its stream and its transcript, and within some bound on the samples of a level's positions. -/
  run : ∃ (O : blake3.Tables) (attempts : ℕ) (e last : Exchange),
    (exchange (· * ·) attempts p p.firstSecurity p.secondSecurity claim extended
      bindingPoints).result O e = .ok (m, last)
  /-- A row of the second word has a field element for each lane. -/
  second_width : ∀ position, (second position).length = (Johnson.secondCode p).lanes
  /-- The rows that the first level opened are rows of the first word. -/
  first_rows : OpensWord word m.folded.opening
  /-- The rows that the second level opened are rows of the second word. -/
  second_rows : OpensWord second m.opening

/-- **The round-by-round soundness of the opening, as a hypothesis** of this file's lemmas, for a
policy: the statement of the BEEP paper (Bloemen–Garreta, [BEEP: IOPPs from List Decoding with
Better Elimination of Pretenders](https://eprint.iacr.org/2026/2930)) for the verifier's
exchange. `Beep.Analysis.roundByRound_of_policy?` proves it for the policy of a key.

The paper's Theorem 4.6 says that its Construction 4.5 is round-by-round sound, with an error
for each round: a prover whose word has no message near it that satisfies the claim gets to an
accepted transcript only through a challenge that is in a set, fixed before the challenge is
sampled, of no more than the round's error of all challenges. `sound` is that, for the
verifier's own exchange and with the errors of `Round.setSize`. Where the exchange is not the
paper's construction (`PQZcash/Hinoki/Soundness/Beep/Rounds.lean`), the statement is of the
exchange.

The list bounds that the theorem takes are not assumed: they are proved in
`PQZcash/Hinoki/Soundness/Johnson.lean`, for the thresholds that the errors are computed
from. -/
structure RoundByRound (p : Policy) : Prop where
  /-- **The zero evader's error** (the paper's Lemma 2.5): a committed message that is not zero
  has the binding evaluation zero at no more than `2 ^ packedLog - 1` points. The errors of
  `sound` take the same of each evaluation that a fold or the second level samples a point
  for. -/
  evader : ZeroEvader
    (interleavedWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
      p.first.lanesLog) p.packedLog
  /-- **The opening is round-by-round sound, with the errors of the rounds.** Fix a word of the
  first level, whose rows have a field element for each lane, a claim with weights for the
  whole committed message, and two binding points. Then there are sets for the challenges of
  the exchange, no larger than the errors allow, and each a function of what the exchange read
  and sampled before its challenge, and of the second word once the exchange has read its root.
  For every accepted exchange whose opened rows are rows of the word, and of a second word:
  *either* a message of the word's list has the claim's binding evaluations at the binding
  points and the packed claim holds of it, *or* a challenge is in its set. -/
  sound : ∀ word : Fin (Johnson.firstCode p).positions → List F128,
    (∀ position, (word position).length = (Johnson.firstCode p).lanes) →
    ∀ (claim : PackedClaim) (extended bindingPoints : List F128),
      extended.length = 2 ^ p.packedLog → bindingPoints.length = 2 →
      ∃ sets : Sets p, sets.Bounded ∧ ∀ second m,
        Opened p claim extended bindingPoints word second m →
          (∃ message ∈ candidates p word bindingPoints (bindingClaims claim.bindingValues),
              HoldsOf extended claim.target message)
            ∨ sets.Hit second m

end PQZcash.Hinoki.Beep
