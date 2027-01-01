module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Binding
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.FoldPoints
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Merkle
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Ties

@[expose] public section

/-!
# The opening, for the log of a run

The opening's step (`Beep.Join.packedHolds_or_wrong`) says: when the opening for a key accepts,
the packed claim holds of the message that a log gives the proof, or the binding points or a
challenge of the exchange is in its set, or a Merkle check is broken. This file states it for
the log of any computation `G` that asks the queries of the stage, with the ways of going wrong
as classes and events of that log.

## The statement

`opening_or_bad`: take a key whose policy has the round-by-round soundness, an accepted run of
its opening on a claim, and a computation `G` that asks the stage's queries. Then *either* the
packed claim holds of the message that the log of `G` gives the claim's root, seed and binding
evaluations (`Beep.Join.messageOfLog`), *or* the log is bad (`OpeningBad`):

* in the class of the binding points (`bindingWay`);
* in the class of a round that has a tie (`HasTie`, `tiedWay`): the first batch, the challenge
  and the batch of a fold, the batch between the levels, and the points that bind the second
  level;
* by an event of two queries (`PairBad`): one of the composition's eight (`pairEvents`), or a
  Merkle hash that is a root which an earlier query of the opening's own transcripts holds
  (`DigestGuess (ownRootOf offset)`): the proof's root in a query of the witness binding, or
  the second level's root in a query of the opening's transcript;
* in the class of the points of a fold (`pointsWay`), which are the tail of the block of the
  batch before them;
* by the positions of a level's queries, in their set (`Untied`), which have no class in this
  file.

`tiedWay_le`, `pointsWay_le` and `bindingWay_le` bound the chance of each class by the number
of queries times the term that `Counts.opening` has for the round, with its proof of work. The
two examples check, at the policies of the Rust's tests, what the bounds and the lemma ask of
the policy's numbers.

## How it is proved

The opening's step is taken at the whole log, for both words. A Merkle check is then broken
only by a collision in the log, since the log has the check's queries. A class reads the set of
a round at the log before a query that touches the round's block. There the reading is the
whole log's, or the extraction is unstable from that cut: the word of a root is the same by
both logs, or `Beep.Join.Unstable`, and the binding points are the run's, by `PointsFirst`. An
unstable extraction is an event of two queries, because the query of the cut, or the query of
a digest before it, holds the root: the proof's, by the composition's `rootOf`, and the second
level's at the place `offset`, for a round that comes after that root.

## What the lemma takes

* Nothing of the round-by-round soundness: the policy of the key is within the ranges
  (`Beep.Analysis.ranges_of_policy?`), which the opening's step derives.
* `Reads`, for every round: the transcript at a round's station fixes what the exchange read
  before the round, for an exchange that starts from the opening's header.
* `SecondRootAt`: the number of bytes of the opening's messages before its second root.
* `PointsFirst`: at every cut of the log at a query that touches the opening's transcript, the
  log before has the two queries of the binding points. A block behind a proof of work may be
  first touched by its work, and then the log before has the digest of the transcript. So a
  game gives this if it asks for the binding points before a sample and before the query of a
  digest.
* One point that binds the second level at least.

## What is proved, and what is not

Proved: the lemma, under these hypotheses. Not proved here: the hypotheses, and a tie for the last
way. Both are proved in other files, for a key's policy and the game that asks for the binding
points first: `PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Final.lean` lists them. The
positions of a level's queries are sampled until enough are distinct, so they are not a block. Their
class is the verifier's own sampling behind its proof of work, and their tie is `untiedTies`
(`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Untied.lean`).
-/

namespace PQZcash.Hinoki.Composition.Opening

variable {scales : ℕ}

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open RingSwitch (PackedClaim)
open RingSwitch.Packing (PackedHolds)
open Beep (Policy Round Tier Part Messages RoundByRound Sets seenAt rounds bindingSet
  bindingPoints committedWord header policyHeader)
open Beep.Join (setsOf messageOfLog pointsOf pointsOf_eq extendedOf extendedOf_eq Unstable Broken)

/-! ## The ways of going wrong, as the log has them -/

/-- **The binding points come first**: at every cut of the log at a query that touches the
opening's transcript for the claim, the log before has the queries of the claim's binding
points. -/
def PointsFirst (scales : ℕ) (O : blake3.Tables) (p : Policy) (claim : PackedClaim)
    (log : blake3.Log) : Prop :=
  ∀ after entry before, log = after ++ entry :: before →
    Touches p claim (extendedOf scales p claim) before entry.1 →
    ∀ x ∈ (bindingPoints p claim).queries O, x ∈ before.keys

/-- **The rounds whose class is `tiedWay`**: those behind a proof of work, and the points that
bind the second level. -/
def HasTie (round : Round) : Prop := BehindWork round ∨ round = .pin

/-- **The chance of the class of a round that has a tie.** For a round whose proof of work has
64 bits at most, a computation with `q i` queries to each oracle `i` goes wrong in the round's
class with probability at most the number of its queries times the round's term, which is the
term of the round in `Counts.opening`. -/
theorem tiedWay_le {α : Type} {p : Policy} (hr : Beep.Analysis.Ranges p) (read : Reading p)
    (parse : Round → List Transcript.Entry → Messages) {round : Round} (htied : HasTie round)
    (hbits : round.work p ≤ 64) {G : Blake3Comp α} {q : Blake3Oracle → ℕ}
    (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure {y | (tiedWay read parse round).Bad y.2}
      ≤ bound ((∑ i, q i : ℕ) * (roundTerm p round).error) := by
  rcases htied with hwork | rfl
  · rw [tiedWay_of_behindWork read parse hwork]
    cases round with
    | binding => exact absurd hwork id
    | pin => exact absurd hwork id
    | queries tier => exact absurd hwork id
    | batch =>
      exact workWay_le hr read _ (count := 2) (m := Tier.first.list p) rfl rfl rfl hbits hq
    | join =>
      exact workWay_le hr read _ (count := Beep.pinSamples p + Tier.first.queries p)
        (m := Tier.second.list p) (by change 1 + _ + _ = _; omega) rfl rfl hbits hq
    | fold tier index part =>
      cases part with
      | points => exact absurd hwork id
      | challenge =>
        exact workWay_le hr read _ (count := 0) (m := tier.outside p + 1 + 2 * tier.list p)
          rfl rfl (by rw [pow_zero, Nat.mul_one]; rfl) hbits hq
      | batch =>
        exact workWay_le hr read _ (count := tier.samples p index) (m := tier.list p) rfl rfl
          rfl hbits hq
  · rw [tiedWay_pin]
    exact blockWay_le hr read _ rfl rfl hq

-- At the two policies of the Rust's tests, every round's proof of work has 64 bits at most, and
-- there is a point that binds the second level: the hypotheses of `tiedWay_le` and of
-- `opening_or_bad` on the policy's numbers can be met.
example : (Beep.testPolicy.map fun p =>
    decide (0 < Round.length p .pin) && (rounds p).all fun round => decide (round.work p ≤ 64))
      = some true := by
  decide +kernel

example : (Beep.testDefaultPolicy.map fun p =>
    decide (0 < Round.length p .pin) && (rounds p).all fun round => decide (round.work p ≤ 64))
      = some true := by
  decide +kernel

/-- **An event of two queries**: one of the eight of the composition, or a Merkle hash that is
a root which an earlier query of the opening's own transcripts holds: the proof's root in a
query of the witness binding, or the opening's second root, at the place `offset`. -/
def PairBad (offset : ℕ) (log : blake3.Log) : Prop :=
  (∃ B ∈ pairEvents, B log) ∨ DigestGuess (ownRootOf offset) log

/-- **The positions of a level's queries are in their set**, all of them, for what the exchange
read before them. This way of going wrong has no class in this file: its class is `queriesWay`
(`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Positions.lean`). -/
def Untied {p : Policy} (sets : Sets p)
    (second : Fin (Beep.Johnson.secondCode p).positions → List F128) (m : Messages) : Prop :=
  ∃ tier, ∀ opened ∈ m.rows tier,
    opened.position ∈ sets.positions tier (seenAt p (.queries tier) second m)

/-- **The opening went wrong, as a log has it**: the log is bad in the class of the binding
points or of a round that has a tie, or it has an event of two queries, or it is bad in the
class of the points of a fold, or the positions of a level's queries are in their set, for the
words that the log gives the two roots. -/
def OpeningBad {p : Policy} (scales : ℕ)
    (parse : Round → List Transcript.Entry → Messages) (offset : ℕ) (claim : PackedClaim)
    (m : Messages) (points : List F128) (log : blake3.Log) : Prop :=
  (bindingWay p (Reading.ofLog p)).Bad log
    ∨ (∃ round ∈ rounds p, HasTie round ∧ (tiedWay (Reading.ofLog p) parse round).Bad log)
    ∨ PairBad offset log
    ∨ (∃ tier index, Round.fold tier index .points ∈ rounds p
      ∧ (pointsWay (Reading.ofLog p) parse tier index).Bad log)
    ∨ Untied (setsOf (committedWord log claim.root (Beep.Johnson.firstCode p)) claim.root
        claim.bindingValues claim.target (extendedOf scales p claim) points)
      (committedWord log m.folded.root (Beep.Johnson.secondCode p)) m

/-! ## The word of a root, at a cut of the log -/

/-- **The word of a root at a cut**: the log before a cut gives a root the word that the whole
log gives it, or the extraction is unstable from the cut. -/
theorem word_eq_or_unstable {O : blake3.Tables} {after before : blake3.Log}
    {entry : Σ x : blake3.Query, blake3.range x.1}
    (hlog : ∀ e ∈ after ++ entry :: before, O e.1.1 e.1.2 = e.2) (root : Digest)
    (code : Beep.Code) :
    committedWord before root code = committedWord (after ++ entry :: before) root code
      ∨ Unstable O before (after ++ [entry]) root := by
  have hsplit : after ++ entry :: before = (after ++ [entry]) ++ before := by
    rw [List.append_assoc, List.singleton_append]
  rw [hsplit] at hlog ⊢
  exact (Beep.Join.committedWord_append_or_unstable O
    (fun e he => hlog e (List.mem_append_right _ he))
    (fun e he => hlog e (List.mem_append_left _ he)) root code).imp Eq.symm id

/-- A collision of the salted leaf oracle is an event of two queries. -/
theorem pairBad_leaf {offset : ℕ} {log : blake3.Log} (h : log.HasCollision .merkleSaltedLeaf) :
    PairBad offset log :=
  .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩

/-- A collision of the node oracle is an event of two queries. -/
theorem pairBad_node {offset : ℕ} {log : blake3.Log} (h : log.HasCollision .merkleNode) :
    PairBad offset log :=
  .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    List.mem_cons_self)), h⟩

/-- A Merkle hash that is the left half of an earlier node is an event of two queries. -/
theorem pairBad_left {offset : ℕ} {log : blake3.Log} (h : DigestGuess leftOf log) :
    PairBad offset log :=
  .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))), h⟩

/-- A Merkle hash that is the right half of an earlier node is an event of two queries. -/
theorem pairBad_right {offset : ℕ} {log : blake3.Log} (h : DigestGuess rightOf log) :
    PairBad offset log :=
  .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))))), h⟩

/-- **An unstable extraction for the proof's root is an event of two queries**, at a cut at a
query to the transcript oracle, if that query or one before it holds the root, by the
composition's reading `rootOf`. -/
theorem pairBad_of_unstable {O : blake3.Tables} {offset : ℕ} {before after : blake3.Log}
    {entry : Σ x : blake3.Query, blake3.range x.1} {root : Digest}
    (he : entry.1.1 = .transcript) (hroot : ∃ e' ∈ entry :: before, rootOf e'.1 = some root)
    (hlog : ∀ e' ∈ after ++ entry :: before, O e'.1.1 e'.1.2 = e'.2)
    (h : Unstable O before (after ++ [entry]) root) :
    PairBad offset (after ++ entry :: before) := by
  rcases events_of_unstable_at rootOf he hroot hlog h with h | h | h | h | h
  · exact pairBad_leaf h
  · exact pairBad_node h
  · exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))), h⟩
  · exact pairBad_left h
  · exact pairBad_right h

/-- **An unstable extraction for a root of the opening's own transcripts is an event of two
queries**, at a cut at a query to the transcript oracle, if that query or one before it holds
the root, by `ownRootOf`. -/
theorem pairBad_of_unstable_own {O : blake3.Tables} {offset : ℕ} {before after : blake3.Log}
    {entry : Σ x : blake3.Query, blake3.range x.1} {root : Digest}
    (he : entry.1.1 = .transcript) (hroot : HoldsSecond offset root before entry)
    (hlog : ∀ e' ∈ after ++ entry :: before, O e'.1.1 e'.1.2 = e'.2)
    (h : Unstable O before (after ++ [entry]) root) :
    PairBad offset (after ++ entry :: before) := by
  rcases events_of_unstable_at (ownRootOf offset) he hroot hlog h with h | h | h | h | h
  · exact pairBad_leaf h
  · exact pairBad_node h
  · exact .inr h
  · exact pairBad_left h
  · exact pairBad_right h

/-- **A broken Merkle check is a collision**, for a log that has the check's queries. -/
theorem pairBad_of_broken {O : blake3.Tables} {offset : ℕ} {log : blake3.Log}
    (hlog : ∀ e ∈ log, O e.1.1 e.1.2 = e.2) {root : Digest} {code : Beep.Code}
    {opening : Merkle.Opening}
    (hcheck : ∀ x ∈ (opening.verify root code.positions.log2).queries O, x ∈ log.keys)
    (h : Broken O log root code opening) : PairBad offset log := by
  have hsub : log.keys ++ (opening.verify root code.positions.log2).queries O ⊆ log.keys :=
    fun x hx => (List.mem_append.mp hx).elim id (hcheck x)
  obtain ⟨hbreak⟩ := h
  rcases hbreak with collision | collision | hit
  · exact pairBad_leaf (hasCollision_of_collision hlog hsub collision)
  · exact pairBad_node (hasCollision_of_collision hlog hsub collision)
  · exact absurd (hcheck _ hit.mem) hit.fresh

/-! ## The root that a query holds -/

/-- A state of the opening's transcript for a claim holds the claim's commitment. -/
theorem commitment_of_hasHeader {p : Policy} {claim : PackedClaim} {extended : List F128}
    {s : Transcript} (hs : HasHeader p claim extended s) :
    commitment? s = some ⟨claim.root, claim.mixerSeed, claim.bindingValues⟩ := by
  obtain ⟨context, history⟩ := s
  obtain ⟨hcontext, trail, htrail⟩ := hs
  dsimp only at hcontext htrail
  subst hcontext htrail
  exact commitment?_opening p claim extended trail

/-- A query that touches the opening's transcript for a claim is a query to the transcript
oracle, and it or a query before it holds the claim's root. -/
theorem holds_of_touches {p : Policy} {claim : PackedClaim} {extended : List F128}
    {before : blake3.Log} {entry : Σ x : blake3.Query, blake3.range x.1}
    (h : Touches p claim extended before entry.1) :
    entry.1.1 = .transcript ∧ ∃ e' ∈ entry :: before, rootOf e'.1 = some claim.root := by
  obtain ⟨s, hvalid, hs, hsample | ⟨digest, bits, nonce, hdigest, hwork⟩⟩ := h
  · exact ⟨by rw [hsample], entry, List.mem_cons_self, by
      rw [hsample]
      exact rootOf_sampleQuery hvalid (by norm_num) (commitment_of_hasHeader hs)⟩
  · exact ⟨by rw [hwork], _, List.mem_cons_of_mem _ hdigest,
      rootOf_digestQuery hvalid (commitment_of_hasHeader hs)⟩

/-- A query of the block of the binding points is a query to the transcript oracle that holds
the root. -/
theorem holds_of_inBlock_binding (offset : ℕ) {p : Policy} {root seed : Digest} {count : ℕ}
    {x : blake3.Query} (h : InBlock count (bindingState p root seed) x) :
    x.1 = .transcript ∧ ownRootOf offset x = some root := by
  obtain ⟨blocks, -, rfl⟩ := h
  refine ⟨rfl, ?_⟩
  have hhistory : (afterSamples (bindingState p root seed) blocks).history
      = Transcript.Entry.absorbed root.toList
        :: ((bindingState p root seed).history.tail ++ blocks.map fun block =>
          Transcript.Entry.sampled (firstBytes 16 (by decide) block).toList) := by
    rw [history_afterSamples]
    rfl
  exact ownRootOf_binding offset (by rw [context_afterSamples]; rfl) hhistory 16

/-- The root that the exchange read is in what it read before a round that comes after it. -/
theorem root_before (m : Messages) {round : Round} (h : round.afterRoot = true) :
    (m.before round).folded.root = m.folded.root := by
  cases round with
  | binding => exact absurd h (by decide)
  | batch => exact absurd h (by decide)
  | pin => rfl
  | join => rfl
  | queries tier => cases tier <;> rfl
  | fold tier index part =>
    cases tier with
    | first => exact absurd h (by simp [Round.afterRoot])
    | second => rfl

/-! ## The opening of an accepted stage -/

/-- **The opening, for an accepted stage and the log of a computation.** Take a key whose
policy has the round-by-round soundness and one point that binds the second level at least, an
accepted run of its opening on a claim, and a computation `G` that asks the queries of the
stage, in whose log the binding points come first. Suppose that the transcript at each round's
station fixes what the exchange read before, and that the opening's second root is at
`offset`. Then *either* the packed claim holds of the message that the log of `G` gives the
claim's root, seed and binding evaluations, *or* the opening went wrong, as the log has it
(`OpeningBad`). -/
theorem opening_or_bad {α : Type} {key : Key} {policy : Policy}
    (hpolicy : key.policy? = some policy) (hpin : 0 < Round.length policy .pin)
    {parse : Round → List Transcript.Entry → Messages}
    (hreads : ∀ round, Reads policy round (parse round)) {offset : ℕ}
    (hoffset : SecondRootAt policy offset) (G : Blake3Comp α) (O : blake3.Tables)
    {claim : PackedClaim} {stream : List UInt8} {output : Beep.Output}
    (hrun : (key.beepOpeningWithin (SamplingLimits.reading scales).opening claim stream).runTables
        O = some (.ok output))
    (hqueries : ∀ x ∈ (key.beepOpeningWithin (SamplingLimits.reading scales).opening claim
        stream).queries O, x ∈ G.queries O)
    (hfirst : PointsFirst scales O policy claim (G.logFrom O [])) :
    PackedHolds claim.weights claim.target
        (messageOfLog scales policy (G.logFrom O []) claim.root claim.mixerSeed claim.bindingValues)
      ∨ OpeningBad (p := policy) scales parse offset claim output.messages output.binding.points
        (G.logFrom O []) := by
  have hL : ∀ e ∈ G.logFrom O [], O e.1.1 e.1.2 = e.2 :=
    (G.logFrom_spec O (log := []) fun _ he => by cases he).2.2
  have hkeys : ∀ x ∈ (key.beepOpeningWithin (SamplingLimits.reading scales).opening claim
      stream).queries O, x ∈ (G.logFrom O []).keys :=
    fun x hx => List.mem_keys_of_mem (G.mem_logFrom O (hqueries x hx))
  obtain ⟨extended, hextend, hbinding, hexchange⟩ :=
    Beep.Join.exchange_of_beepOpeningWithin (bounds := (SamplingLimits.reading scales).opening)
        hpolicy hrun
  rw [SamplingLimits.reading_scales] at hextend
  have hbp : output.binding.points = ((bindingPoints policy claim).runTables O).points := by
    rw [hbinding]
  have hpointsLength : output.binding.points.length = 2 := by
    rw [hbp]
    exact Beep.Join.length_points_bindingPoints O policy claim
  have hpointsL : pointsOf policy (G.logFrom O []) claim.root claim.mixerSeed
      = output.binding.points := by
    rw [hbp]
    exact pointsOf_eq hL policy claim fun x hx =>
      hkeys x (Beep.Join.mem_queries_beepOpening hpolicy hrun hx)
  have hasked : ∀ x ∈ Hinoki.Step.asked (Beep.exchange (· * ·) Beep.bounds.samples policy
      policy.firstSecurity policy.secondSecurity claim extended.toList output.binding.points) O
      { Beep.start stream with
        transcript := (Transcript.new .opening).absorbAll (header policy claim extended.toList) },
      x ∈ G.queries O := fun x hx =>
    hqueries x (Beep.Join.mem_queries_beepOpening_of_asked hpolicy hextend (by
      rw [← hbp]
      exact hx))
  unfold PointsFirst at hfirst
  unfold OpeningBad
  rw [extendedOf_eq hextend] at hfirst ⊢
  have hstep := Beep.Join.packedHolds_or_wrong hpolicy hrun hL hL
  rw [SamplingLimits.reading_scales, extendedOf_eq hextend] at hstep
  rcases hstep with h | h | h | h | h
  · -- The packed claim holds: the message is that of the whole log.
    refine .inl ?_
    rw [messageOfLog, hpointsL]
    exact h
  · -- The binding points are in the set of the whole log's word.
    by_cases hstable : ∀ after entry before, G.logFrom O [] = after ++ entry :: before →
        InBlock 2 (bindingState policy claim.root claim.mixerSeed) entry.1 →
        committedWord before claim.root (Beep.Johnson.firstCode policy)
          = committedWord (G.logFrom O []) claim.root (Beep.Johnson.firstCode policy)
    · refine .inr (.inl (binding_bad (Reading.ofLog policy) G O claim
        (fun x hx => hqueries x (Beep.Join.mem_queries_beepOpening hpolicy hrun hx))
        fun after entry before hlog hin => ?_))
      change ((bindingPoints policy claim).runTables O).points
        ∈ bindingSet policy (committedWord before claim.root (Beep.Johnson.firstCode policy))
      rw [hstable after entry before hlog hin, ← hbp]
      exact h
    · have hcut : ∃ after entry before, G.logFrom O [] = after ++ entry :: before
          ∧ InBlock 2 (bindingState policy claim.root claim.mixerSeed) entry.1
          ∧ committedWord before claim.root (Beep.Johnson.firstCode policy)
            ≠ committedWord (G.logFrom O []) claim.root (Beep.Johnson.firstCode policy) := by
        by_contra hnone
        exact hstable fun after entry before hlog hin =>
          by_contra fun hne => hnone ⟨after, entry, before, hlog, hin, hne⟩
      obtain ⟨after, entry, before, hlog, hin, hne⟩ := hcut
      have hL' : ∀ e ∈ after ++ entry :: before, O e.1.1 e.1.2 = e.2 := hlog ▸ hL
      rw [hlog] at hne ⊢
      obtain ⟨he, hroot⟩ := holds_of_inBlock_binding offset hin
      exact .inr (.inr (.inr (.inl (pairBad_of_unstable_own he
        ⟨entry, List.mem_cons_self, hroot⟩ hL'
        ((word_eq_or_unstable hL' claim.root _).resolve_left hne)))))
  · -- A challenge of the exchange is in its set.
    rcases h with ⟨round, hround, challenge, hchallenge, hmem⟩ | hpositions
    · have htied : HasTie round ∨ ∃ tier index, round = .fold tier index .points := by
        cases round with
        | binding => exact absurd hchallenge (by simp [Messages.challenge])
        | queries tier => exact absurd hchallenge (by simp [Messages.challenge])
        | batch => exact .inl (.inl trivial)
        | join => exact .inl (.inl trivial)
        | pin => exact .inl (.inr rfl)
        | fold tier index part =>
          cases part with
          | points => exact .inr ⟨tier, index, rfl⟩
          | challenge => exact .inl (.inl trivial)
          | batch => exact .inl (.inl trivial)
      · -- The set of the round, at a cut at a query that touches the opening's transcript.
        by_cases hstable : ∀ after entry before, G.logFrom O [] = after ++ entry :: before →
            Touches policy claim extended.toList before entry.1 →
            committedWord before claim.root (Beep.Johnson.firstCode policy)
              = committedWord (G.logFrom O []) claim.root (Beep.Johnson.firstCode policy)
        · by_cases hstable' : ∀ after entry before, G.logFrom O [] = after ++ entry :: before →
              Touches policy claim extended.toList before entry.1 →
              HoldsSecond offset output.messages.folded.root before entry →
              committedWord before output.messages.folded.root (Beep.Johnson.secondCode policy)
                = committedWord (G.logFrom O []) output.messages.folded.root
                  (Beep.Johnson.secondCode policy)
          · have hset : ∀ after entry before, G.logFrom O [] = after ++ entry :: before →
                Touches policy claim extended.toList before entry.1 →
                (round.afterRoot = true →
                  HoldsSecond offset output.messages.folded.root before entry) →
                challenge ∈ roundSet (Reading.ofLog policy) round before
                  (fixedOf claim extended.toList (output.messages.before round)) := by
              intro after entry before hlog htouch hholds
              have hbefore : ∀ e ∈ before, O e.1.1 e.1.2 = e.2 := fun e he =>
                hL e (hlog ▸ List.mem_append_right _ (List.mem_cons_of_mem _ he))
              have hpts : pointsOf policy before claim.root claim.mixerSeed
                  = output.binding.points := by
                rw [hbp]
                exact pointsOf_eq hbefore policy claim (hfirst after entry before hlog htouch)
              have hseen : (⟨output.messages.before round,
                  if round.afterRoot then
                    some (committedWord before (output.messages.before round).folded.root
                      (Beep.Johnson.secondCode policy))
                  else none⟩ : Beep.Seen policy)
                  = seenAt policy round
                    (committedWord (G.logFrom O []) output.messages.folded.root
                      (Beep.Johnson.secondCode policy)) output.messages := by
                unfold seenAt
                cases hafter : round.afterRoot with
                | false => rfl
                | true =>
                  rw [root_before output.messages hafter,
                    hstable' after entry before hlog htouch (hholds hafter)]
              have hgoal := hmem
              rw [← hseen, ← hpts, ← hstable after entry before hlog htouch] at hgoal
              exact hgoal
            rcases htied with (hwork | rfl) | ⟨tier, index, rfl⟩
            · rcases tied_bad (Reading.ofLog policy) (hreads round) hoffset G O rfl rfl rfl
                  rfl (Beep.Join.length_toList_of_extend hextend) hpointsLength hexchange hasked
                  hround hwork hchallenge hset with hbad | hguess | hcollision
              · exact .inr (.inr (.inl ⟨round, hround, .inl hwork, hbad⟩))
              · exact .inr (.inr (.inr (.inl (.inl ⟨_, List.mem_cons_of_mem _
                  List.mem_cons_self, hguess⟩))))
              · exact .inr (.inr (.inr (.inl (.inl ⟨_, List.mem_cons_self, hcollision⟩))))
            · obtain rfl : output.messages.folded.pinPoints = challenge :=
                Option.some.inj hchallenge
              exact .inr (.inr (.inl ⟨.pin, hround, .inr rfl,
                pin_bad (Reading.ofLog policy) (hreads .pin) hoffset G O rfl rfl rfl rfl
                  (Beep.Join.length_toList_of_extend hextend) hpointsLength hexchange hasked
                  hpin fun after entry before hlog htouch hholds =>
                    hset after entry before hlog htouch fun _ => hholds⟩))
            · exact .inr (.inr (.inr (.inr (.inl ⟨tier, index, hround,
                foldPoints_bad (Reading.ofLog policy) (hreads _) hoffset G O rfl rfl rfl rfl
                  (Beep.Join.length_toList_of_extend hextend) hpointsLength hexchange hasked
                  hround hchallenge hset⟩))))
          · have hcut : ∃ after entry before, G.logFrom O [] = after ++ entry :: before
                ∧ Touches policy claim extended.toList before entry.1
                ∧ HoldsSecond offset output.messages.folded.root before entry
                ∧ committedWord before output.messages.folded.root
                    (Beep.Johnson.secondCode policy)
                  ≠ committedWord (G.logFrom O []) output.messages.folded.root
                    (Beep.Johnson.secondCode policy) := by
              by_contra hnone
              exact hstable' fun after entry before hlog htouch hholds =>
                by_contra fun hne => hnone ⟨after, entry, before, hlog, htouch, hholds, hne⟩
            obtain ⟨after, entry, before, hlog, htouch, hholds, hne⟩ := hcut
            have hL' : ∀ e ∈ after ++ entry :: before, O e.1.1 e.1.2 = e.2 := hlog ▸ hL
            rw [hlog] at hne ⊢
            exact .inr (.inr (.inr (.inl (pairBad_of_unstable_own (holds_of_touches htouch).1
              hholds hL' ((word_eq_or_unstable hL' _ _).resolve_left hne)))))
        · have hcut : ∃ after entry before, G.logFrom O [] = after ++ entry :: before
              ∧ Touches policy claim extended.toList before entry.1
              ∧ committedWord before claim.root (Beep.Johnson.firstCode policy)
                ≠ committedWord (G.logFrom O []) claim.root (Beep.Johnson.firstCode policy) := by
            by_contra hnone
            exact hstable fun after entry before hlog htouch =>
              by_contra fun hne => hnone ⟨after, entry, before, hlog, htouch, hne⟩
          obtain ⟨after, entry, before, hlog, htouch, hne⟩ := hcut
          have hL' : ∀ e ∈ after ++ entry :: before, O e.1.1 e.1.2 = e.2 := hlog ▸ hL
          rw [hlog] at hne ⊢
          obtain ⟨he, hroot⟩ := holds_of_touches htouch
          exact .inr (.inr (.inr (.inl (pairBad_of_unstable he hroot hL'
            ((word_eq_or_unstable hL' claim.root _).resolve_left hne)))))
    · exact .inr (.inr (.inr (.inr (.inr hpositions))))
  · -- The first Merkle check is broken: the log has its queries, so two of them collide.
    exact .inr (.inr (.inr (.inl (pairBad_of_broken hL
      (fun x hx => hkeys x (Beep.Join.mem_queries_of_firstCheck hpolicy hrun hx)) h))))
  · exact .inr (.inr (.inr (.inl (pairBad_of_broken hL
      (fun x hx => hkeys x (Beep.Join.mem_queries_of_secondCheck hpolicy hrun hx)) h))))

end PQZcash.Hinoki.Composition.Opening
