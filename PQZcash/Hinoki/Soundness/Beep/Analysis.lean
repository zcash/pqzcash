module

public import PQZcash.Hinoki.Soundness.Beep.Analysis.Exchange
public import PQZcash.Hinoki.Soundness.Beep.Analysis.States
public import PQZcash.Hinoki.Soundness.Beep.Analysis.Switch

@[expose] public section

/-!
# The round-by-round soundness of the BEEP opening

`Beep.RoundByRound` (`PQZcash/Hinoki/Soundness/Beep.lean`) is what the soundness of the opening
takes from the BEEP paper (Bloemen–Garreta, [BEEP: IOPPs from List Decoding with Better
Elimination of Pretenders](https://eprint.iacr.org/2026/2930), Theorem 4.6), stated of the
verifier's own exchange. This file proves it, for every policy of a key
(`roundByRound_of_ofFrame?`, `roundByRound_of_policy?`). Nothing about the code is assumed: the
list bounds are the Johnson bound of `PQZcash/Hinoki/Soundness/Johnson.lean`, and no correlated
agreement of the code is used.

## The sets

`Beep.RoundByRound` asks, for a word of the first level, a claim and two binding points, for a
set for each challenge of the exchange: no larger than the round's error allows, and a function
of what is fixed when the challenge is sampled. `sets` gives them, from the round lemmas of
`PQZcash/Hinoki/Soundness/Beep/Analysis/`.

A level starts with a state: its word, the verifier's weights and its claim (`firstStart`,
`secondStart`). The state in front of each of its folds is `Setting.stateAt`, and the sets of a
fold's three challenges are those of `PQZcash/Hinoki/Soundness/Beep/Analysis/States.lean`,
taken at what the exchange read before the challenge (`Setting.partSet`).

| The challenge | Its set |
|---|---|
| the first batch | `Beep.batchSet` of the first word's list |
| a fold's points | `Setting.foldPoints`: too many challenges with a pretender |
| a fold's challenge | `Setting.foldChallenge`: the sumcheck, and the pretenders if few |
| a fold's batch | `Setting.foldBatch`: `Beep.batchSet` of the folded word's list |
| the points that bind the second message | `Setting.pinSet` of the second word |
| the first level's positions | `Setting.farSet`, for the message that the points pin |
| the batch between the levels | `joinSet`: `Beep.batchSet` of the second word's list |
| the second level's positions | `Setting.farSet`, for the final message |

Every set has the size of `Round.setSize`, whatever the exchange read
(`Ranges.sets_bounded`).

## The argument

`Ranges.holds_or_hit` goes through an accepted exchange from its end. The final message opens
the last claim, and each queried row of the second level is made to fold to the final
message's value at its position. So the final message is near the word that the second
commitment folds to, and the state after the second level's folds is alive, or the queries are
in their set. If a level's state is alive after its folds, it is alive before them, or a
challenge of a fold is in its set (`Ranges.start_alive_or_hit`). The second level starts
after the batch between the levels: outside that batch's set, a message of the second word's
list has the claim after the first level's folds, the evaluations at the points that bind it,
and the values of the first level's queried rows. Outside the set of those points it is the
only such message of the list, so it is near the word that the first commitment folds to, or
the first level's queries are in their set. The first level's folds follow, and the first
batch: a message of the first word's list that has the batched claim is a candidate of which
the packed claim holds, or the batch is in its set (`Beep.candidate_of_firstClaim`).

## Where the opening is not the paper's construction

The three differences that `PQZcash/Hinoki/Soundness/Beep/Rounds.lean` lists do not break the
argument. The opening starts with a batch of three claims and no queries, which is the first
step above. Its positions are distinct, which matters only to how likely a set of positions
is: a set of a level's queries has fewer positions than the level's agreement count. And the
second level ends with the final message in the clear, so the last queries are against that
message, with no points and no batch after them.

The paper's theorem asks that the positions outside the threshold are fewer than the code's
distance. That holds at the thresholds of the Johnson analysis
(`Setting.Valid.rank_lt_agreement`). It also asks that some position is outside the
threshold, which the argument does not use.

## What is proved, and what is not

Proved: `Beep.RoundByRound p` for a policy within the ranges of `Ranges`
(`Ranges.roundByRound`), which every policy that is read from a key's frame is
(`ranges_of_ofFrame?`). Both fields: the zero evader's error, and the round-by-round soundness
with the errors of `Round.setSize`.

Not proved: anything about chance. A set is a set of challenges, and its size is a count: how
a challenge is read from an oracle's answer, how the positions of a level are sampled, what a
proof of work costs, and that the opened rows are rows of the committed words
(`Beep.Opened`, from `Beep.opensWord_or_break`) belong to the composition of the stages.
-/

namespace PQZcash.Hinoki.Beep.Analysis

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Coding
open RingSwitch (PackedClaim)

/-! ## The levels of a policy -/

/-- **The level of a policy**, as far as its code goes: the basis of the committed message, the
level's code, and its explicit slack. -/
def setting (p : Policy) (tier : Tier) : Setting :=
  { size := p.packedLog, code := tier.code p, slack := tier.slack p }

/-- **The ranges of a policy** within which the analysis holds: its two levels are within the
ranges of `Setting.Valid`. Every policy of a key is (`ranges_of_ofFrame?`). -/
structure Ranges (p : Policy) : Prop where
  /-- The first level is within the ranges. -/
  first : (setting p .first).Valid
  /-- The second level is within the ranges. -/
  second : (setting p .second).Valid

/-- Each level of a policy within the ranges is within them. -/
theorem Ranges.valid {p : Policy} (h : Ranges p) : ∀ tier, (setting p tier).Valid
  | .first => h.first
  | .second => h.second

/-- **The policy of a key is within the ranges.** -/
theorem ranges_of_ofFrame? {logWords dataWords : ℕ} {frame : Vector UInt8 6} {p : Policy}
    (h : Policy.ofFrame? logWords dataWords frame = some p) : Ranges p where
  first :=
    { range := (Johnson.inRange_of_ofFrame? h).1
      size_le := (Johnson.basis_of_ofFrame? h).1
      log_le := le_refl _
      lanes_le := (Johnson.basis_of_ofFrame? h).2.1 }
  second :=
    { range := (Johnson.inRange_of_ofFrame? h).2
      size_le := (Johnson.basis_of_ofFrame? h).1
      log_le := Nat.sub_le _ _
      lanes_le := (Johnson.basis_of_ofFrame? h).2.2 }

/-- The lanes of the message whose evaluation the first fold of a level samples points for: the
very first fold of the opening folds a message that is still in rows of lanes. -/
def interleavedOf (p : Policy) : Tier → Option ℕ
  | .first => some (p.first.lanesLog - 1)
  | .second => none

/-- Those lanes are no more than the words that the first fold folds to. -/
theorem interleavedOf_le {p : Policy} (h : Ranges p) (tier : Tier) :
    ∀ lanesLog ∈ interleavedOf p tier, lanesLog ≤ (setting p tier).code.messageLog - 1 := by
  intro lanesLog hmem
  cases tier with
  | first =>
    have hlanes : p.first.lanesLog ≤ p.packedLog := h.first.lanes_le
    have heq : lanesLog = p.first.lanesLog - 1 := (Option.some.inj hmem).symm
    show lanesLog ≤ p.packedLog - 1
    omega
  | second => cases hmem

/-! ## The sets of the folds of a level -/

/-- A fold of which nothing was read. -/
def blank : Fold :=
  { points := [], evaluations := [], constant := 0, leading := 0, challenge := 0, batch := [] }

namespace Setting

variable (s : Setting)

/-- What the sets of the fold `index` take of the folds that were read: the level has such a
fold, it was read at least in part, and the weights in front of it are as many as the words of
the message there. -/
def Reached (interleaved : Option ℕ) (start : State s) (folds : List Fold) (index : ℕ) : Prop :=
  index < s.code.lanesLog ∧ index < folds.length
    ∧ (s.stateAt interleaved start folds index).weights.length
      = 2 ^ (s.code.messageLog - index)

/-- **The set of a challenge of the fold `index` of a level**, from the state that the level
starts with and the folds as far as they were read: the folds before `index`, and the fold
`index` as far as the challenge. A fold samples `samples` points. -/
def partSet (interleaved : Option ℕ) (samples : ℕ) (start : State s) (folds : List Fold)
    (index : ℕ) : Part → Set (List F128)
  | .points =>
    {z | s.Reached interleaved start folds index
      ∧ z ∈ s.foldPoints interleaved index (s.stateAt interleaved start folds index) samples}
  | .challenge =>
    {z | s.Reached interleaved start folds index
      ∧ ∃ α ∈ s.foldChallenge interleaved index (s.stateAt interleaved start folds index)
        (folds.getD index blank), z = [α]}
  | .batch =>
    {z | s.Reached interleaved start folds index
      ∧ (folds.getD index blank).evaluations.length = 2 * (folds.getD index blank).points.length
      ∧ (folds.getD index blank).points.length = samples
      ∧ z ∈ s.foldBatch interleaved index (s.stateAt interleaved start folds index)
        (folds.getD index blank)}

/-- The most challenges that the set of a fold's challenge has: the three errors of a fold. -/
def partSize (samples index : ℕ) : Part → ℕ
  | .points => (2 ^ 128 * s.bound) ^ 3 * (2 ^ s.logAt index - 1) ^ samples / (s.outside + 1) ^ 2
  | .challenge => s.outside + 1 + 2 * s.bound
  | .batch => s.bound * (2 ^ 128) ^ samples

variable {s}

/-- **The set of a challenge of a fold has the size of the fold's error**, whatever was read. -/
theorem Valid.encard_partSet_le (h : s.Valid) {interleaved : Option ℕ}
    (hlanes : ∀ lanesLog ∈ interleaved, lanesLog ≤ s.code.messageLog - 1) (samples : ℕ)
    (start : State s) (folds : List Fold) (index : ℕ) (part : Part) :
    (s.partSet interleaved samples start folds index part).encard
      ≤ ((s.partSize samples index part : ℕ) : ℕ∞) := by
  by_cases hreached : s.Reached interleaved start folds index
  · obtain ⟨hindex, -, hweights⟩ := hreached
    cases part with
    | points =>
      exact (Set.encard_le_encard fun z hz => hz.2).trans
        (h.encard_foldPoints_le hlanes hindex _ samples)
    | challenge =>
      have hsub : s.partSet interleaved samples start folds index .challenge
          ⊆ (fun α : F128 => [α]) '' s.foldChallenge interleaved index
            (s.stateAt interleaved start folds index) (folds.getD index blank) := by
        rintro z ⟨-, α, hα, rfl⟩
        exact ⟨α, hα, rfl⟩
      exact (Set.encard_le_encard hsub).trans ((Set.encard_image_le _ _).trans
        (h.encard_foldChallenge_le interleaved hindex hweights _))
    | batch =>
      by_cases hshape : (folds.getD index blank).evaluations.length
          = 2 * (folds.getD index blank).points.length
          ∧ (folds.getD index blank).points.length = samples
      · have hbound := h.encard_foldBatch_le hlanes hindex hweights hshape.1
        rw [hshape.2] at hbound
        exact (Set.encard_le_encard fun z hz => hz.2.2.2).trans hbound
      · have hempty : s.partSet interleaved samples start folds index .batch = ∅ :=
          Set.eq_empty_of_forall_notMem fun z hz => hshape ⟨hz.2.1, hz.2.2.1⟩
        rw [hempty]
        simp
  · have hempty : s.partSet interleaved samples start folds index part = ∅ := by
      cases part <;> exact Set.eq_empty_of_forall_notMem fun z hz => hreached hz.1
    rw [hempty]
    simp

variable (s)

/-- The folds as far as a challenge of the fold `index` have the folds before `index`. -/
theorem getElem?_foldsBefore_of_lt (part : Part) (folds : List Fold) {index j : ℕ}
    (hj : j < index) (hindex : index < folds.length) :
    (foldsBefore index part folds)[j]? = folds[j]? := by
  rw [foldsBefore, List.getElem?_append_left (by rw [List.length_take]; omega),
    List.getElem?_take_of_lt hj]

/-- The folds as far as a challenge of the fold `index` end with that fold, as far as the
challenge. -/
theorem getD_foldsBefore (part : Part) {folds : List Fold} {index : ℕ} {fold : Fold}
    (hfold : folds[index]? = some fold) :
    (foldsBefore index part folds).getD index blank = fold.before part := by
  have hindex : index < folds.length := (List.getElem?_eq_some_iff.mp hfold).1
  rw [foldsBefore, hfold, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [List.length_take]; omega), List.length_take,
    Nat.min_eq_left hindex.le, Nat.sub_self]
  rfl

/-- The folds as far as a challenge of the fold `index` are `index + 1`. -/
theorem length_foldsBefore (part : Part) {folds : List Fold} {index : ℕ} {fold : Fold}
    (hfold : folds[index]? = some fold) :
    (foldsBefore index part folds).length = index + 1 := by
  have hindex : index < folds.length := (List.getElem?_eq_some_iff.mp hfold).1
  rw [foldsBefore, hfold, List.length_append, List.length_take, Nat.min_eq_left hindex.le]
  rfl

/-- **A challenge of a fold that is in its set is in the set that the level has for it**, which
takes the folds only as far as the challenge. -/
theorem mem_partSet {interleaved : Option ℕ} {samples : ℕ} {start : State s}
    {folds : List Fold} {index : ℕ} {fold : Fold} (hfold : folds[index]? = some fold)
    (hindex : index < s.code.lanesLog)
    (hweights : (s.stateAt interleaved start folds index).weights.length
      = 2 ^ (s.code.messageLog - index))
    (hpoints : fold.points.length = samples)
    (hevaluations : fold.evaluations.length = 2 * samples)
    (hhit : fold.points ∈ s.foldPoints interleaved index
          (s.stateAt interleaved start folds index) fold.points.length
      ∨ fold.challenge ∈ s.foldChallenge interleaved index
          (s.stateAt interleaved start folds index) fold
      ∨ fold.batch ∈ s.foldBatch interleaved index
          (s.stateAt interleaved start folds index) fold) :
    ∃ part, fold.part part
      ∈ s.partSet interleaved samples start (foldsBefore index part folds) index part := by
  have hlt : index < folds.length := (List.getElem?_eq_some_iff.mp hfold).1
  have hstate : ∀ part, s.stateAt interleaved start (foldsBefore index part folds) index
      = s.stateAt interleaved start folds index := fun part =>
    s.stateAt_congr interleaved start fun j hj => getElem?_foldsBefore_of_lt part folds hj hlt
  have hreached : ∀ part, s.Reached interleaved start (foldsBefore index part folds) index :=
    fun part => ⟨hindex, by rw [length_foldsBefore part hfold]; omega, by
      rw [hstate part]; exact hweights⟩
  rcases hhit with hhit | hhit | hhit
  · refine ⟨.points, hreached .points, ?_⟩
    rw [hstate, ← hpoints]
    exact hhit
  · refine ⟨.challenge, hreached .challenge, fold.challenge, ?_, rfl⟩
    rw [hstate, getD_foldsBefore .challenge hfold]
    exact hhit
  · refine ⟨.batch, hreached .batch, ?_, ?_, ?_⟩
    · rw [getD_foldsBefore .batch hfold]
      show fold.evaluations.length = 2 * fold.points.length
      rw [hevaluations, hpoints]
    · rw [getD_foldsBefore .batch hfold]
      exact hpoints
    · rw [hstate, getD_foldsBefore .batch hfold]
      exact hhit

end Setting

/-! ## The states of the opening -/

section Policy

variable (p : Policy) (word : Fin (Johnson.firstCode p).positions → List F128)
  (claim : PackedClaim) (extended bindingPoints : List F128)

/-- The weights of the binding points: those of one evaluation of the whole committed message
at each. -/
def pins : List (List F128) :=
  bindingPoints.map
    (interleavedWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
      p.first.lanesLog)

/-- **The state that the first level starts with**, after the first batch: the word of the
commitment, the weights of the claim batched with those of the binding points, and the claim
batched with the binding evaluations. -/
def firstStart (batch : List F128) : State (setting p .first) where
  word := Setting.lanesOf word
  weights := batchWeights (· * ·) extended batch (pins p bindingPoints)
  claim := firstClaim (· * ·) claim.target claim.bindingValues batch []

/-- **The state after the folds of the first level.** -/
def firstEnd (batch : List F128) (folds : List Fold) : State (setting p .first) :=
  (setting p .first).stateAt (interleavedOf p .first)
    (firstStart p word claim extended bindingPoints batch) folds folds.length

/-- **The state that the second level starts with**, after the batch between the levels: the
word of the second commitment, with the weights and the claim that the verifier computes. -/
def secondStart (second : Fin (Johnson.secondCode p).positions → List F128) (f : Folded) :
    State (setting p .second) where
  word := Setting.lanesOf second
  weights := joinWeights (· * ·) (setting p .second).basis p.secondLog
    (firstEnd p word claim extended bindingPoints f.batch f.first).weights f.join f.pinPoints
    (f.opening.rows.map (·.position))
  claim := joinClaim (· * ·) (firstEnd p word claim extended bindingPoints f.batch f.first).claim
    f.join f.pinClaims (foldedQueries (· * ·) f.first (f.opening.rows.map (·.row)))

/-- **The state after the folds of the second level.** -/
def secondEnd (second : Fin (Johnson.secondCode p).positions → List F128) (f : Folded) :
    State (setting p .second) :=
  (setting p .second).stateAt (interleavedOf p .second)
    (secondStart p word claim extended bindingPoints second f) f.second f.second.length

/-- The state that a level starts with. -/
def startOf (second : Fin (Johnson.secondCode p).positions → List F128) (f : Folded) :
    (tier : Tier) → State (setting p tier)
  | .first => firstStart p word claim extended bindingPoints f.batch
  | .second => secondStart p word claim extended bindingPoints second f

/-- The word of the second commitment, in what is fixed when a challenge is sampled: rows of no
lanes before the exchange has read the second root. -/
def secondOf (seen : Seen p) : Fin (Johnson.secondCode p).positions → List F128 :=
  seen.second.getD fun _ => []

/-- **The messages of the second word's list with the evaluations that the prover sent at the
binding points of the second level.** Outside the set of those points there is one at most. -/
def pinned (second : Fin (Johnson.secondCode p).positions → List F128) (f : Folded) :
    Set (List F128) :=
  {w | w ∈ (setting p .second).list (2 ^ p.second.lanesLog) (Setting.lanesOf second)
    ∧ (f.pinPoints.map ((setting p .second).basis.weights (· * ·) p.secondLog)).map
      (dot (· * ·) · w) = f.pinClaims}

/-- **The set of the batch between the levels**: the set of the second word's list, for the
claim after the first level's folds, the evaluations at the binding points of the second level,
and the values of the queried rows. -/
def joinSetFor (sec : Tier → Security) (second : Fin (Johnson.secondCode p).positions → List F128) (f : Folded) :
    Set (List F128) :=
  {z | (firstEnd p word claim extended bindingPoints f.batch f.first).weights.length
        = 2 ^ p.secondLog
      ∧ f.pinPoints.length = (sec .second).bindingSamples p.secondLog ∧ f.pinClaims.length = f.pinPoints.length
      ∧ f.opening.rows.length = (sec .first).queries
      ∧ z ∈ batchSet
        ((setting p .second).list (2 ^ p.second.lanesLog) (Setting.lanesOf second))
        (firstEnd p word claim extended bindingPoints f.batch f.first).weights
        (firstEnd p word claim extended bindingPoints f.batch f.first).claim
        (Setting.joinRows (setting p .second).basis p.secondLog f.pinPoints
          (f.opening.rows.map (·.position)))
        (f.pinClaims ++ foldedQueries (· * ·) f.first (f.opening.rows.map (·.row)))}

/-- The original policy uses its full-dimension schedule. -/
def joinSet := joinSetFor p word claim extended bindingPoints (Tier.security p)

/-! ## The sets -/

/-- The counts come from the actual exchange. The full code still supplies
the agreement threshold and list bound, even for a shorter message. -/
def samplesFor (p : Policy) (sec : Tier → Security) (tier : Tier) (index : ℕ) : ℕ :=
  (sec tier).foldSamples (tier.halfLog p index)

def setSizeFor (p : Policy) (sec : Tier → Security) : Round → ℕ
  | .fold tier index part => (setting p tier).partSize (samplesFor p sec tier index) index part
  | .pin => Tier.second.list p ^ 2 * (2 ^ p.secondLog - 1) ^ (sec .second).bindingSamples p.secondLog / 2
  | .queries tier => (tier.agreement p).descFactorial (sec tier).queries
  | .join => Tier.second.list p * (2 ^ 128) ^
      ((sec .second).bindingSamples p.secondLog + (sec .first).queries)
  | r => Round.setSize p r

def BoundedFor (p : Policy) (sec : Tier → Security) (families : Sets p) : Prop :=
  (∀ round seen, (families.elements round seen).encard ≤ (setSizeFor p sec round : ℕ))
    ∧ ∀ tier seen, (families.positions tier seen).card ≤ tier.agreement p


/-- **The sets of the challenges of the exchange**, for a word of the first level, a claim, its
extended weights and the binding points. Each is a function of what is fixed when its challenge
is sampled. -/
noncomputable def setsFor (sec : Tier → Security) : Sets p where
  elements := fun round seen =>
    match round with
    | .binding => ∅
    | .batch =>
      batchSet (listOf p word) extended claim.target (pins p bindingPoints)
        (bindingClaims claim.bindingValues)
    | .fold tier index part =>
      (setting p tier).partSet (interleavedOf p tier) (samplesFor p sec tier index)
        (startOf p word claim extended bindingPoints (secondOf p seen) seen.messages.folded tier)
        (seen.messages.folds tier) index part
    | .pin =>
      (setting p .second).pinSet (2 ^ p.second.lanesLog) (Setting.lanesOf (secondOf p seen))
        ((setting p .second).basis.weights (· * ·) p.secondLog) ((sec .second).bindingSamples p.secondLog)
    | .queries _ => ∅
    | .join => joinSetFor p word claim extended bindingPoints sec (secondOf p seen) seen.messages.folded
  positions := fun tier seen =>
    match tier with
    | .first =>
      (setting p .first).farSet
        (firstEnd p word claim extended bindingPoints seen.messages.folded.batch
          seen.messages.folded.first).word
        (pinned p (secondOf p seen) seen.messages.folded)
    | .second =>
      (setting p .second).farSet
        (secondEnd p word claim extended bindingPoints (secondOf p seen)
          seen.messages.folded).word
        {seen.messages.folded.final}

/-- The original exchange's sets. -/
noncomputable def sets := setsFor p word claim extended bindingPoints (Tier.security p)

variable {p}

/-- The error of a fold's challenge is the size that its set has for the level. -/
theorem partSize_eq (tier : Tier) (index : ℕ) (part : Part) :
    (setting p tier).partSize (tier.samples p index) index part
      = Round.setSize p (.fold tier index part) := by
  cases tier <;> cases part <;> rfl

/-- A message of `2 ^ secondLog` words is a message of the second level, in rows of its
lanes. -/
theorem Ranges.second_words (h : Ranges p) :
    2 ^ (setting p .second).rank * 2 ^ p.second.lanesLog = 2 ^ p.secondLog := by
  have hlanes : p.second.lanesLog ≤ p.secondLog := h.second.lanes_le
  rw [← pow_add]
  congr 1
  show p.secondLog - p.second.lanesLog + p.second.lanesLog = p.secondLog
  omega

/-- A message of `2 ^ packedLog` words is a message of the first level, in rows of its
lanes. -/
theorem Ranges.first_words (h : Ranges p) :
    2 ^ (setting p .first).rank * 2 ^ p.first.lanesLog = 2 ^ p.packedLog := by
  have hlanes : p.first.lanesLog ≤ p.packedLog := h.first.lanes_le
  rw [← pow_add]
  congr 1
  show p.packedLog - p.first.lanesLog + p.first.lanesLog = p.packedLog
  omega

/-- The second level's message has no more words than the committed message. -/
theorem secondLog_le (p : Policy) : p.secondLog ≤ p.packedLog := Nat.sub_le _ _

/-- The list of a word of the first level has at most as many messages as the level's list
bound. -/
theorem Ranges.encard_listOf_le (h : Ranges p)
    (word : Fin (Johnson.firstCode p).positions → List F128) :
    (listOf p word).encard ≤ Tier.first.list p :=
  Johnson.encard_messages_le h.first.range h.first.size_le h.first.rank_le h.first.lanes_le word

/-- **The sets are no larger than the errors of the rounds allow**, whatever the exchange read:
`Sets.Bounded`. -/
theorem Ranges.sets_bounded_for (h : Ranges p) (sec : Tier → Security)
    (word : Fin (Johnson.firstCode p).positions → List F128) (claim : PackedClaim)
    {extended bindingPoints : List F128} (hextended : extended.length = 2 ^ p.packedLog)
    (hpoints : bindingPoints.length = 2) :
    BoundedFor p sec (setsFor p word claim extended bindingPoints sec) := by
  refine ⟨fun round seen => ?_, fun tier seen => ?_⟩
  · cases round with
    | binding =>
      show (∅ : Set (List F128)).encard ≤ _
      simp
    | batch =>
      have hbound := encard_batchSet_le (h.encard_listOf_le word) claim.target
        (weights := extended) (rows := pins p bindingPoints)
        (claims := bindingClaims claim.bindingValues)
        (by
          intro row hrow
          obtain ⟨z, -, rfl⟩ := List.mem_map.mp hrow
          rw [hextended]
          exact length_interleavedWeights h.first.lanes_le (le_refl _) z)
        (by rw [pins, List.length_map, hpoints]; rfl)
      rw [pins, List.length_map, hpoints] at hbound
      exact hbound
    | fold tier index part =>
      have hbound := (h.valid tier).encard_partSet_le (interleavedOf_le h tier)
        (samplesFor p sec tier index)
        (startOf p word claim extended bindingPoints (secondOf p seen) seen.messages.folded tier)
        (seen.messages.folds tier) index part
      exact hbound
    | pin =>
      exact h.second.encard_pinSet_le _
        (zeroEvader_weights h.second.size_le (secondLog_le p)) h.second_words ((sec .second).bindingSamples p.secondLog)
    | queries tier =>
      show (∅ : Set (List F128)).encard ≤ _
      simp
    | join =>
      set f := seen.messages.folded with hf
      by_cases hguard :
          (firstEnd p word claim extended bindingPoints f.batch f.first).weights.length
            = 2 ^ p.secondLog
          ∧ f.pinPoints.length = (sec .second).bindingSamples p.secondLog ∧ f.pinClaims.length = f.pinPoints.length
          ∧ f.opening.rows.length = (sec .first).queries
      · obtain ⟨hweights, hpin, hclaims, hrows⟩ := hguard
        have hbound := encard_batchSet_le
          (h.second.encard_list_le (2 ^ p.second.lanesLog)
            (Setting.lanesOf (secondOf p seen)))
          (firstEnd p word claim extended bindingPoints f.batch f.first).claim
          (weights := (firstEnd p word claim extended bindingPoints f.batch f.first).weights)
          (rows := Setting.joinRows (setting p .second).basis p.secondLog f.pinPoints
            (f.opening.rows.map (·.position)))
          (claims := f.pinClaims ++ foldedQueries (· * ·) f.first (f.opening.rows.map (·.row)))
          (by
            intro row hrow
            rw [hweights]
            rcases List.mem_append.mp hrow with hrow | hrow
            · obtain ⟨z, -, rfl⟩ := List.mem_map.mp hrow
              exact NovelBasis.length_weights (· * ·) (secondLog_le p) z
            · obtain ⟨position, -, rfl⟩ := List.mem_map.mp hrow
              exact NovelBasis.length_weights (· * ·) (secondLog_le p) _)
          (by
            simp only [Setting.joinRows, foldedQueries, List.length_append, List.length_map,
              hclaims])
        have hlength : (Setting.joinRows (setting p .second).basis p.secondLog f.pinPoints
            (f.opening.rows.map (·.position))).length
            = (sec .second).bindingSamples p.secondLog + (sec .first).queries := by
          simp only [Setting.joinRows, List.length_append, List.length_map, hpin, hrows]
        rw [hlength] at hbound
        exact (Set.encard_le_encard fun z hz => hz.2.2.2.2).trans hbound
      · have hempty : joinSetFor p word claim extended bindingPoints sec (secondOf p seen) f = ∅ :=
          Set.eq_empty_of_forall_notMem fun z hz =>
            hguard ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1⟩
        show (joinSetFor p word claim extended bindingPoints sec (secondOf p seen) f).encard ≤ _
        rw [hempty]
        simp
  · cases tier with
    | first => exact Setting.card_farSet_le _ _ _
    | second => exact Setting.card_farSet_le _ _ _

/-- Recover the original bounds with the full-dimension schedule. -/
theorem Ranges.sets_bounded (h : Ranges p)
    (word : Fin (Johnson.firstCode p).positions → List F128) (claim : PackedClaim)
    {extended bindingPoints : List F128} (hextended : extended.length = 2 ^ p.packedLog)
    (hpoints : bindingPoints.length = 2) :
    (sets p word claim extended bindingPoints).Bounded := by
  have hbound := h.sets_bounded_for (Tier.security p) word claim hextended hpoints
  refine ⟨fun round seen => ?_, hbound.2⟩
  have heq : setSizeFor p (Tier.security p) round = round.setSize p := by
    cases round with
    | fold tier i part => exact partSize_eq tier i part
    | _ => rfl
  rw [← heq]
  exact hbound.1 round seen

/-! ## The states of an exchange -/

/-- Weights with the weights of positions added to them are as many as before. -/
theorem length_addPositions {size log : ℕ} (hlog : log ≤ size) :
    ∀ (coefficients : List F128) (positions : List ℕ) {weights : List F128},
      weights.length = 2 ^ log →
        (addPositions (· * ·) (NovelBasis.new (· * ·) size) log coefficients positions
          weights).length = 2 ^ log
  | [], _, _, h => h
  | _ :: _, [], _, h => h
  | coefficient :: coefficients, position :: positions, weights, h => by
    rw [addPositions]
    exact length_addPositions hlog coefficients positions
      (by rw [List.length_zipWith, h, NovelBasis.length_scaledWeights (· * ·) hlog, Nat.min_self])

/-- The weights after the batch between the levels are as many as before it. -/
theorem length_joinWeights {size log : ℕ} (hlog : log ≤ size) {weights : List F128}
    (hweights : weights.length = 2 ^ log) (gamma pinPoints : List F128) (positions : List ℕ) :
    (joinWeights (· * ·) (NovelBasis.new (· * ·) size) log weights gamma pinPoints
      positions).length = 2 ^ log := by
  rw [joinWeights]
  refine length_addPositions hlog _ _ ?_
  rw [length_batchWeights _ _ (by
    intro row hrow
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hrow
    rw [hweights]
    exact NovelBasis.length_weights (· * ·) hlog z), hweights]

/-- The first level starts with a weight for each word of the committed message. -/
theorem Ranges.length_firstStart (h : Ranges p)
    (word : Fin (Johnson.firstCode p).positions → List F128) (claim : PackedClaim)
    {extended : List F128} (hextended : extended.length = 2 ^ p.packedLog)
    (bindingPoints batch : List F128) :
    (firstStart p word claim extended bindingPoints batch).weights.length = 2 ^ p.packedLog := by
  show (batchWeights (· * ·) extended batch (pins p bindingPoints)).length = _
  rw [length_batchWeights _ _ (by
    intro row hrow
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hrow
    rw [hextended]
    exact length_interleavedWeights h.first.lanes_le (le_refl _) z), hextended]

/-- The first level ends with a weight for each word of the message that it folds to. -/
theorem Ranges.length_firstEnd (h : Ranges p)
    (word : Fin (Johnson.firstCode p).positions → List F128) (claim : PackedClaim)
    {extended : List F128} (hextended : extended.length = 2 ^ p.packedLog)
    (bindingPoints batch : List F128) {folds : List Fold}
    (hfolds : folds.length = p.first.lanesLog) :
    (firstEnd p word claim extended bindingPoints batch folds).weights.length
      = 2 ^ p.secondLog := by
  have hlength := h.first.length_weights_stateAt (interleavedOf_le h .first)
    (h.length_firstStart word claim hextended bindingPoints batch) folds folds.length
    (le_refl _) (le_of_eq hfolds)
  show ((setting p .first).stateAt _ _ folds folds.length).weights.length
    = 2 ^ (p.packedLog - p.first.lanesLog)
  rw [hlength, hfolds]
  rfl

/-- The second level starts with a weight for each word of its message. -/
theorem Ranges.length_secondStart (h : Ranges p)
    (word : Fin (Johnson.firstCode p).positions → List F128) (claim : PackedClaim)
    {extended : List F128} (hextended : extended.length = 2 ^ p.packedLog)
    (bindingPoints : List F128) (second : Fin (Johnson.secondCode p).positions → List F128)
    {f : Folded} (hfolds : f.first.length = p.first.lanesLog) :
    (secondStart p word claim extended bindingPoints second f).weights.length
      = 2 ^ p.secondLog :=
  length_joinWeights (secondLog_le p)
    (h.length_firstEnd word claim hextended bindingPoints f.batch hfolds) _ _ _

variable (p)

/-- **The weights after the folds of the second level are the weights that the final message is
opened with** (`Folded.weights`). -/
theorem weights_secondEnd (second : Fin (Johnson.secondCode p).positions → List F128)
    (f : Folded) :
    (secondEnd p word claim extended bindingPoints second f).weights
      = f.weights (· * ·) p extended bindingPoints := by
  rw [secondEnd, Setting.weights_stateAt]
  show foldsWeights (· * ·) _ _ _
    (joinWeights (· * ·) _ _
      (firstEnd p word claim extended bindingPoints f.batch f.first).weights _ _ _) _ = _
  rw [firstEnd, Setting.weights_stateAt]
  rfl

/-- **The claim after the folds of the second level is the claim that the final message has to
open** (`Folded.secondClaim`). -/
theorem claim_secondEnd (second : Fin (Johnson.secondCode p).positions → List F128)
    (f : Folded) :
    (secondEnd p word claim extended bindingPoints second f).claim
      = f.secondClaim (· * ·) claim.target claim.bindingValues := by
  rw [secondEnd, Setting.claim_stateAt]
  show List.foldl _
    (joinClaim (· * ·) (firstEnd p word claim extended bindingPoints f.batch f.first).claim
      _ _ _) _ = _
  rw [firstEnd, Setting.claim_stateAt]
  rfl

/-- **A row of the first commitment folds to the symbol of the word after the first level's
folds**: the value that the verifier takes for a queried row. -/
theorem word_firstEnd (batch : List F128) (folds : List Fold)
    (x : Fin (Johnson.firstCode p).positions) :
    (firstEnd p word claim extended bindingPoints batch folds).word x 0
      = dot (· * ·) (word x) (Bitz.eqTable (· * ·) (foldPoint folds)).toList := by
  have h := congrFun ((setting p .first).word_stateAt (interleavedOf p .first)
    (firstStart p word claim extended bindingPoints batch) folds x) 0
  rw [dot_eqTable]
  exact h

/-- **A row of the second commitment folds to the symbol of the word after the second level's
folds.** -/
theorem word_secondEnd (second : Fin (Johnson.secondCode p).positions → List F128) (f : Folded)
    (x : Fin (Johnson.secondCode p).positions) :
    (secondEnd p word claim extended bindingPoints second f).word x 0
      = dot (· * ·) (second x) (Bitz.eqTable (· * ·) (foldPoint f.second)).toList := by
  have h := congrFun ((setting p .second).word_stateAt (interleavedOf p .second)
    (secondStart p word claim extended bindingPoints second f) f.second x) 0
  rw [dot_eqTable]
  exact h

/-! ## The sets, at what an exchange read -/

/-- The set of a fold's challenge, at what an exchange read before it. -/
theorem elements_fold (sec : Tier → Security) (second : Fin (Johnson.secondCode p).positions → List F128)
    (m : Messages) (tier : Tier) (j : ℕ) (part : Part) :
    (setsFor p word claim extended bindingPoints sec).elements (.fold tier j part)
        (seenAt p (.fold tier j part) second m)
      = (setting p tier).partSet (interleavedOf p tier) (samplesFor p sec tier j)
        (startOf p word claim extended bindingPoints second m.folded tier)
        (foldsBefore j part (m.folds tier)) j part := by
  cases tier <;> rfl

variable {p}

/-- The challenges of a level's folds are challenges of the opening. -/
theorem fold_mem_rounds {tier : Tier} {index : ℕ} (part : Part) (h : index < tier.folds p) :
    Round.fold tier index part ∈ rounds p := by
  have hmem : Round.fold tier index part ∈ foldRounds p tier := by
    rw [foldRounds, List.mem_flatMap]
    exact ⟨index, List.mem_range.mpr h, by cases part <;> simp⟩
  cases tier <;> simp [rounds, hmem]

end Policy

/-! ## An accepted exchange -/

section Accepted

variable {sec : Tier → Security}

variable {p : Policy} {word : Fin (Johnson.firstCode p).positions → List F128}
  {claim : PackedClaim} {extended bindingPoints : List F128}
  {second : Fin (Johnson.secondCode p).positions → List F128} {m : Messages}

/-- A challenge of field elements that is in its set is a challenge of the exchange in its
set. -/
theorem hit_of_mem {round : Round} (hround : round ∈ rounds p) {challenge : List F128}
    (hchallenge : m.challenge round = some challenge)
    (hmem : challenge ∈ (setsFor p word claim extended bindingPoints sec).elements round
      (seenAt p round second m)) :
    (setsFor p word claim extended bindingPoints sec).Hit second m :=
  Or.inl ⟨round, hround, challenge, hchallenge, hmem⟩

/-- **A challenge of a fold that is in its set is a challenge of the exchange in its set.** -/
theorem Ranges.hit_of_fold (h : Ranges p) (hextended : extended.length = 2 ^ p.packedLog)
    (hshape : Shape p (sec .first) (sec .second) bindingPoints m) (tier : Tier) {j : ℕ}
    {fold : Fold} (hfold : (m.folds tier)[j]? = some fold)
    (hhit : fold.points ∈ (setting p tier).foldPoints (interleavedOf p tier) j
          ((setting p tier).stateAt (interleavedOf p tier)
            (startOf p word claim extended bindingPoints second m.folded tier) (m.folds tier) j)
          fold.points.length
      ∨ fold.challenge ∈ (setting p tier).foldChallenge (interleavedOf p tier) j
          ((setting p tier).stateAt (interleavedOf p tier)
            (startOf p word claim extended bindingPoints second m.folded tier) (m.folds tier) j)
          fold
      ∨ fold.batch ∈ (setting p tier).foldBatch (interleavedOf p tier) j
          ((setting p tier).stateAt (interleavedOf p tier)
            (startOf p word claim extended bindingPoints second m.folded tier) (m.folds tier) j)
          fold) :
    (setsFor p word claim extended bindingPoints sec).Hit second m := by
  have hlt : j < (m.folds tier).length := (List.getElem?_eq_some_iff.mp hfold).1
  have hlength : (m.folds tier).length = (setting p tier).code.lanesLog := by
    cases tier
    · exact hshape.first_length
    · exact hshape.second_length
  have hj : j < tier.folds p := by
    have hfolds : (setting p tier).code.lanesLog = tier.folds p := by cases tier <;> rfl
    omega
  have hfoldShape : FoldShape (samplesFor p sec tier j) fold := by
    cases tier
    · exact hshape.first j fold hfold
    · exact hshape.second j fold hfold
  have hstart : (startOf p word claim extended bindingPoints second m.folded tier).weights.length
      = 2 ^ (setting p tier).code.messageLog := by
    cases tier
    · exact h.length_firstStart word claim hextended bindingPoints m.folded.batch
    · exact h.length_secondStart word claim hextended bindingPoints second hshape.first_length
  have hweights := (h.valid tier).length_weights_stateAt (interleavedOf_le h tier) hstart
    (m.folds tier) j hlt.le (by omega)
  obtain ⟨part, hmem⟩ := (setting p tier).mem_partSet hfold (by omega) hweights
    hfoldShape.points hfoldShape.evaluations hhit
  refine hit_of_mem (fold_mem_rounds part hj) (challenge := fold.part part) ?_ ?_
  · show (m.folds tier)[j]?.map (·.part part) = some (fold.part part)
    rw [hfold]
    rfl
  · rw [elements_fold]
    exact hmem

/-- **The folds of a level of an accepted exchange.** If the state after the level's folds is
alive, then *either* the state that the level starts with is alive, *or* a challenge of the
exchange is in its set. -/
theorem Ranges.start_alive_or_hit (h : Ranges p) (hextended : extended.length = 2 ^ p.packedLog)
    (hshape : Shape p (sec .first) (sec .second) bindingPoints m) (tier : Tier)
    (halive : (setting p tier).AliveAt 1
      ((setting p tier).stateAt (interleavedOf p tier)
        (startOf p word claim extended bindingPoints second m.folded tier) (m.folds tier)
        (m.folds tier).length)) :
    (setting p tier).AliveAt (2 ^ tier.folds p)
        (startOf p word claim extended bindingPoints second m.folded tier)
      ∨ (setsFor p word claim extended bindingPoints sec).Hit second m := by
  have hlength : (m.folds tier).length = (setting p tier).code.lanesLog := by
    cases tier
    · exact hshape.first_length
    · exact hshape.second_length
  have hfolds : (setting p tier).code.lanesLog = tier.folds p := by cases tier <;> rfl
  have hbatches : ∀ (j : ℕ) (fold : Fold), (m.folds tier)[j]? = some fold →
      fold.batch.length = fold.points.length + 1 := by
    intro j fold hfold
    have hfoldShape : FoldShape (samplesFor p sec tier j) fold := by
      cases tier
      · exact hshape.first j fold hfold
      · exact hshape.second j fold hfold
    rw [hfoldShape.batch, hfoldShape.points]
  have hzero : (setting p tier).code.lanesLog - (m.folds tier).length = 0 := by omega
  have halive' : (setting p tier).AliveAt
      (2 ^ ((setting p tier).code.lanesLog - (m.folds tier).length))
      ((setting p tier).stateAt (interleavedOf p tier)
        (startOf p word claim extended bindingPoints second m.folded tier) (m.folds tier)
        (m.folds tier).length) := by
    rw [hzero, pow_zero]
    exact halive
  rcases (h.valid tier).alive_of_stateAt (interleavedOf p tier)
      (startOf p word claim extended bindingPoints second m.folded tier) hbatches
      (m.folds tier).length (le_refl _) (le_of_eq hlength) halive' with
    hstart | ⟨j, -, fold, hfold, hhit⟩
  · rw [hfolds] at hstart
    exact Or.inl hstart
  · exact Or.inr (h.hit_of_fold hextended hshape tier hfold hhit)

/-- **An accepted exchange has the packed claim hold of a candidate, or a challenge in its
set.** For a policy within the ranges, a word of the first level whose rows have a field
element for each lane, a claim with weights for the whole committed message, and two binding
points: if the exchange accepts and the rows that it opened are rows of the word and of a
second word, then *either* a message of the word's list has the claim's binding evaluations at
the binding points and the packed claim holds of it, *or* a challenge is in its set. -/
theorem Ranges.holds_or_hit_for (h : Ranges p)
    (hword : ∀ position, (word position).length = (Johnson.firstCode p).lanes)
    (hextended : extended.length = 2 ^ p.packedLog)
    (hshape : Shape p (sec .first) (sec .second) bindingPoints m)
    (hfirstRows : OpensWord word m.folded.opening) (hsecondRows : OpensWord second m.opening)
    (hfirstCount : m.folded.opening.rows.length = (sec .first).queries)
    (hfinalCount : m.folded.final.length = 2 ^ p.finalLog)
    (hfinal : HoldsOf (m.folded.weights (· * ·) p extended bindingPoints)
      (m.folded.secondClaim (· * ·) claim.target claim.bindingValues) m.folded.final)
    (hrowDot : ∀ row ∈ m.opening.rows,
      dot (· * ·) row.row (Bitz.eqTable (· * ·) (foldPoint m.folded.second)).toList
        = dot (· * ·) m.folded.final
          ((NovelBasis.new (· * ·) p.packedLog).weights (· * ·) p.finalLog
            (fieldOfNat row.position))) :
    (∃ message ∈ candidates p word bindingPoints (bindingClaims claim.bindingValues),
        HoldsOf extended claim.target message)
      ∨ (setsFor p word claim extended bindingPoints sec).Hit second m := by
  have hfirstEnd := h.length_firstEnd word claim hextended bindingPoints m.folded.batch
    hshape.first_length
  -- The final message opens the last claim, and each queried row of the second level folds to
  -- its value: it is near the folded word, or the queries are in their set.
  have hrank : (setting p .second).rank = p.finalLog := Nat.sub_sub _ _ _
  have hfinalLength : m.folded.final.length = 2 ^ (setting p .second).rank := by
    rw [hfinalCount, hrank]
  rcases (setting p .second).queries_step
      (u := (secondEnd p word claim extended bindingPoints second m.folded).word)
      (candidates := {m.folded.final}) Set.subsingleton_singleton (Set.mem_singleton _)
      hfinalLength (positions := m.opening.rows.map (·.position)) (by
        intro x hx
        obtain ⟨opened, hmem, rfl⟩ := List.mem_map.mp hx
        obtain ⟨hlt, hrow⟩ := hsecondRows opened hmem
        refine ⟨hlt, ?_⟩
        calc (setting p .second).enc 1 m.folded.final ⟨opened.position, hlt⟩ 0
            = dot (· * ·) m.folded.final
              ((setting p .second).basis.weights (· * ·) (setting p .second).rank
                (fieldOfNat opened.position)) :=
              (setting p .second).enc_one_eq_dot hfinalLength _
          _ = dot (· * ·) m.folded.final
              ((NovelBasis.new (· * ·) p.packedLog).weights (· * ·) p.finalLog
                (fieldOfNat opened.position)) := by
              rw [hrank]
              rfl
          _ = dot (· * ·) opened.row
              (Bitz.eqTable (· * ·) (foldPoint m.folded.second)).toList :=
              (hrowDot opened hmem).symm
          _ = dot (· * ·) (second ⟨opened.position, hlt⟩)
              (Bitz.eqTable (· * ·) (foldPoint m.folded.second)).toList := by rw [hrow]
          _ = (secondEnd p word claim extended bindingPoints second m.folded).word
              ⟨opened.position, hlt⟩ 0 :=
              (word_secondEnd p word claim extended bindingPoints second m.folded
                ⟨_, hlt⟩).symm) with
    hnear | hfar
  swap
  · exact Or.inr (Or.inr ⟨.second, fun opened hmem => hfar _ (List.mem_map_of_mem hmem)⟩)
  have hend₂ : (setting p .second).AliveAt 1
      (secondEnd p word claim extended bindingPoints second m.folded) :=
    ⟨m.folded.final, hnear, by
      rw [weights_secondEnd, claim_secondEnd]
      exact hfinal⟩
  -- The folds of the second level.
  rcases h.start_alive_or_hit hextended hshape .second hend₂ with hstart₂ | hhit
  swap
  · exact Or.inr hhit
  -- The batch between the levels.
  rcases (setting p .second).join_step (K := 2 ^ p.second.lanesLog)
      (u := Setting.lanesOf second) (basis := (setting p .second).basis) (log := p.secondLog)
      (weights := (firstEnd p word claim extended bindingPoints m.folded.batch
        m.folded.first).weights)
      (gamma := m.folded.join) (pinPoints := m.folded.pinPoints)
      (pinClaims := m.folded.pinClaims)
      (queries := foldedQueries (· * ·) m.folded.first
        (m.folded.opening.rows.map Merkle.OpenedRow.row))
      (claim := (firstEnd p word claim extended bindingPoints m.folded.batch
        m.folded.first).claim)
      (positions := m.folded.opening.rows.map Merkle.OpenedRow.position)
      (by rw [hshape.join, hshape.pinClaims, List.length_map])
      hshape.pinClaims
      (fun z _ => by
        rw [hfirstEnd]
        exact NovelBasis.length_weights (· * ·) (secondLog_le p) z)
      (fun position _ => by
        rw [hfirstEnd]
        exact NovelBasis.length_weights (· * ·) (secondLog_le p) _)
      hstart₂ with
    ⟨w, hw, hdot, hpin, hquery⟩ | hjoin
  swap
  · exact Or.inr (hit_of_mem (round := .join) (by simp [rounds]) (challenge := m.folded.join)
      rfl (show m.folded.join ∈ joinSetFor p word claim extended bindingPoints sec second m.folded
        from ⟨hfirstEnd, hshape.pinPoints, hshape.pinClaims, hfirstCount, hjoin⟩))
  -- The points that bind the second level's message, and the queries of the first level.
  by_cases hpinSet : m.folded.pinPoints ∈ (setting p .second).pinSet (2 ^ p.second.lanesLog)
      (Setting.lanesOf second) ((setting p .second).basis.weights (· * ·) p.secondLog)
      ((sec .second).bindingSamples p.secondLog)
  · exact Or.inr (hit_of_mem (round := .pin) (by simp [rounds])
      (challenge := m.folded.pinPoints) rfl hpinSet)
  have hone : (pinned p second m.folded).Subsingleton :=
    (setting p .second).subsingleton_of_notMem_pinSet
      (by rw [hshape.pinPoints]; exact hpinSet) m.folded.pinClaims
  have hwLength : w.length = 2 ^ (setting p .first).rank := hw.1.trans h.second_words
  rcases (setting p .first).queries_step
      (u := (firstEnd p word claim extended bindingPoints m.folded.batch m.folded.first).word)
      hone (show w ∈ pinned p second m.folded from ⟨hw, hpin⟩) hwLength
      (positions := m.folded.opening.rows.map (·.position)) (by
        intro x hx
        obtain ⟨opened, hmem, rfl⟩ := List.mem_map.mp hx
        obtain ⟨hlt, hrow⟩ := hfirstRows opened hmem
        refine ⟨hlt, ?_⟩
        have hvalue : dot (· * ·)
            ((setting p .second).basis.weights (· * ·) p.secondLog
              (fieldOfNat opened.position)) w
            = dot (· * ·) opened.row
              (Bitz.eqTable (· * ·) (foldPoint m.folded.first)).toList := by
          simp only [foldedQueries, List.map_map] at hquery
          exact List.map_inj_left.mp hquery opened hmem
        calc (setting p .first).enc 1 w ⟨opened.position, hlt⟩ 0
            = dot (· * ·) w
              ((setting p .first).basis.weights (· * ·) (setting p .first).rank
                (fieldOfNat opened.position)) :=
              (setting p .first).enc_one_eq_dot hwLength _
          _ = dot (· * ·)
              ((setting p .second).basis.weights (· * ·) p.secondLog
                (fieldOfNat opened.position)) w := dot_comm _ _
          _ = dot (· * ·) opened.row
              (Bitz.eqTable (· * ·) (foldPoint m.folded.first)).toList := hvalue
          _ = dot (· * ·) (word ⟨opened.position, hlt⟩)
              (Bitz.eqTable (· * ·) (foldPoint m.folded.first)).toList := by rw [hrow]
          _ = (firstEnd p word claim extended bindingPoints m.folded.batch
                m.folded.first).word ⟨opened.position, hlt⟩ 0 :=
              (word_firstEnd p word claim extended bindingPoints m.folded.batch
                m.folded.first ⟨_, hlt⟩).symm) with
    hnear₁ | hfar₁
  swap
  · exact Or.inr (Or.inr ⟨.first, fun opened hmem => hfar₁ _ (List.mem_map_of_mem hmem)⟩)
  have hend₁ : (setting p .first).AliveAt 1
      (firstEnd p word claim extended bindingPoints m.folded.batch m.folded.first) :=
    ⟨w, hnear₁, hdot⟩
  -- The folds of the first level.
  rcases h.start_alive_or_hit (second := second) hextended hshape .first hend₁ with
    hstart₁ | hhit
  swap
  · exact Or.inr hhit
  -- The first batch.
  obtain ⟨message, hmessage, hbatched⟩ := hstart₁
  have hlisted : message ∈ listOf p word :=
    ⟨hmessage.1.trans h.first_words, Setting.Near.le_agreement hword hmessage⟩
  rcases candidate_of_firstClaim hshape.batch hlisted hbatched with hcandidate | hbatch
  · exact Or.inl ⟨message, hcandidate.1, hcandidate.2⟩
  · exact Or.inr (hit_of_mem (round := .batch) (by simp [rounds])
      (challenge := m.folded.batch) rfl hbatch)

/-- Specialize the shared argument to the original salted exchange. -/
theorem Ranges.holds_or_hit (h : Ranges p)
    (hword : ∀ position, (word position).length = (Johnson.firstCode p).lanes)
    (hextended : extended.length = 2 ^ p.packedLog)
    (hopened : Opened p claim extended bindingPoints word second m) :
    (∃ message ∈ candidates p word bindingPoints (bindingClaims claim.bindingValues),
        HoldsOf extended claim.target message)
      ∨ (sets p word claim extended bindingPoints).Hit second m := by
  obtain ⟨O, attempts, e, last, hrun⟩ := hopened.run
  have hread := (of_exchange hrun).1
  have hshape := shape_of_exchange hrun
  exact h.holds_or_hit_for (sec := Tier.security p) hword hextended hshape
    hopened.first_rows hopened.second_rows hread.first_queries hread.final_length
    (holdsOf_final hread) hread.dot_row

/-- **The opening is round-by-round sound**: `Beep.RoundByRound`, for a policy within the
ranges. The zero evader's error is `evader_of_basis`. The sets are `sets`, which are no larger
than the errors of the rounds allow (`Ranges.sets_bounded`), and an accepted exchange has the
packed claim hold of a candidate or a challenge in its set (`Ranges.holds_or_hit`). -/
theorem Ranges.roundByRound (h : Ranges p) : RoundByRound p where
  evader := evader_of_basis h.first.size_le h.first.lanes_le
  sound := fun word hword claim extended bindingPoints hextended hpoints =>
    ⟨sets p word claim extended bindingPoints, h.sets_bounded word claim hextended hpoints,
      fun _ _ hopened => h.holds_or_hit hword hextended hopened⟩

/-- **The opening of a key is round-by-round sound**: `Beep.RoundByRound` of every policy that
is read from a key's frame. -/
theorem roundByRound_of_ofFrame? {logWords dataWords : ℕ} {frame : Vector UInt8 6}
    (h : Policy.ofFrame? logWords dataWords frame = some p) : RoundByRound p :=
  (ranges_of_ofFrame? h).roundByRound

/-- **The policy of a key is within the ranges**: `Ranges` of the key's policy, which the
lemmas of an accepted verifier's opening take for the explicit sets of the analysis. -/
theorem ranges_of_policy? {key : Key} (h : key.policy? = some p) : Ranges p := by
  unfold Key.policy? at h
  obtain ⟨layout, -, h⟩ := Option.bind_eq_some_iff.mp h
  exact ranges_of_ofFrame? h

/-- **The opening of a key is round-by-round sound**: `Beep.RoundByRound` of the key's policy,
which is the hypothesis that the lemmas of an accepted verifier's opening take. -/
theorem roundByRound_of_policy? {key : Key} (h : key.policy? = some p) : RoundByRound p := by
  unfold Key.policy? at h
  obtain ⟨layout, -, h⟩ := Option.bind_eq_some_iff.mp h
  exact roundByRound_of_ofFrame? h

end Accepted

end PQZcash.Hinoki.Beep.Analysis
