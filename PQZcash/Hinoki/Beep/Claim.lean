module

public import PQZcash.Hinoki.Beep.Mask
public import PQZcash.Hinoki.RingSwitch.Claim
meta import PQZcash.Hinoki.Beep.Mask
meta import PQZcash.Hinoki.RingSwitch.Claim

@[expose] public section

/-!
# The BEEP opening: the claim and its weights

The seventh stage of Hinoki's verifier opens the packed claim: the sum of the committed message
with the weights of the claim is the target. It keeps a claim of that shape all the way, about
a message that is folded to half its words at each step, and at the end it has the message
itself. This file has what the verifier computes on the way: the running claim, which is a field
element, and the weights that go with it, one for each word of the message as it is then.
`PQZcash/Hinoki/Beep/Opening.lean` has what goes through the transcript.

The specification is `writeups/PIOP.md` of halo2, "BEEP opening". Of what is computed it says
that the verifier "replays the folds", "authenticates the sampled rows and checks that they fold
consistently", and "computes the final inner product directly". It gives no formula. So every
formula here follows the Rust alone, `prove_or_verify` in
`halo2_proofs/src/plonk/hinoki/pcs/beep/mod.rs`:

| Here | The Rust |
| --- | --- |
| `RingSwitch.PackedClaim` | `PackedClaim`, with its `Binding` |
| `Beep.Fold.claim`, `Beep.Fold.weights` | the body of the loop over the folds |
| `Beep.batchWeights` | `batch_weights` |
| `Beep.joinClaim`, `Beep.joinWeights` | the end of the loop over the levels |
| `Beep.Folded.opens` | the test of the final message |

## The steps

The claim is `⟨w, f⟩ = c`, for weights `w`, a message `f` that the prover holds, and a value `c`.

* **A batch** joins other claims about the same message to it. The verifier samples a challenge
  for each, and the new claim is the sum of the claims, each times its challenge. The first
  batch joins the two binding evaluations of the proof. A fold's batch joins the evaluations
  that the prover sent for the fold's sampled points. The batch between the two levels joins the
  evaluations that bind the next level's message, and the values of the queried rows.
* **A fold** halves the message. The prover sends two coefficients of a polynomial of degree 2
  whose values at 0 and 1 sum to the claim, the verifier samples `x`, and the new claim is the
  polynomial's value at `x`, about the message with each pair of words joined at `x`.
* **At the end** the prover sends the folded message, and the verifier computes the sum.

## What is proved

Each step keeps the claim's shape if the prover's messages are what they are meant to be, with
the product of the field:

* a batch of claims about one message is the claim about it with the batched weights
  (`dot_batchWeights`);
* a fold of a message and of the weights has the sum that the fold's polynomial has at the
  challenge (`dot_bindLow`), and the value that a fold adds for a sampled point is the folded
  message's (`dot_bindLow_left`), so the claim after a fold is the sum of the folded message
  with the weights after it (`Fold.claim_eq_dot`);
* the batch between the levels is the claim about the same message with the weights after it
  (`joinClaim_eq_dot`).

These are the steps of the completeness of the opening. `PQZcash/Hinoki/Beep/Complete.lean` puts
them together: for a policy whose folds leave a message, as the policy of every key is, the
messages of an honest prover that holds a message of which the packed claim holds pass the final
test, whatever the verifier samples (`Folded.opens_honest`). That is the final test alone. No
theorem says that the verifier accepts an honest prover's proof: nothing is proved of an honest
prover's transcript, proofs of work, Merkle paths or stream.

Of soundness, that a prover who passes the final test held a message with the claimed sum is the
analysis of BEEP (Bloemen–Garreta,
[BEEP: IOPPs from List Decoding with Better Elimination of
Pretenders](https://eprint.iacr.org/2026/2930)), which
`PQZcash/Hinoki/Soundness/Beep/Analysis.lean` proves of this exchange. No chance is bounded here.

The verifier computes with `F128.mulFast`, which is the product of the field
(`Folded.opensOf_eq`).

## What is checked

`PQZcash/Hinoki/Fixtures/KeyCheck.lean` runs the opening for the Recovery key on the recorded
runs that got to it. The running claim of each level is the recorded one, and the final test,
which takes all the weights, decides as the Rust did: it passes on the accepted run, and fails on
the run whose final message has one bit changed. `§ A small case` has the steps on a message of
16 words with messages of an honest prover, computed here: the final test passes, and it fails
with any one of the prover's messages changed.
-/

namespace PQZcash.Hinoki.Beep

open CompPoly CompPoly.Bytes
open PQZcash.Fields BF128Ghash

-- The packed claim that the opening opens is the one that the stage before it leaves
-- (`RingSwitch.PackedClaim`): the sum of the data words of the message that its root commits
-- to, with its weights, is its target.
open RingSwitch (PackedClaim)

/-- A fold, as it goes through the transcript: the points that the verifier samples for the
folded message, the two evaluations that the prover sends for each, the two coefficients of the
fold's polynomial, the challenge, and the challenges that batch the evaluations with the
claim. -/
structure Fold where
  /-- The sampled points. -/
  points : List F128
  /-- The evaluations of the two halves of the message at each point, one pair after another. -/
  evaluations : List F128
  /-- The constant coefficient of the fold's polynomial. -/
  constant : F128
  /-- The leading coefficient of the fold's polynomial. -/
  leading : F128
  /-- The challenge of the fold. -/
  challenge : F128
  /-- The challenges of the batch: one for the claim, and one for each point. -/
  batch : List F128
  deriving DecidableEq

/-- What the opening reads and samples up to the final message, in order. -/
structure Folded where
  /-- The challenges of the first batch: one for the target, and one for each binding
  evaluation. -/
  batch : List F128
  /-- The folds of the first level. -/
  first : List Fold
  /-- The root of the second level's commitment, to the message that the first level folds
  to. -/
  root : Digest
  /-- The points that bind the second level's message. -/
  pinPoints : List F128
  /-- The evaluations that the prover sends at those points. -/
  pinClaims : List F128
  /-- The rows of the first level's commitment that were queried, with their salts, and the
  siblings of their Merkle check. -/
  opening : Merkle.Opening
  /-- The challenges of the batch between the levels: one for the claim, one for each binding
  evaluation, and one for each queried row. -/
  join : List F128
  /-- The folds of the second level. -/
  second : List Fold
  /-- The final message. -/
  final : List F128

/-- The two binding evaluations, as field elements (`pin_claims`). -/
def bindingClaims (values : Vector UInt8 32) : List F128 :=
  [Bitz.fieldOfBytes (values.toList.take 16), Bitz.fieldOfBytes (values.toList.drop 16)]

/-- The challenges of a list of folds, in order (`fold_point`). -/
def foldPoint (folds : List Fold) : List F128 := folds.map (·.challenge)

section Product

variable (mul : F128 → F128 → F128)

/-- The product that the computations of this section take. -/
local infixl:70 " ⊗ " => mul

/-! ## The running claim -/

/-- **The claim after a fold** (the loop over the folds). The fold's polynomial `h` has the
constant and the leading coefficient that the prover sent, and `h(0) + h(1)` is the claim before,
which gives its middle coefficient. The claim is `h` at the challenge. Then the batch: the claim
times its challenge, plus each sampled point's challenge times the value at the fold's challenge
of the line through the point's two evaluations. -/
def Fold.claim (claim : F128) (fold : Fold) : F128 :=
  (fold.constant + fold.challenge ⊗ (claim + (fold.challenge + 1) ⊗ fold.leading))
      ⊗ fold.batch.headD 0
    + dot mul fold.batch.tail (bindLow mul fold.challenge fold.evaluations)

/-- **The claim when the first level gets to its queries**: the target and the two binding
evaluations, batched, and then the folds of the level. -/
def firstClaim (target : F128) (bindingValues : Vector UInt8 32) (batch : List F128)
    (folds : List Fold) : F128 :=
  folds.foldl (Fold.claim mul)
    (batch.headD 0 ⊗ target + dot mul batch.tail (bindingClaims bindingValues))

/-- What the queried rows of a level fold to, under the weights of a Boolean cube at the level's
fold point (`folded_queries`). A row has a lane for each point of the cube. -/
def foldedQueries (folds : List Fold) (rows : List (List F128)) : List F128 :=
  rows.map (dot mul · (Bitz.eqTable mul (foldPoint folds)).toList)

/-- **The claim after the batch between the levels**: the claim times its challenge, the
evaluations that bind the next level's message, each times its challenge, and what the queried
rows fold to, each times its challenge. -/
def joinClaim (claim : F128) (gamma pinClaims queries : List F128) : F128 :=
  gamma.headD 0 ⊗ claim + dot mul (gamma.tail.take pinClaims.length) pinClaims
    + dot mul (gamma.tail.drop pinClaims.length) queries

/-- The claim when the first level gets to its queries. -/
def Folded.firstClaim (target : F128) (bindingValues : Vector UInt8 32) (f : Folded) : F128 :=
  Beep.firstClaim mul target bindingValues f.batch f.first

/-- **The claim when the second level gets to its queries**, which the final message has to
open: the first level's claim, the batch between the levels, and the folds of the second
level. -/
def Folded.secondClaim (target : F128) (bindingValues : Vector UInt8 32) (f : Folded) : F128 :=
  f.second.foldl (Fold.claim mul)
    (joinClaim mul (f.firstClaim mul target bindingValues) f.join f.pinClaims
      (foldedQueries mul f.first (f.opening.rows.map (·.row))))

/-! ## The weights -/

/-- Add rows to weights, each row times its coefficient. -/
def addRows : List F128 → List (List F128) → List F128 → List F128
  | coefficient :: coefficients, row :: rows, weights =>
    addRows coefficients rows
      (List.zipWith (fun weight entry => weight + coefficient ⊗ entry) weights row)
  | _, _, weights => weights

/-- **The weights after a batch** (`batch_weights`): the weights times the first challenge, plus
each row times its challenge. A row is the weights of one of the claims that the batch joins.
The Rust stops unless there is a challenge for each row, and the opening samples one for
each. -/
def batchWeights (weights gamma : List F128) (rows : List (List F128)) : List F128 :=
  addRows mul gamma.tail rows (weights.map (gamma.headD 0 ⊗ ·))

/-- The weights of the points that a fold samples, over the folded message of `2 ^ log` words.
The very first fold of the opening folds a message that is still in rows of lanes, so the
weights of a point are those of one evaluation of the whole message, in rows of `2 ^ lanesLog`
lanes (`interleavedWeights`). After it they are the weights of the point in the basis. -/
def Fold.deepWeights (basis : NovelBasis) (log : ℕ) (interleaved : Option ℕ) (fold : Fold) :
    List (List F128) :=
  fold.points.map fun z =>
    match interleaved with
    | some lanesLog => interleavedWeights mul basis log lanesLog z
    | none => basis.weights mul log z

/-- **The weights after a fold**: each pair of weights joined at the challenge (`bind_low`), and
then the batch with the weights of the sampled points. -/
def Fold.weights (basis : NovelBasis) (log : ℕ) (interleaved : Option ℕ) (weights : List F128)
    (fold : Fold) : List F128 :=
  batchWeights mul (bindLow mul fold.challenge weights) fold.batch
    (fold.deepWeights mul basis log interleaved)

/-- The weights after the folds of a level, from weights of `2 ^ log` words. Only the first of
the folds can be the very first of the opening. -/
def foldsWeights (basis : NovelBasis) : ℕ → Option ℕ → List F128 → List Fold → List F128
  | _, _, weights, [] => weights
  | log, interleaved, weights, fold :: folds =>
    foldsWeights basis (log - 1) none (fold.weights mul basis (log - 1) interleaved weights)
      folds

/-- Add to weights the weights of positions of a codeword, each times its coefficient
(`scaled_at`). The point of a position is the field element with the position's bits. -/
def addPositions (basis : NovelBasis) (log : ℕ) : List F128 → List ℕ → List F128 → List F128
  | coefficient :: coefficients, position :: positions, weights =>
    addPositions basis log coefficients positions
      (List.zipWith (· + ·) weights
        (basis.scaledWeights mul log (fieldOfNat position) coefficient))
  | _, _, weights => weights

/-- **The weights after the batch between the levels**, over a message of `2 ^ log` words: the
batch with the weights of the points that bind the message, and then the weights of each queried
position, times its challenge. The value of a queried row, folded, is the value of the folded
message's polynomial at the row's position. -/
def joinWeights (basis : NovelBasis) (log : ℕ) (weights gamma pinPoints : List F128)
    (positions : List ℕ) : List F128 :=
  addPositions mul basis log (gamma.drop (1 + pinPoints.length)) positions
    (batchWeights mul weights (gamma.take (1 + pinPoints.length))
      (pinPoints.map (basis.weights mul log)))

/-- **The weights that the final message is opened with**, for a policy, the weights of the claim
extended to the committed message (`Mask.extend`), and the two binding points. The first batch
joins the weights of the binding points, which are evaluations of the whole committed message.
Then come the folds of the first level, the batch between the levels, and the folds of the
second level. -/
def Folded.weights (p : Policy) (extended bindingPoints : List F128) (f : Folded) : List F128 :=
  let basis := NovelBasis.new mul p.packedLog
  let pins := bindingPoints.map (interleavedWeights mul basis p.packedLog p.first.lanesLog)
  let first := foldsWeights mul basis p.packedLog (some (p.first.lanesLog - 1))
    (batchWeights mul extended f.batch pins) f.first
  let joined := joinWeights mul basis p.secondLog first f.join f.pinPoints
    (f.opening.rows.map (·.position))
  foldsWeights mul basis p.secondLog none joined f.second

/-- **Whether the final message opens the claim**: its sum with the weights is the claim that
the second level ends with. The opening is refused if not. -/
def Folded.opens (p : Policy) (claim : PackedClaim) (extended bindingPoints : List F128)
    (f : Folded) : Bool :=
  dot mul (f.weights mul p extended bindingPoints) f.final
    == f.secondClaim mul claim.target claim.bindingValues

end Product

/-! ## An honest prover's messages

What a prover that holds the message sends at a fold, as the Rust computes it
(`prove_or_verify`, where it has a witness). `§ What the steps keep` says what the verifier's
steps do with these messages, and `§ A small case` runs the steps on them. -/

/-- The entries of a list at its even places: the first of each pair. -/
def evens : List F128 → List F128
  | even :: _ :: rest => even :: evens rest
  | _ => []

/-- The entries of a list at its odd places: the second of each pair. -/
def odds : List F128 → List F128
  | _ :: odd :: rest => odd :: odds rest
  | _ => []

section Product

variable (mul : F128 → F128 → F128)

/-- The constant coefficient of the polynomial of a fold of `message` under `weights`: the sum
over the pairs of the products of their first entries. -/
def constantOf (message weights : List F128) : F128 := dot mul (evens message) (evens weights)

/-- The leading coefficient of the polynomial of a fold: the sum over the pairs of the products
of the differences of their entries. -/
def leadingOf (message weights : List F128) : F128 :=
  dot mul (List.zipWith (· + ·) (odds message) (evens message))
    (List.zipWith (· + ·) (odds weights) (evens weights))

/-- The evaluations that a fold sends for its sampled points: for the weights of each point,
the sum of the first entries of the message's pairs, and the sum of the second entries. -/
def evaluationsOf (message : List F128) (rows : List (List F128)) : List F128 :=
  rows.flatMap fun row => [dot mul (evens message) row, dot mul (odds message) row]

end Product

/-! ## What the steps keep

With the product of the field. The claim is the sum of a message with weights. A batch, a fold
with an honest prover's messages, and the batch between the levels each leave the sum of the
message that they leave with the weights that they leave. -/

/-- Weights that are each multiplied by an element have the sum multiplied by it. -/
theorem dot_map_mul_left (scale : F128) (weights message : List F128) :
    dot (· * ·) (weights.map (scale * ·)) message = scale * dot (· * ·) weights message := by
  induction weights generalizing message with
  | nil => simp [dot]
  | cons weight weights ih =>
    cases message with
    | nil => simp [dot]
    | cons word message =>
      rw [List.map_cons, dot_cons, dot_cons, ih]
      ring

/-- Weights with a row added to them, times a coefficient, have the sum of the weights plus the
coefficient times the sum of the row. -/
theorem dot_zipWith_add_mul (coefficient : F128) {weights row : List F128}
    (h : row.length = weights.length) (message : List F128) :
    dot (· * ·) (List.zipWith (fun weight entry => weight + coefficient * entry) weights row)
        message
      = dot (· * ·) weights message + coefficient * dot (· * ·) row message := by
  induction weights generalizing row message with
  | nil =>
    rw [List.length_nil, List.length_eq_zero_iff] at h
    rw [h]
    simp [dot]
  | cons weight weights ih =>
    cases row with
    | nil => simp at h
    | cons entry row =>
      cases message with
      | nil => simp [dot]
      | cons word message =>
        rw [List.zipWith_cons_cons, dot_cons, dot_cons, dot_cons, ih (by simpa using h)]
        ring

/-- Rows that are added to weights do not change how many weights there are, if each row is as
long as the weights. -/
theorem length_addRows (mul : F128 → F128 → F128) {coefficients : List F128}
    {rows : List (List F128)} {weights : List F128}
    (h : ∀ row ∈ rows, row.length = weights.length) :
    (addRows mul coefficients rows weights).length = weights.length := by
  induction coefficients generalizing rows weights with
  | nil => rfl
  | cons coefficient coefficients ih =>
    cases rows with
    | nil => rfl
    | cons row rows =>
      have hrow : row.length = weights.length := h row List.mem_cons_self
      have hlength : (List.zipWith (fun weight entry => weight + mul coefficient entry) weights
          row).length = weights.length := by
        rw [List.length_zipWith, hrow, Nat.min_self]
      rw [addRows, ih (fun other hother => by
        rw [hlength]
        exact h other (List.mem_cons_of_mem _ hother)), hlength]

/-- A batch does not change how many weights there are, if each row is as long as the
weights. -/
theorem length_batchWeights (mul : F128 → F128 → F128) {weights : List F128}
    (gamma : List F128) {rows : List (List F128)}
    (h : ∀ row ∈ rows, row.length = weights.length) :
    (batchWeights mul weights gamma rows).length = weights.length := by
  rw [batchWeights, length_addRows mul (by simpa using h), List.length_map]

/-- Weights with rows added to them, each times its coefficient, have the sum of the weights
plus the sums of the rows, each times its coefficient. -/
theorem dot_addRows {coefficients : List F128} {rows : List (List F128)} {weights : List F128}
    (h : ∀ row ∈ rows, row.length = weights.length) (message : List F128) :
    dot (· * ·) (addRows (· * ·) coefficients rows weights) message
      = dot (· * ·) weights message
        + dot (· * ·) coefficients (rows.map (dot (· * ·) · message)) := by
  induction coefficients generalizing rows weights with
  | nil =>
    have hnone : addRows (· * ·) [] rows weights = weights := rfl
    rw [hnone, dot_nil_left, _root_.add_zero]
  | cons coefficient coefficients ih =>
    cases rows with
    | nil =>
      have hnone : addRows (· * ·) (coefficient :: coefficients) [] weights = weights := rfl
      rw [hnone, List.map_nil, dot_nil_right, _root_.add_zero]
    | cons row rows =>
      have hrow : row.length = weights.length := h row List.mem_cons_self
      have hlength : (List.zipWith (fun weight entry => weight + coefficient * entry) weights
          row).length = weights.length := by
        rw [List.length_zipWith, hrow, Nat.min_self]
      rw [addRows, ih (fun other hother => by
        rw [hlength]
        exact h other (List.mem_cons_of_mem _ hother)), dot_zipWith_add_mul _ hrow, List.map_cons,
        dot_cons]
      ring

/-- **A batch of claims about one message is the claim about it with the batched weights.** The
sum of a message with the weights after a batch is the sum with the weights before, times the
first challenge, plus the sum with each row, times the row's challenge. So if the claim is the
sum with the weights, and each claim that the batch joins is the sum with its row, the batched
claim is the sum with the batched weights. Every row is as long as the weights. -/
theorem dot_batchWeights {weights : List F128} (gamma : List F128) {rows : List (List F128)}
    (h : ∀ row ∈ rows, row.length = weights.length) (message : List F128) :
    dot (· * ·) (batchWeights (· * ·) weights gamma rows) message
      = gamma.headD 0 * dot (· * ·) weights message
        + dot (· * ·) gamma.tail (rows.map (dot (· * ·) · message)) := by
  rw [batchWeights, dot_addRows (by simpa using h), dot_map_mul_left]

/-- A fold halves a list of an even number of entries. -/
theorem length_bindLow (mul : F128 → F128 → F128) (x : F128) {half : ℕ} {list : List F128}
    (h : list.length = 2 * half) : (bindLow mul x list).length = half := by
  induction half generalizing list with
  | zero =>
    rw [List.length_eq_zero_iff.mp (by omega : list.length = 0)]
    rfl
  | succ half ih =>
    match list, h with
    | lo :: hi :: rest, h =>
      rw [bindLow, List.length_cons, ih (by simp at h; omega)]

/-- **The sum of a folded message with weights is the line through the sums of its two halves**,
at the fold's challenge. The halves are the first and the second entries of the message's pairs,
and an honest prover sends their sums with the weights of a sampled point. So the value that the
claim takes for a sampled point, after the fold, is the folded message's sum with the point's
weights. -/
theorem dot_bindLow_left (x : F128) (message row : List F128) :
    dot (· * ·) (bindLow (· * ·) x message) row
      = interpolate (· * ·) (dot (· * ·) (evens message) row) (dot (· * ·) (odds message) row)
        x := by
  fun_induction bindLow (· * ·) x message generalizing row with
  | case1 lo hi rest ih =>
    cases row with
    | nil => simp [dot, interpolate]
    | cons weight row =>
      rw [evens, odds, dot_cons, dot_cons, dot_cons, ih]
      simp only [interpolate]
      ring
  | case2 list hlist =>
    have hevens : evens list = [] := by
      unfold evens
      split
      · rename_i even next rest
        exact absurd rfl (hlist even next rest)
      · rfl
    have hodds : odds list = [] := by
      unfold odds
      split
      · rename_i even next rest
        exact absurd rfl (hlist even next rest)
      · rfl
    rw [hevens, hodds]
    simp [dot, interpolate]

/-- The evaluations that an honest prover sends for a fold's sampled points, folded at the
challenge, are the sums of the folded message with the weights of the points. -/
theorem bindLow_evaluationsOf (x : F128) (message : List F128) (rows : List (List F128)) :
    bindLow (· * ·) x (evaluationsOf (· * ·) message rows)
      = rows.map (dot (· * ·) (bindLow (· * ·) x message)) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rw [evaluationsOf, List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append,
      bindLow, List.map_cons, dot_bindLow_left]
    congr 1

/-- **A fold of a message and of its weights has the sum that the fold's polynomial has at the
challenge.** Let `h` be the polynomial of degree 2 with the constant and the leading coefficient
of an honest prover, whose values at 0 and 1 sum to the sum of the message with the weights.
Then the sum of the folded message with the folded weights is `h` at the challenge. The message
and the weights have the same even number of entries. -/
theorem dot_bindLow (x : F128) {half : ℕ} {weights message : List F128}
    (hweights : weights.length = 2 * half) (hmessage : message.length = 2 * half) :
    dot (· * ·) (bindLow (· * ·) x weights) (bindLow (· * ·) x message)
      = constantOf (· * ·) message weights
        + x * (dot (· * ·) weights message + (x + 1) * leadingOf (· * ·) message weights) := by
  induction half generalizing weights message with
  | zero =>
    rw [List.length_eq_zero_iff.mp (by omega : weights.length = 0),
      List.length_eq_zero_iff.mp (by omega : message.length = 0)]
    simp [bindLow, constantOf, leadingOf, evens, odds, dot]
  | succ half ih =>
    match weights, message, hweights, hmessage with
    | w0 :: w1 :: weights, f0 :: f1 :: message, hweights, hmessage =>
      have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
      have hrest := ih (weights := weights) (message := message) (by simp at hweights; omega)
        (by simp at hmessage; omega)
      simp only [bindLow, constantOf, leadingOf, evens, odds, List.zipWith_cons_cons, dot_cons,
        interpolate] at hrest ⊢
      linear_combination hrest - x * w1 * f1 * h2

/-- **The claim after a fold is the sum of the folded message with the weights after the fold**,
if the claim before it is the sum of the message with the weights before it, and the prover's
messages are an honest prover's: the two coefficients of the fold's polynomial, and the
evaluations for the sampled points. The message and the weights have the same even number of
entries, and the weights of each sampled point are half as many. -/
theorem Fold.claim_eq_dot {basis : NovelBasis} {log half : ℕ} {interleaved : Option ℕ}
    {weights message : List F128} {fold : Fold} (hweights : weights.length = 2 * half)
    (hmessage : message.length = 2 * half)
    (hrows : ∀ row ∈ fold.deepWeights (· * ·) basis log interleaved, row.length = half)
    (hconstant : fold.constant = constantOf (· * ·) message weights)
    (hleading : fold.leading = leadingOf (· * ·) message weights)
    (hevaluations : fold.evaluations
      = evaluationsOf (· * ·) message (fold.deepWeights (· * ·) basis log interleaved)) :
    fold.claim (· * ·) (dot (· * ·) weights message)
      = dot (· * ·) (fold.weights (· * ·) basis log interleaved weights)
        (bindLow (· * ·) fold.challenge message) := by
  have hfolded : ∀ row ∈ fold.deepWeights (· * ·) basis log interleaved,
      row.length = (bindLow (· * ·) fold.challenge weights).length := by
    intro row hrow
    rw [length_bindLow _ _ hweights]
    exact hrows row hrow
  have hsums : (fold.deepWeights (· * ·) basis log interleaved).map
        (dot (· * ·) (bindLow (· * ·) fold.challenge message))
      = (fold.deepWeights (· * ·) basis log interleaved).map
        (dot (· * ·) · (bindLow (· * ·) fold.challenge message)) :=
    List.map_congr_left fun row _ => dot_comm _ _
  rw [Fold.claim, Fold.weights, dot_batchWeights _ hfolded, hconstant, hleading, hevaluations,
    bindLow_evaluationsOf, ← dot_bindLow _ hweights hmessage, hsums, mul_comm]

/-- Weights with a row added to them have the sum of the weights plus the sum of the row. -/
theorem dot_zipWith_add {weights row : List F128} (h : row.length = weights.length)
    (message : List F128) :
    dot (· * ·) (List.zipWith (· + ·) weights row) message
      = dot (· * ·) weights message + dot (· * ·) row message := by
  have hone := dot_zipWith_add_mul 1 h message
  simpa using hone

/-- Weights with the weights of positions added to them, each times its coefficient, have the
sum of the weights plus the sums with the weights of the positions, each times its
coefficient. -/
theorem dot_addPositions {basis : NovelBasis} {log : ℕ} {coefficients : List F128}
    {positions : List ℕ} {weights : List F128}
    (h : ∀ position ∈ positions,
      (basis.weights (· * ·) log (fieldOfNat position)).length = weights.length)
    (message : List F128) :
    dot (· * ·) (addPositions (· * ·) basis log coefficients positions weights) message
      = dot (· * ·) weights message
        + dot (· * ·) coefficients
          (positions.map fun position =>
            dot (· * ·) (basis.weights (· * ·) log (fieldOfNat position)) message) := by
  induction coefficients generalizing positions weights with
  | nil =>
    have hnone : addPositions (· * ·) basis log [] positions weights = weights := rfl
    rw [hnone, dot_nil_left, _root_.add_zero]
  | cons coefficient coefficients ih =>
    cases positions with
    | nil =>
      have hnone : addPositions (· * ·) basis log (coefficient :: coefficients) [] weights
          = weights := rfl
      rw [hnone, List.map_nil, dot_nil_right, _root_.add_zero]
    | cons position positions =>
      have hrow : (basis.weights (· * ·) log (fieldOfNat position)).length = weights.length :=
        h position List.mem_cons_self
      have hscaled : (basis.scaledWeights (· * ·) log (fieldOfNat position) coefficient).length
          = weights.length := by
        rw [NovelBasis.scaledWeights_eq_map, List.length_map, hrow]
      have hlength : (List.zipWith (· + ·) weights
          (basis.scaledWeights (· * ·) log (fieldOfNat position) coefficient)).length
          = weights.length := by
        rw [List.length_zipWith, hscaled, Nat.min_self]
      rw [addPositions, ih (fun other hother => by
        rw [hlength]
        exact h other (List.mem_cons_of_mem _ hother)), dot_zipWith_add hscaled,
        NovelBasis.scaledWeights_eq_map, dot_map_mul_left, List.map_cons, dot_cons]
      ring

/-- **The claim after the batch between the levels is the sum of the message with the weights
after it**, if the claim before it is the sum of the message with the weights before it, the
evaluations that bind the message are its sums with the weights of the binding points, and the
values of the queried rows are its sums with the weights of the rows' positions. That a queried
row folds to such a sum is what the code of the commitment gives, which is not stated here. The
weights of each point and of each position are as many as the weights. -/
theorem joinClaim_eq_dot {basis : NovelBasis} {log : ℕ}
    {weights message gamma pinPoints : List F128} {positions : List ℕ}
    (hpins : ∀ z ∈ pinPoints, (basis.weights (· * ·) log z).length = weights.length)
    (hpositions : ∀ position ∈ positions,
      (basis.weights (· * ·) log (fieldOfNat position)).length = weights.length) :
    joinClaim (· * ·) (dot (· * ·) weights message) gamma
        (pinPoints.map fun z => dot (· * ·) (basis.weights (· * ·) log z) message)
        (positions.map fun position =>
          dot (· * ·) (basis.weights (· * ·) log (fieldOfNat position)) message)
      = dot (· * ·) (joinWeights (· * ·) basis log weights gamma pinPoints positions)
        message := by
  have hrows : ∀ row ∈ pinPoints.map (basis.weights (· * ·) log),
      row.length = weights.length := by
    intro row hrow
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hrow
    exact hpins z hz
  have hbatched : ∀ position ∈ positions,
      (basis.weights (· * ·) log (fieldOfNat position)).length
        = (batchWeights (· * ·) weights (gamma.take (1 + pinPoints.length))
          (pinPoints.map (basis.weights (· * ·) log))).length := by
    intro position hposition
    rw [length_batchWeights _ _ hrows]
    exact hpositions position hposition
  have hhead : (gamma.take (1 + pinPoints.length)).headD 0 = gamma.headD 0 := by
    cases gamma with
    | nil => simp
    | cons first rest => rw [Nat.add_comm, List.take_succ_cons]; rfl
  have htail : (gamma.take (1 + pinPoints.length)).tail = gamma.tail.take pinPoints.length := by
    cases gamma with
    | nil => simp
    | cons first rest => rw [Nat.add_comm, List.take_succ_cons]; rfl
  have hdrop : gamma.drop (1 + pinPoints.length) = gamma.tail.drop pinPoints.length := by
    cases gamma with
    | nil => simp
    | cons first rest => rw [Nat.add_comm, List.drop_succ_cons]; rfl
  rw [joinClaim, joinWeights, dot_addPositions hbatched, dot_batchWeights _ hrows, hhead, htail,
    hdrop, List.length_map, List.map_map]
  rfl

/-- **The verifier's test of the final message**, computed with `F128.mulFast`. -/
def Folded.opensOf (p : Policy) (claim : PackedClaim) (extended bindingPoints : List F128)
    (f : Folded) : Bool :=
  f.opens F128.mulFast p claim extended bindingPoints

/-- **The verifier's test is the one that the product of the field gives.** -/
theorem Folded.opensOf_eq (p : Policy) (claim : PackedClaim) (extended bindingPoints : List F128)
    (f : Folded) : f.opensOf p claim extended bindingPoints
      = f.opens (· * ·) p claim extended bindingPoints := by
  rw [Folded.opensOf, F128.mulFast_eq_mul]

/-! ## A small case

The steps on a message of 16 words in rows of 4 lanes, with two folds at the first level and one
at the second, so that the final message has 2 words. The challenges are fixed field elements
that no transcript gave. The prover's messages are an honest prover's, computed here: the
binding evaluations, the coefficients and the evaluations of each fold, the evaluations that
bind the second level's message, and the queried rows of the first level, which are the values
of the lanes' polynomials at the rows' positions.

The final test passes on them, and fails with any one of them changed. `#guard` evaluates this
when the file is built, with the product that the verifier takes. It tests that the steps fit
each other and the rows of the code. It does not test the weights of a sampled point or of a
binding point against the Rust: an honest prover's evaluations fit any weights, and only the
recorded proof has the Rust's. -/

/-- The policy of the small case: a message of `2 ^ 4` words, two folds at the first level and
one at the second. -/
def casePolicy : Policy where
  packedLog := 4
  first := { lanesLog := 2, inverseRateLog := 1 }
  second := { lanesLog := 1, inverseRateLog := 1 }
  queryWork := 0
  slackLogs := none
  dataWords := 16

/-- A fold of the small case, with `samples` sampled points and the messages of an honest
prover that holds `message`, for the claim with `weights`. -/
def caseFold (basis : NovelBasis) (log : ℕ) (interleaved : Option ℕ)
    (weights message : List F128) (seed samples : ℕ) : Fold :=
  let shape : Fold :=
    { points := (List.range samples).map fun k => Bitz.caseField (seed + k)
      evaluations := []
      constant := 0
      leading := 0
      challenge := Bitz.caseField (seed + 50)
      batch := (List.range (samples + 1)).map fun k => Bitz.caseField (seed + 60 + k) }
  { shape with
    evaluations := evaluationsOf F128.mulFast message
      (shape.deepWeights F128.mulFast basis log interleaved)
    constant := constantOf F128.mulFast message weights
    leading := leadingOf F128.mulFast message weights }

/-- A row of the commitment to a message in rows of `lanes` lanes, at a position: for each lane,
the value of the lane's polynomial at the position's point, which is the sum of the lane's
coefficients with the weights of the point (`evaluate_rows` in
`halo2_proofs/src/plonk/hinoki/pcs/commitment.rs`). -/
def caseRow (basis : NovelBasis) (rowsLog lanes : ℕ) (message : List F128) (position : ℕ) :
    List F128 :=
  let weights := basis.weights F128.mulFast rowsLog (fieldOfNat position)
  (List.range lanes).map fun lane =>
    dot F128.mulFast ((List.range (2 ^ rowsLog)).map fun row => message.getD (row * lanes + lane) 0)
      weights

/-- The small case: a claim, its extended weights, the binding points, and what the opening
reads. -/
structure Case where
  /-- The claim. -/
  claim : PackedClaim
  /-- The weights of the claim, one for each word of the message. -/
  extended : List F128
  /-- The two binding points. -/
  bindingPoints : List F128
  /-- What the opening reads and samples up to the final message. -/
  folded : Folded

/-- The small case with an honest prover's messages, for a message whose words are multiples of
`seed`. -/
def caseHonest (seed : ℕ) : Case :=
  let mul := F128.mulFast
  let basis := NovelBasis.new mul 4
  let zero : Digest := Vector.replicate 32 0
  let message := (List.range 16).map fun k => Bitz.caseField (seed + k)
  let extended := (List.range 16).map fun k => Bitz.caseField (2000 + k)
  let bindingPoints := [Bitz.caseField 3000, Bitz.caseField 3001]
  let pins := bindingPoints.map (interleavedWeights mul basis 4 2)
  let values := pins.map (dot mul message)
  let batch := [Bitz.caseField 3100, Bitz.caseField 3101, Bitz.caseField 3102]
  let weights := batchWeights mul extended batch pins
  let first := caseFold basis 3 (some 1) weights message 100 2
  let weights := first.weights mul basis 3 (some 1) weights
  let half := bindLow mul first.challenge message
  let second := caseFold basis 2 none weights half 200 2
  let weights := second.weights mul basis 2 none weights
  let quarter := bindLow mul second.challenge half
  let pinPoints := [Bitz.caseField 3200, Bitz.caseField 3201]
  let positions := [1, 6]
  let join := (List.range 5).map fun k => Bitz.caseField (3300 + k)
  let weights := joinWeights mul basis 2 weights join pinPoints positions
  let third := caseFold basis 1 none weights quarter 300 2
  { claim :=
      { root := zero
        mixerSeed := zero
        bindingValues := Vector.ofFn fun i : Fin 32 => (values.flatMap Bitz.fieldBytes).getD i.val 0
        context := zero
        weights := #[]
        target := dot mul extended message }
    extended := extended
    bindingPoints := bindingPoints
    folded :=
      { batch := batch
        first := [first, second]
        root := zero
        pinPoints := pinPoints
        pinClaims := pinPoints.map fun z => dot mul quarter (basis.weights mul 2 z)
        opening :=
          { rows := positions.map fun position =>
              { position := position, row := caseRow basis 2 4 message position, salt := zero }
            siblings := [] }
        join := join
        second := [third]
        final := bindLow mul third.challenge quarter } }

/-- Whether the final message of a case opens its claim, by the verifier's test. -/
def Case.opens (c : Case) : Bool :=
  c.folded.opensOf casePolicy c.claim c.extended c.bindingPoints

/-- A case with what the opening reads changed. -/
def Case.withFolded (c : Case) (change : Folded → Folded) : Case :=
  { c with folded := change c.folded }

/-- A fold with one more in its constant coefficient. -/
def Fold.withConstant (fold : Fold) : Fold := { fold with constant := fold.constant + 1 }

/-- A fold with one more in its leading coefficient. -/
def Fold.withLeading (fold : Fold) : Fold := { fold with leading := fold.leading + 1 }

/-- A fold with one more in its first evaluation. -/
def Fold.withEvaluation (fold : Fold) : Fold :=
  { fold with evaluations := fold.evaluations.modify 0 (· + 1) }

/-- The folds of a level, with the last of them changed. -/
def changeLast (change : Fold → Fold) (folds : List Fold) : List Fold :=
  folds.dropLast ++ (folds.getLast?.map change).toList

-- The final message of an honest prover opens the claim.
#guard (caseHonest 1000).opens

-- So it does for another message.
#guard (caseHonest 7).opens

-- With one more in the target, it does not.
#guard !({ caseHonest 1000 with
  claim := { (caseHonest 1000).claim with target := (caseHonest 1000).claim.target + 1 } }).opens

-- With another weight for a word, it does not.
#guard !({ caseHonest 1000 with
  extended := (caseHonest 1000).extended.modify 5 (· + 1) }).opens

-- With the second binding evaluation changed in its last byte, it does not.
#guard !({ caseHonest 1000 with
  claim := { (caseHonest 1000).claim with
    bindingValues := (caseHonest 1000).claim.bindingValues.set 31 0x5a } }).opens

-- With one more in the constant coefficient of a fold, in its leading coefficient, or in one of
-- its evaluations, it does not: for the last fold of the first level, and for the fold of the
-- second.
#guard !((caseHonest 1000).withFolded fun f =>
  { f with first := changeLast Fold.withConstant f.first }).opens
#guard !((caseHonest 1000).withFolded fun f =>
  { f with first := changeLast Fold.withLeading f.first }).opens
#guard !((caseHonest 1000).withFolded fun f =>
  { f with first := changeLast Fold.withEvaluation f.first }).opens
#guard !((caseHonest 1000).withFolded fun f =>
  { f with second := changeLast Fold.withConstant f.second }).opens
#guard !((caseHonest 1000).withFolded fun f =>
  { f with second := changeLast Fold.withLeading f.second }).opens
#guard !((caseHonest 1000).withFolded fun f =>
  { f with second := changeLast Fold.withEvaluation f.second }).opens

-- With one more in an evaluation that binds the second level's message, it does not.
#guard !((caseHonest 1000).withFolded fun f =>
  { f with pinClaims := f.pinClaims.modify 1 (· + 1) }).opens

-- With one more in a lane of a queried row, or with a row at another position, it does not.
#guard !((caseHonest 1000).withFolded fun f =>
  { f with opening :=
    { f.opening with rows := f.opening.rows.modify 1 fun row =>
        { row with row := row.row.modify 3 (· + 1) } } }).opens
#guard !((caseHonest 1000).withFolded fun f =>
  { f with opening :=
    { f.opening with rows := f.opening.rows.modify 0 fun row =>
        { row with position := row.position + 1 } } }).opens

-- With one more in a word of the final message, it does not.
#guard !((caseHonest 1000).withFolded fun f =>
  { f with final := f.final.modify 1 (· + 1) }).opens

-- The messages of the small case meet what `Fold.claim_eq_dot` asks of a fold: the weights of
-- each sampled point of the first fold are as many as half the message, which is 8.
#guard ((caseHonest 1000).folded.first.head?.map fun fold =>
  (fold.deepWeights F128.mulFast (NovelBasis.new F128.mulFast 4) 3 (some 1)).map
    (·.length)) = some [8, 8]

end PQZcash.Hinoki.Beep
