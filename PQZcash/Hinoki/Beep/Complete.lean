module

public import PQZcash.Hinoki.Soundness.Beep.Analysis

@[expose] public section

/-!
# The BEEP opening: an honest prover's messages pass the final test

The claim of the opening goes through a batch, the folds of two levels with a batch between
them, and a test of the final message (`Folded.opens`). `PQZcash/Hinoki/Beep/Claim.lean` proves
that each step keeps the claim the sum of the prover's message with the verifier's weights, if
the prover's messages are an honest prover's. This file puts the steps together. For a prover
that holds a message of which the packed claim holds, and for any challenges, the messages of
an honest prover pass the final test (`Folded.opens_honest`).

## The messages

`Folded.honest` is what an honest prover sends in an exchange `f`, as the Rust computes it
(`prove_or_verify` in `halo2_proofs/src/plonk/hinoki/pcs/beep/mod.rs`, where it has a witness).
It keeps what the verifier samples in `f`: the challenges of the two batches, the points, the
challenge and the batch of each fold, the points that bind the second level's message, and the
positions of the queried rows. It replaces the field elements that the prover sends:

* at each fold, the two coefficients of the fold's polynomial and the two evaluations for each
  sampled point (`honestFolds`, with `constantOf`, `leadingOf` and `evaluationsOf`);
* the evaluations that bind the second level's message, which is the message after the folds of
  the first level (`bindAll`);
* the queried rows of the first commitment, which are rows of the codeword of the message
  (`codeRow`), in the code of the soundness analysis (`Folded.opensWord_honest`). They are
  computed with the verifier's basis, which has the weights of the basis that the Rust's
  commitment makes for its rows (`codeRow_new_of_le`);
* the final message, which is the message after all the folds.

The root of the second commitment and the salts and siblings of the queried rows are the
prover's too. The final test does not read them, and they stay as they are in `f`.

The definition follows the Rust by reading. No proof that the Rust's prover made is compared
with it here.

## The conditions

`Folded.opens_honest` takes these, and no other:

* the folds of the policy leave a message: `p.first.lanesLog + p.second.lanesLog ≤ p.packedLog`;
* the message and the extended weights have `2 ^ p.packedLog` entries each;
* `f` has the policy's number of folds at each level;
* the packed claim holds of the message (`HoldsOf`): the sum of the message with the extended
  weights is the target;
* the binding values of the claim are the message's evaluations at the binding points
  (`evaluationsAt`).

The last two are the predicates of the soundness lemma (`RoundByRound.sound` in
`PQZcash/Hinoki/Soundness/Beep.lean`), which gives them of a message for an accepted exchange.
Nothing is asked of the number of challenges of a batch, of the points of a fold, or of the
queried rows and their positions.

They can be met. The policy of a key meets the first (`Key.lanesLog_add_le_of_policy?`), and
the weights that the verifier extends have the length (`Key.opensOf_honest`). Any two field
elements are the binding values of a header (`bindingClaims_bindingBytes`). The small case of
`Claim.lean` meets all of them: its messages are `Folded.honest` of its message
(`caseHonest_folded`), so its final test passes for every message of the case
(`Case.opens_caseHonest`), where `Claim.lean` evaluates two.

## The argument

1. The first batch joins the target and the two binding evaluations, and its claim is the sum
   of the message with the batched weights (`dot_batchWeights`).
2. The folds of a level keep that (`foldl_claim_honestFolds`, from `Fold.claim_eq_dot`).
3. The batch between the levels keeps it (`joinClaim_eq_dot`) if each queried row folds to the
   value of the folded message at the row's position. `Claim.lean` leaves that to the code of
   the commitment. It is `dot_codeRow_eqTable`: a fold of a row's lanes is the row of the folded
   message.
4. The folds of the second level keep it, and the final message is the folded message.

## What is proved, and what is not

Proved, with the product of the field: `Folded.opens_honest`. The verifier's test, which is
computed with `F128.mulFast`, passes on the messages computed with it
(`Folded.opensOf_honest`).

Not proved: that the verifier accepts an honest prover's proof. This is the final test alone.
Nothing here is about the transcript, the proofs of work, the Merkle checks, the rows of the
second level, the decoding of the stream or the bounds of this model, and nothing is about the
six stages before the opening. The challenges are any field elements here, and not the ones
that a transcript gives for the prover's messages. No prover is modelled beyond these messages:
not how it gets a message of which the claim holds, and not its mask or its commitments. That
the Rust's prover sends these messages is not checked. The plan of the formalization lists the
prover as a non-goal.
-/

namespace PQZcash.Hinoki.Beep

open CompPoly CompPoly.Bytes
open PQZcash.Fields BF128Ghash
open RingSwitch (PackedClaim)
open Bitz (caseField fieldBytes fieldOfBytes_fieldBytes)

/-! ## An honest prover's messages -/

section Product

variable (mul : F128 → F128 → F128)

/-- A message after folds: folded at each challenge of `point`, in order (`bind_low`, once
for each fold). -/
def bindAll (point message : List F128) : List F128 :=
  point.foldl (fun folded x => bindLow mul x folded) message

/-- The folds of a level with an honest prover's messages, for a prover that holds `message`
when the claim has `weights`, each of `2 ^ log` words. A fold keeps what the verifier samples:
its points, its challenge and its batch. The prover's part is replaced: the two coefficients of
the fold's polynomial (`constantOf`, `leadingOf`) and the evaluations for the sampled points
(`evaluationsOf`). The next fold is for the folded message and the weights after the fold
(`Fold.weights`). As in `foldsWeights`, only the first of the folds can be the very first of
the opening, whose points have the weights of a message in rows of lanes. -/
def honestFolds (basis : NovelBasis) :
    ℕ → Option ℕ → List F128 → List F128 → List Fold → List Fold
  | _, _, _, _, [] => []
  | log, interleaved, weights, message, fold :: folds =>
    let sent : Fold :=
      { fold with
        evaluations :=
          evaluationsOf mul message (fold.deepWeights mul basis (log - 1) interleaved)
        constant := constantOf mul message weights
        leading := leadingOf mul message weights }
    sent :: honestFolds basis (log - 1) none
      (sent.weights mul basis (log - 1) interleaved weights) (bindLow mul sent.challenge message)
      folds

/-- A row of the commitment to a message, at a position (`evaluate_rows` in
`halo2_proofs/src/plonk/hinoki/pcs/commitment.rs`): the message is in `2 ^ rowsLog` rows of
`lanes` lanes, and the row has, for each lane, the sum of the lane's words with the weights of
the position's point. The weights are of the basis given. The Rust makes a basis of `rowsLog`
coordinates for them, which has the weights of the verifier's (`codeRow_new_of_le`). -/
def codeRow (basis : NovelBasis) (rowsLog lanes : ℕ) (message : List F128) (position : ℕ) :
    List F128 :=
  (List.range lanes).map fun lane =>
    dot mul ((List.range (2 ^ rowsLog)).map fun row => message.getD (row * lanes + lane) 0)
      (basis.weights mul rowsLog (fieldOfNat position))

/-- **An honest prover's messages** in the exchange `f`, for a prover that holds `message`, with
the claim's weights extended to the committed message and the two binding points. What the
verifier samples in `f` is kept, and so are the root, the salts and the siblings, which the
final test does not read. The prover's field elements are replaced: those of each fold
(`honestFolds`), the evaluations of the folded message at the points that bind it, the queried
rows (`codeRow`), and the final message. The weights are the ones that `Folded.weights` computes
on the way. -/
def Folded.honest (p : Policy) (extended bindingPoints message : List F128) (f : Folded) :
    Folded :=
  let basis := NovelBasis.new mul p.packedLog
  let pins := bindingPoints.map (interleavedWeights mul basis p.packedLog p.first.lanesLog)
  let batched := batchWeights mul extended f.batch pins
  let first :=
    honestFolds mul basis p.packedLog (some (p.first.lanesLog - 1)) batched message f.first
  let folded := bindAll mul (foldPoint f.first) message
  let rows := f.opening.rows.map fun opened =>
    { opened with
      row := codeRow mul basis p.secondLog (2 ^ p.first.lanesLog) message opened.position }
  let joined := joinWeights mul basis p.secondLog
    (foldsWeights mul basis p.packedLog (some (p.first.lanesLog - 1)) batched first) f.join
    f.pinPoints (rows.map (·.position))
  { f with
    first := first
    pinClaims := f.pinPoints.map fun z => dot mul folded (basis.weights mul p.secondLog z)
    opening := { f.opening with rows := rows }
    second := honestFolds mul basis p.secondLog none joined folded f.second
    final := bindAll mul (foldPoint f.second) folded }

end Product

/-! ## The folds of a level -/

/-- A message of `2 ^ log` words, folded no more than `log` times, has half as many words after
each fold. -/
theorem length_bindAll :
    ∀ (point : List F128) {log : ℕ} {message : List F128}, point.length ≤ log →
      message.length = 2 ^ log →
      (bindAll (· * ·) point message).length = 2 ^ (log - point.length)
  | [], _, _, _, hmessage => hmessage
  | x :: point, log, message, hpoint, hmessage => by
    have hlog : log = (log - 1) + 1 := by simp at hpoint; omega
    have hhalf : (bindLow (· * ·) x message).length = 2 ^ (log - 1) :=
      length_bindLow _ _ (by rw [hmessage, ← pow_succ', ← hlog])
    rw [bindAll, List.foldl_cons, ← bindAll,
      length_bindAll point (by simp at hpoint; omega) hhalf, List.length_cons]
    congr 1
    omega

/-- The folds with an honest prover's messages have the challenges of the folds that they were
made from. -/
theorem foldPoint_honestFolds (mul : F128 → F128 → F128) (basis : NovelBasis) :
    ∀ (folds : List Fold) (log : ℕ) (interleaved : Option ℕ) (weights message : List F128),
      foldPoint (honestFolds mul basis log interleaved weights message folds) = foldPoint folds
  | [], _, _, _, _ => rfl
  | fold :: folds, log, interleaved, weights, message => by
    rw [honestFolds, foldPoint, List.map_cons, ← foldPoint, foldPoint_honestFolds mul basis folds]
    rfl

/-- **The folds of a level keep the claim's shape, with an honest prover's messages.** If the
claim before the folds is the sum of the message with the weights, then the claim after them is
the sum of the folded message with the weights after them, and those weights are one for each
word of the folded message. The message and the weights have `2 ^ log` entries, the folds are
`log` at most, and the basis has `log` coordinates or more. -/
theorem foldl_claim_honestFolds {size : ℕ} :
    ∀ (folds : List Fold) {log : ℕ} {interleaved : Option ℕ} {weights message : List F128},
      folds.length ≤ log → log ≤ size → (∀ lanesLog ∈ interleaved, lanesLog ≤ log - 1) →
      weights.length = 2 ^ log → message.length = 2 ^ log →
      (honestFolds (· * ·) (NovelBasis.new (· * ·) size) log interleaved weights message
          folds).foldl (Fold.claim (· * ·)) (dot (· * ·) weights message)
        = dot (· * ·)
          (foldsWeights (· * ·) (NovelBasis.new (· * ·) size) log interleaved weights
            (honestFolds (· * ·) (NovelBasis.new (· * ·) size) log interleaved weights message
              folds))
          (bindAll (· * ·) (foldPoint folds) message)
        ∧ (foldsWeights (· * ·) (NovelBasis.new (· * ·) size) log interleaved weights
            (honestFolds (· * ·) (NovelBasis.new (· * ·) size) log interleaved weights message
              folds)).length = 2 ^ (log - folds.length)
  | [], _, _, _, _, _, _, _, hweights, _ => ⟨rfl, hweights⟩
  | fold :: folds, log, interleaved, weights, message, hfolds, hlog, hlanes, hweights,
      hmessage => by
    have hpos : log = (log - 1) + 1 := by simp at hfolds; omega
    have hweights' : weights.length = 2 * 2 ^ (log - 1) := by rw [hweights, ← pow_succ', ← hpos]
    have hmessage' : message.length = 2 * 2 ^ (log - 1) := by rw [hmessage, ← pow_succ', ← hpos]
    -- The fold with the prover's messages, and the weights of its sampled points.
    set sent : Fold :=
      { fold with
        evaluations := evaluationsOf (· * ·) message
          (fold.deepWeights (· * ·) (NovelBasis.new (· * ·) size) (log - 1) interleaved)
        constant := constantOf (· * ·) message weights
        leading := leadingOf (· * ·) message weights } with hsent
    have hrows : ∀ row ∈ sent.deepWeights (· * ·) (NovelBasis.new (· * ·) size) (log - 1)
        interleaved, row.length = 2 ^ (log - 1) := by
      intro row hrow
      have hdeep := Analysis.Setting.deepWeights_eq
        ({ size := size, code := ⟨0, 0, 0⟩, slack := none } : Analysis.Setting) sent (log - 1)
        interleaved
      rw [show ({ size := size, code := ⟨0, 0, 0⟩, slack := none } : Analysis.Setting).basis
        = NovelBasis.new (· * ·) size from rfl] at hdeep
      rw [hdeep] at hrow
      obtain ⟨z, -, rfl⟩ := List.mem_map.mp hrow
      exact Analysis.Setting.length_deepRow hlanes ((Nat.sub_le _ _).trans hlog) z
    have hstep := Fold.claim_eq_dot (fold := sent) hweights' hmessage' hrows rfl rfl rfl
    have hafter : (sent.weights (· * ·) (NovelBasis.new (· * ·) size) (log - 1) interleaved
        weights).length = 2 ^ (log - 1) := by
      rw [Fold.weights, length_batchWeights _ _ (by
        intro row hrow
        rw [length_bindLow _ _ hweights']
        exact hrows row hrow), length_bindLow _ _ hweights']
    have hfolded : (bindLow (· * ·) sent.challenge message).length = 2 ^ (log - 1) :=
      length_bindLow _ _ hmessage'
    obtain ⟨hclaim, hlength⟩ := foldl_claim_honestFolds folds (interleaved := none)
      (by simp at hfolds; omega) ((Nat.sub_le _ _).trans hlog) (fun _ h => by cases h) hafter
      hfolded
    refine ⟨?_, ?_⟩
    · rw [honestFolds, List.foldl_cons, ← hsent, hstep, hclaim, foldsWeights]
      rfl
    · rw [honestFolds, ← hsent, foldsWeights, hlength, List.length_cons]
      congr 1
      omega

/-! ## The basis of a row

The verifier has one basis, of as many coordinates as the committed message has, and takes the
weights of fewer coordinates from it. The Rust's commitment makes a basis of the rows' own
number of coordinates (`evaluate_rows`). The two have the same weights. -/

/-- The normalizers of a basis are found one after the other, so the first of them are the
normalizers of a basis of fewer coordinates. -/
theorem NovelBasis.take_normalizers (mul : F128 → F128 → F128) {log size : ℕ} (h : log ≤ size) :
    (NovelBasis.new mul size).normalizers.take log = (NovelBasis.new mul log).normalizers := by
  have hgrows : ∀ (list : List ℕ) (start : List F128), ∃ rest,
      list.foldl
        (fun found i =>
          found ++ [found.foldl (fun value normalizer => mul value (value + normalizer))
            (fieldOfNat (2 ^ i))]) start = start ++ rest := by
    intro list
    induction list with
    | nil => exact fun start => ⟨[], (List.append_nil start).symm⟩
    | cons i list ih =>
      intro start
      obtain ⟨rest, hrest⟩ := ih (start ++ [start.foldl
        (fun value normalizer => mul value (value + normalizer)) (fieldOfNat (2 ^ i))])
      exact ⟨_ :: rest, by rw [List.foldl_cons, hrest, List.append_assoc, List.singleton_append]⟩
  obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_le h
  have hlength := NovelBasis.length_normalizers mul log
  obtain ⟨rest, hrest⟩ := hgrows ((List.range more).map (log + ·))
    (NovelBasis.new mul log).normalizers
  have hnew : (NovelBasis.new mul (log + more)).normalizers
      = (NovelBasis.new mul log).normalizers ++ rest := by
    rw [← hrest]
    show (List.range (log + more)).foldl _ [] = _
    rw [List.range_add, List.foldl_append]
    rfl
  rw [hnew, List.take_left' hlength]

/-- The weights of a basis are those of a basis of fewer coordinates, over the coordinates
of the smaller one. -/
theorem NovelBasis.weights_new_of_le (mul : F128 → F128 → F128) {log size : ℕ} (h : log ≤ size)
    (point : F128) :
    (NovelBasis.new mul size).weights mul log point
      = (NovelBasis.new mul log).weights mul log point := by
  have hinverses : ∀ count : ℕ, (NovelBasis.new mul count).inverses
      = (NovelBasis.new mul count).normalizers.map (Bitz.inverse mul) := fun _ => rfl
  rw [NovelBasis.weights, NovelBasis.weights, NovelBasis.scaledWeights, NovelBasis.scaledWeights,
    hinverses size, hinverses log, ← List.map_take, ← List.map_take,
    NovelBasis.take_normalizers mul h, NovelBasis.take_normalizers mul (le_refl log)]

/-! ## A queried row -/

/-- A row with the verifier's basis is the row with the commitment's own, which has the
rows' number of coordinates. -/
theorem codeRow_new_of_le (mul : F128 → F128 → F128) {rowsLog size : ℕ} (h : rowsLog ≤ size)
    (lanes : ℕ) (message : List F128) (position : ℕ) :
    codeRow mul (NovelBasis.new mul size) rowsLog lanes message position
      = codeRow mul (NovelBasis.new mul rowsLog) rowsLog lanes message position := by
  rw [codeRow, codeRow, NovelBasis.weights_new_of_le mul h]

/-- A row of the commitment is the row of the codeword that the soundness analysis is about
(`Johnson.row`), for the level's code. -/
theorem codeRow_eq_row (basis : NovelBasis) (code : Code) (message : List F128) (position : ℕ) :
    codeRow (· * ·) basis (code.messageLog - code.lanesLog) code.lanes message position
      = Johnson.row basis code message position := rfl

/-- The sums of the lanes of a message with weights: for a message in `rows` rows of `lanes`
lanes, the sum of each lane's words with the weights, and zero past the lanes. -/
def laneSums (weights : List F128) (rows lanes : ℕ) (message : List F128) : ℕ → F128 :=
  fun lane =>
    if lane < lanes then
      dot (· * ·) ((List.range rows).map fun row => message.getD (row * lanes + lane) 0) weights
    else 0

/-- The entries of a row of the commitment are the sums of the lanes of the message with the
weights of the row's position. -/
theorem getD_codeRow (basis : NovelBasis) (rowsLog lanes : ℕ) (message : List F128)
    (position : ℕ) :
    (fun lane => (codeRow (· * ·) basis rowsLog lanes message position).getD lane 0)
      = laneSums (basis.weights (· * ·) rowsLog (fieldOfNat position)) (2 ^ rowsLog) lanes
        message := by
  funext lane
  unfold laneSums codeRow
  split
  · rename_i h
    rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]
    rfl

/-- The sum with weights of words that are each on a line is on the line through the sums. -/
theorem dot_map_interpolate (α : F128) (lo hi : ℕ → F128) :
    ∀ (indices : List ℕ) (weights : List F128),
      dot (· * ·) (indices.map fun j => interpolate (· * ·) (lo j) (hi j) α) weights
        = interpolate (· * ·) (dot (· * ·) (indices.map lo) weights)
          (dot (· * ·) (indices.map hi) weights) α
  | [], weights => by simp [dot, interpolate]
  | j :: indices, [] => by simp [dot, interpolate]
  | j :: indices, weight :: weights => by
    rw [List.map_cons, List.map_cons, List.map_cons, dot_cons, dot_cons, dot_cons,
      dot_map_interpolate α lo hi indices weights]
    simp only [interpolate]
    ring

/-- A fold of the lanes is the lanes of the folded message: the sums of the lanes of a
message in rows of `2 * lanes` lanes, folded at a challenge, are the sums of the lanes of the
folded message, which is in rows of `lanes` lanes. -/
theorem foldLanes_laneSums (α : F128) (weights : List F128) (rows lanes : ℕ) {half : ℕ}
    {message : List F128} (h : message.length = 2 * half) :
    Analysis.Setting.foldLanes α (laneSums weights rows (2 * lanes) message)
      = laneSums weights rows lanes (bindLow (· * ·) α message) := by
  funext lane
  unfold Analysis.Setting.foldLanes laneSums
  by_cases hlane : lane < lanes
  · have hlo : 2 * lane < 2 * lanes := by omega
    have hhi : 2 * lane + 1 < 2 * lanes := by omega
    rw [ite_eq_left hlo, ite_eq_left hhi, ite_eq_left hlane, ← dot_map_interpolate]
    congr 1
    refine List.map_congr_left fun row _ => ?_
    rw [Analysis.Setting.getD_bindLow α h]
    congr 2 <;> ring
  · have hlo : ¬ 2 * lane < 2 * lanes := by omega
    have hhi : ¬ 2 * lane + 1 < 2 * lanes := by omega
    rw [ite_eq_right hlo, ite_eq_right hhi, ite_eq_right hlane]
    simp [interpolate]

/-- The folds of a level leave one lane: the sums of the lanes of a message in rows of a lane
for each point of the cube of the challenges, folded at each challenge, are the sums of the
folded message. -/
theorem foldl_foldLanes_laneSums (weights : List F128) (rows : ℕ) :
    ∀ (challenges : List F128) {message : List F128},
      message.length = rows * 2 ^ challenges.length →
      challenges.foldl (fun f α => Analysis.Setting.foldLanes α f)
          (laneSums weights rows (2 ^ challenges.length) message)
        = laneSums weights rows 1 (bindAll (· * ·) challenges message)
  | [], _, _ => rfl
  | α :: challenges, message, h => by
    have hlength : message.length = 2 * (rows * 2 ^ challenges.length) := by
      rw [h, List.length_cons, pow_succ]
      ring
    rw [List.foldl_cons, List.length_cons, pow_succ',
      foldLanes_laneSums α weights rows _ hlength,
      foldl_foldLanes_laneSums weights rows challenges (length_bindLow _ _ hlength)]
    rfl

/-- **A row of the commitment folds to the value of the folded message at the row's position.**
The sum of a row with the weights of a Boolean cube at the challenges of the folds, which the
verifier takes for the value of a queried row (`foldedQueries`), is the sum of the folded
message with the weights of the row's position, which the batch between the levels adds to the
weights (`joinWeights`). The message is in `2 ^ rowsLog` rows of a lane for each point of the
cube. -/
theorem dot_codeRow_eqTable (basis : NovelBasis) (rowsLog : ℕ) (challenges : List F128)
    {message : List F128} (h : message.length = 2 ^ rowsLog * 2 ^ challenges.length)
    (position : ℕ) :
    dot (· * ·) (codeRow (· * ·) basis rowsLog (2 ^ challenges.length) message position)
        (Bitz.eqTable (· * ·) challenges).toList
      = dot (· * ·) (basis.weights (· * ·) rowsLog (fieldOfNat position))
        (bindAll (· * ·) challenges message) := by
  have hfolded : (bindAll (· * ·) challenges message).length = 2 ^ rowsLog := by
    rw [length_bindAll challenges (log := rowsLog + challenges.length) (Nat.le_add_left _ _)
      (by rw [h, pow_add]), Nat.add_sub_cancel]
  rw [Analysis.dot_eqTable, getD_codeRow, foldl_foldLanes_laneSums _ _ challenges h, laneSums,
    ite_eq_left Nat.one_pos]
  simp only [Nat.mul_one, Nat.add_zero]
  rw [← hfolded, Analysis.Setting.map_getD_range, dot_comm]

/-! ## The final test -/

/-- **An honest prover's messages pass the final test.** Let the packed claim hold of a message:
the sum of the message with the extended weights is the target (`HoldsOf`), and the claim's
binding values are the message's evaluations at the binding points (`evaluationsAt`). Then every
exchange `f`, whatever it samples, passes `Folded.opens` with the messages of an honest prover
that holds the message (`Folded.honest`). The folds of the policy leave a message, the message
and the weights have `2 ^ packedLog` entries, and `f` has the policy's number of folds at each
level. The argument is in the module docstring, and stepped through in the body. -/
theorem Folded.opens_honest {p : Policy}
    (hfolds : p.first.lanesLog + p.second.lanesLog ≤ p.packedLog) {claim : PackedClaim}
    {extended bindingPoints message : List F128} (hextended : extended.length = 2 ^ p.packedLog)
    (hmessage : message.length = 2 ^ p.packedLog)
    (hholds : HoldsOf extended claim.target message)
    (hbinding : evaluationsAt p bindingPoints message = bindingClaims claim.bindingValues)
    {f : Folded} (hfirst : f.first.length = p.first.lanesLog)
    (hsecond : f.second.length = p.second.lanesLog) :
    (f.honest (· * ·) p extended bindingPoints message).opens (· * ·) p claim extended
      bindingPoints = true := by
  have hsecondLog : p.secondLog ≤ p.packedLog := Nat.sub_le _ _
  let basis := NovelBasis.new (· * ·) p.packedLog
  let pins := bindingPoints.map (interleavedWeights (· * ·) basis p.packedLog p.first.lanesLog)
  let batched := batchWeights (· * ·) extended f.batch pins
  let first := honestFolds (· * ·) basis p.packedLog (some (p.first.lanesLog - 1)) batched
    message f.first
  let afterFirst := foldsWeights (· * ·) basis p.packedLog (some (p.first.lanesLog - 1)) batched
    first
  let folded := bindAll (· * ·) (foldPoint f.first) message
  let rows := f.opening.rows.map fun opened =>
    { opened with
      row := codeRow (· * ·) basis p.secondLog (2 ^ p.first.lanesLog) message opened.position }
  let joined := joinWeights (· * ·) basis p.secondLog afterFirst f.join f.pinPoints
    (rows.map (·.position))
  let second := honestFolds (· * ·) basis p.secondLog none joined folded f.second
  -- The first batch: the target and the two binding evaluations.
  have hpinRows : ∀ row ∈ pins, row.length = extended.length := by
    intro row hrow
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hrow
    rw [hextended]
    exact length_interleavedWeights (by omega) (le_refl _) z
  have hbatch : f.batch.headD 0 * claim.target
        + dot (· * ·) f.batch.tail (bindingClaims claim.bindingValues)
      = dot (· * ·) batched message := by
    have hvalues : pins.map (dot (· * ·) · message) = evaluationsAt p bindingPoints message :=
      List.map_map
    rw [dot_batchWeights _ hpinRows, hvalues, hbinding,
      show dot (· * ·) extended message = claim.target from hholds]
  -- The folds of the first level.
  have hbatched : batched.length = 2 ^ p.packedLog := by
    rw [length_batchWeights _ _ hpinRows, hextended]
  obtain ⟨hfirstClaim, hafterFirst⟩ := foldl_claim_honestFolds (size := p.packedLog) f.first
    (interleaved := some (p.first.lanesLog - 1)) (weights := batched) (message := message)
    (by omega) (le_refl _)
    (by
      intro lanesLog hmem
      have heq : lanesLog = p.first.lanesLog - 1 := (Option.some.inj hmem).symm
      omega)
    hbatched hmessage
  have hafterLength : afterFirst.length = 2 ^ p.secondLog := by
    rw [hafterFirst, hfirst]
    rfl
  have hfoldedLength : folded.length = 2 ^ p.secondLog := by
    have hpoint : (foldPoint f.first).length = p.first.lanesLog := by
      rw [foldPoint, List.length_map, hfirst]
    rw [length_bindAll (foldPoint f.first) (by omega) hmessage, hpoint]
    rfl
  -- The batch between the levels: the evaluations that bind the folded message, and the rows.
  have hpinClaims : (f.pinPoints.map fun z =>
        dot (· * ·) folded (basis.weights (· * ·) p.secondLog z))
      = f.pinPoints.map fun z => dot (· * ·) (basis.weights (· * ·) p.secondLog z) folded :=
    List.map_congr_left fun z _ => dot_comm _ _
  have hqueries : foldedQueries (· * ·) first (rows.map (·.row))
      = (rows.map (·.position)).map fun position =>
        dot (· * ·) (basis.weights (· * ·) p.secondLog (fieldOfNat position)) folded := by
    have hpoint : (foldPoint f.first).length = p.first.lanesLog := by
      rw [foldPoint, List.length_map, hfirst]
    rw [foldedQueries, foldPoint_honestFolds]
    simp only [rows, List.map_map]
    refine List.map_congr_left fun opened _ => ?_
    have hrow := dot_codeRow_eqTable basis p.secondLog (foldPoint f.first) (message := message)
      (by
        rw [hpoint, hmessage, ← pow_add]
        congr 1
        show p.packedLog = p.packedLog - p.first.lanesLog + p.first.lanesLog
        omega) opened.position
    rw [hpoint] at hrow
    exact hrow
  have hjoin := joinClaim_eq_dot (basis := basis) (log := p.secondLog) (weights := afterFirst)
    (message := folded) (gamma := f.join) (pinPoints := f.pinPoints)
    (positions := rows.map (·.position))
    (fun z _ => by
      rw [hafterLength]
      exact NovelBasis.length_weights (· * ·) hsecondLog z)
    (fun position _ => by
      rw [hafterLength]
      exact NovelBasis.length_weights (· * ·) hsecondLog _)
  -- The folds of the second level.
  have hjoined : joined.length = 2 ^ p.secondLog :=
    Analysis.length_joinWeights hsecondLog hafterLength _ _ _
  obtain ⟨hsecondClaim, -⟩ := foldl_claim_honestFolds (size := p.packedLog) f.second
    (interleaved := none) (weights := joined) (message := folded)
    (by
      rw [hsecond]
      show p.second.lanesLog ≤ p.packedLog - p.first.lanesLog
      omega)
    hsecondLog (fun _ h => by cases h) hjoined hfoldedLength
  -- The final test, on the final message.
  rw [Folded.opens, beq_iff_eq]
  show dot (· * ·) (foldsWeights (· * ·) basis p.secondLog none joined second)
      (bindAll (· * ·) (foldPoint f.second) folded)
    = second.foldl (Fold.claim (· * ·))
      (joinClaim (· * ·)
        (first.foldl (Fold.claim (· * ·))
          (f.batch.headD 0 * claim.target
            + dot (· * ·) f.batch.tail (bindingClaims claim.bindingValues)))
        f.join (f.pinPoints.map fun z => dot (· * ·) folded (basis.weights (· * ·) p.secondLog z))
        (foldedQueries (· * ·) first (rows.map (·.row))))
  rw [hbatch, hfirstClaim, hpinClaims, hqueries, hjoin, hsecondClaim]

/-- An honest prover's messages pass the verifier's test, which is computed with
`F128.mulFast`, as the messages are here: `Folded.opens_honest`, with the same conditions. -/
theorem Folded.opensOf_honest {p : Policy}
    (hfolds : p.first.lanesLog + p.second.lanesLog ≤ p.packedLog) {claim : PackedClaim}
    {extended bindingPoints message : List F128} (hextended : extended.length = 2 ^ p.packedLog)
    (hmessage : message.length = 2 ^ p.packedLog)
    (hholds : HoldsOf extended claim.target message)
    (hbinding : evaluationsAt p bindingPoints message = bindingClaims claim.bindingValues)
    {f : Folded} (hfirst : f.first.length = p.first.lanesLog)
    (hsecond : f.second.length = p.second.lanesLog) :
    (f.honest F128.mulFast p extended bindingPoints message).opensOf p claim extended
      bindingPoints = true := by
  rw [Folded.opensOf_eq, F128.mulFast_eq_mul]
  exact Folded.opens_honest hfolds hextended hmessage hholds hbinding hfirst hsecond

/-- The rows that an honest prover opens are rows of the codeword of its message, in the
first level's code with the verifier's basis, which is the code of the soundness analysis
(`listOf`). The positions are positions of the codeword. -/
theorem Folded.opensWord_honest (p : Policy) (extended bindingPoints message : List F128)
    {f : Folded}
    (hpositions : ∀ opened ∈ f.opening.rows, opened.position < (Johnson.firstCode p).positions) :
    OpensWord
      (Johnson.codeword (NovelBasis.new (· * ·) p.packedLog) (Johnson.firstCode p) message)
      (f.honest (· * ·) p extended bindingPoints message).opening := by
  intro sent hsent
  obtain ⟨opened, hopened, rfl⟩ := List.mem_map.mp hsent
  exact ⟨hpositions opened hopened, rfl⟩

/-! ## The conditions can be met

The policy of a key, the binding values of a header, and the small case of
`PQZcash/Hinoki/Beep/Claim.lean`. -/

/-- The folds of a key's policy leave a message: a policy that is read from a frame has no
more folds, at its two levels together, than the logarithm of its committed message. -/
theorem Policy.lanesLog_add_le_of_ofFrame? {logWords dataWords : ℕ} {frame : Vector UInt8 6}
    {p : Policy} (h : Policy.ofFrame? logWords dataWords frame = some p) :
    p.first.lanesLog + p.second.lanesLog ≤ p.packedLog := by
  obtain ⟨-, hfirst, hsecond⟩ := Johnson.basis_of_ofFrame? h
  have hfirst' : p.first.lanesLog ≤ p.packedLog := hfirst
  have hsecond' : p.second.lanesLog ≤ p.packedLog - p.first.lanesLog := hsecond
  omega

/-- The binding values that two evaluations spell: the 16 bytes of each (`F128::to_bytes`),
one after the other, as a proof's header has them. -/
def bindingBytes (first second : F128) : Vector UInt8 32 :=
  Vector.ofFn fun i : Fin 32 => ([first, second].flatMap fieldBytes).getD i.val 0

/-- Any two field elements are the binding evaluations of a header: the verifier reads them
back from the bytes that spell them. So for a message and two binding points there are binding
values that are the message's evaluations. -/
theorem bindingClaims_bindingBytes (first second : F128) :
    bindingClaims (bindingBytes first second) = [first, second] := by
  have hlength : ∀ x : F128, (fieldBytes x).length = 16 := fun x => by
    rw [fieldBytes, length_toListLE]
  have hbytes : (bindingBytes first second).toList = fieldBytes first ++ fieldBytes second := by
    refine List.ext_getElem (by simp [hlength]) fun i h₁ h₂ => ?_
    simp [bindingBytes, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]
  rw [bindingClaims, hbytes, List.take_left' (hlength first), List.drop_left' (hlength first),
    fieldOfBytes_fieldBytes, fieldOfBytes_fieldBytes]

/-- The message of the small case (`caseHonest`): the 16 words `caseField seed`, …,
`caseField (seed + 15)`. -/
def caseMessage (seed : ℕ) : List F128 := (List.range 16).map fun k => caseField (seed + k)

/-- The messages of the small case are an honest prover's, for the message of the case:
`caseHonest` computes what `Folded.honest` does. -/
theorem caseHonest_folded (seed : ℕ) :
    (caseHonest seed).folded.honest F128.mulFast casePolicy (caseHonest seed).extended
        (caseHonest seed).bindingPoints (caseMessage seed)
      = (caseHonest seed).folded := rfl

/-- **The final test passes on the small case, for every message of the case.** `Claim.lean`
evaluates it for two. Here it is `Folded.opensOf_honest`: the case meets every condition of the
theorem. -/
theorem Case.opens_caseHonest (seed : ℕ) : (caseHonest seed).opens = true := by
  rw [Case.opens, ← caseHonest_folded]
  refine Folded.opensOf_honest (p := casePolicy) (by decide) rfl rfl ?_ ?_ rfl rfl
  · -- The target of the case is the sum of its message with its weights.
    show dot (· * ·) (caseHonest seed).extended (caseMessage seed)
      = dot F128.mulFast (caseHonest seed).extended (caseMessage seed)
    rw [F128.mulFast_eq_mul]
  · -- The binding values of the case spell the message's evaluations at the two points.
    show _ = bindingClaims (bindingBytes
      (dot F128.mulFast (caseMessage seed)
        (interleavedWeights F128.mulFast (NovelBasis.new F128.mulFast 4) 4 2 (caseField 3000)))
      (dot F128.mulFast (caseMessage seed)
        (interleavedWeights F128.mulFast (NovelBasis.new F128.mulFast 4) 4 2 (caseField 3001))))
    rw [bindingClaims_bindingBytes, F128.mulFast_eq_mul]
    exact congrArg₂ (fun x y => [x, y]) (dot_comm _ _) (dot_comm _ _)

end PQZcash.Hinoki.Beep

namespace PQZcash.Hinoki

open CompPoly PQZcash.Fields

/-! ## The opening of a key -/

/-- The folds of the policy of a key leave a message, which is the condition that
`Beep.Folded.opens_honest` puts on a policy. -/
theorem Key.lanesLog_add_le_of_policy? {key : Key} {p : Beep.Policy}
    (h : key.policy? = some p) : p.first.lanesLog + p.second.lanesLog ≤ p.packedLog := by
  unfold Key.policy? at h
  obtain ⟨layout, -, h⟩ := Option.bind_eq_some_iff.mp h
  exact Beep.Policy.lanesLog_add_le_of_ofFrame? h

/-- **For a key, an honest prover's messages pass the verifier's test.** With the policy of the
key and the weights that the opening extends to the committed message (`Beep.Mask.extend`), the
theorem takes no condition on the policy or on the weights: a message of the policy's length of
which the packed claim holds, and an exchange with the policy's numbers of folds. -/
theorem Key.opensOf_honest {key : Key} {p : Beep.Policy} (hpolicy : key.policy? = some p)
    {mul : F128 → F128 → F128} {blocks : ℕ → Block} {attempts : ℕ}
    {claim : RingSwitch.PackedClaim} {extended : Array F128}
    (hextend : Beep.Mask.extend mul p.maskLayout blocks attempts claim.weights = .ok extended)
    {bindingPoints message : List F128} (hmessage : message.length = 2 ^ p.packedLog)
    (hholds : Beep.HoldsOf extended.toList claim.target message)
    (hbinding : Beep.evaluationsAt p bindingPoints message
      = Beep.bindingClaims claim.bindingValues)
    {f : Beep.Folded} (hfirst : f.first.length = p.first.lanesLog)
    (hsecond : f.second.length = p.second.lanesLog) :
    (f.honest F128.mulFast p extended.toList bindingPoints message).opensOf p claim
      extended.toList bindingPoints = true :=
  Beep.Folded.opensOf_honest (Key.lanesLog_add_le_of_policy? hpolicy)
    (by rw [Array.length_toList, Beep.Mask.size_extend hextend]; rfl) hmessage hholds hbinding
    hfirst hsecond

end PQZcash.Hinoki
