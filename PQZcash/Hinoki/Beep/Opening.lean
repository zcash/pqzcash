module

public import PQZcash.Hinoki.Beep.Claim
public import PQZcash.Hinoki.Key
public import PQZcash.Hinoki.Step
meta import PQZcash.Hinoki.Beep.Claim

@[expose] public section

/-!
# The BEEP opening: what goes through its transcripts

The seventh and last stage of Hinoki's verifier opens the packed claim that the ring switch
leaves: the sum of the committed message with the claim's weights is the target. The prover
sends folds of the message, a second commitment to the message that the first level folds to,
the final message, and rows of the two commitments with their Merkle proofs. This file has what
goes through the stage's two transcripts: the messages that the verifier reads, in order, the
challenges that it samples, its proofs of work and its Merkle checks. What the verifier computes
with them is in three files: `PQZcash/Hinoki/Beep/Claim.lean` has the running claim and its
weights, `PQZcash/Hinoki/Beep/Mask.lean` the weights of the compact mask, and
`PQZcash/Hinoki/Beep/Basis.lean` the weights of a point of the code.
`PQZcash/Hinoki/Beep/Policy.lean` has the stage's parameters.

The specification is `writeups/PIOP.md` of halo2, "BEEP opening". Under "Transcript and
encoding" it gives:

* "BEEP has the fourth transcript, with the domain `Halo2 BEEP opening v1`. It absorbs the Merkle
  root, the opening frame, the number of occupied message words as 8 bytes, the mixer seed, the
  binding evaluations, and the context from the ring switch transcript. It then absorbs each
  weight of the packed claim, after the verifier extends the weights for the compact mask, and
  the target."
* "Work checks follow the rule of the BitZ reduction, always with 8-byte nonces. One precedes
  each fold challenge, each batching challenge, and each level's query positions." The check is
  `Transcript.checkWork`.
* "At a level with `b` positions outside the agreement threshold and list bound `L`, a fold
  challenge carries `⌈log₂ (b + 1 + 2L)⌉` bits and a batching challenge `⌈log₂ L⌉` bits. The
  batch that follows a level's queries uses the next level's list bound. The query positions
  carry the profile's grinding bits."
* "The verifier rejects a first fold challenge of zero."
* "Query positions are the low bits of sampled field elements. Sampling repeats until the level
  has its number of distinct positions, which are then used in increasing order."
* "For each level the proof gives the opened rows, the Merkle siblings, and one 32-byte salt per
  row. At the final level each row omits the first lane whose fold weight is nonzero, and the
  verifier reconstructs it from the final message."
* "The multiproof gives, from the leaves up and in increasing position order, each sibling that
  is not itself on a queried path. The verifier rejects any other number of siblings."
* "The verifier rejects a proof with bytes left over."

Under "Witness commitment" it gives the second transcript: "The two binding points come from a
separate transcript with the domain `Halo2 BEEP witness binding v1`. It absorbs the root, the
opening frame, the number of occupied message words as 8 bytes, and the mixer seed, then samples
two elements of `F_{2^128}`."

It does not give the order of the messages of a fold or of a level, or the number of points
that a fold samples. Those follow the Rust alone,
`halo2_proofs/src/plonk/hinoki/pcs/beep/mod.rs`:

| Here | The Rust |
| --- | --- |
| `Beep.pieces`, `Beep.fields`, `Beep.hashes` | `Transcript::fixed`, `fields`, `hashes` |
| `Beep.work`, `Beep.points`, `Beep.positions` | `Transcript::work`, `points`, `positions` |
| `Beep.finalRows` | `Transcript::final_rows` |
| `Beep.siblingCount` | `sibling_count` in `pcs/commitment.rs` |
| `Beep.fold`, `Beep.queries`, `Beep.exchange` | `prove_or_verify`, as the verifier runs it |
| `Beep.policyHeader`, `Beep.bindingPoints` | `bind_policy`, `binding_weights` |
| `Beep.runExchange` | `verify` |
| `Key.beepOpening` | `verify`, as `verify_opening` calls it in `pcs/mod.rs` |
| `Key.beepOfBytes`, `Key.verify` | `verify_inner` and `verify` in `proof/verifier.rs` |

## The order of the messages

After the header comes a proof of work, and a batch of three challenges joins the claim with the
two binding evaluations. A fold samples its points, reads two evaluations for each and then the
two coefficients of its polynomial, checks a proof of work, samples its challenge, checks a
second proof of work, and samples the challenges of its batch. After the folds of the first
level the verifier reads the root of the second commitment, samples the points that bind it, and
reads the prover's evaluations at them. The queries of a level are a proof of work, the
positions, the rows, the siblings and the salts, and then the Merkle check. The batch between
the levels is a proof of work and its challenges. After the folds of the second level the final
message is read and tested, and the queries of the second level follow, with the rows that the
verifier reconstructs. The Rust has a loop over the levels. A policy has two, the first of which
is not the last, so the exchange here is written out for the two.

## A refusal, and its reason

A step goes on or refuses, and a refusal is the state where it stopped
(`PQZcash/Hinoki/Step.lean`). The Rust returns no reason for a refusal. The state here keeps
one (`Reason`), because two refusals can leave the same transcript: an opening that is refused
at its final test and one that is refused at the proof of work after it have absorbed the same
bytes. The state also keeps what the opening had derived and decided when it stopped: the claim
of each level whose queries it got to, and each Merkle check that it made (`LevelClaim`,
`Check`). The Rust's tooling records the same two things at the same two places, so a refused
run is compared with a recorded one in all of them.

## The differences

* **Two bounds.** The Rust samples positions until a level has its number of distinct ones, and
  reads the mixer's stream until a scale is not zero. Here each takes a bound (`Bounds`), and an
  opening that meets one is refused, for the reason `Reason.bound`. The bounds only refuse: with
  larger ones the opening accepts whatever it accepted, and leaves the same
  (`runExchange_mono`, `Key.beepOpeningWithin_mono`). The chance that the samples of a level
  meet theirs is bounded (`Composition.Limits.positionsLimit_prob_le` in
  `PQZcash/Hinoki/Soundness/Composition/Limits/Positions.lean`). That no scale meets its bound
  is not proved, and not needed: the soundness theorems hold for every bound on a scale.
* **The mixer's stream.** The oracles have none for it, so the opening takes it as a function
  (`PQZcash/Hinoki/Beep/Mask.lean`). The stage for a key takes BLAKE3's (`blake3Mixer`).
* **The number of siblings.** The Rust refuses a multiproof with another number of siblings than
  its positions need. The Merkle check of `PQZcash/Hinoki/Merkle.lean` has no such test: a
  proof with too few or too many fails on the way up or at the top. The opening reads exactly
  the number that the positions need, and the climb then neither runs out of them nor leaves
  any (`climb_siblingCount`), so the missing test would refuse nothing.

Two tests of the Rust never refuse, and one of them is not made here. The Rust tests that the
extended weights are one for each word of the committed message, which they are
(`Mask.size_extend`). It refuses a final level without a lane whose fold weight is not zero. The
exchange has that refusal (`Reason.noLane`), and there always is such a lane
(`omittedLane_eqTable_isSome`).

## What is proved

An accepted exchange read what `Read` says (`of_exchange`, `of_runExchange`,
`Key.of_beepOpeningWithin`): the folds of its two levels, with a first challenge that is not
zero. It read as many rows as each level has queries, at positions that the Merkle check found
increasing and in range. Both Merkle checks accepted, the first against the root of the claim
and the second against the root that the transcript absorbed. The final message has its length
and opens the claim (`Folded.opens`), and each row of the second level folds to the final
message's value at its position (`Read.dot_row`). The stream was used up.

That is what the verifier checked, and not what it means. That a prover who passes holds a
message with the claimed sum is the analysis of BEEP, which
`PQZcash/Hinoki/Soundness/Beep/Analysis.lean` proves of this exchange. What the Merkle checks
of the opening commit a prover to is proved in
`PQZcash/Hinoki/Soundness/Beep/Committed.lean`.

## What it leaves

`Beep.Output` is the binding points with their transcript, what the verifier read and sampled
(`Messages`), and the exchange at its end. The stage is the verifier's last: the verifier
accepts a proof exactly if the opening is accepted (`Key.beepAccepts`). A refusal is the state
of the exchange where it stopped, with the binding points if the opening got to them.

## The verifier

The ring switch leaves the packed claim and the bytes of the opening stream that it did not
read, and the opening takes those two and nothing else of the stages before it. So
`Key.beepOfBytes` is the seven stages on the bytes of a proof, which the key decodes as
`from_bytes` does: the verifier through the ring switch (`Key.ringSwitchOfBytes`), and then
this stage. `Key.verify` is its decision.

The claim that the opening opens is the one that the ring switch computed, which is of the proof's
commitment and has a weight for each data word of the key's policy (`Key.packed_of_ringSwitchUsing`,
`Key.dataWords?_of_ringSwitchUsing`). That an accepted verifier, with any limit on the reads of a
scale, opened that claim is `Key.of_verifyWithin` (`PQZcash/Hinoki/Beep/Limits.lean`). What the
stages before the opening checked of the proof is in their own files, and the files of
`PQZcash/Hinoki/Soundness/Join/` put it together with this, stage by stage.

## What is checked

`PQZcash/Hinoki/Fixtures/KeyCheck.lean` runs the verifier for the Recovery key on every
recorded run, with BLAKE3 for the oracles, and compares what its opening leaves with the run
(`Capture.beepMatches` in `PQZcash/Hinoki/Capture/Beep.lean`): every byte of the two
transcripts, the claim of each level, each Merkle check, and where a refused run stopped. The
packed claim is the one that the ring switch computes, and nothing of it is read from the run.
The verifier accepts the accepted run and no other.
`§ Small cases` has the kernel check each step and each refusal against oracles that answer
with fixed bytes, and the exchange on a message of 8 words. `§ The whole opening` runs the
opening with its mask and its header on a message of `2 ^ 12` words.
-/

namespace PQZcash.Hinoki.Beep

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open RingSwitch (PackedClaim)

/-! ## The exchange -/

/-- What the opening has at a level when it gets to the level's queries (`LevelClaim`). -/
structure LevelClaim where
  /-- The root that the level's rows are opened against. -/
  root : Digest
  /-- The challenges of the level's folds. -/
  foldPoint : List F128
  /-- The running claim after the level's folds. -/
  claim : F128
  /-- The positions of the queried rows, in increasing order. -/
  positions : List ℕ
  deriving DecidableEq

/-- A Merkle check that the opening made: the rows that it opened against a root, and what the
check decided. -/
structure Check where
  /-- The root. -/
  root : Digest
  /-- The height of the tree: the base-two logarithm of the number of its leaves. -/
  height : ℕ
  /-- The opened rows, with their salts, and the siblings. -/
  opening : Merkle.Opening
  /-- Whether the check accepted. -/
  accepted : Bool

/-- Why an opening was refused. -/
inductive Reason
  /-- The weights of the claim do not extend to the committed message (`extend_weights`). -/
  | mask
  /-- A bound of this model was met: on the samples of a level's positions, or on the attempts
  of a scale of the mask. The Rust has no such bound, and goes on. -/
  | bound
  /-- The stream is too short for the next message. -/
  | short
  /-- A proof of work was refused. -/
  | work
  /-- The challenge of the first fold is zero. -/
  | zeroChallenge
  /-- The final message does not open the claim. -/
  | equation
  /-- No lane of the final level has a fold weight that is not zero. This never happens
  (`omittedLane_eqTable_isSome`). -/
  | noLane
  /-- A Merkle check was refused. -/
  | merkle
  /-- Bytes of the stream are left over. -/
  | leftover
  deriving DecidableEq

/-- The verifier's side of the opening (`Transcript` in `beep/mod.rs`): the opening's transcript
and what is left of the stream, with what the opening has derived and decided so far. -/
structure Exchange where
  /-- The transcript of the opening. -/
  transcript : Transcript
  /-- What is left of the stream. -/
  bytes : List UInt8
  /-- The levels whose queries the opening got to, in order. -/
  levels : List LevelClaim
  /-- The Merkle checks that the opening made, in order. -/
  checks : List Check
  /-- Why the opening was refused, if it was. -/
  reason : Option Reason

/-- A step of the opening. It goes on with a new state, or it refuses, and a refusal is the state
where it stopped (`PQZcash/Hinoki/Step.lean`). -/
abbrev Step := Hinoki.Step Exchange

/-- Refuse, for a reason: the state as it is, with the reason. -/
def refuseFor {α : Type} (reason : Reason) : Step α :=
  get >>= fun e => throw { e with reason := some reason }

/-- Cut a list into `count` pieces of `width` entries each (`chunks_exact`). -/
def cut {α : Type} (width : ℕ) : ℕ → List α → List (List α)
  | 0, _ => []
  | count + 1, list => list.take width :: cut width count (list.drop width)

/-- Cutting lists of one width, written one after another, gives them back. -/
theorem cut_flatten {α : Type} {width : ℕ} : ∀ (pieces : List (List α)),
    (∀ piece ∈ pieces, piece.length = width) → cut width pieces.length pieces.flatten = pieces
  | [], _ => rfl
  | piece :: pieces, h => by
    have hpiece := h piece List.mem_cons_self
    rw [List.length_cons, cut, List.flatten_cons, List.take_left' hpiece, List.drop_left' hpiece,
      cut_flatten pieces fun p hp => h p (List.mem_cons_of_mem _ hp)]

/-- The digest that 32 bytes are. -/
def digestOf (bytes : List UInt8) : Digest := Vector.ofFn fun i : Fin 32 => bytes.getD i.val 0

/-- **Read `count` messages of `width` bytes each** (`Transcript::fixed`, with the absorbing of
`fields` and of `hashes`). The stream has to hold all of them, and then the transcript absorbs
each as a message. A stream that is too short is refused with nothing read. -/
def pieces (width count : ℕ) : Step (List (List UInt8)) :=
  get >>= fun e =>
    match readBytes (count * width) e.bytes with
    | some (read, rest) =>
      set { e with bytes := rest, transcript := e.transcript.absorbAll (cut width count read) }
        >>= fun _ => Pure.pure (cut width count read)
    | none => refuseFor .short

/-- Read `count` field elements, 16 bytes each (`Transcript::fields`). -/
def fields (count : ℕ) : Step (List F128) :=
  pieces 16 count >>= fun read => Pure.pure (read.map Bitz.fieldOfBytes)

/-- Read `count` hashes, 32 bytes each (`Transcript::hashes`). -/
def hashes (count : ℕ) : Step (List Digest) :=
  pieces 32 count >>= fun read => Pure.pure (read.map digestOf)

/-- **A proof of work of `bits` bits** on the next 8 bytes of the stream, which are the nonce
(`Transcript::work`). The check is `Transcript.checkWork`. A refused proof of work leaves the
transcript as it was. -/
def work (bits : ℕ) : Step Unit :=
  get >>= fun e =>
    match readBytes 8 e.bytes with
    | some (nonce, rest) =>
      (e.transcript.checkWork bits (UInt64.ofNat (ofListLE nonce)) : Blake3Comp _) >>= fun
        | some checked => set { e with bytes := rest, transcript := checked }
        | none => throw { e with bytes := rest, reason := some .work }
    | none => refuseFor .short

/-- Sample `count` field elements, 16 bytes each (`Transcript::points`). -/
def points : ℕ → Step (List F128)
  | 0 => Pure.pure []
  | count + 1 =>
    get >>= fun e =>
      (e.transcript.sample 16 : Blake3Comp _) >>= fun (bytes, sampled) =>
        set { e with transcript := sampled } >>= fun _ =>
          points count >>= fun rest => Pure.pure (Bitz.fieldOfBytes bytes.toList :: rest)

/-! ## The queries -/

/-- Put a position among positions in increasing order, unless it is there already. -/
def insertPosition (position : ℕ) : List ℕ → List ℕ
  | [] => [position]
  | first :: rest =>
    if position < first then position :: first :: rest
    else if position = first then first :: rest
    else first :: insertPosition position rest

/-- **The positions of a level's queries** (`Transcript::positions`): `count` distinct positions
below `modulus`, in increasing order, within `attempts` samples. A sample is a field element,
and its position is its low bits: its integer modulo `modulus`, which is a power of two. The
Rust takes the low 64 bits and masks them with `modulus - 1`, which is the same for a power of
two of 64 bits at most. A position that was sampled before does not count. The Rust samples
until it has `count` of them. Here the opening is refused if it has fewer after `attempts`
samples. -/
def positions (modulus count : ℕ) (found : List ℕ) : ℕ → Step (List ℕ)
  | 0 => if count ≤ found.length then Pure.pure found else refuseFor .bound
  | attempts + 1 =>
    if count ≤ found.length then Pure.pure found
    else
      get >>= fun e =>
        (e.transcript.sample 16 : Blake3Comp _) >>= fun (bytes, sampled) =>
          set { e with transcript := sampled } >>= fun _ =>
            positions modulus count (insertPosition (ofListLE bytes.toList % modulus) found)
              attempts

/-- The number of siblings that one height of a Merkle check takes from the proof, for nodes at
`positions`: one for each node whose sibling is not the next node. -/
def unpaired : List ℕ → ℕ
  | [] => 0
  | [_] => 1
  | position :: next :: rest =>
    if position % 2 = 0 ∧ next = position + 1 then unpaired rest else 1 + unpaired (next :: rest)

/-- The positions of the parents of the nodes at `positions`. -/
def parentPositions : List ℕ → List ℕ
  | [] => []
  | [position] => [position / 2]
  | position :: next :: rest =>
    if position % 2 = 0 ∧ next = position + 1 then position / 2 :: parentPositions rest
    else position / 2 :: parentPositions (next :: rest)

/-- **The number of siblings of a Merkle multiproof** (`sibling_count`), for leaves at
`positions` in a tree of `2 ^ height` leaves. -/
def siblingCount : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | height + 1, positions => unpaired positions + siblingCount height (parentPositions positions)

/-- The opened rows of a Merkle check, from their positions, their field elements and their
salts. -/
def openedRows : List ℕ → List (List F128) → List Digest → List Merkle.OpenedRow
  | position :: positions, row :: rows, salt :: salts =>
    { position := position, row := row, salt := salt } :: openedRows positions rows salts
  | _, _, _ => []

/-- **The queries of a level**: a proof of work, the positions, the rows that `rows` reads for
them, the siblings of the multiproof, a salt for each row, and the Merkle check of the rows
against `root` (`commitment::verify`). The level is recorded when its positions are sampled, and
the check when it is made. A refused check refuses the opening. -/
def queries (attempts queryWork : ℕ) (security : Security) (root : Digest)
    (foldPoint : List F128) (claim : F128) (rows : List ℕ → Step (List (List F128))) :
    Step Merkle.Opening :=
  work queryWork >>= fun _ =>
    positions security.positions security.queries [] attempts >>= fun indices =>
      modify (fun e =>
        { e with levels := e.levels ++ [{ root := root, foldPoint := foldPoint, claim := claim,
                                          positions := indices }] }) >>= fun _ =>
        rows indices >>= fun opened =>
          hashes (siblingCount security.positions.log2 indices) >>= fun siblings =>
            hashes indices.length >>= fun salts =>
              let opening : Merkle.Opening :=
                { rows := openedRows indices opened salts, siblings := siblings }
              (opening.verify root security.positions.log2 : Blake3Comp Bool) >>= fun authentic =>
                modify (fun e =>
                  { e with checks := e.checks ++ [{ root := root,
                                                    height := security.positions.log2,
                                                    opening := opening,
                                                    accepted := authentic }] }) >>= fun _ =>
                  if authentic then Pure.pure opening else refuseFor .merkle

section Product

variable (mul : F128 → F128 → F128)

/-- **The rows of the final level** (`Transcript::final_rows`), with the lane that each leaves
out reconstructed. A row has a lane for each fold weight. The lane that is left out is the first
whose fold weight is not zero. The stream holds the other lanes of each row, and the left-out
lane is the one that makes the row fold to its value in `expected` (`reconstruct`). The
transcript absorbs the whole rows, each field element as a message. -/
def finalRows (foldBasis expected : List F128) : Step (List (List F128)) :=
  match omittedLane foldBasis with
  | none => refuseFor .noLane
  | some omitted =>
    get >>= fun e =>
      match readBytes (expected.length * (foldBasis.length - 1) * 16) e.bytes with
      | none => refuseFor .short
      | some (read, rest) =>
        let sent := cut (foldBasis.length - 1) expected.length
          ((cut 16 (expected.length * (foldBasis.length - 1)) read).map Bitz.fieldOfBytes)
        let rows := List.zipWith (reconstruct mul foldBasis omitted) expected sent
        set { e with bytes := rest
                     transcript := e.transcript.absorbAll (rows.flatten.map Bitz.fieldBytes) }
          >>= fun _ => Pure.pure rows

end Product

/-! ## The folds -/

/-- **A fold** (the body of the loop over the folds), with `samples` sampled points: the points,
two evaluations for each, the two coefficients of the fold's polynomial, a proof of work of
`foldWork` bits, the challenge, a proof of work of `batchWork` bits, and the challenges of the
batch. The very first fold of the opening is refused if its challenge is zero. -/
def fold (foldWork batchWork samples : ℕ) (first : Bool) : Step Fold :=
  points samples >>= fun deep =>
    fields (2 * samples) >>= fun evaluations =>
      fields 2 >>= fun polynomial =>
        work foldWork >>= fun _ =>
          points 1 >>= fun challenge =>
            if first ∧ challenge.headD 0 = 0 then refuseFor .zeroChallenge
            else
              work batchWork >>= fun _ =>
                points (samples + 1) >>= fun batch =>
                  Pure.pure
                    { points := deep, evaluations := evaluations
                      constant := polynomial.headD 0, leading := polynomial.getD 1 0
                      challenge := challenge.headD 0, batch := batch }

/-- The folds of a level, one after another, by their numbers of sampled points. Only the first
of them can be the very first of the opening. -/
def folds (foldWork batchWork : ℕ) : List ℕ → Bool → Step (List Fold)
  | [], _ => Pure.pure []
  | samples :: rest, first =>
    fold foldWork batchWork samples first >>= fun head =>
      folds foldWork batchWork rest false >>= fun tail => Pure.pure (head :: tail)

/-- The numbers of points that the folds of a level sample, from a message of `2 ^ log` words:
the fold to `2 ^ halfLog` words samples `Security.foldSamples halfLog`. -/
def foldSamples (security : Security) (log lanesLog : ℕ) : List ℕ :=
  (List.range lanesLog).map fun fold => security.foldSamples (log - 1 - fold)

/-! ## The opening -/

/-- What the opening reads and samples, in order: what comes before the final test, and the rows
of the second level's commitment that were queried, with their salts and siblings. -/
structure Messages where
  /-- What the opening reads and samples up to the final message. -/
  folded : Folded
  /-- The queried rows of the second level, each with the lane that it left out. -/
  opening : Merkle.Opening

section Product

variable (mul : F128 → F128 → F128)

/-- **What goes through the opening's transcript** (`prove_or_verify`, as the verifier runs it),
after its header: for a bound on the samples of a level's positions, a policy with the numbers of
its two levels, the claim, its weights extended to the committed message, and the two binding
points.

A proof of work and the first batch come first. Then the first level: its folds, the root of the
second level's commitment with the points that bind it and the prover's evaluations there, and
its queries. The batch between the levels follows, and the folds of the second level. Then the
final message is read, and the opening is refused if it does not open the claim
(`Folded.opens`). The queries of the second level come last, with the left-out lane of each row
reconstructed from the final message, and the stream has to be used up. -/
def exchange (attempts : ℕ) (p : Policy) (first second : Security) (claim : PackedClaim)
    (extended bindingPoints : List F128) : Step Messages :=
  let basis := NovelBasis.new mul p.packedLog
  work first.batchWork >>= fun _ =>
    points (bindingPoints.length + 1) >>= fun batch =>
      folds first.foldWork first.batchWork (foldSamples first p.packedLog p.first.lanesLog) true
        >>= fun firstFolds =>
        hashes 1 >>= fun roots =>
          points (second.bindingSamples p.secondLog) >>= fun pinPoints =>
            fields pinPoints.length >>= fun pinClaims =>
              queries attempts p.queryWork first claim.root (foldPoint firstFolds)
                (firstClaim mul claim.target claim.bindingValues batch firstFolds)
                (fun _ =>
                  fields (first.queries * 2 ^ p.first.lanesLog) >>= fun values =>
                    Pure.pure (cut (2 ^ p.first.lanesLog) first.queries values))
                >>= fun firstOpening =>
                work second.batchWork >>= fun _ =>
                  points (1 + pinClaims.length + firstOpening.rows.length) >>= fun join =>
                    folds second.foldWork second.batchWork
                      (foldSamples second p.secondLog p.second.lanesLog) false
                      >>= fun secondFolds =>
                      fields (2 ^ p.finalLog) >>= fun final =>
                        let folded : Folded :=
                          { batch := batch, first := firstFolds
                            root := roots.headD (Vector.replicate 32 0)
                            pinPoints := pinPoints, pinClaims := pinClaims
                            opening := firstOpening, join := join, second := secondFolds
                            final := final }
                        if !folded.opens mul p claim extended bindingPoints then
                          refuseFor .equation
                        else
                          queries attempts p.queryWork second folded.root
                            (foldPoint secondFolds)
                            (folded.secondClaim mul claim.target claim.bindingValues)
                            (fun indices =>
                              finalRows mul (Bitz.eqTable mul (foldPoint secondFolds)).toList
                                (indices.map fun position =>
                                  dot mul final
                                    (basis.weights mul p.finalLog (fieldOfNat position))))
                            >>= fun secondOpening =>
                            get >>= fun e =>
                              if e.bytes.isEmpty then
                                Pure.pure { folded := folded, opening := secondOpening }
                              else refuseFor .leftover

end Product

/-- **The messages that the transcript of the witness binding absorbs, and that the opening's
transcript absorbs first** (`bind_policy`): the root, the frame of the opening's parameters, the
number of data words in 8 bytes, and the mixer seed. -/
def policyHeader (p : Policy) (claim : PackedClaim) : List (List UInt8) :=
  [claim.root.toList, p.frame.toList, encodeU64 p.dataWords, claim.mixerSeed.toList]

/-- **The messages that the opening's transcript absorbs before its first proof of work**
(`prove_or_verify`): the header of the witness binding, the two binding evaluations as one
message, the context, each weight of the claim as extended to the committed message, and the
target. -/
def header (p : Policy) (claim : PackedClaim) (extended : List F128) : List (List UInt8) :=
  policyHeader p claim ++ [claim.bindingValues.toList, claim.context.toList]
    ++ extended.map Bitz.fieldBytes ++ [Bitz.fieldBytes claim.target]

/-- The points at which the proof's two evaluations bind the witness, with the transcript that
they were sampled from. -/
structure Binding where
  /-- The points. -/
  points : List F128
  /-- The transcript of the witness binding, after its samples. -/
  transcript : Transcript

/-- Sample `count` field elements from a transcript, 16 bytes each. -/
def samplePoints : ℕ → Transcript → Blake3Comp Binding
  | 0, transcript => Pure.pure { points := [], transcript := transcript }
  | count + 1, transcript =>
    transcript.sample 16 >>= fun (bytes, sampled) =>
      samplePoints count sampled >>= fun rest =>
        Pure.pure { rest with points := Bitz.fieldOfBytes bytes.toList :: rest.points }

/-- **The two binding points** (`binding_weights`): a transcript of its own absorbs the header of
the witness binding, and two field elements are sampled from it. -/
def bindingPoints (p : Policy) (claim : PackedClaim) : Blake3Comp Binding :=
  samplePoints 2 ((Transcript.new .witnessBinding).absorbAll (policyHeader p claim))

/-- The bounds that this model puts where the Rust has none. -/
structure Bounds where
  /-- The number of samples that the positions of a level's queries may take. -/
  samples : ℕ
  /-- The number of reads of 16 bytes that a scale of the mask may take. -/
  scales : ℕ
  deriving DecidableEq

/-- The verifier's bounds. A level of the Recovery key asks for at most 37 positions among
`2 ^ 16` or more, so 2,048 samples hold too few distinct ones with a chance far below
`2 ^ -128` for each query (`Composition.Limits.positionsLimit_prob_le`,
`Composition.Recovery.levelsError_le`). A scale is zero with the chance `2 ^ -128`, if the
stream is uniform. The stream is no oracle here, so no chance is stated for 4 reads that find
no scale. The soundness theorems hold for every bound on the reads of a scale, and a verifier
within larger limits is compared with the model at its own bound (`SamplingLimits.reading`). -/
def bounds : Bounds := { samples := 2048, scales := 4 }

/-- What an accepted opening leaves: the binding points with their transcript, what was read
and sampled, and the state of the exchange at its end. -/
structure Output where
  /-- The binding points, and the transcript of the witness binding. -/
  binding : Binding
  /-- What the opening read and sampled. -/
  messages : Messages
  /-- The exchange at its end: its transcript, the levels and the Merkle checks. -/
  exchange : Exchange

/-- A refused opening: the binding points with their transcript, if the opening got to them, and
the state of the exchange where it stopped. -/
structure Refusal where
  /-- The binding points and their transcript. They are `none` if the weights of the claim did
  not extend. -/
  binding : Option Binding
  /-- The exchange where it stopped, with the reason. -/
  exchange : Exchange

/-- The exchange before anything is read: a new transcript of the opening, the whole stream,
and no level, no Merkle check and no reason yet. -/
def start (bytes : List UInt8) : Exchange :=
  { transcript := Transcript.new .opening, bytes := bytes, levels := [], checks := []
    reason := none }

section Product

variable (mul : F128 → F128 → F128)

/-- **The opening of a packed claim on a stream** (`beep::verify`), for the mixer's stream, the
bounds, a policy with the numbers of its two levels, the claim, and the bytes of the proof's
opening stream that the stage before left. The weights of the claim are extended to the
committed message (`Mask.extend`), and the opening is refused if they do not extend. The
opening's transcript absorbs its header, the binding points are sampled from the transcript of
the witness binding, and the exchange runs on the stream. -/
def runExchange (mixer : Digest → ℕ → Block) (bounds : Bounds) (p : Policy)
    (first second : Security) (claim : PackedClaim) (bytes : List UInt8) :
    Blake3Comp (Except Refusal Output) :=
  match Mask.extend mul p.maskLayout (mixer claim.mixerSeed) bounds.scales claim.weights with
  | .error .refused =>
    Pure.pure (.error { binding := none, exchange := { start bytes with reason := some .mask } })
  | .error .bound =>
    Pure.pure (.error { binding := none, exchange := { start bytes with reason := some .bound } })
  | .ok extended =>
    bindingPoints p claim >>= fun binding =>
      ((exchange mul bounds.samples p first second claim extended.toList binding.points).run
          { start bytes with
            transcript := (Transcript.new .opening).absorbAll (header p claim extended.toList) }
        ).run >>= fun result =>
        Pure.pure (match result with
          | .ok (messages, last) =>
            .ok { binding := binding, messages := messages, exchange := last }
          | .error stopped => .error { binding := some binding, exchange := stopped })

end Product

/-! ## More samples for the positions

The bound on the samples of a level's positions only refuses. With a larger bound, whatever was
accepted is accepted, with the same messages and the same state. -/

/-- A refusal for a reason is the state as it is, with the reason. -/
theorem result_refuseFor {α : Type} (reason : Reason) (O : blake3.Tables) (e : Exchange) :
    (refuseFor reason : Step α).result O e = .error { e with reason := some reason } := rfl

/-- A refusal for a reason accepts nothing, so every step extends it. -/
theorem extends_refuseFor {α : Type} (reason : Reason) (a : Step α) :
    Step.Extends (refuseFor reason) a := by
  intro O s r h
  rw [result_refuseFor] at h
  exact absurd h (by simp)

/-- The positions within more samples extend the positions within fewer. -/
theorem positions_mono {few many : ℕ} (h : few ≤ many) (modulus count : ℕ) (found : List ℕ) :
    Step.Extends (positions modulus count found few) (positions modulus count found many) := by
  induction few generalizing many found with
  | zero =>
    cases many with
    | zero => exact Step.Extends.refl _
    | succ many =>
      rw [positions, positions]
      exact Step.Extends.ite (Step.Extends.refl _) (extends_refuseFor _ _)
  | succ few ih =>
    obtain ⟨many, rfl⟩ : ∃ m, many = m + 1 := ⟨many - 1, by omega⟩
    rw [positions, positions]
    refine Step.Extends.ite (Step.Extends.refl _) ?_
    refine Step.Extends.bind (Step.Extends.refl _) fun e => ?_
    refine Step.Extends.bind (Step.Extends.refl _) fun sampled => ?_
    obtain ⟨bytes, sampled⟩ := sampled
    dsimp only
    exact Step.Extends.bind (Step.Extends.refl _) fun _ => ih (by omega) _

/-- The queries of a level within more samples for its positions extend the queries within
fewer. -/
theorem queries_mono {few many : ℕ} (h : few ≤ many) (queryWork : ℕ) (security : Security)
    (root : Digest) (foldPoint : List F128) (claim : F128)
    (rows : List ℕ → Step (List (List F128))) :
    Step.Extends (queries few queryWork security root foldPoint claim rows)
      (queries many queryWork security root foldPoint claim rows) := by
  unfold queries
  refine Step.Extends.bind (Step.Extends.refl _) fun _ => ?_
  exact Step.Extends.bind (positions_mono h _ _ _) fun _ => Step.Extends.refl _

/-- **A larger bound on the samples changes nothing that is accepted.** The exchange within more
samples for a level's positions accepts whatever the exchange within fewer accepts, and leaves
the same messages and the same state. -/
theorem exchange_mono (mul : F128 → F128 → F128) {few many : ℕ} (h : few ≤ many) (p : Policy)
    (first second : Security) (claim : PackedClaim) (extended bindingPoints : List F128) :
    Step.Extends (exchange mul few p first second claim extended bindingPoints)
      (exchange mul many p first second claim extended bindingPoints) := by
  unfold exchange
  dsimp only
  refine Step.Extends.bind (Step.Extends.refl _) fun _ => ?_
  refine Step.Extends.bind (Step.Extends.refl _) fun batch => ?_
  refine Step.Extends.bind (Step.Extends.refl _) fun firstFolds => ?_
  refine Step.Extends.bind (Step.Extends.refl _) fun roots => ?_
  refine Step.Extends.bind (Step.Extends.refl _) fun pinPoints => ?_
  refine Step.Extends.bind (Step.Extends.refl _) fun pinClaims => ?_
  refine Step.Extends.bind (queries_mono h _ _ _ _ _ _) fun firstOpening => ?_
  refine Step.Extends.bind (Step.Extends.refl _) fun _ => ?_
  refine Step.Extends.bind (Step.Extends.refl _) fun join => ?_
  refine Step.Extends.bind (Step.Extends.refl _) fun secondFolds => ?_
  refine Step.Extends.bind (Step.Extends.refl _) fun final => ?_
  refine Step.Extends.ite (Step.Extends.refl _) ?_
  exact Step.Extends.bind (queries_mono h _ _ _ _ _ _) fun _ => Step.Extends.refl _

/-! ## The opening on a stream, against fixed oracles -/

/-- What `runExchange` computes, against fixed oracles. If the weights of the claim do not
extend, it is a refusal at the start, for the mask or for the bound on a scale. If they do, it
is the exchange from the transcript that has absorbed the header, with the binding points that
the transcript of the witness binding gives. -/
theorem runTables_runExchange (O : blake3.Tables) (mul : F128 → F128 → F128)
    (mixer : Digest → ℕ → Block) (bounds : Bounds) (p : Policy) (first second : Security)
    (claim : PackedClaim) (bytes : List UInt8) :
    (runExchange mul mixer bounds p first second claim bytes).runTables O
      = match Mask.extend mul p.maskLayout (mixer claim.mixerSeed) bounds.scales
          claim.weights with
        | .error .refused =>
          .error { binding := none, exchange := { start bytes with reason := some .mask } }
        | .error .bound =>
          .error { binding := none, exchange := { start bytes with reason := some .bound } }
        | .ok extended =>
          match (exchange mul bounds.samples p first second claim extended.toList
              ((bindingPoints p claim).runTables O).points).result O
              { start bytes with
                transcript :=
                  (Transcript.new .opening).absorbAll (header p claim extended.toList) } with
          | .ok (messages, last) =>
            .ok { binding := (bindingPoints p claim).runTables O, messages := messages
                  exchange := last }
          | .error stopped =>
            .error { binding := some ((bindingPoints p claim).runTables O)
                     exchange := stopped } := by
  unfold runExchange
  cases hextend : Mask.extend mul p.maskLayout (mixer claim.mixerSeed) bounds.scales
      claim.weights with
  | error failure => cases failure <;> rfl
  | ok extended =>
    dsimp only
    rw [runTables_bind, runTables_bind, runTables_pure]
    rfl

/-- **With larger bounds, the opening accepts whatever it accepted with smaller ones, and leaves
the same.** So does a verifier with no bound at all, which is the Rust's, wherever it ends. -/
theorem runExchange_mono {O : blake3.Tables} {mul : F128 → F128 → F128}
    {mixer : Digest → ℕ → Block} {few many : Bounds} (hsamples : few.samples ≤ many.samples)
    (hscales : few.scales ≤ many.scales) {p : Policy} {first second : Security}
    {claim : PackedClaim} {bytes : List UInt8} {output : Output}
    (h : (runExchange mul mixer few p first second claim bytes).runTables O = .ok output) :
    (runExchange mul mixer many p first second claim bytes).runTables O = .ok output := by
  rw [runTables_runExchange] at h ⊢
  cases hextend : Mask.extend mul p.maskLayout (mixer claim.mixerSeed) few.scales
      claim.weights with
  | error failure =>
    rw [hextend] at h
    cases failure <;> exact absurd h (by simp)
  | ok extended =>
    rw [hextend] at h
    rw [Mask.extend_mono hscales hextend]
    dsimp only at h ⊢
    split at h
    · rename_i messages last hresult
      rw [exchange_mono mul hsamples p first second claim _ _ O _ _ hresult]
      exact h
    · exact absurd h (by simp)

/-! ## What an accepted exchange read -/

/-- A computation of the oracles alone, taken as a step, leaves the state as it is. -/
theorem result_lift {α : Type} (x : Blake3Comp α) (O : blake3.Tables) (e : Exchange) :
    Step.result (liftM x : Step α) O e = .ok (x.runTables O, e) := by
  induction x with
  | pure a => rfl
  | query i t k ih => exact ih (O i t)

/-- A list is cut into as many pieces as were asked for. -/
theorem length_cut {α : Type} (width count : ℕ) (list : List α) :
    (cut width count list).length = count := by
  induction count generalizing list with
  | zero => rfl
  | succ count ih => rw [cut, List.length_cons, ih]

/-- The pieces of a list that is long enough for them have the width that was asked for. -/
theorem length_of_mem_cut {α : Type} {width count : ℕ} {list : List α}
    (h : count * width ≤ list.length) : ∀ piece ∈ cut width count list, piece.length = width := by
  induction count generalizing list with
  | zero => intro piece hpiece; cases hpiece
  | succ count ih =>
    intro piece hpiece
    rw [cut] at hpiece
    have hwidth : width ≤ list.length := by
      have : width ≤ (count + 1) * width := Nat.le_mul_of_pos_left width (by omega)
      omega
    rcases List.mem_cons.mp hpiece with rfl | hpiece
    · exact List.length_take_of_le hwidth
    · refine ih ?_ piece hpiece
      rw [List.length_drop]
      have : (count + 1) * width = count * width + width := by ring
      omega

/-- Messages that were read one after another are as many as were asked for, and each has the
width that was asked for. -/
theorem of_pieces {O : blake3.Tables} {width count : ℕ} {e last : Exchange}
    {read : List (List UInt8)} (h : (pieces width count).result O e = .ok (read, last)) :
    read.length = count ∧ ∀ piece ∈ read, piece.length = width := by
  unfold pieces at h
  obtain ⟨current, state, -, h⟩ := Step.of_result_bind h
  cases hread : readBytes (count * width) current.bytes with
  | none =>
    rw [hread, result_refuseFor] at h
    exact absurd h (by simp)
  | some pair =>
    obtain ⟨bytes, rest⟩ := pair
    rw [hread] at h
    obtain ⟨done, state, -, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    have hlength := (eq_append_of_readBytes hread).2
    exact ⟨length_cut _ _ _, length_of_mem_cut (by rw [hlength])⟩

/-- Field elements that were read are as many as were asked for. -/
theorem of_fields {O : blake3.Tables} {count : ℕ} {e last : Exchange} {values : List F128}
    (h : (fields count).result O e = .ok (values, last)) : values.length = count := by
  unfold fields at h
  obtain ⟨read, state, hread, h⟩ := Step.of_result_bind h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.1, List.length_map]
  exact (of_pieces hread).1

/-- Hashes that were read are as many as were asked for. -/
theorem of_hashes {O : blake3.Tables} {count : ℕ} {e last : Exchange} {digests : List Digest}
    (h : (hashes count).result O e = .ok (digests, last)) : digests.length = count := by
  unfold hashes at h
  obtain ⟨read, state, hread, h⟩ := Step.of_result_bind h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.1, List.length_map]
  exact (of_pieces hread).1

/-! ## Positions in increasing order -/

/-- The positions after one is put among them are that one and the others. -/
theorem mem_insertPosition {position x : ℕ} {found : List ℕ} :
    x ∈ insertPosition position found ↔ x = position ∨ x ∈ found := by
  induction found with
  | nil => simp [insertPosition]
  | cons first rest ih =>
    rw [insertPosition]
    split
    · simp
    · split
      · next h =>
        subst h
        simp
      · rw [List.mem_cons, ih, List.mem_cons]
        tauto

/-- A position that is among positions in increasing order is not put among them again. -/
theorem insertPosition_of_mem {position : ℕ} {found : List ℕ}
    (hsorted : found.Pairwise (· < ·)) (hmem : position ∈ found) :
    insertPosition position found = found := by
  induction found with
  | nil => cases hmem
  | cons first rest ih =>
    obtain ⟨hfirst, hrest⟩ := List.pairwise_cons.mp hsorted
    rw [insertPosition]
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simp
    · have hlt := hfirst position hmem
      have hnot : ¬position < first := by omega
      have hne : position ≠ first := by omega
      simp only [hnot, hne, ↓reduceIte, ih hrest hmem]

/-- A new position adds one to the positions. -/
theorem length_insertPosition_of_notMem {position : ℕ} {found : List ℕ}
    (h : position ∉ found) : (insertPosition position found).length = found.length + 1 := by
  induction found with
  | nil => rfl
  | cons first rest ih =>
    have hne : position ≠ first := fun heq => h (heq ▸ List.mem_cons_self)
    rw [insertPosition]
    by_cases hlt : position < first
    · simp only [hlt, ↓reduceIte, List.length_cons]
    · simp only [hlt, hne, ↓reduceIte, List.length_cons,
        ih fun hmem => h (List.mem_cons_of_mem _ hmem)]

/-- Positions in increasing order stay in increasing order when one is put among them. -/
theorem pairwise_insertPosition {position : ℕ} {found : List ℕ}
    (hsorted : found.Pairwise (· < ·)) : (insertPosition position found).Pairwise (· < ·) := by
  induction found with
  | nil => simp [insertPosition]
  | cons first rest ih =>
    obtain ⟨hfirst, hrest⟩ := List.pairwise_cons.mp hsorted
    rw [insertPosition]
    split
    · next hlt =>
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hsorted⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hlt
      · exact hlt.trans (hfirst x hx)
    · split
      · exact hsorted
      · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih hrest⟩
        rcases mem_insertPosition.mp hx with rfl | hx
        · omega
        · exact hfirst x hx

/-- Positions below `n` stay below `n` when one below `n` is put among them. -/
theorem lt_of_mem_insertPosition {position n : ℕ} {found : List ℕ} (hposition : position < n)
    (hbelow : ∀ x ∈ found, x < n) : ∀ x ∈ insertPosition position found, x < n := by
  intro x hx
  rcases mem_insertPosition.mp hx with rfl | hx
  · exact hposition
  · exact hbelow x hx

/-- Positions below `n` in increasing order are `n` at most. -/
theorem length_le_of_pairwise {found : List ℕ} {n : ℕ} (hsorted : found.Pairwise (· < ·))
    (hlt : ∀ x ∈ found, x < n) : found.length ≤ n := by
  have hnodup : found.Nodup := hsorted.imp fun h => Nat.ne_of_lt h
  rw [← List.toFinset_card_of_nodup hnodup]
  calc found.toFinset.card ≤ (Finset.range n).card :=
        Finset.card_le_card fun x hx => Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
    _ = n := Finset.card_range n

/-- Positions below `n` in increasing order that leave one out are fewer than `n`. -/
theorem length_lt_of_pairwise {found : List ℕ} {n position : ℕ}
    (hsorted : found.Pairwise (· < ·)) (hlt : ∀ x ∈ found, x < n) (hposition : position < n)
    (hnew : position ∉ found) : found.length < n := by
  have h := length_le_of_pairwise (pairwise_insertPosition (position := position) hsorted)
    (lt_of_mem_insertPosition hposition hlt)
  rw [length_insertPosition_of_notMem hnew] at h
  exact h

/-- A position that is put among others adds one of them at most. -/
theorem length_insertPosition_le (position : ℕ) (found : List ℕ) :
    (insertPosition position found).length ≤ found.length + 1 := by
  induction found with
  | nil => simp [insertPosition]
  | cons first rest ih =>
    rw [insertPosition]
    split
    · simp
    · split
      · simp
      · simp only [List.length_cons]
        omega

/-- The positions of a level's queries are as many as the level has queries, if no more were
found before. -/
theorem of_positions {O : blake3.Tables} {modulus count attempts : ℕ} {found out : List ℕ}
    {e last : Exchange}
    (h : (positions modulus count found attempts).result O e = .ok (out, last))
    (hfound : found.length ≤ count) : out.length = count := by
  induction attempts generalizing found e with
  | zero =>
    rw [positions] at h
    split at h
    · rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      omega
    · rw [result_refuseFor] at h
      exact absurd h (by simp)
  | succ attempts ih =>
    rw [positions] at h
    split at h
    · rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      omega
    · rename_i hmore
      obtain ⟨current, state, -, h⟩ := Step.of_result_bind h
      obtain ⟨⟨bytes, sampled⟩, state, -, h⟩ := Step.of_result_bind h
      dsimp only at h
      obtain ⟨done, state, -, h⟩ := Step.of_result_bind h
      refine ih h ?_
      have := length_insertPosition_le (ofListLE bytes.toList % modulus) found
      omega

/-- The challenge of a fold that was read as the very first of the opening is not zero. -/
theorem of_fold {O : blake3.Tables} {foldWork batchWork samples : ℕ} {first : Bool}
    {e last : Exchange} {read : Fold}
    (h : (fold foldWork batchWork samples first).result O e = .ok (read, last))
    (hfirst : first = true) : read.challenge ≠ 0 := by
  unfold fold at h
  obtain ⟨deep, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨evaluations, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨polynomial, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨worked, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨challenge, state, -, h⟩ := Step.of_result_bind h
  split at h
  · rw [result_refuseFor] at h
    exact absurd h (by simp)
  · rename_i hnot
    obtain ⟨worked, state, -, h⟩ := Step.of_result_bind h
    obtain ⟨batch, state, -, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact fun hzero => hnot ⟨hfirst, hzero⟩

/-- The folds of a level that were read are as many as their numbers of sampled points, and if
the first of them is the very first of the opening, its challenge is not zero. -/
theorem of_folds {O : blake3.Tables} {foldWork batchWork : ℕ} {samples : List ℕ} {first : Bool}
    {e last : Exchange} {read : List Fold}
    (h : (folds foldWork batchWork samples first).result O e = .ok (read, last)) :
    read.length = samples.length
      ∧ (first = true → ∀ head, read.head? = some head → head.challenge ≠ 0) := by
  induction samples generalizing first e read last with
  | nil =>
    rw [folds, Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact ⟨rfl, fun _ head hhead => by simp at hhead⟩
  | cons count samples ih =>
    rw [folds] at h
    obtain ⟨head, state, hhead, h⟩ := Step.of_result_bind h
    obtain ⟨tail, state, htail, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    refine ⟨by rw [List.length_cons, List.length_cons, (ih htail).1], fun hfirst found hfound => ?_⟩
    rw [List.head?_cons, Option.some.injEq] at hfound
    rw [← hfound]
    exact of_fold hhead hfirst

/-- An opened row is at one of the positions, and has one of the rows. -/
theorem of_mem_openedRows {positions : List ℕ} {rows : List (List F128)} {salts : List Digest}
    {opened : Merkle.OpenedRow} (h : opened ∈ openedRows positions rows salts) :
    opened.position ∈ positions ∧ opened.row ∈ rows := by
  induction positions generalizing rows salts with
  | nil => simp [openedRows] at h
  | cons position positions ih =>
    cases rows with
    | nil => simp [openedRows] at h
    | cons row rows =>
      cases salts with
      | nil => simp [openedRows] at h
      | cons salt salts =>
        rw [openedRows] at h
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨List.mem_cons_self, List.mem_cons_self⟩
        · exact ⟨List.mem_cons_of_mem _ (ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

/-- There is an opened row for each position, if there are as many rows and as many salts. -/
theorem length_openedRows {positions : List ℕ} {rows : List (List F128)} {salts : List Digest}
    (hrows : rows.length = positions.length) (hsalts : salts.length = positions.length) :
    (openedRows positions rows salts).length = positions.length := by
  induction positions generalizing rows salts with
  | nil => rfl
  | cons position positions ih =>
    cases rows with
    | nil => simp at hrows
    | cons row rows =>
      cases salts with
      | nil => simp at hsalts
      | cons salt salts =>
        rw [openedRows, List.length_cons, List.length_cons,
          ih (by simpa using hrows) (by simpa using hsalts)]

/-- **The queries of a level that were accepted**: the Merkle check of the opened rows against
the root accepted, and the rows are at as many positions as the level has queries, with what
`rows` read for those positions and a salt for each. -/
theorem of_queries {O : blake3.Tables} {attempts queryWork : ℕ} {security : Security}
    {root : Digest} {foldPoint : List F128} {claim : F128}
    {rows : List ℕ → Step (List (List F128))} {e last : Exchange} {opening : Merkle.Opening}
    (h : (queries attempts queryWork security root foldPoint claim rows).result O e
      = .ok (opening, last)) :
    (opening.verify root security.positions.log2).runTables O = true
      ∧ ∃ indices opened salts before after,
        (rows indices).result O before = .ok (opened, after)
          ∧ opening.rows = openedRows indices opened salts
          ∧ indices.length = security.queries ∧ salts.length = indices.length := by
  unfold queries at h
  obtain ⟨worked, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨indices, state, hindices, h⟩ := Step.of_result_bind h
  obtain ⟨recorded, before, -, h⟩ := Step.of_result_bind h
  obtain ⟨opened, after, hopened, h⟩ := Step.of_result_bind h
  obtain ⟨siblings, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨salts, state, hsalts, h⟩ := Step.of_result_bind h
  dsimp only at h
  obtain ⟨authentic, state', hverify, h⟩ := Step.of_result_bind h
  rw [result_lift, Except.ok.injEq, Prod.mk.injEq] at hverify
  obtain ⟨checked, state'', -, h⟩ := Step.of_result_bind h
  split at h
  · rename_i hauthentic
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    refine ⟨by rw [hverify.1]; exact hauthentic, indices, opened, salts, before, after, hopened,
      rfl, of_positions hindices (Nat.zero_le _), of_hashes hsalts⟩
  · rw [result_refuseFor] at h
    exact absurd h (by simp)

/-- **The rows of the final level that were read**: there is a lane that the rows leave out, the
stream held the other lanes of a row for each expected value, and each row is those lanes with
the left-out one reconstructed for its expected value. -/
theorem of_finalRows {O : blake3.Tables} {mul : F128 → F128 → F128}
    {foldBasis expected : List F128} {e last : Exchange} {rows : List (List F128)}
    (h : (finalRows mul foldBasis expected).result O e = .ok (rows, last)) :
    ∃ omitted sent, omittedLane foldBasis = some omitted ∧ sent.length = expected.length
      ∧ (∀ others ∈ sent, others.length = foldBasis.length - 1)
      ∧ rows = List.zipWith (reconstruct mul foldBasis omitted) expected sent := by
  unfold finalRows at h
  cases homitted : omittedLane foldBasis with
  | none =>
    rw [homitted, result_refuseFor] at h
    exact absurd h (by simp)
  | some omitted =>
    rw [homitted] at h
    obtain ⟨current, state, -, h⟩ := Step.of_result_bind h
    cases hread : readBytes (expected.length * (foldBasis.length - 1) * 16) current.bytes with
    | none =>
      rw [hread, result_refuseFor] at h
      exact absurd h (by simp)
    | some pair =>
      obtain ⟨bytes, rest⟩ := pair
      rw [hread] at h
      obtain ⟨done, state, -, h⟩ := Step.of_result_bind h
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      refine ⟨omitted, _, rfl, length_cut _ _ _, length_of_mem_cut ?_, h.1.symm⟩
      rw [List.length_map, length_cut]

/-- An opened row of the final level is, at its position, a row that was reconstructed for the
value that its position expects. -/
theorem of_mem_openedRows_zipWith {indices : List ℕ} {expected : ℕ → F128}
    {rebuild : F128 → List F128 → List F128} {sent : List (List F128)} {salts : List Digest}
    {opened : Merkle.OpenedRow}
    (h : opened ∈ openedRows indices (List.zipWith rebuild (indices.map expected) sent) salts) :
    ∃ others ∈ sent, opened.row = rebuild (expected opened.position) others := by
  induction indices generalizing sent salts with
  | nil => simp [openedRows] at h
  | cons index indices ih =>
    cases sent with
    | nil => simp [openedRows] at h
    | cons others sent =>
      cases salts with
      | nil => simp [openedRows] at h
      | cons salt salts =>
        rw [List.map_cons, List.zipWith_cons_cons, openedRows] at h
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨others, List.mem_cons_self, rfl⟩
        · obtain ⟨found, hfound, hrow⟩ := ih h
          exact ⟨found, List.mem_cons_of_mem _ hfound, hrow⟩

/-- **What an accepted exchange read**, against the oracles `O`, for a policy with the numbers
of its two levels, the claim, its extended weights and the binding points. -/
structure Read (mul : F128 → F128 → F128) (O : blake3.Tables) (p : Policy)
    (first second : Security) (claim : PackedClaim) (extended bindingPoints : List F128)
    (m : Messages) : Prop where
  /-- The first level has a fold for each bit of a lane's index. -/
  first_length : m.folded.first.length = p.first.lanesLog
  /-- So has the second level. -/
  second_length : m.folded.second.length = p.second.lanesLog
  /-- The challenge of the very first fold is not zero. -/
  challenge_ne_zero : ∀ head, m.folded.first.head? = some head → head.challenge ≠ 0
  /-- The final message has `2 ^ finalLog` words. -/
  final_length : m.folded.final.length = 2 ^ p.finalLog
  /-- The final message opens the claim. -/
  opens : m.folded.opens mul p claim extended bindingPoints = true
  /-- The first level opened as many rows as it has queries. -/
  first_queries : m.folded.opening.rows.length = first.queries
  /-- A row of the first level has a field element for each lane. -/
  first_width : ∀ row ∈ m.folded.opening.rows, row.row.length = 2 ^ p.first.lanesLog
  /-- The Merkle check of the first level's rows accepted, against the root of the claim. -/
  first_authentic :
    (m.folded.opening.verify claim.root first.positions.log2).runTables O = true
  /-- The second level opened as many rows as it has queries. -/
  second_queries : m.opening.rows.length = second.queries
  /-- The Merkle check of the second level's rows accepted, against the root that the opening
  read. -/
  second_authentic : (m.opening.verify m.folded.root second.positions.log2).runTables O = true
  /-- A row of the second level is the lanes that the prover sent, with the lane that the rows
  leave out reconstructed for the value of the final message at the row's position. -/
  second_rows :
    ∃ omitted, omittedLane (Bitz.eqTable mul (foldPoint m.folded.second)).toList = some omitted
      ∧ ∀ row ∈ m.opening.rows, ∃ others : List F128,
        others.length = (Bitz.eqTable mul (foldPoint m.folded.second)).toList.length - 1
          ∧ row.row = reconstruct mul (Bitz.eqTable mul (foldPoint m.folded.second)).toList
            omitted
            (dot mul m.folded.final
              ((NovelBasis.new mul p.packedLog).weights mul p.finalLog
                (fieldOfNat row.position)))
            others

/-- The folds of a level sample points for as many folds as the level has. -/
theorem length_foldSamples (security : Security) (log lanesLog : ℕ) :
    (foldSamples security log lanesLog).length = lanesLog := by
  simp [foldSamples]

/-- **What an accepted exchange read.** Each level has its folds, and the very first challenge is
not zero. Each level opened as many rows as it has queries, and the Merkle check of the rows
accepted: the first level's against the root of the claim, and the second level's against the
root that the opening read. The final message has its length and opens the claim, and each row
of the second level was reconstructed from it. The stream was used up. -/
theorem of_exchange {O : blake3.Tables} {mul : F128 → F128 → F128} {attempts : ℕ} {p : Policy}
    {first second : Security} {claim : PackedClaim} {extended bindingPoints : List F128}
    {e last : Exchange} {m : Messages}
    (h : (exchange mul attempts p first second claim extended bindingPoints).result O e
      = .ok (m, last)) :
    Read mul O p first second claim extended bindingPoints m ∧ last.bytes = [] := by
  unfold exchange at h
  dsimp only at h
  obtain ⟨worked, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨batch, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨firstFolds, state, hfirst, h⟩ := Step.of_result_bind h
  obtain ⟨roots, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨pinPoints, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨pinClaims, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨firstOpening, state, hfirstQueries, h⟩ := Step.of_result_bind h
  obtain ⟨joined, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨join, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨secondFolds, state, hsecond, h⟩ := Step.of_result_bind h
  obtain ⟨final, state, hfinal, h⟩ := Step.of_result_bind h
  split at h
  · rw [result_refuseFor] at h
    exact absurd h (by simp)
  · rename_i hopens
    obtain ⟨secondOpening, state, hsecondQueries, h⟩ := Step.of_result_bind h
    obtain ⟨current, state', hget, h⟩ := Step.of_result_bind h
    rw [Step.result_get, Except.ok.injEq, Prod.mk.injEq] at hget
    split at h
    · rename_i hempty
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hm, hlast⟩ := h
      -- The rows of the first level: field elements that were read, cut into rows.
      obtain ⟨hfirstAuthentic, indices, opened, salts, before, after, hrows, hopening, hindices,
        hsalts⟩ := of_queries hfirstQueries
      obtain ⟨values, between, hvalues, hrows⟩ := Step.of_result_bind hrows
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hrows
      have hopened : opened.length = indices.length := by
        rw [← hrows.1, length_cut, hindices]
      have hwidth : ∀ row ∈ opened, row.length = 2 ^ p.first.lanesLog := by
        rw [← hrows.1]
        exact length_of_mem_cut (by rw [of_fields hvalues])
      -- The rows of the second level: reconstructed from the final message.
      obtain ⟨hsecondAuthentic, indices', opened', salts', before', after', hrows', hopening',
        hindices', hsalts'⟩ := of_queries hsecondQueries
      obtain ⟨omitted, sent, homitted, hsent, hothers, hrebuilt⟩ := of_finalRows hrows'
      rw [List.length_map] at hsent
      have hopened' : opened'.length = indices'.length := by
        rw [hrebuilt, List.length_zipWith, List.length_map, hsent, Nat.min_self]
      refine ⟨?_, ?_⟩
      · rw [← hm]
        exact
          { first_length := by rw [(of_folds hfirst).1, length_foldSamples]
            second_length := by rw [(of_folds hsecond).1, length_foldSamples]
            challenge_ne_zero := (of_folds hfirst).2 rfl
            final_length := of_fields hfinal
            opens := by simpa using hopens
            first_queries := by
              rw [hopening, length_openedRows hopened hsalts, hindices]
            first_width := by
              intro row hrow
              rw [hopening] at hrow
              exact hwidth _ (of_mem_openedRows hrow).2
            first_authentic := hfirstAuthentic
            second_queries := by
              rw [hopening', length_openedRows hopened' hsalts', hindices']
            second_authentic := hsecondAuthentic
            second_rows := by
              refine ⟨omitted, homitted, fun row hrow => ?_⟩
              rw [hopening', hrebuilt] at hrow
              obtain ⟨others, hmem, hrow⟩ := of_mem_openedRows_zipWith hrow
              exact ⟨others, hothers others hmem, hrow⟩ }
      · rw [← hlast, ← hget.2, hget.1]
        simpa using hempty
    · rw [result_refuseFor] at h
      exact absurd h (by simp)

/-- **The rows of the second level fold to the values of the final message**, with the product of
the field: a row that an accepted exchange read at the second level has, with the fold weights
of that level, the sum that the final message has with the weights of the row's position. The
Rust checks this of an honest prover's rows. The verifier need not: its rows are made to agree,
since each has a lane that is reconstructed (`dot_reconstruct`). -/
theorem Read.dot_row {O : blake3.Tables} {p : Policy} {first second : Security}
    {claim : PackedClaim} {extended bindingPoints : List F128} {m : Messages}
    (h : Read (· * ·) O p first second claim extended bindingPoints m) :
    ∀ row ∈ m.opening.rows,
      dot (· * ·) row.row (Bitz.eqTable (· * ·) (foldPoint m.folded.second)).toList
        = dot (· * ·) m.folded.final
          ((NovelBasis.new (· * ·) p.packedLog).weights (· * ·) p.finalLog
            (fieldOfNat row.position)) := by
  intro row hrow
  obtain ⟨omitted, homitted, hrows⟩ := h.second_rows
  obtain ⟨others, hlength, hrebuilt⟩ := hrows row hrow
  obtain ⟨hlt, hne⟩ := of_omittedLane homitted
  rw [hrebuilt]
  exact dot_reconstruct _ (by omega) hlt hne

/-- **What an accepted opening on a stream read.** The weights of the claim extended, the binding
points are the ones that the transcript of the witness binding gives, the exchange read what
`Read` says, with those weights and points, and the stream was used up. -/
theorem of_runExchange {O : blake3.Tables} {mul : F128 → F128 → F128}
    {mixer : Digest → ℕ → Block} {bounds : Bounds} {p : Policy} {first second : Security}
    {claim : PackedClaim} {bytes : List UInt8} {output : Output}
    (h : (runExchange mul mixer bounds p first second claim bytes).runTables O = .ok output) :
    ∃ extended,
      Mask.extend mul p.maskLayout (mixer claim.mixerSeed) bounds.scales claim.weights
          = .ok extended
        ∧ output.binding = (bindingPoints p claim).runTables O
        ∧ Read mul O p first second claim extended.toList output.binding.points output.messages
        ∧ output.exchange.bytes = [] := by
  rw [runTables_runExchange] at h
  cases hextend : Mask.extend mul p.maskLayout (mixer claim.mixerSeed) bounds.scales
      claim.weights with
  | error failure =>
    rw [hextend] at h
    cases failure <;> exact absurd h (by simp)
  | ok extended =>
    rw [hextend] at h
    dsimp only at h
    split at h
    · rename_i messages last hresult
      rw [Except.ok.injEq] at h
      obtain ⟨hread, hbytes⟩ := of_exchange hresult
      rw [← h]
      exact ⟨extended, rfl, rfl, hread, hbytes⟩
    · exact absurd h (by simp)

/-! ## The siblings of a Merkle check

The Rust refuses a multiproof that does not have exactly the siblings that its positions need
(`commitment::verify`), and the check of `PQZcash/Hinoki/Merkle.lean` has no such test: there a
proof with too few or too many fails on the way up, or at the top. The opening reads exactly the
number that the positions need (`siblingCount`). With that many, the climb neither runs out nor
leaves any, so the missing test would refuse nothing. -/

/-- One height of the climb takes from the proof the siblings that `unpaired` counts, if there
are that many, and gives parents at the positions of `parentPositions`. -/
theorem pairUp_of_unpaired_le {nodes : List Merkle.Node} {siblings : List Digest}
    (h : unpaired (nodes.map (·.position)) ≤ siblings.length) :
    ∃ parents,
      Merkle.pairUp nodes siblings
          = some (parents, siblings.drop (unpaired (nodes.map (·.position))))
        ∧ parents.map (·.position) = parentPositions (nodes.map (·.position)) := by
  fun_induction Merkle.pairUp nodes siblings with
  | case1 siblings => exact ⟨[], rfl, rfl⟩
  | case2 node sibling siblings =>
    exact ⟨[node.parent sibling], rfl, by simp [parentPositions]⟩
  | case3 node => simp [unpaired] at h
  | case4 node next nodes siblings hpair ih =>
    have hcount : unpaired ((node :: next :: nodes).map (·.position))
        = unpaired (nodes.map (·.position)) := by
      simp only [List.map_cons, unpaired, hpair, and_self, ↓reduceIte]
    rw [hcount] at h ⊢
    obtain ⟨parents, hparents, hpositions⟩ := ih h
    refine ⟨node.parent next.digest :: parents, by rw [hparents]; rfl, ?_⟩
    simp only [List.map_cons, parentPositions, hpair, and_self, ↓reduceIte,
      Merkle.Node.position_parent, hpositions]
  | case5 node next nodes hpair =>
    have hcount : unpaired ((node :: next :: nodes).map (·.position))
        = 1 + unpaired ((next :: nodes).map (·.position)) := by
      simp only [List.map_cons, unpaired, hpair, ↓reduceIte]
    rw [hcount] at h
    simp at h
  | case6 node next nodes hpair sibling siblings ih =>
    have hcount : unpaired ((node :: next :: nodes).map (·.position))
        = 1 + unpaired ((next :: nodes).map (·.position)) := by
      simp only [List.map_cons, unpaired, hpair, ↓reduceIte]
    rw [hcount] at h ⊢
    obtain ⟨parents, hparents, hpositions⟩ :=
      ih (by rw [List.length_cons] at h; omega)
    refine ⟨node.parent sibling :: parents, ?_, ?_⟩
    · rw [hparents, Nat.add_comm 1, List.drop_succ_cons]
      rfl
    · rw [List.map_cons] at hpositions
      simp only [List.map_cons, parentPositions, hpair, ↓reduceIte,
        Merkle.Node.position_parent, hpositions]

/-- **The climb of a Merkle check uses up the siblings that the opening reads.** With exactly as
many siblings as `siblingCount` gives the positions of the nodes, the climb does not run out of
them and leaves none. So the check decides by the root that it arrives at alone, as the Rust's
does once it has compared the number of siblings. -/
theorem climb_siblingCount (O : blake3.Tables) {height : ℕ} {nodes : List Merkle.Node}
    {siblings : List Digest}
    (h : siblings.length = siblingCount height (nodes.map (·.position))) :
    ∃ top, (Merkle.climb height nodes siblings).runTables O = some (top, []) := by
  induction height generalizing nodes siblings with
  | zero =>
    rw [siblingCount] at h
    rw [List.length_eq_zero_iff.mp h]
    exact ⟨nodes, rfl⟩
  | succ height ih =>
    rw [siblingCount] at h
    obtain ⟨parents, hparents, hpositions⟩ :=
      pairUp_of_unpaired_le (nodes := nodes) (siblings := siblings) (by omega)
    rw [Merkle.climb_succ hparents, runTables_bind, runTables_mapM']
    refine ih ?_
    rw [List.length_drop, h, List.map_map]
    have hmapped : (parents.map ((·.position) ∘ fun parent => parent.hash.runTables O))
        = parents.map (·.position) := List.map_congr_left fun parent _ => rfl
    rw [hmapped, hpositions]
    omega

/-! ## Small cases

The steps of the opening and its refusals, against oracles that answer with fixed bytes, and the
exchange on a message of 8 words. The kernel checks them. -/

/-- Oracles for the tests. The hash of a proof of work has the byte `work` in every place: with 0
every proof of work is accepted, with 1 one of up to 7 bits, and with 255 one of no bit only. A
query of a transcript is answered with a block whose first byte is `sample` of the query's
length, and whose other bytes are zero, so a sampled field element is that byte. Every hash of a
Merkle tree is zeros. -/
def testTables (work : UInt8) (sample : ℕ → UInt8) : blake3.Tables := fun i =>
  match i with
  | .transcript => fun (context, asked) =>
    if context = .openingWork then Vector.replicate 64 work
    else Vector.ofFn fun i : Fin 64 => if i.val = 0 then sample asked.length else 0
  | .merkleLeaf => fun _ => Vector.replicate 32 0
  | .merkleSaltedLeaf => fun _ => Vector.replicate 32 0
  | .merkleNode => fun _ => Vector.replicate 32 0
  | .bindingWeights => fun _ => Vector.replicate 64 0

/-- What a step leaves, for a test: the number of steps of the transcript, the number of bytes
that are left of the stream, the number of levels that were recorded, what each Merkle check
decided, and the reason of a refusal. -/
structure TestOutcome where
  /-- The number of steps of the transcript. -/
  steps : ℕ
  /-- The number of bytes that are left of the stream. -/
  left : ℕ
  /-- The number of levels whose queries the opening got to. -/
  levels : ℕ
  /-- What each Merkle check decided. -/
  checks : List Bool
  /-- Why the step was refused, if it was. -/
  reason : Option Reason
  deriving DecidableEq

/-- What a state of the exchange is, for a test. -/
def outcomeOf (e : Exchange) : TestOutcome :=
  { steps := e.transcript.history.length, left := e.bytes.length, levels := e.levels.length
    checks := e.checks.map (·.accepted), reason := e.reason }

/-- A step from the start of an exchange on a stream. -/
def testStep {α : Type} (step : Step α) (O : blake3.Tables) (stream : List UInt8) :
    TestOutcome :=
  match step.result O (start stream) with
  | .ok (_, last) => outcomeOf last
  | .error stopped => outcomeOf stopped

/-- Messages are read all or none. Three field elements from a stream of 47 bytes are refused
with nothing read and nothing absorbed. From 50 bytes they are read, each is absorbed as a
message, and 2 bytes are left. -/
example :
    testStep (fields 3) (testTables 0 fun _ => 0) (List.replicate 47 0)
        = { steps := 0, left := 47, levels := 0, checks := [], reason := some .short }
      ∧ testStep (fields 3) (testTables 0 fun _ => 0) (List.replicate 50 0)
        = { steps := 3, left := 2, levels := 0, checks := [], reason := none } := by
  decide +kernel

/-- A proof of work reads a nonce of 8 bytes, and a shorter stream is refused with nothing read.
A refused proof of work has read its nonce and absorbed nothing: against a hash of bytes of 255,
which has no leading zero bit, one bit of work is refused and no bit is accepted. A hash of
bytes of 1 has 7 leading zero bits. -/
example :
    testStep (work 1) (testTables 255 fun _ => 0) (List.replicate 7 0)
        = { steps := 0, left := 7, levels := 0, checks := [], reason := some .short }
      ∧ testStep (work 1) (testTables 255 fun _ => 0) (List.replicate 9 0)
        = { steps := 0, left := 1, levels := 0, checks := [], reason := some .work }
      ∧ testStep (work 0) (testTables 255 fun _ => 0) (List.replicate 9 0)
        = { steps := 1, left := 1, levels := 0, checks := [], reason := none }
      ∧ testStep (work 7) (testTables 1 fun _ => 0) (List.replicate 9 0)
        = { steps := 1, left := 1, levels := 0, checks := [], reason := none }
      ∧ testStep (work 8) (testTables 1 fun _ => 0) (List.replicate 9 0)
        = { steps := 0, left := 1, levels := 0, checks := [], reason := some .work } := by
  decide +kernel

/-- The very first fold is refused if its challenge is zero: against oracles that answer with
zeros, it stops after 7 steps, which are a sampled point, two evaluations, two coefficients, a
nonce and the challenge. A later fold with the same challenge goes on, and so does the first
fold with the challenge 1: three more steps, a nonce and the two challenges of the batch. -/
example :
    testStep (fold 0 0 1 true) (testTables 0 fun _ => 0) (List.replicate 80 0)
        = { steps := 7, left := 8, levels := 0, checks := [], reason := some .zeroChallenge }
      ∧ testStep (fold 0 0 1 false) (testTables 0 fun _ => 0) (List.replicate 80 0)
        = { steps := 10, left := 0, levels := 0, checks := [], reason := none }
      ∧ testStep (fold 0 0 1 true) (testTables 0 fun _ => 1) (List.replicate 80 0)
        = { steps := 10, left := 0, levels := 0, checks := [], reason := none } := by
  decide +kernel

/-- **What a fold reads, in order.** A sampled field element is its 16 bytes, least significant
first, and so is one that is read. Against samples of 9, and on a stream that holds the field
elements 1 to 4 and two nonces, a fold with one sampled point has the point 9, the evaluations 1
and 2, the constant coefficient 3 and the leading coefficient 4, the challenge 9, and the
challenges 9 and 9 of its batch. -/
example :
    (match (fold 0 0 1 false).result (testTables 0 fun _ => 9)
        (start ((List.range 4).flatMap (fun k => Bitz.fieldBytes (fieldOfNat (k + 1)))
          ++ List.replicate 16 0)) with
      | .ok (read, _) =>
        read
          == { points := [fieldOfNat 9]
               evaluations := [fieldOfNat 1, fieldOfNat 2]
               constant := fieldOfNat 3
               leading := fieldOfNat 4
               challenge := fieldOfNat 9
               batch := [fieldOfNat 9, fieldOfNat 9] }
      | .error _ => false) = true := by
  decide +kernel

/-- The two proofs of work of a fold: the first has the bits of a fold challenge, and the second
those of a batch. Against a work hash with 7 leading zero bits, a fold with 8 bits for its
challenge stops at its first nonce, after 5 steps, and one with 8 bits for its batch at its
second, after 7. With 7 bits for each it goes on. -/
example :
    testStep (fold 8 0 1 false) (testTables 1 fun _ => 0) (List.replicate 80 0)
        = { steps := 5, left := 8, levels := 0, checks := [], reason := some .work }
      ∧ testStep (fold 0 8 1 false) (testTables 1 fun _ => 0) (List.replicate 80 0)
        = { steps := 7, left := 0, levels := 0, checks := [], reason := some .work }
      ∧ testStep (fold 7 7 1 false) (testTables 1 fun _ => 0) (List.replicate 80 0)
        = { steps := 10, left := 0, levels := 0, checks := [], reason := none } := by
  decide +kernel

/-- What the positions of a level's queries are, for a test: the positions and the number of
samples that they took, or the number of samples before a refusal. -/
structure TestPositions where
  /-- The positions. -/
  positions : List ℕ
  /-- The number of samples. -/
  samples : ℕ
  /-- Whether the bound on the samples was met. -/
  bound : Bool
  deriving DecidableEq

/-- Two positions below 4, from a new transcript, within `attempts` samples. -/
def testPositions (attempts : ℕ) (sample : ℕ → UInt8) : TestPositions :=
  match (positions 4 2 [] attempts).result (testTables 0 sample) (start []) with
  | .ok (found, last) =>
    { positions := found, samples := last.transcript.history.length, bound := false }
  | .error stopped =>
    { positions := [], samples := stopped.transcript.history.length
      bound := stopped.reason == some .bound }

/-- A position is the low bits of its sample, a position that was sampled before does not count,
and the positions are in increasing order. The first three samples of a new transcript hash 9,
34 and 59 bytes. Against the samples 5, 9 and 2, whose low two bits are 1, 1 and 2, two positions
take three samples, and two samples meet the bound. Against the samples 3 and 1, the positions
are 1 and 3. -/
example :
    testPositions 3 (fun length => if length < 10 then 5 else if length < 35 then 9 else 2)
        = { positions := [1, 2], samples := 3, bound := false }
      ∧ testPositions 2 (fun length => if length < 10 then 5 else if length < 35 then 9 else 2)
        = { positions := [], samples := 2, bound := true }
      ∧ testPositions 2 (fun length => if length < 10 then 3 else 1)
        = { positions := [1, 3], samples := 2, bound := false } := by
  decide +kernel

/-- The number of siblings that the opening reads is the number that the Merkle check of
`PQZcash/Hinoki/Merkle.lean` takes from a proof, for every set of leaves of a tree of 2, 4 or 8
(`testSiblingCount` in `PQZcash/Hinoki/Beep/Policy.lean`, which the bounds on a proof's length
are compared with). `climb_siblingCount` proves it of every tree. -/
example :
    [1, 2, 3].all (fun height =>
      (List.range (2 ^ height)).sublists.all fun leaves =>
        siblingCount height leaves == testSiblingCount height leaves) = true := by
  decide +kernel

/-- The queries of a level with 2 queries among 4 positions, whose rows have 2 lanes each, read
as the first level reads them. -/
def testQueries (root : Digest) : Step Merkle.Opening :=
  queries 4 0 { positions := 4, list := 1, foldWork := 0, batchWork := 0, queries := 2
                foldSampleBits := 1 }
    root [] 0 fun _ => fields 4 >>= fun values => Pure.pure (cut 2 2 values)

/-- **The queries of a level**, against samples that give the positions 1 and 2. The stream holds
a nonce, two rows of two lanes, the two siblings that those positions need, and two salts: 200
bytes, which make 11 steps of the transcript. Every hash of the tests' Merkle tree is zeros, so
the check against a root of zeros is accepted, and the check against another root is refused
after all was read, with the level and the check recorded. A stream that is a byte short is
refused at the salts, with the level recorded and no check made. -/
example :
    let sample (length : ℕ) : UInt8 := if length < 30 then 1 else 2
    testStep (testQueries (Vector.replicate 32 0)) (testTables 0 sample) (List.replicate 200 0)
        = { steps := 11, left := 0, levels := 1, checks := [true], reason := none }
      ∧ testStep (testQueries (Vector.replicate 32 1)) (testTables 0 sample)
          (List.replicate 200 0)
        = { steps := 11, left := 0, levels := 1, checks := [false], reason := some .merkle }
      ∧ testStep (testQueries (Vector.replicate 32 0)) (testTables 0 sample)
          (List.replicate 199 0)
        = { steps := 9, left := 63, levels := 1, checks := [], reason := some .short } := by
  decide +kernel

/-- **The rows of the final level.** With the fold weights 0 and 1, the first lane has no weight,
so a row leaves out its second lane. The stream holds the first lanes of two rows, 5 and 6, and
the rows are made to fold to 7 and 9: they are 5 with 7 and 6 with 9, and the transcript absorbs
all four field elements. Fold weights that are all zero have no lane to leave out, and a stream
that is a byte short is refused with nothing read. -/
example :
    let stream := Bitz.fieldBytes (fieldOfNat 5) ++ Bitz.fieldBytes (fieldOfNat 6)
    let oracles := testTables 0 fun _ => 0
    (match (finalRows F128.mulFast [0, 1] [fieldOfNat 7, fieldOfNat 9]).result oracles
        (start stream) with
      | .ok (rows, last) =>
        rows == [[fieldOfNat 5, fieldOfNat 7], [fieldOfNat 6, fieldOfNat 9]]
          && outcomeOf last
            == { steps := 4, left := 0, levels := 0, checks := [], reason := none }
      | .error _ => false) = true
      ∧ testStep (finalRows F128.mulFast [0, 0] [fieldOfNat 7, fieldOfNat 9]) oracles stream
        = { steps := 0, left := 32, levels := 0, checks := [], reason := some .noLane }
      ∧ testStep (finalRows F128.mulFast [0, 1] [fieldOfNat 7, fieldOfNat 9]) oracles
          (stream.take 31)
        = { steps := 0, left := 31, levels := 0, checks := [], reason := some .short } := by
  decide +kernel

/-- A policy for the tests: a message of 8 words, with one fold at each level, so that a row has
2 lanes and the final message 2 words. -/
def smallPolicy : Policy where
  packedLog := 3
  first := { lanesLog := 1, inverseRateLog := 1 }
  second := { lanesLog := 1, inverseRateLog := 1 }
  queryWork := 0
  slackLogs := none
  dataWords := 8

/-- The numbers of a level for the tests: 2 queries among `positions`, one sampled point for a
fold, a list bound of 1, with which two points bind a message, and no bit of work. -/
def smallSecurity (positions : ℕ) : Security :=
  { positions := positions, list := 1, foldWork := 0, batchWork := 0, queries := 2
    foldSampleBits := 1 }

/-- A claim for the tests, with a root: no weight, the target 0, and zeros for the rest. -/
def smallClaim (root : Digest) : PackedClaim :=
  { root := root, mixerSeed := Vector.replicate 32 0, bindingValues := Vector.replicate 32 0
    context := Vector.replicate 32 0, weights := #[], target := 0 }

/-- A sample for the tests that varies with the length of what was hashed, and is never zero. -/
def variedSample (length : ℕ) : UInt8 := UInt8.ofNat (1 + length % 251)

/-- The exchange on a policy of 8 words with the numbers of its two levels, from the start of
an exchange on a stream: within 16 samples for the positions of a level, for a claim whose
extended weights are 1 to 8 and with the binding points 3 and 5. -/
def smallRun (O : blake3.Tables) (p : Policy) (first second : Security) (root : Digest)
    (stream : List UInt8) : TestOutcome :=
  testStep
    (exchange F128.mulFast 16 p first second (smallClaim root)
      ((List.range 8).map fun k => fieldOfNat (k + 1)) [fieldOfNat 3, fieldOfNat 5])
    O stream

/-- The exchange on the small policy, with 8 and 4 positions at the two levels. -/
def smallExchange (O : blake3.Tables) (root : Digest) (stream : List UInt8) : TestOutcome :=
  smallRun O smallPolicy (smallSecurity 8) (smallSecurity 4) root stream

/-- A stream of zeros that the exchange on the small policy uses up: the messages of a prover
that holds the message of zeros, whose claims are all zero. It has 512 bytes that do not depend
on the positions, and the five siblings of the two Merkle checks. -/
def smallStream : List UInt8 := List.replicate (512 + 5 * 32) 0

/-- **The exchange on the small policy.** Against samples that vary, and with a Merkle tree
whose hashes are all zeros, the stream of zeros is accepted against a root of zeros: 60 steps of
the transcript, two levels, and two Merkle checks. With a byte more it is refused when
everything else is done, and with a byte less at the last salts. -/
example :
    let oracles := testTables 0 variedSample
    let root : Digest := Vector.replicate 32 0
    smallExchange oracles root smallStream
        = { steps := 60, left := 0, levels := 2, checks := [true, true], reason := none }
      ∧ smallExchange oracles root (smallStream ++ [0])
        = { steps := 60, left := 1, levels := 2, checks := [true, true]
            reason := some .leftover }
      ∧ smallExchange oracles root (smallStream.take 671)
        = { steps := 58, left := 63, levels := 2, checks := [true], reason := some .short } := by
  decide +kernel

/-- **The final test.** The final message is the 32 bytes from byte 472 on. With one of its
bytes changed, it does not open the claim, and the exchange is refused when it has absorbed it:
49 steps, with the second level's nonce still in the stream. A changed evaluation of the second
level's fold, at byte 440, makes the claim another, and is refused at the same place. -/
example :
    let oracles := testTables 0 variedSample
    let root : Digest := Vector.replicate 32 0
    smallExchange oracles root (smallStream.set 472 1)
        = { steps := 49, left := 168, levels := 1, checks := [true], reason := some .equation }
      ∧ smallExchange oracles root (smallStream.set 440 1)
        = { steps := 49, left := 168, levels := 1, checks := [true]
            reason := some .equation } := by
  decide +kernel

/-- **The Merkle checks.** Against a root of ones, the first level's check is refused, when its
rows, siblings and salts are read. The root of the second level is the 32 bytes from byte 88 on:
with one of them changed, the first check is accepted and the second is refused, at the end of
the stream. -/
example :
    let oracles := testTables 0 variedSample
    smallExchange oracles (Vector.replicate 32 1) smallStream
        = { steps := 31, left := 288, levels := 1, checks := [false], reason := some .merkle }
      ∧ smallExchange oracles (Vector.replicate 32 0) (smallStream.set 88 1)
        = { steps := 60, left := 0, levels := 2, checks := [true, false]
            reason := some .merkle } := by
  decide +kernel

/-- **Two other refusals of the exchange.** Against samples that are all zero, the first fold's
challenge is zero, and the exchange stops there. Against samples that are all 1, the positions of
the first level never have two distinct ones, and the 16 samples meet the bound. -/
example :
    let root : Digest := Vector.replicate 32 0
    smallExchange (testTables 0 fun _ => 0) root smallStream
        = { steps := 11, left := 592, levels := 0, checks := [], reason := some .zeroChallenge }
      ∧ smallExchange (testTables 0 fun _ => 1) root smallStream
        = { steps := 36, left := 512, levels := 0, checks := [], reason := some .bound } := by
  decide +kernel

/-- **The bits of each proof of work.** Against a work hash with 7 leading zero bits, a proof of
work of 8 bits is refused, at its nonce, which is read and not absorbed. With 8 bits for the
batches of the first level, the exchange stops at its first nonce. With 8 for the fold
challenges of the first level it stops in the first fold, and with 8 for the queries at the
first level's queries. The batch between the levels has the bits of the second level's batches:
with 8 for those the exchange stops there, when the first level's Merkle check is made. With 8
for the fold challenges of the second level it stops in that level's fold. -/
example :
    let oracles := testTables 1 variedSample
    let root : Digest := Vector.replicate 32 0
    smallRun oracles smallPolicy { smallSecurity 8 with batchWork := 8 } (smallSecurity 4) root
          smallStream
        = { steps := 0, left := 664, levels := 0, checks := [], reason := some .work }
      ∧ smallRun oracles smallPolicy { smallSecurity 8 with foldWork := 8 } (smallSecurity 4) root
          smallStream
        = { steps := 9, left := 592, levels := 0, checks := [], reason := some .work }
      ∧ smallRun oracles { smallPolicy with queryWork := 8 } (smallSecurity 8) (smallSecurity 4)
          root smallStream
        = { steps := 19, left := 512, levels := 0, checks := [], reason := some .work }
      ∧ smallRun oracles smallPolicy (smallSecurity 8) { smallSecurity 4 with batchWork := 8 } root
          smallStream
        = { steps := 31, left := 280, levels := 1, checks := [true], reason := some .work }
      ∧ smallRun oracles smallPolicy (smallSecurity 8) { smallSecurity 4 with foldWork := 8 } root
          smallStream
        = { steps := 42, left := 208, levels := 1, checks := [true], reason := some .work } := by
  decide +kernel

/-- With 7 bits for every proof of work, the exchange is accepted against that work hash. -/
example :
    smallRun (testTables 1 variedSample) { smallPolicy with queryWork := 7 }
        { smallSecurity 8 with batchWork := 7, foldWork := 7 }
        { smallSecurity 4 with batchWork := 7, foldWork := 7 } (Vector.replicate 32 0)
        smallStream
      = { steps := 60, left := 0, levels := 2, checks := [true, true], reason := none } := by
  decide +kernel

/-- **The points that bind the second level's message** are as many as the second level's list
bound asks for. With a list bound of `2 ^ 63` at the second level, three points bind a message
of 4 words, where a bound of 1 has two. The stream then has one more evaluation, and with the
positions of this run one sibling less: 656 bytes, and 62 steps of the transcript. -/
example :
    Security.bindingSamples { smallSecurity 4 with list := 2 ^ 63 } 2 = 3
      ∧ Security.bindingSamples (smallSecurity 4) 2 = 2
      ∧ smallRun (testTables 0 variedSample) smallPolicy (smallSecurity 8)
          { smallSecurity 4 with list := 2 ^ 63 } (Vector.replicate 32 0) (List.replicate 656 0)
        = { steps := 62, left := 0, levels := 2, checks := [true, true], reason := none } := by
  decide +kernel

/-- The numbers of points that the folds of the two levels sample, for the policy of the Rust's
unit test `smaller_compact_profile_counts_distinct_queries_and_mask_views`, which is the Recovery
key's but for its number of words: 6, 6, 5 and 5 at the first level, and 5 at each fold of the
second. -/
example :
    testPolicy.map (fun p =>
      [foldSamples p.firstSecurity p.packedLog p.first.lanesLog,
        foldSamples p.secondSecurity p.secondLog p.second.lanesLog])
      = some [[6, 6, 5, 5], [5, 5, 5]] := by
  decide +kernel

/-- **The header of the opening's transcript**, on the small policy: the root, the frame, the
number of data words in 8 bytes, the mixer seed, the two binding evaluations as one message, the
context, each weight in 16 bytes, and the target. -/
example :
    header smallPolicy
        { root := Vector.replicate 32 1, mixerSeed := Vector.replicate 32 2
          bindingValues := Vector.replicate 32 3, context := Vector.replicate 32 4
          weights := #[], target := fieldOfNat 7 }
        [fieldOfNat 5, fieldOfNat 6]
      = [List.replicate 32 1, [0xc3, 0, 1, 1, 1, 1], 8 :: List.replicate 7 0,
          List.replicate 32 2, List.replicate 32 3, List.replicate 32 4,
          5 :: List.replicate 15 0, 6 :: List.replicate 15 0, 7 :: List.replicate 15 0] := by
  decide +kernel

/-- **The transcript of the witness binding**: its own context, the first four messages of the
header, and two samples, which are the binding points. -/
example :
    let claim : PackedClaim :=
      { root := Vector.replicate 32 1, mixerSeed := Vector.replicate 32 2
        bindingValues := Vector.replicate 32 3, context := Vector.replicate 32 4
        weights := #[], target := fieldOfNat 7 }
    let binding := (bindingPoints smallPolicy claim).runTables (testTables 0 fun _ => 9)
    binding.points = [fieldOfNat 9, fieldOfNat 9]
      ∧ binding.transcript.context = .witnessBinding
      ∧ binding.transcript.history.take 4
        = [List.replicate 32 1, [0xc3, 0, 1, 1, 1, 1], 8 :: List.replicate 7 0,
          List.replicate 32 2].map .absorbed
      ∧ binding.transcript.history.length = 6 := by
  decide +kernel

/-! ## The whole opening

The opening of a claim on a stream, with the mask, the header and the transcript of the witness
binding, on a committed message of `2 ^ 12` words, which is the least that has room for the
2,048 pads of a mask and for data. `#guard` evaluates it when this file is built, against the
oracles of the tests and a mixer's stream of fixed bytes. -/

/-- A policy for the tests of the whole opening: a committed message of `2 ^ 12` words, of which
the last 8 hold data, with one fold at each level. -/
def maskedPolicy : Policy where
  packedLog := 12
  first := { lanesLog := 1, inverseRateLog := 1 }
  second := { lanesLog := 1, inverseRateLog := 1 }
  queryWork := 0
  slackLogs := none
  dataWords := 8

/-- The opening on the policy of these tests, for a claim with the weights 1 to `weights` and
the target 0, against a root of zeros. -/
def maskedRun (bounds : Bounds) (weights : ℕ) (stream : List UInt8) : Except Refusal Output :=
  (runExchange F128.mulFast (fun _ => Mask.testBlocks) bounds maskedPolicy (smallSecurity 8)
    (smallSecurity 4)
    { smallClaim (Vector.replicate 32 0) with
      weights := (Array.range weights).map fun k => fieldOfNat (k + 1) }
    stream).runTables (testTables 0 variedSample)

/-- A stream of zeros that the opening on the policy of these tests uses up: 480 bytes that do
not depend on the positions, a final message of `2 ^ 10` words, and four siblings. -/
def maskedStream : List UInt8 := List.replicate (480 + 16 * 2 ^ 10 + 4 * 32) 0

-- The stream of zeros is accepted. The opening's transcript has 5,184 steps, of which 4,103
-- are the header: 6 messages, the 4,096 weights and the target. The transcript of the witness
-- binding has its 4 messages and its 2 samples.
#guard (match maskedRun { samples := 16, scales := 2 } 8 maskedStream with
  | .ok output =>
    outcomeOf output.exchange
        == { steps := 5184, left := 0, levels := 2, checks := [true, true], reason := none }
      && output.binding.transcript.history.length == 6 && output.binding.points.length == 2
  | .error _ => false)

-- With larger bounds it is accepted as well.
#guard (maskedRun { samples := 64, scales := 5 } 8 maskedStream).toOption.isSome

-- With a byte more, it is refused when everything else is done.
#guard (match maskedRun { samples := 16, scales := 2 } 8 (maskedStream ++ [0]) with
  | .ok _ => false
  | .error refusal =>
    outcomeOf refusal.exchange
        == { steps := 5184, left := 1, levels := 2, checks := [true, true]
             reason := some .leftover }
      && refusal.binding.isSome)

-- A claim with a weight less than there are data words does not extend: the opening is refused
-- before it absorbs anything, and before the binding points are sampled.
#guard (match maskedRun { samples := 16, scales := 2 } 7 maskedStream with
  | .ok _ => false
  | .error refusal =>
    outcomeOf refusal.exchange
        == { steps := 0, left := maskedStream.length, levels := 0, checks := []
             reason := some .mask }
      && refusal.binding.isNone)

-- With no attempt for a scale, the bound is met, at the same place.
#guard (match maskedRun { samples := 16, scales := 0 } 8 maskedStream with
  | .ok _ => false
  | .error refusal =>
    outcomeOf refusal.exchange
        == { steps := 0, left := maskedStream.length, levels := 0, checks := []
             reason := some .bound }
      && refusal.binding.isNone)

end PQZcash.Hinoki.Beep

namespace PQZcash.Hinoki

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-- **The BEEP opening for a key, within bounds** (`beep::verify`, as `verify_opening` calls
it): the opening of the packed claim on the bytes that the stage before left of the proof's
opening stream, with the policy of the key and the numbers of its two levels. It computes with
`F128.mulFast`, and its mixer's stream is BLAKE3's (`Beep.blake3Mixer`). The result is `none` if
the key has no policy. If not, it is what the opening leaves, or the state where it was
refused. -/
def Key.beepOpeningWithin (key : Key) (bounds : Beep.Bounds) (claim : RingSwitch.PackedClaim)
    (stream : List UInt8) : Blake3Comp (Option (Except Beep.Refusal Beep.Output)) :=
  match key.policy? with
  | none => Pure.pure none
  | some policy =>
    Beep.runExchange Fields.F128.mulFast Beep.blake3Mixer bounds policy policy.firstSecurity
        policy.secondSecurity claim stream >>= fun result => Pure.pure (some result)

/-- **The BEEP opening for a key**: within the verifier's bounds, `Beep.bounds`. -/
def Key.beepOpening (key : Key) (claim : RingSwitch.PackedClaim) (stream : List UInt8) :
    Blake3Comp (Option (Except Beep.Refusal Beep.Output)) :=
  key.beepOpeningWithin Beep.bounds claim stream

/-- **Whether the verifier accepts**, at its last stage: the opening for the key is accepted.
`verify_opening` returns what `beep::verify` decides, and the verifier accepts a proof exactly
if it does. -/
def Key.beepAccepts (key : Key) (claim : RingSwitch.PackedClaim) (stream : List UInt8) :
    Blake3Comp Bool :=
  key.beepOpening claim stream >>= fun result =>
    Pure.pure (match result with
      | some (.ok _) => true
      | _ => false)

/-- What `beepOpeningWithin` computes, against fixed oracles, for a key with a policy: the
opening on the stream, with the policy and the numbers of its two levels. -/
theorem Key.runTables_beepOpeningWithin (O : blake3.Tables) {key : Key} {policy : Beep.Policy}
    (hpolicy : key.policy? = some policy) (bounds : Beep.Bounds) (claim : RingSwitch.PackedClaim)
    (stream : List UInt8) :
    (key.beepOpeningWithin bounds claim stream).runTables O
      = some ((Beep.runExchange Fields.F128.mulFast Beep.blake3Mixer bounds policy
        policy.firstSecurity policy.secondSecurity claim stream).runTables O) := by
  unfold Key.beepOpeningWithin
  rw [hpolicy]
  dsimp only
  rw [runTables_bind, runTables_pure]

/-- **With larger bounds, the stage accepts whatever it accepted with smaller ones, and leaves
the same.** The bounds, which the Rust does not have, only refuse. -/
theorem Key.beepOpeningWithin_mono {O : blake3.Tables} {key : Key} {few many : Beep.Bounds}
    (hsamples : few.samples ≤ many.samples) (hscales : few.scales ≤ many.scales)
    {claim : RingSwitch.PackedClaim} {stream : List UInt8} {output : Beep.Output}
    (h : (key.beepOpeningWithin few claim stream).runTables O = some (.ok output)) :
    (key.beepOpeningWithin many claim stream).runTables O = some (.ok output) := by
  cases hpolicy : key.policy? with
  | none =>
    unfold Key.beepOpeningWithin at h
    rw [hpolicy] at h
    exact absurd h (by simp [runTables_pure])
  | some policy =>
    rw [Key.runTables_beepOpeningWithin O hpolicy] at h ⊢
    rw [Option.some.injEq] at h
    rw [Beep.runExchange_mono hsamples hscales h]

/-- **What an accepted stage read**, for any bounds, with the product of the field. The weights
of the claim extended to the committed message of the key's policy, and the exchange read what
`Beep.Read` says with them: its folds, a first challenge that is not zero, the rows of each
level's queries with their Merkle checks accepted, and a final message that opens the claim.
The stream was used up. -/
theorem Key.of_beepOpeningWithin {O : blake3.Tables} {key : Key} {bounds : Beep.Bounds}
    {claim : RingSwitch.PackedClaim} {stream : List UInt8} {policy : Beep.Policy}
    {output : Beep.Output} (hpolicy : key.policy? = some policy)
    (h : (key.beepOpeningWithin bounds claim stream).runTables O = some (.ok output)) :
    ∃ extended,
      Beep.Mask.extend (· * ·) policy.maskLayout (Beep.blake3Mixer claim.mixerSeed)
          bounds.scales claim.weights = .ok extended
        ∧ Beep.Read (· * ·) O policy policy.firstSecurity policy.secondSecurity claim
          extended.toList output.binding.points output.messages
        ∧ output.exchange.bytes = [] := by
  rw [Key.runTables_beepOpeningWithin O hpolicy, Option.some.injEq,
    Fields.F128.mulFast_eq_mul] at h
  obtain ⟨extended, hextended, -, hread, hbytes⟩ := Beep.of_runExchange h
  exact ⟨extended, hextended, hread, hbytes⟩

/-- **The verifier accepts exactly if the opening is accepted.** -/
theorem Key.runTables_beepAccepts (O : blake3.Tables) (key : Key) (claim : RingSwitch.PackedClaim)
    (stream : List UInt8) :
    (key.beepAccepts claim stream).runTables O = true
      ↔ ∃ output, (key.beepOpening claim stream).runTables O = some (.ok output) := by
  unfold Key.beepAccepts
  rw [runTables_bind, runTables_pure]
  cases (key.beepOpening claim stream).runTables O with
  | none => simp
  | some result =>
    cases result with
    | error refusal => simp
    | ok output => simp

/-! ## The verifier, on the bytes of a proof

The ring switch leaves the packed claim, and the bytes of the proof's opening stream that it did
not read (`RingSwitch.Output`). The opening takes those two, and nothing else of the stages
before it. So the seven stages are one function of a key, the public inputs and the bytes of a
proof (`Key.beepOfBytes`), and the verifier accepts exactly if that function gets to the opening
and the opening accepts (`Key.verify`). -/

/-- The verifier at the end of its seventh and last stage, on a proof that the masked Pallas
reduction took. -/
structure Beep.Run where
  /-- The verifier through its sixth stage. -/
  through : RingSwitch.Run
  /-- What the opening left, or where it was refused. It is `none` if the ring switch was
  refused or not reached, or if the key has no policy. -/
  opening : Option (Except Beep.Refusal Beep.Output)

/-- **The verifier, on the bytes of a proof** (`verify_inner`, on the proof that `from_bytes`
decodes), with the function `claimOf` for the claim of the BitZ reduction and the function
`answer` for the binary circuit: the verifier through the ring switch
(`Key.ringSwitchOfBytesUsing`), and then the opening of the packed claim that the ring switch
left, on the bytes that it left of the proof's opening stream. The result is `none` if a stage
before the masked Pallas reduction refuses, and the state of the exchange where that reduction
was refused if it was. If not, it is what the stages leave, where a stage from the bit sumcheck
on may have been refused. -/
def Key.beepOfBytesUsing (key : Key)
    (claimOf : BitzLayout → Bitz.Inputs → Bitz.Messages → Bitz.SumClaim)
    (answer : RingSwitch.Circuit → RingSwitch.Query → Fields.F128)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (bytes : List UInt8) :
    Blake3Comp (Option (Except Pallas.Exchange Beep.Run)) :=
  key.ringSwitchOfBytesUsing claimOf answer publicInputs bytes >>= fun
    | some (.ok through) =>
      match through.switch with
      | some (.ok switched) =>
        key.beepOpening switched.packed switched.rest >>= fun opening =>
          Pure.pure (some (.ok { through := through, opening := opening }))
      | _ => Pure.pure (some (.ok { through := through, opening := none }))
    | some (.error exchange) => Pure.pure (some (.error exchange))
    | none => Pure.pure none

/-- **The verifier, on the bytes of a proof**: with the verifier's claim of the BitZ reduction
and its passes over the binary circuit. -/
def Key.beepOfBytes (key : Key) (publicInputs : List (List CompElliptic.Fields.Pasta.Fp))
    (bytes : List UInt8) : Blake3Comp (Option (Except Pallas.Exchange Beep.Run)) :=
  key.beepOfBytesUsing Bitz.claimOf RingSwitch.Circuit.answer publicInputs bytes

/-- Whether a run of the verifier accepted: it got to the opening, and the opening accepted. -/
def Beep.accepted (result : Option (Except Pallas.Exchange Beep.Run)) : Bool :=
  match result with
  | some (.ok run) =>
    match run.opening with
    | some (.ok _) => true
    | _ => false
  | _ => false

/-- **Whether Hinoki's verifier accepts the bytes of a proof** (`verify` in
`proof/verifier.rs`, on the proof that `from_bytes` decodes): the seven stages run on the bytes,
and the last one accepts. -/
def Key.verify (key : Key) (publicInputs : List (List CompElliptic.Fields.Pasta.Fp))
    (bytes : List UInt8) : Blake3Comp Bool :=
  key.beepOfBytes publicInputs bytes >>= fun result => Pure.pure (Beep.accepted result)

/-- What `beepOfBytes` computes, against fixed oracles: the verifier through the ring switch,
and then the opening on the packed claim and the bytes that the ring switch left. -/
theorem Key.runTables_beepOfBytes (O : blake3.Tables) (key : Key)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (bytes : List UInt8) :
    (key.beepOfBytes publicInputs bytes).runTables O
      = ((key.ringSwitchOfBytes publicInputs bytes).runTables O).map fun result =>
        result.map fun through =>
          { through := through
            opening :=
              match through.switch with
              | some (.ok switched) =>
                (key.beepOpening switched.packed switched.rest).runTables O
              | _ => none } := by
  unfold Key.beepOfBytes Key.beepOfBytesUsing
  rw [runTables_bind]
  have hswitch : (key.ringSwitchOfBytesUsing Bitz.claimOf RingSwitch.Circuit.answer publicInputs
      bytes).runTables O = (key.ringSwitchOfBytes publicInputs bytes).runTables O := rfl
  rw [hswitch]
  cases (key.ringSwitchOfBytes publicInputs bytes).runTables O with
  | none => rfl
  | some result =>
    cases result with
    | error exchange => rfl
    | ok through =>
      cases hswitched : through.switch with
      | none =>
        simp only [hswitched, Option.map_some, Except.map]
        rfl
      | some switched =>
        cases switched with
        | error refusal =>
          simp only [hswitched, Option.map_some, Except.map]
          rfl
        | ok switched =>
          simp only [hswitched, Option.map_some, Except.map]
          show ((key.beepOpening switched.packed switched.rest >>= fun opening =>
            Pure.pure (some (Except.ok
              ({ through := through, opening := opening } : Beep.Run)))) :
              Blake3Comp (Option (Except Pallas.Exchange Beep.Run))).runTables O = _
          rw [runTables_bind, runTables_pure]

/-- The verifier's decision, against fixed oracles, is whether its run accepted. -/
theorem Key.runTables_verify (O : blake3.Tables) (key : Key)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (bytes : List UInt8) :
    (key.verify publicInputs bytes).runTables O
      = Beep.accepted ((key.beepOfBytes publicInputs bytes).runTables O) := by
  unfold Key.verify
  rw [runTables_bind, runTables_pure]

/-! ## What an accepted verifier opened

The claim that the opening opens is the one that the ring switch computed from the proof, and
not one that is given to it. It is of the proof's commitment, and it has a weight for each data
word of the key's policy, which is the number that the mask of the opening extends. -/

/-- **The policy of a key is for the words of its witness and its masks**: its number of data
words is the one that the key's layouts give (`Key.dataWords?`). -/
theorem Key.dataWords?_of_policy? {key : Key} {policy : Beep.Policy}
    (h : key.policy? = some policy) : key.dataWords? = some policy.dataWords := by
  unfold Key.policy? at h
  obtain ⟨layout, hlayout, h⟩ := Option.bind_eq_some_iff.mp h
  rw [Key.dataWords?, Key.masks?, hlayout, Option.map_some, Option.map_some,
    Beep.Policy.dataWords_of_ofFrame? h]

/-- **The packed claim that the ring switch leaves is of the proof's commitment**: it has the
proof's root, the seed of its mixer, and its binding evaluations. -/
theorem Key.packed_of_ringSwitchUsing {O : blake3.Tables} {key : Key}
    {answer : RingSwitch.Circuit → RingSwitch.Query → Fields.F128} {reduction : Bitz.Reduction}
    {proof : Proof} {output : RingSwitch.Output}
    (h : (key.ringSwitchUsing answer reduction proof).runTables O = some (.ok output)) :
    output.packed.root = proof.root ∧ output.packed.mixerSeed = proof.mixerSeed
      ∧ output.packed.bindingValues = proof.bindingValues := by
  cases hsetup : key.ringSwitchSetup? with
  | none =>
    unfold Key.ringSwitchUsing at h
    rw [hsetup] at h
    exact absurd h (by simp [runTables_pure])
  | some setup =>
    rw [Key.runTables_ringSwitchUsing O hsetup, Option.some.injEq, RingSwitch.runTables_run] at h
    split at h
    · exact absurd h (by simp)
    · split at h
      · exact absurd h (by simp)
      · rw [Except.ok.injEq] at h
        rw [← h]
        exact ⟨rfl, rfl, rfl⟩

/-- **What a run through the ring switch is a run of.** The bytes decode for the key to the
run's proof, and the key takes the public inputs. What the ring switch left, it left as the
stage for the key on that proof, after some BitZ reduction. -/
theorem Key.of_ringSwitchOfBytes {O : blake3.Tables} {key : Key}
    {publicInputs : List (List CompElliptic.Fields.Pasta.Fp)} {bytes : List UInt8}
    {through : RingSwitch.Run} {switched : RingSwitch.Output}
    (h : (key.ringSwitchOfBytes publicInputs bytes).runTables O = some (.ok through))
    (hswitched : through.switch = some (.ok switched)) :
    key.decodeProof? bytes = some through.through.through.proof
      ∧ key.relation.acceptsInstance publicInputs = true
      ∧ ∃ reduction, (key.ringSwitch reduction through.through.through.proof).runTables O
        = some (.ok switched) := by
  -- Each stage's run on bytes is the run of the stage before it, with its own part added. So
  -- the run is taken apart stage by stage, down to the start, which decodes the proof.
  rw [Key.runTables_ringSwitchOfBytes, Option.map_eq_some_iff] at h
  obtain ⟨result, hbitz, h⟩ := h
  cases result with
  | error exchange => exact absurd h (by simp [Except.map])
  | ok reduced =>
    simp only [Except.map, Except.ok.injEq] at h
    rw [← h] at hswitched ⊢
    dsimp only at hswitched ⊢
    rw [Key.runTables_bitzOfBytes, Option.map_eq_some_iff] at hbitz
    obtain ⟨result, hbits, hbitz⟩ := hbitz
    cases result with
    | error exchange => exact absurd hbitz (by simp [Except.map])
    | ok reached =>
      simp only [Except.map, Except.ok.injEq] at hbitz
      rw [← hbitz] at hswitched ⊢
      dsimp only at hswitched ⊢
      rw [Key.runTables_bitSumcheckOfBytes, Option.map_eq_some_iff] at hbits
      obtain ⟨result, hpallas, hbits⟩ := hbits
      cases result with
      | error exchange => exact absurd hbits (by simp [Except.map])
      | ok left =>
        obtain ⟨proof, pallas⟩ := left
        simp only [Except.map, Except.ok.injEq] at hbits
        rw [← hbits] at hswitched ⊢
        dsimp only at hswitched ⊢
        rw [Key.runTables_pallasOfBytes, Option.map_eq_some_iff] at hpallas
        obtain ⟨⟨decoded, t⟩, hstart, hpallas⟩ := hpallas
        obtain ⟨hdecode, haccepts, -⟩ := Key.of_startOfBytes hstart
        dsimp only at hpallas
        have hproof : decoded = proof := by
          cases hreduction : (key.pallasReduction publicInputs decoded t).runTables O with
          | error exchange =>
            rw [hreduction] at hpallas
            exact absurd hpallas (by simp [Except.map])
          | ok output =>
            rw [hreduction] at hpallas
            simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hpallas
            exact hpallas.1
        rw [← hproof] at hswitched ⊢
        refine ⟨hdecode, haccepts, ?_⟩
        split at hswitched
        · rename_i reduction hreduction
          exact ⟨reduction, hswitched⟩
        · exact absurd hswitched (by simp)

/-! ## The stage for a key

The stage on a key with the grid, the frame and the numbers of the Recovery key
(`Key.testRecoveryKey`), against the oracles of the tests. `#guard` evaluates it when this file
is built. -/

/-- A claim for the tests of the stage for a key: `weights` weights of zero, and zeros for the
rest. -/
def Beep.keyClaim (weights : ℕ) : RingSwitch.PackedClaim :=
  { Beep.smallClaim (Vector.replicate 32 0) with weights := Array.replicate weights 0 }

-- The Recovery key's policy has 30,231 data words. On a claim with a weight for each and on an
-- empty stream, the stage extends the weights with BLAKE3's mixer, absorbs its header, which is
-- 6 messages, a weight for each of the `2 ^ 15` words and the target, and is refused at the
-- nonce of its first proof of work. The verifier does not accept.
#guard (match (Key.testRecoveryKey.beepOpening (Beep.keyClaim 30231) []).runTables
    (Beep.testTables 0 Beep.variedSample) with
  | some (.error refusal) =>
    Beep.outcomeOf refusal.exchange
        == { steps := 6 + 2 ^ 15 + 1, left := 0, levels := 0, checks := []
             reason := some .short }
      && refusal.binding.isSome
  | _ => false)
#guard !(Key.testRecoveryKey.beepAccepts (Beep.keyClaim 30231) []).runTables
  (Beep.testTables 0 Beep.variedSample)

-- With a weight less, the weights do not extend.
#guard (match (Key.testRecoveryKey.beepOpening (Beep.keyClaim 30230) []).runTables
    (Beep.testTables 0 Beep.variedSample) with
  | some (.error refusal) => refusal.exchange.reason == some .mask
  | _ => false)

-- A key whose frame spells no policy has no stage to run.
#guard ((({ Key.testRecoveryKey with frame := #v[0xd0, 18, 4, 0x76, 3, 0x38] } : Key).beepOpening
  (Beep.keyClaim 30231) []).runTables (Beep.testTables 0 Beep.variedSample)).isNone

-- Bytes that do not decode for the key are no proof: the verifier has no run on them, and does
-- not accept them. The recorded runs of the Recovery key test the verifier on proofs.
#guard ((Key.testRecoveryKey.beepOfBytes [] []).runTables
  (Beep.testTables 0 Beep.variedSample)).isNone
#guard !(Key.testRecoveryKey.verify [] []).runTables (Beep.testTables 0 Beep.variedSample)

end PQZcash.Hinoki
