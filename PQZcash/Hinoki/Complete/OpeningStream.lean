module

public import PQZcash.Hinoki.Complete.BeepStream
public import PQZcash.Hinoki.Complete.OpeningStage

@[expose] public section

/-!
# The opening on the stream, for an honest prover

The opening reads its messages from what the ring switch left of the opening stream
(`Beep.exchange`, `PQZcash/Hinoki/Beep/Opening.lean`). This file has an honest prover for it on
the stream, built with the tools of `PQZcash/Hinoki/Complete/BeepStream.lean`.

## The queries of a level

`Prover.queries` writes the nonce of the level's proof of work, the rows at the positions that
the transcript samples, the digests that the climb needs (`allSiblings`) and the salts, and sends
nothing for the Merkle check, which accepts (`honest_queries`). The digests are as many as the
verifier reads (`length_allSiblings`). The positions are the verifier's own: they increase and
are rows of the table (`BeepStream.value_positions`), and under the condition of the run there
are as many as the level asks for, so the Merkle check of `Complete.Opening.verify_honestOpening`
accepts them.

## What is proved, and what is not

Each law holds for every oracle, under the conditions of the run: each nonce passes at the
transcript that the run reaches, and the positions of each level are found within the
verifier's limit on samples.
-/

namespace PQZcash.Hinoki.Complete.Opening

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Merkle PQZcash.Hinoki.Beep
open PQZcash.Hinoki.Bitz (fieldBytes fieldOfBytes_fieldBytes)
open PQZcash.Hinoki.Complete.BeepStream

/-! ## The digests of the climb -/

/-- The digests that one height of the climb needs are as many as the verifier counts. -/
theorem length_levelSiblings (d : ℕ → Digest) (ps : List ℕ) :
    (levelSiblings d ps).length = unpaired ps := by
  induction ps using parentsOf.induct with
  | case1 => rfl
  | case2 p => rfl
  | case3 p q ps hpair ih =>
    simp only [levelSiblings, unpaired, hpair, and_self, ↓reduceIte, ih]
  | case4 p q ps hpair ih =>
    simp only [levelSiblings, unpaired, hpair, ↓reduceIte, List.length_cons, ih]
    omega

/-- The positions of the parents are the verifier's. -/
theorem parentsOf_eq (ps : List ℕ) : parentsOf ps = parentPositions ps := by
  induction ps using parentsOf.induct with
  | case1 => rfl
  | case2 p => rfl
  | case3 p q ps hpair ih => simp only [parentsOf, parentPositions, hpair, and_self, ↓reduceIte, ih]
  | case4 p q ps hpair ih => simp only [parentsOf, parentPositions, hpair, ↓reduceIte, ih]

/-- **The digests that the climb needs are as many as the verifier reads** (`siblingCount`). -/
theorem length_allSiblings (O : blake3.Tables) (leaf : ℕ → Digest) :
    ∀ (height base : ℕ) (ps : List ℕ),
      (allSiblings O leaf base height ps).length = siblingCount height ps
  | 0, _, _ => rfl
  | height + 1, base, ps => by
    rw [allSiblings, List.length_append, length_levelSiblings, siblingCount,
      length_allSiblings O leaf height, parentsOf_eq]

/-- The rows that the verifier opens from an honest prover's rows and salts are the honest
opening's. -/
theorem openedRows_map (salt : ℕ → Digest) (row : ℕ → List F128) :
    ∀ ps : List ℕ, openedRows ps (ps.map row) (ps.map salt) = openRows salt row ps
  | [] => rfl
  | p :: ps => by
    rw [List.map_cons, List.map_cons, openedRows, openedRows_map salt row ps]
    rfl

/-! ## The queries of a level -/

/-- **A prover for the queries of a level**: the nonce of its proof of work, nothing for the
positions, the rows that `rowsP` writes at them, the digests that the climb needs in the tree of
the rows' leaves, and the salts; nothing for the Merkle check. -/
def Prover.queries (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) (attempts queryWork : ℕ)
    (security : Security) (root : Digest) (foldPoint : List F128) (claim : F128)
    (rowsP : List ℕ → BeepStream.Prover (List (List F128))) (row : ℕ → List F128)
    (salt : ℕ → Digest) : BeepStream.Prover Merkle.Opening :=
  (BeepStream.Prover.work O nonce queryWork).bind fun _ =>
    (BeepStream.Prover.positions O security.positions security.queries [] attempts).bind
      fun indices =>
      (BeepStream.Prover.modify fun e =>
          { e with levels := e.levels ++ [{ root := root, foldPoint := foldPoint, claim := claim
                                            positions := indices }] }).bind fun _ =>
        (rowsP indices).bind fun opened =>
          (BeepStream.Prover.hashes
              (allSiblings O (rowLeaf O salt row) 0 security.positions.log2 indices)).bind
            fun siblings =>
            (BeepStream.Prover.hashes (indices.map salt)).bind fun salts =>
              (BeepStream.Prover.lift O
                  (({ rows := openedRows indices opened salts, siblings := siblings } :
                    Merkle.Opening).verify root security.positions.log2)).bind fun authentic =>
                (BeepStream.Prover.modify fun e =>
                    { e with checks := e.checks ++ [{ root := root
                                                      height := security.positions.log2
                                                      opening := { rows := openedRows indices
                                                                     opened salts
                                                                   siblings := siblings }
                                                      accepted := authentic }] }).bind fun _ =>
                  BeepStream.Prover.pure
                    { rows := openedRows indices opened salts, siblings := siblings }

/-- **The queries of a level accept an honest prover.** Let the root be the root of the tree of
the leaves of `row` with the salts, of `2 ^ log2 positions` rows, where the number of positions
is a power of two, and let the level ask for one position at least. Let the reader of the rows
accept what `rowsP` writes and get the rows of `row` at the positions. Then the queries accept,
under the conditions of the run: the nonce passes, and the positions are found within the limit
of `attempts` samples. -/
theorem honest_queries (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64)
    (attempts queryWork : ℕ) {security : Security} (hpow : security.positions
      = 2 ^ security.positions.log2) (hqueries : 0 < security.queries) {root : Digest}
    (foldPoint : List F128) (claim : F128) {rows : List ℕ → Beep.Step (List (List F128))}
    {rowsP : List ℕ → BeepStream.Prover (List (List F128))} {row : ℕ → List F128}
    {salt : ℕ → Digest} (hroot : root = tree O (rowLeaf O salt row) security.positions.log2 0)
    (hrows : ∀ indices, indices.length = security.queries → Honest O (rows indices) (rowsP indices))
    (hvalue : ∀ indices, indices.length = security.queries → ∀ e,
      (rowsP indices e).value = indices.map row) :
    Honest O (Beep.queries attempts queryWork security root foldPoint claim rows)
      (Prover.queries O nonce attempts queryWork security root foldPoint claim rowsP row salt) := by
  intro e
  unfold Beep.queries Prover.queries
  refine honestAt_bind (honest_work O nonce queryWork e) fun _ => ?_
  refine honestAt_bind (honest_positions O _ _ attempts [] _) fun hpos => ?_
  have hmodulus : 0 < security.positions := by rw [hpow]; exact Nat.two_pow_pos _
  obtain ⟨hinc, hlt, hcount⟩ := value_positions O hmodulus security.queries attempts []
    (BeepStream.Prover.work O nonce queryWork e).next (by simp) (by simp)
  have hlen := hcount hpos
  have hcountEq := length_positions O security.positions security.queries attempts []
    (BeepStream.Prover.work O nonce queryWork e).next (Nat.zero_le _) hpos
  generalize (BeepStream.Prover.positions O security.positions security.queries [] attempts
    (BeepStream.Prover.work O nonce queryWork e).next) = sent at hinc hlt hlen hcountEq ⊢
  have hne : sent.value ≠ [] := by
    intro h
    rw [h, List.length_nil] at hlen
    omega
  have hlt' : ∀ position ∈ sent.value, position < 2 ^ security.positions.log2 := fun p hp => by
    rw [← hpow]
    exact hlt p hp
  refine honestAt_bind (honest_modify O _ (fun _ _ => rfl) _) fun _ => ?_
  refine honestAt_bind (hrows _ hcountEq _) fun _ => ?_
  have hsiblings := honest_hashes O
    (allSiblings O (rowLeaf O salt row) 0 security.positions.log2 sent.value)
  rw [length_allSiblings] at hsiblings
  refine honestAt_bind (hsiblings _) fun _ => ?_
  have hsalts := honest_hashes O (sent.value.map salt)
  rw [List.length_map] at hsalts
  refine honestAt_bind (hsalts _) fun _ => ?_
  refine honestAt_bind (honest_lift O _ _) fun _ => ?_
  refine honestAt_bind (honest_modify O _ (fun _ _ => rfl) _) fun _ => ?_
  intro _ rest
  have hauth : ((Merkle.Opening.mk (openedRows sent.value (sent.value.map row)
        (sent.value.map salt))
      (allSiblings O (rowLeaf O salt row) 0 security.positions.log2 sent.value)).verify root
        security.positions.log2).runTables O = true := by
    rw [openedRows_map, hroot]
    exact verify_honestOpening O salt row hne hinc hlt'
  simp only [BeepStream.Prover.lift, BeepStream.Prover.hashes, BeepStream.Prover.modify,
    BeepStream.Prover.pure, hvalue _ hcountEq, hauth, ↓reduceIte]
  rfl

/-! ## The folds -/

/-- The weights of the points that a fold samples, as `Fold.deepWeights` takes them. -/
def deepRows (basis : NovelBasis) (log : ℕ) (interleaved : Option ℕ) (deep : List F128) :
    List (List F128) :=
  deep.map fun z =>
    match interleaved with
    | some lanesLog => interleavedWeights (· * ·) basis log lanesLog z
    | none => basis.weights (· * ·) log z

/-- The evaluations of a fold are two for each point. -/
theorem length_evaluationsOf (message : List F128) (rows : List (List F128)) :
    (evaluationsOf (· * ·) message rows).length = 2 * rows.length := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [evaluationsOf, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    rw [ih]
    ring

/-- **A prover for a fold**, for the message and the weights before it: nothing for the points,
the two evaluations of the message's halves for each, the two coefficients of the fold's
polynomial, the nonce of a proof of work, nothing for the challenge (which the verifier refuses
if it is zero at the very first fold: a condition of the run), the nonce of a second proof of work,
and nothing for the batch. -/
def Prover.fold (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) (foldWork batchWork : ℕ)
    (basis : NovelBasis) (samples : ℕ) (first : Bool) (log : ℕ) (interleaved : Option ℕ)
    (weights message : List F128) : BeepStream.Prover Fold :=
  (BeepStream.Prover.points O samples).bind fun deep =>
    (BeepStream.Prover.fields
        (evaluationsOf (· * ·) message (deepRows basis (log - 1) interleaved deep))).bind
      fun evaluations =>
      (BeepStream.Prover.fields
          [constantOf (· * ·) message weights, leadingOf (· * ·) message weights]).bind
        fun polynomial =>
        (BeepStream.Prover.work O nonce foldWork).bind fun _ =>
          (BeepStream.Prover.points O 1).bind fun challenge =>
            BeepStream.Prover.unless (first = true ∧ challenge.headD 0 = 0)
              ((BeepStream.Prover.work O nonce batchWork).bind fun _ =>
                (BeepStream.Prover.points O (samples + 1)).bind fun batch =>
                  BeepStream.Prover.pure
                    { points := deep, evaluations := evaluations
                      constant := polynomial.headD 0, leading := polynomial.getD 1 0
                      challenge := challenge.headD 0, batch := batch })

/-- **The reader of a fold reads an honest prover's fold**, under the conditions of the run. -/
theorem honest_fold (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) (foldWork batchWork : ℕ)
    (basis : NovelBasis) (samples : ℕ) (first : Bool) (log : ℕ) (interleaved : Option ℕ)
    (weights message : List F128) :
    Honest O (fold foldWork batchWork samples first)
      (Prover.fold O nonce foldWork batchWork basis samples first log interleaved weights
        message) := by
  intro e
  unfold fold Prover.fold
  refine honestAt_bind (honest_points O samples e) fun _ => ?_
  have hlen : (evaluationsOf (· * ·) message (deepRows basis (log - 1) interleaved
      (BeepStream.Prover.points O samples e).value)).length = 2 * samples := by
    rw [length_evaluationsOf, deepRows, List.length_map, length_points]
  have hevals := honest_fields O (evaluationsOf (· * ·) message (deepRows basis (log - 1)
    interleaved (BeepStream.Prover.points O samples e).value))
  rw [hlen] at hevals
  refine honestAt_bind (hevals _) fun _ => ?_
  refine honestAt_bind (honest_fields O [_, _] _) fun _ => ?_
  refine honestAt_bind (honest_work O nonce foldWork _) fun _ => ?_
  refine honestAt_bind (honest_points O 1 _) fun _ => ?_
  exact (honest_unless _ .zeroChallenge <|
    honest_bind (honest_work O nonce batchWork) fun _ =>
      honest_bind (honest_points O (samples + 1)) fun _ => honest_pure O _) _

/-- **A prover for the folds of a level**: each fold for the message and the weights that the
folds before leave (`Fold.weights`, `bindLow`), as `honestFolds` computes them. -/
def Prover.folds (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) (foldWork batchWork : ℕ)
    (basis : NovelBasis) :
    List ℕ → Bool → ℕ → Option ℕ → List F128 → List F128 → BeepStream.Prover (List Fold)
  | [], _, _, _, _, _ => BeepStream.Prover.pure []
  | samples :: rest, first, log, interleaved, weights, message =>
    (Prover.fold O nonce foldWork batchWork basis samples first log interleaved weights
        message).bind fun head =>
      (Prover.folds O nonce foldWork batchWork basis rest false (log - 1) none
          (head.weights (· * ·) basis (log - 1) interleaved weights)
          (bindLow (· * ·) head.challenge message)).bind fun tail =>
        BeepStream.Prover.pure (head :: tail)

/-- **The reader of the folds of a level reads an honest prover's folds**, under the conditions
of the run. -/
theorem honest_folds (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) (foldWork batchWork : ℕ)
    (basis : NovelBasis) :
    ∀ (samples : List ℕ) (first : Bool) (log : ℕ) (interleaved : Option ℕ)
      (weights message : List F128),
      Honest O (folds foldWork batchWork samples first)
        (Prover.folds O nonce foldWork batchWork basis samples first log interleaved weights
          message)
  | [], _, _, _, _, _ => honest_pure O []
  | samples :: rest, first, log, interleaved, weights, message =>
    honest_bind (honest_fold O nonce foldWork batchWork basis samples first log interleaved
      weights message) fun _ =>
      honest_bind (honest_folds O nonce foldWork batchWork basis rest false _ _ _ _) fun _ =>
        honest_pure O _

/-- An honest prover's folds are as many as were asked for. -/
theorem length_folds (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) (foldWork batchWork : ℕ)
    (basis : NovelBasis) :
    ∀ (samples : List ℕ) (first : Bool) (log : ℕ) (interleaved : Option ℕ)
      (weights message : List F128) (e : Exchange),
      (Prover.folds O nonce foldWork batchWork basis samples first log interleaved weights message
        e).value.length = samples.length
  | [], _, _, _, _, _, _ => rfl
  | samples :: rest, first, log, interleaved, weights, message, e => by
    simp only [Prover.folds, BeepStream.Prover.bind, BeepStream.Prover.pure, List.length_cons]
    rw [length_folds O nonce foldWork batchWork basis rest]

/-- **What the verifier reads of an honest prover's folds** is `honestFolds` of what it read: the
prover's messages are those of `honestFolds` for the points, challenges and batches that the
transcript sampled. -/
theorem value_folds (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) (foldWork batchWork : ℕ)
    (basis : NovelBasis) :
    ∀ (samples : List ℕ) (first : Bool) (log : ℕ) (interleaved : Option ℕ)
      (weights message : List F128) (e : Exchange),
      (Prover.folds O nonce foldWork batchWork basis samples first log interleaved weights message
        e).value
        = honestFolds (· * ·) basis log interleaved weights message
          (Prover.folds O nonce foldWork batchWork basis samples first log interleaved weights
            message e).value
  | [], _, _, _, _, _, _ => rfl
  | samples :: rest, first, log, interleaved, weights, message, e => by
    simp only [Prover.folds, Prover.fold, BeepStream.Prover.bind, BeepStream.Prover.pure,
      BeepStream.Prover.unless, BeepStream.Prover.fields, honestFolds, List.headD_cons,
      List.getD_cons_succ, List.getD_cons_zero]
    congr 1
    exact value_folds O nonce foldWork batchWork basis rest false _ _ _ _ _

/-! ## The rows of the two levels -/

/-- **A prover for the rows of the first level**: the field elements of the rows of `row` at the
positions, one row after another. -/
def Prover.firstRows (row : ℕ → List F128) (indices : List ℕ) :
    BeepStream.Prover (List (List F128)) :=
  (BeepStream.Prover.fields (indices.map row).flatten).bind fun values =>
    BeepStream.Prover.pure (cut (row 0).length indices.length values)

/-- **The reader of the rows of the first level reads an honest prover's rows**, if every row has
`lanes` entries and the positions are as many as the level asks for, and gets the rows. -/
theorem honest_firstRows (O : blake3.Tables) {row : ℕ → List F128} {lanes queries : ℕ}
    (hrow : ∀ p, (row p).length = lanes) {indices : List ℕ} (hlen : indices.length = queries) :
    Honest O (Beep.fields (queries * lanes) >>= fun values =>
        Pure.pure (cut lanes queries values)) (Prover.firstRows row indices)
      ∧ ∀ e, (Prover.firstRows row indices e).value = indices.map row := by
  have hflat : ((indices.map row).flatten).length = queries * lanes := by
    rw [List.length_flatten, List.map_map]
    simp only [Function.comp_def, hrow, List.map_const', List.sum_replicate, hlen, smul_eq_mul]
  have hcut : cut lanes queries (indices.map row).flatten = indices.map row := by
    have := cut_flatten (width := lanes) (indices.map row) (fun m hm => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hm
      exact hrow p)
    rwa [List.length_map, hlen] at this
  have hfields := honest_fields O (indices.map row).flatten
  rw [hflat] at hfields
  refine ⟨fun e => ?_, fun e => ?_⟩
  · refine honestAt_bind (hfields e) fun _ => ?_
    have h0 : (row 0).length = lanes := hrow 0
    simp only [BeepStream.Prover.fields, h0, hlen]
    exact honest_pure O _ _
  · simp only [Prover.firstRows, BeepStream.Prover.bind, BeepStream.Prover.pure,
      BeepStream.Prover.fields, hrow 0, hlen, hcut]

/-- **A prover for the rows of the final level**: for each row, the field elements of the lanes
that it does not leave out. The value is what the verifier rebuilds from them. -/
def Prover.finalRows (foldBasis : List F128) (omitted : ℕ) (expected : List F128)
    (sent : List (List F128)) : BeepStream.Prover (List (List F128)) := fun e =>
  let rows := List.zipWith (reconstruct (· * ·) foldBasis omitted) expected sent
  { bytes := (sent.flatten.map fieldBytes).flatten
    next := { e with transcript := e.transcript.absorbAll (rows.flatten.map fieldBytes) }
    value := rows
    ok := True }

/-- **The reader of the rows of the final level reads an honest prover's lanes**, for a row of
lanes for each expected value, each without the lane that the fold weights leave out, and gets
the rows that it rebuilds. -/
theorem honest_finalRows (O : blake3.Tables) {foldBasis : List F128} {omitted : ℕ}
    (homitted : omittedLane foldBasis = some omitted) {expected : List F128}
    {sent : List (List F128)} (hlen : sent.length = expected.length)
    (hrow : ∀ r ∈ sent, r.length = foldBasis.length - 1) :
    Honest O (finalRows (· * ·) foldBasis expected)
      (Prover.finalRows foldBasis omitted expected sent) := by
  intro e _ rest
  have hflat : sent.flatten.length = expected.length * (foldBasis.length - 1) := by
    rw [← hlen]
    exact length_flatten' sent hrow
  have hbytes : ((sent.flatten.map fieldBytes).flatten).length
      = expected.length * (foldBasis.length - 1) * 16 := by
    rw [length_flatten (width := 16) _ (fun m hm => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hm
      exact Bitz.length_fieldBytes x), List.length_map, hflat]
  have hread := readBytes_append ((sent.flatten.map fieldBytes).flatten) rest
  rw [hbytes] at hread
  have hfields : (cut 16 (expected.length * (foldBasis.length - 1))
      (sent.flatten.map fieldBytes).flatten).map Bitz.fieldOfBytes = sent.flatten := by
    have := cut_flatten (width := 16) (sent.flatten.map fieldBytes) (fun m hm => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hm
      exact Bitz.length_fieldBytes x)
    rw [List.length_map, hflat] at this
    rw [this, List.map_map]
    have hback : (Bitz.fieldOfBytes ∘ fieldBytes) = id := funext fieldOfBytes_fieldBytes
    rw [hback, List.map_id]
  have hsent : cut (foldBasis.length - 1) expected.length sent.flatten = sent := by
    have := cut_flatten sent hrow
    rwa [hlen] at this
  unfold finalRows
  simp only [homitted]
  rw [Step.result_bind, Step.result_get]
  simp only [Prover.finalRows, hread, hfields, hsent]
  rw [Step.result_bind, Stream.result_set]
  dsimp only
  rw [Step.result_pure]

end PQZcash.Hinoki.Complete.Opening
