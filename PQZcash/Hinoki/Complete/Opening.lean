module

public import PQZcash.Hinoki.Beep.Complete
public import PQZcash.Hinoki.Complete.OpeningMerkle

@[expose] public section

/-!
# The opening, for an honest prover

The seventh stage of Hinoki's verifier opens the packed claim that the ring switch leaves
(`Beep.exchange` in `PQZcash/Hinoki/Beep/Opening.lean`). Up to the final message it reads the
messages that `Beep.Folded` holds, and it makes two checks of them: the Merkle check of the first
level's queried rows against the root of the claim (`Beep.queries`), and the final test
(`Beep.Folded.opens`).

This file joins the two for an honest prover (`firstLevel_honest`). The prover commits to the
rows of the code of its message (`Beep.codeRow`) with salts, and the root of the claim is the root
of that tree (`firstRoot`). For the positions that the verifier sampled, it opens those rows
(`honestOpening`), and its other messages are `Beep.Folded.honest`.

After the final test the verifier queries the second level: it reads each queried row of the
second commitment without one lane, rebuilds that lane from the final message (`Beep.finalRows`,
`Beep.reconstruct`), and checks the rows against the second root. `secondLevel_honest` says that
for an honest prover the rebuilt rows are the rows of the code of the message that the first
level folds to (`secondRow`), and that their Merkle check accepts against the root of their tree
(`secondRoot`).

## What is proved, and what is not

`firstLevel_honest` takes what `Beep.Folded.opens_honest` takes, and `secondLevel_honest` the
lengths of the message and of the folds; both take of the positions what the verifier's sampling
gives them: they increase, are rows of the table, and are not none. It is
for any functions of the hashes, and for the messages that the opening reads and the challenges
and positions that it samples. Nothing here is about the transcript, the proofs of work or the
bytes of a proof.
-/

namespace PQZcash.Hinoki.Complete.Opening

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Merkle PQZcash.Hinoki.Beep
open RingSwitch (PackedClaim)

/-! ## The first level -/

/-- **The rows of the first level's commitment, as an honest prover computes them**: the rows of
the code of its message, in `2 ^ secondLog` rows of `2 ^ first.lanesLog` lanes, with the
verifier's basis (`Beep.codeRow`). -/
def firstRow (p : Policy) (message : List F128) : ℕ → List F128 :=
  codeRow (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.secondLog (2 ^ p.first.lanesLog) message

/-- **The root of the first level's commitment, as an honest prover computes it**: the root of
the tree of the leaves of its rows with their salts, of `2 ^ height` rows. -/
def firstRoot (O : blake3.Tables) (p : Policy) (salt : ℕ → Digest) (message : List F128)
    (height : ℕ) : Digest :=
  tree O (rowLeaf O salt (firstRow p message)) height 0

/-- **An honest prover's messages keep an honest opening of the first level**: the rows that
`Folded.honest` puts at the opening's positions are the rows of the code, which the opening
holds already. -/
theorem opening_honest (p : Policy) (extended bindingPoints message : List F128) {f : Folded}
    {O : blake3.Tables} {salt : ℕ → Digest} {height : ℕ} {ps : List ℕ}
    (hopening : f.opening = honestOpening O salt (firstRow p message) height ps) :
    (f.honest (· * ·) p extended bindingPoints message).opening = f.opening := by
  simp [Folded.honest, hopening, honestOpening, openRows, firstRow]

/-- **The first level of the opening, with an honest prover's messages.** Fix the functions of
the hashes, a message of which the packed claim holds and whose evaluations at the binding
points are the claim's binding values, and salts for the rows. Let the claim's root be the root
of the honest commitment, and the exchange's opening of the first level the honest opening at
positions that increase, are rows of the table and are not none. Then the Merkle check of the
first level and the final test both pass on an honest prover's messages, whatever the
challenges are. -/
theorem firstLevel_honest (O : blake3.Tables) {p : Policy}
    (hfolds : p.first.lanesLog + p.second.lanesLog ≤ p.packedLog) {claim : PackedClaim}
    {extended bindingPoints message : List F128} (hextended : extended.length = 2 ^ p.packedLog)
    (hmessage : message.length = 2 ^ p.packedLog)
    (hholds : HoldsOf extended claim.target message)
    (hbinding : evaluationsAt p bindingPoints message = bindingClaims claim.bindingValues)
    {salt : ℕ → Digest} {height : ℕ} (hroot : claim.root = firstRoot O p salt message height)
    {ps : List ℕ} (hne : ps ≠ []) (hinc : ps.Pairwise (· < ·))
    (hlt : ∀ position ∈ ps, position < 2 ^ height) {f : Folded}
    (hfirst : f.first.length = p.first.lanesLog) (hsecond : f.second.length = p.second.lanesLog)
    (hopening : f.opening = honestOpening O salt (firstRow p message) height ps) :
    ((f.honest (· * ·) p extended bindingPoints message).opening.verify claim.root
        height).runTables O = true
      ∧ (f.honest (· * ·) p extended bindingPoints message).opens (· * ·) p claim extended
        bindingPoints = true := by
  refine ⟨?_, Folded.opens_honest hfolds hextended hmessage hholds hbinding hfirst hsecond⟩
  rw [opening_honest p extended bindingPoints message hopening, hopening, hroot, firstRoot]
  exact verify_honestOpening O salt (firstRow p message) hne hinc hlt

/-! ## The second level -/

/-- **One lane is fixed by the sum of a row with the fold weights**: two rows that differ in the
lane `omitted` alone, where the fold weight is not zero, and have the same sum, are the same. -/
theorem lane_eq_of_dot_eq {foldBasis before after : List F128} {x y : F128}
    (hbefore : before.length < foldBasis.length)
    (hne : foldBasis.getD before.length 0 ≠ 0)
    (h : dot (· * ·) (before ++ x :: after) foldBasis
      = dot (· * ·) (before ++ y :: after) foldBasis) :
    x = y := by
  have hsplit : foldBasis = foldBasis.take before.length
      ++ foldBasis.getD before.length 0 :: foldBasis.drop (before.length + 1) := by
    rw [List.getD_eq_getElem _ _ hbefore, ← List.drop_eq_getElem_cons hbefore,
      List.take_append_drop]
  have hlen : before.length = (foldBasis.take before.length).length := by
    rw [List.length_take, Nat.min_eq_left hbefore.le]
  rw [hsplit, dot_append hlen, dot_append hlen, dot_cons, dot_cons] at h
  have hmul : x * foldBasis.getD before.length 0 = y * foldBasis.getD before.length 0 := by
    linear_combination h
  exact mul_right_cancel₀ hne hmul

/-- **The verifier rebuilds an honest row of the final level**: a row whose sum with the fold
weights is `expected`, sent without the lane `omitted`, whose fold weight is not zero, is rebuilt
as it was. -/
theorem reconstruct_eraseIdx {foldBasis row : List F128} {omitted : ℕ}
    (hlength : row.length = foldBasis.length) (hbasis : omitted < foldBasis.length)
    (hne : foldBasis.getD omitted 0 ≠ 0) :
    reconstruct (· * ·) foldBasis omitted (dot (· * ·) row foldBasis) (row.eraseIdx omitted)
      = row := by
  have hrow : omitted < row.length := hlength ▸ hbasis
  have herase : row.eraseIdx omitted = row.take omitted ++ row.drop (omitted + 1) :=
    List.eraseIdx_eq_take_drop_succ row omitted
  have htake : (row.eraseIdx omitted).take omitted = row.take omitted := by
    rw [herase, List.take_append_of_le_length (by simp [List.length_take]; omega),
      List.take_take, Nat.min_self]
  have hdrop : (row.eraseIdx omitted).drop omitted = row.drop (omitted + 1) := by
    rw [herase, List.drop_append_of_le_length (by simp [List.length_take]; omega),
      List.drop_take_self, List.nil_append]
  have hshape : ∃ z, reconstruct (· * ·) foldBasis omitted (dot (· * ·) row foldBasis)
      (row.eraseIdx omitted) = row.take omitted ++ z :: row.drop (omitted + 1) :=
    ⟨_, by rw [reconstruct, htake, hdrop]⟩
  obtain ⟨z, hz⟩ := hshape
  have hle : omitted ≤ (row.eraseIdx omitted).length := by
    simp only [List.length_eraseIdx, hrow, ↓reduceIte]
    omega
  have hdot := dot_reconstruct (dot (· * ·) row foldBasis) hle hbasis hne
  have hrow' : row = row.take omitted ++ row.getD omitted 0 :: row.drop (omitted + 1) := by
    rw [List.getD_eq_getElem _ _ hrow, ← List.drop_eq_getElem_cons hrow, List.take_append_drop]
  have htakeLen : (row.take omitted).length = omitted := by
    rw [List.length_take, Nat.min_eq_left hrow.le]
  have hzv : z = row.getD omitted 0 := by
    refine lane_eq_of_dot_eq (foldBasis := foldBasis) (before := row.take omitted)
      (after := row.drop (omitted + 1))
      (by rw [htakeLen]; exact hbasis) (by rw [htakeLen]; exact hne) ?_
    rw [← hz, hdot, ← hrow']
  rw [hz, hzv, ← hrow']

/-- **The rows of the second level's commitment, as an honest prover computes them**: the rows of
the code of the message that the first level folds to, in `2 ^ finalLog` rows of
`2 ^ second.lanesLog` lanes, with the verifier's basis. -/
def secondRow (p : Policy) (f : Folded) (message : List F128) : ℕ → List F128 :=
  codeRow (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.finalLog (2 ^ p.second.lanesLog)
    (bindAll (· * ·) (foldPoint f.first) message)

/-- **The root of the second level's commitment, as an honest prover computes it**: the root of
the tree of the leaves of its rows with their salts, of `2 ^ height` rows. -/
def secondRoot (O : blake3.Tables) (p : Policy) (f : Folded) (salt : ℕ → Digest)
    (message : List F128) (height : ℕ) : Digest :=
  tree O (rowLeaf O salt (secondRow p f message)) height 0

/-- **The verifier rebuilds the honest rows of the second level.** For a message of
`2 ^ packedLog` words and an exchange with the policy's numbers of folds, the fold weights of the
second level of an honest prover's messages have a lane to leave out. Each honest row of the second
level without that lane has one lane less than there are fold weights, and at any positions the
rows that the verifier rebuilds from the final message, as `Beep.finalRows` does, from those rows
are the honest rows. -/
theorem rebuild_secondRows {p : Policy}
    (hfolds : p.first.lanesLog + p.second.lanesLog ≤ p.packedLog)
    (extended bindingPoints : List F128) {message : List F128}
    (hmessage : message.length = 2 ^ p.packedLog) {f : Folded}
    (hfirst : f.first.length = p.first.lanesLog) (hsecond : f.second.length = p.second.lanesLog) :
    ∃ omitted, omittedLane (Bitz.eqTable (· * ·)
          (foldPoint (f.honest (· * ·) p extended bindingPoints message).second)).toList
        = some omitted
      ∧ (∀ position, ((secondRow p f message position).eraseIdx omitted).length
        = (Bitz.eqTable (· * ·)
          (foldPoint (f.honest (· * ·) p extended bindingPoints message).second)).toList.length - 1)
      ∧ ∀ ps : List ℕ, List.zipWith
          (reconstruct (· * ·) (Bitz.eqTable (· * ·)
            (foldPoint (f.honest (· * ·) p extended bindingPoints message).second)).toList omitted)
          (ps.map fun position =>
            dot (· * ·) (f.honest (· * ·) p extended bindingPoints message).final
              ((NovelBasis.new (· * ·) p.packedLog).weights (· * ·) p.finalLog
                (fieldOfNat position)))
          (ps.map fun position => (secondRow p f message position).eraseIdx omitted)
        = ps.map (secondRow p f message) := by
  have hpoint : foldPoint (f.honest (· * ·) p extended bindingPoints message).second
      = foldPoint f.second := by
    simp only [Folded.honest]
    exact foldPoint_honestFolds _ _ _ _ _ _ _
  have hfinal : (f.honest (· * ·) p extended bindingPoints message).final
      = bindAll (· * ·) (foldPoint f.second) (bindAll (· * ·) (foldPoint f.first) message) := by
    simp only [Folded.honest]
  rw [hpoint, hfinal]
  obtain ⟨omitted, homitted⟩ := Option.isSome_iff_exists.mp
    (omittedLane_eqTable_isSome (foldPoint f.second))
  have hfoldLength : (foldPoint f.second).length = p.second.lanesLog := by
    rw [foldPoint, List.length_map, hsecond]
  have hfirstLength : (foldPoint f.first).length = p.first.lanesLog := by
    rw [foldPoint, List.length_map, hfirst]
  have hfolded : (bindAll (· * ·) (foldPoint f.first) message).length
      = 2 ^ p.finalLog * 2 ^ (foldPoint f.second).length := by
    rw [length_bindAll _ (by omega) hmessage, hfirstLength, hfoldLength, ← pow_add, Policy.finalLog]
    congr 1
    omega
  -- The lane that is left out has a fold weight that is not zero, inside the row.
  obtain ⟨hbasis, hne'⟩ : omitted < (Bitz.eqTable (· * ·) (foldPoint f.second)).toList.length
      ∧ (Bitz.eqTable (· * ·) (foldPoint f.second)).toList.getD omitted 0 ≠ 0 := by
    rw [omittedLane, List.findIdx?_eq_some_iff_getElem] at homitted
    obtain ⟨hlt', hval, -⟩ := homitted
    refine ⟨hlt', ?_⟩
    rw [List.getD_eq_getElem _ _ hlt']
    simpa using hval
  have hrowLength : ∀ position, (secondRow p f message position).length
      = (Bitz.eqTable (· * ·) (foldPoint f.second)).toList.length := fun position => by
    rw [secondRow, codeRow, List.length_map, List.length_range, Array.length_toList,
      RingSwitch.size_eqTable, hfoldLength]
  have hrow : ∀ position, reconstruct (· * ·) (Bitz.eqTable (· * ·) (foldPoint f.second)).toList
        omitted
        (dot (· * ·) (bindAll (· * ·) (foldPoint f.second)
            (bindAll (· * ·) (foldPoint f.first) message))
          ((NovelBasis.new (· * ·) p.packedLog).weights (· * ·) p.finalLog (fieldOfNat position)))
        ((secondRow p f message position).eraseIdx omitted)
      = secondRow p f message position := fun position => by
    have hcode := dot_codeRow_eqTable (NovelBasis.new (· * ·) p.packedLog) p.finalLog
      (foldPoint f.second) hfolded position
    rw [hfoldLength] at hcode
    rw [dot_comm, ← hcode]
    exact reconstruct_eraseIdx (hrowLength position) hbasis hne'
  refine ⟨omitted, homitted, fun position => ?_, fun ps => ?_⟩
  · rw [List.length_eraseIdx_of_lt (by rw [hrowLength]; exact hbasis), hrowLength]
  · induction ps with
    | nil => rfl
    | cons position ps ih => rw [List.map_cons, List.map_cons, List.zipWith_cons_cons, hrow, ih,
        List.map_cons]

/-- **The second level of the opening, with an honest prover's messages.** Fix the functions of
the hashes, a message of `2 ^ packedLog` words, and salts for the rows of the second level. Let
the root of the second level's commitment in the exchange be the root of the honest commitment.
Then for the positions that the verifier sampled, if they increase, are rows of the table and are
not none:

* the fold weights of the second level have a lane to leave out (`omittedLane`);
* the rows that the verifier rebuilds from the final message, as `Beep.finalRows` does, from an
  honest prover's rows without that lane, are the honest rows;
* the Merkle check of the honest opening of those rows against the root accepts.

The messages are `Folded.honest`, and the challenges are any. -/
theorem secondLevel_honest (O : blake3.Tables) {p : Policy}
    (hfolds : p.first.lanesLog + p.second.lanesLog ≤ p.packedLog)
    (extended bindingPoints : List F128) {message : List F128}
    (hmessage : message.length = 2 ^ p.packedLog) {f : Folded}
    (hfirst : f.first.length = p.first.lanesLog) (hsecond : f.second.length = p.second.lanesLog)
    {salt : ℕ → Digest} {height : ℕ}
    (hroot : f.root = secondRoot O p f salt message height) {ps : List ℕ} (hne : ps ≠ [])
    (hinc : ps.Pairwise (· < ·)) (hlt : ∀ position ∈ ps, position < 2 ^ height) :
    ∃ omitted, omittedLane (Bitz.eqTable (· * ·)
          (foldPoint (f.honest (· * ·) p extended bindingPoints message).second)).toList
        = some omitted
      ∧ List.zipWith
          (reconstruct (· * ·) (Bitz.eqTable (· * ·)
            (foldPoint (f.honest (· * ·) p extended bindingPoints message).second)).toList omitted)
          (ps.map fun position =>
            dot (· * ·) (f.honest (· * ·) p extended bindingPoints message).final
              ((NovelBasis.new (· * ·) p.packedLog).weights (· * ·) p.finalLog
                (fieldOfNat position)))
          (ps.map fun position => (secondRow p f message position).eraseIdx omitted)
        = ps.map (secondRow p f message)
      ∧ ((honestOpening O salt (secondRow p f message) height ps).verify
          (f.honest (· * ·) p extended bindingPoints message).root height).runTables O = true := by
  obtain ⟨omitted, homitted, -, hrows⟩ :=
    rebuild_secondRows hfolds extended bindingPoints hmessage hfirst hsecond
  have hroot' : (f.honest (· * ·) p extended bindingPoints message).root = f.root := by
    simp only [Folded.honest]
  refine ⟨omitted, homitted, hrows ps, ?_⟩
  rw [hroot', hroot, secondRoot]
  exact verify_honestOpening O salt (secondRow p f message) hne hinc hlt

end PQZcash.Hinoki.Complete.Opening
