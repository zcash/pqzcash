module

public import PQZcash.Hinoki.Complete.OpeningStream
public import PQZcash.Hinoki.Complete.OpeningMask

@[expose] public section

/-!
# The opening's exchange on the stream, for an honest prover

The opening's exchange (`Beep.exchange`) reads, after its header: a proof of work and the first
batch, the folds of the first level, the second root with the points that bind the second level
and the prover's evaluations there, the queries of the first level, the batch between the levels,
the folds of the second level and the final message, which it tests (`Folded.opens`), and the
queries of the second level, with the rows that it rebuilds. Then nothing may be left.

`Prover.exchange` is an honest prover for it, for a committed message, the rows of the code of
the message and of the message after the first level's folds with their salts, and the nonces.
Its messages are those of `Beep.Folded.honest` of what the exchange reads
(`honest_folded`), so the final test passes, and the Merkle checks of the two levels accept at
the positions that the verifier samples.

## What is proved, and what is not

`honest_exchange`: the exchange accepts the honest prover's stream and leaves nothing of it,
under the conditions of the run (each nonce passes at the transcript that the run reaches, the
very first fold challenge is not zero, and the positions of each level are found within the
limit on samples), if the packed claim holds of the message, the claim's binding values are the
message's evaluations at the binding points, and the claim's root is the honest commitment.

`runExchange_accepts` is the same for `Beep.runExchange`, after the header and for the binding
points that the witness binding samples, if the claim's weights extend. `Key.beepOpening_accepts`
is the verifier's opening for a key (`F128.mulFast`, BLAKE3's mixer, the verifier's bounds), for
the message that hides the data words under the prover's pads, if the ring switch's claim holds
of the data words (`Packing.PackedHolds`).

That the claim's weights extend (`Mask.extend`) is a hypothesis: it is the verifier's own test, and
it holds of the weights that the ring switch leaves if BLAKE3's mixer finds each scale within the
four reads of the verifier's bound (`extend_of_findsScalesOf` gives it from `Key.FindsScalesOf`).
That the two levels of a key's policy have a power of two of positions and ask for one position at
least is a computed check of the policy (`Policy.levelsCheck`).
-/

namespace PQZcash.Hinoki.Complete.Opening

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Merkle PQZcash.Hinoki.Beep
open PQZcash.Hinoki.Complete.BeepStream
open RingSwitch (PackedClaim)

/-- The rows of the code of the message after the given folds, in `2 ^ finalLog` rows of
`2 ^ second.lanesLog` lanes: the rows of the second level's commitment. -/
def rowsAfter (p : Policy) (folds : List Fold) (message : List F128) : ℕ → List F128 :=
  codeRow (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.finalLog (2 ^ p.second.lanesLog)
    (bindAll (· * ·) (foldPoint folds) message)

/-- The rows of the second level of an exchange are those after its first level's folds. -/
theorem secondRow_eq (p : Policy) (f : Folded) (message : List F128) :
    secondRow p f message = rowsAfter p f.first message := rfl

/-- **The honest prover's messages of an exchange are `Folded.honest` of them**, if its folds are
`honestFolds` of themselves, its evaluations at the points that bind the second level are the
folded message's, its opening of the first level is the honest one, and its final message is the
message after all the folds. -/
theorem honest_folded (O : blake3.Tables) {p : Policy} {extended bindingPoints message : List F128}
    {f : Folded} {salt : ℕ → Digest} {height : ℕ} {ps : List ℕ}
    (hfirst : f.first = honestFolds (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
      (some (p.first.lanesLog - 1))
      (batchWeights (· * ·) extended f.batch (bindingPoints.map
        (interleavedWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
          p.first.lanesLog))) message f.first)
    (hpins : f.pinClaims = f.pinPoints.map fun z => dot (· * ·)
      (bindAll (· * ·) (foldPoint f.first) message)
      ((NovelBasis.new (· * ·) p.packedLog).weights (· * ·) p.secondLog z))
    (hopening : f.opening = honestOpening O salt (firstRow p message) height ps)
    (hsecond : f.second = honestFolds (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.secondLog none
      (joinWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.secondLog
        (foldsWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
          (some (p.first.lanesLog - 1))
          (batchWeights (· * ·) extended f.batch (bindingPoints.map
            (interleavedWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
              p.first.lanesLog))) f.first)
        f.join f.pinPoints (f.opening.rows.map (·.position)))
      (bindAll (· * ·) (foldPoint f.first) message) f.second)
    (hfinal : f.final = bindAll (· * ·) (foldPoint f.second)
      (bindAll (· * ·) (foldPoint f.first) message)) :
    f.honest (· * ·) p extended bindingPoints message = f := by
  have hopen := opening_honest p extended bindingPoints message hopening
  have h1 : (f.honest (· * ·) p extended bindingPoints message).first = f.first := by
    simp only [Folded.honest]
    exact hfirst.symm
  have h3 : (f.honest (· * ·) p extended bindingPoints message).pinClaims = f.pinClaims := by
    simp only [Folded.honest]
    exact hpins.symm
  have h4 : (f.honest (· * ·) p extended bindingPoints message).second = f.second := by
    simp only [Folded.honest]
    rw [← hfirst, List.map_map]
    exact hsecond.symm
  have h5 : (f.honest (· * ·) p extended bindingPoints message).final = f.final := by
    simp only [Folded.honest]
    exact hfinal.symm
  calc f.honest (· * ·) p extended bindingPoints message
      = { batch := f.batch, first := (f.honest (· * ·) p extended bindingPoints message).first
          root := f.root, pinPoints := f.pinPoints
          pinClaims := (f.honest (· * ·) p extended bindingPoints message).pinClaims
          opening := (f.honest (· * ·) p extended bindingPoints message).opening
          join := f.join, second := (f.honest (· * ·) p extended bindingPoints message).second
          final := (f.honest (· * ·) p extended bindingPoints message).final } := rfl
    _ = f := by rw [h1, h3, hopen, h4, h5]

/-! ## The prover -/

/-- **The rest of an honest prover's exchange, from the second level's folds on**: the second
level's folds for the weights that the batch between the levels leaves, the final message, and
the queries of the second level with the lanes that the rows do not leave out. -/
def Prover.secondPart (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) (attempts : ℕ)
    (p : Policy) (second : Security) (claim : PackedClaim)
    (extended bindingPoints message : List F128)
    (salt : ℕ → Digest) (batch : List F128) (firstFolds : List Fold) (root : Digest)
    (pinPoints pinClaims : List F128) (firstOpening : Merkle.Opening) (join : List F128) :
    BeepStream.Prover Messages :=
  (Prover.folds O nonce second.foldWork second.batchWork (NovelBasis.new (· * ·) p.packedLog)
      (foldSamples second p.secondLog p.second.lanesLog) false p.secondLog none
      (joinWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.secondLog
        (foldsWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
          (some (p.first.lanesLog - 1))
          (batchWeights (· * ·) extended batch (Analysis.pins p bindingPoints))
          firstFolds)
        join pinPoints (firstOpening.rows.map (·.position)))
      (bindAll (· * ·) (foldPoint firstFolds) message)).bind fun secondFolds =>
    (BeepStream.Prover.fields (bindAll (· * ·) (foldPoint secondFolds)
        (bindAll (· * ·) (foldPoint firstFolds) message))).bind fun final =>
      match omittedLane (Bitz.eqTable (· * ·) (foldPoint secondFolds)).toList with
      | none => BeepStream.Prover.pure
          { folded := { batch := batch, first := firstFolds, root := root, pinPoints := pinPoints
                        pinClaims := pinClaims, opening := firstOpening, join := join
                        second := secondFolds, final := final }
            opening := { rows := [], siblings := [] } }
      | some omitted =>
        (Prover.queries O nonce attempts p.queryWork second root (foldPoint secondFolds)
            (Folded.secondClaim (· * ·) claim.target claim.bindingValues
              { batch := batch, first := firstFolds, root := root, pinPoints := pinPoints
                pinClaims := pinClaims, opening := firstOpening, join := join
                second := secondFolds, final := final })
            (fun indices => Prover.finalRows (Bitz.eqTable (· * ·) (foldPoint secondFolds)).toList
              omitted
              (indices.map fun position => dot (· * ·) final
                ((NovelBasis.new (· * ·) p.packedLog).weights (· * ·) p.finalLog
                  (fieldOfNat position)))
              (indices.map fun position =>
                (rowsAfter p firstFolds message position).eraseIdx omitted))
            (rowsAfter p firstFolds message) salt).bind fun secondOpening =>
          BeepStream.Prover.pure
            { folded := { batch := batch, first := firstFolds, root := root, pinPoints := pinPoints
                          pinClaims := pinClaims, opening := firstOpening, join := join
                          second := secondFolds, final := final }
              opening := secondOpening }

/-- **An honest prover for the opening's exchange**, for the committed message, the salts of the
rows of the two levels, and the nonces: the messages of `Folded.honest` for what the exchange
samples, the second root of the honest commitment, the honest openings at the sampled positions,
and the nonces. -/
def Prover.exchange (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) (attempts : ℕ)
    (p : Policy) (first second : Security) (claim : PackedClaim)
    (extended bindingPoints message : List F128) (firstSalt secondSalt : ℕ → Digest) :
    BeepStream.Prover Messages :=
  (BeepStream.Prover.work O nonce first.batchWork).bind fun _ =>
    (BeepStream.Prover.points O (bindingPoints.length + 1)).bind fun batch =>
      (Prover.folds O nonce first.foldWork first.batchWork (NovelBasis.new (· * ·) p.packedLog)
          (foldSamples first p.packedLog p.first.lanesLog) true p.packedLog
          (some (p.first.lanesLog - 1))
          (batchWeights (· * ·) extended batch (Analysis.pins p bindingPoints))
          message).bind fun firstFolds =>
        (BeepStream.Prover.hashes [tree O (rowLeaf O secondSalt (rowsAfter p firstFolds message))
            second.positions.log2 0]).bind fun roots =>
          (BeepStream.Prover.points O (second.bindingSamples p.secondLog)).bind fun pinPoints =>
            (BeepStream.Prover.fields (pinPoints.map fun z => dot (· * ·)
                (bindAll (· * ·) (foldPoint firstFolds) message)
                ((NovelBasis.new (· * ·) p.packedLog).weights (· * ·) p.secondLog z))).bind
              fun pinClaims =>
              (Prover.queries O nonce attempts p.queryWork first claim.root (foldPoint firstFolds)
                  (firstClaim (· * ·) claim.target claim.bindingValues batch firstFolds)
                  (Prover.firstRows (firstRow p message)) (firstRow p message) firstSalt).bind
                fun firstOpening =>
                (BeepStream.Prover.work O nonce second.batchWork).bind fun _ =>
                  (BeepStream.Prover.points O
                      (1 + pinClaims.length + firstOpening.rows.length)).bind fun join =>
                    Prover.secondPart O nonce attempts p second claim extended bindingPoints message
                      secondSalt batch firstFolds (roots.headD (Vector.replicate 32 0)) pinPoints
                      pinClaims firstOpening join

/-! ## The laws -/

/-- The reader of as many field elements as a list has reads an honest prover's image of it. -/
theorem honest_fields_map {α : Type} (O : blake3.Tables) (l : List α) (g : α → F128) :
    Honest O (Beep.fields l.length) (BeepStream.Prover.fields (l.map g)) := by
  have h := honest_fields O (l.map g)
  rwa [List.length_map] at h

/-- **What the honest queries of a level open** is the honest opening at the positions that the
verifier sampled, under the condition of the run, if the rows that `rowsP` gives are those of
`row`. -/
theorem value_queries (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64)
    (attempts queryWork : ℕ) (security : Security) (root : Digest) (foldPoint : List F128)
    (claim : F128) {rowsP : List ℕ → BeepStream.Prover (List (List F128))}
    {row : ℕ → List F128} (salt : ℕ → Digest)
    (hvalue : ∀ indices, indices.length = security.queries → ∀ e,
      (rowsP indices e).value = indices.map row) (e : Exchange)
    (hok : (Prover.queries O nonce attempts queryWork security root foldPoint claim rowsP row salt
      e).ok) :
    ∃ ps, (Prover.queries O nonce attempts queryWork security root foldPoint claim rowsP row salt
      e).value = honestOpening O salt row security.positions.log2 ps := by
  simp only [Prover.queries, BeepStream.Prover.bind, BeepStream.Prover.pure,
    BeepStream.Prover.modify, BeepStream.Prover.hashes, BeepStream.Prover.lift] at hok ⊢
  obtain ⟨-, hpos, -⟩ := hok
  have hlen := length_positions O security.positions security.queries attempts []
    (BeepStream.Prover.work O nonce queryWork e).next (Nat.zero_le _) hpos
  refine ⟨(BeepStream.Prover.positions O security.positions security.queries [] attempts
    (BeepStream.Prover.work O nonce queryWork e).next).value, ?_⟩
  rw [hvalue _ hlen, openedRows_map]
  rfl

/-- **The exchange from the second level's folds on**, as `Beep.exchange` runs it, for what it
read before them. -/
def secondStep (attempts : ℕ) (p : Policy) (second : Security) (claim : PackedClaim)
    (extended bindingPoints : List F128) (batch : List F128) (firstFolds : List Fold)
    (roots : List Digest) (pinPoints pinClaims : List F128) (firstOpening : Merkle.Opening)
    (join : List F128) : Beep.Step Messages :=
  folds second.foldWork second.batchWork (foldSamples second p.secondLog p.second.lanesLog) false
    >>= fun secondFolds =>
    Beep.fields (2 ^ p.finalLog) >>= fun final =>
      let folded : Folded :=
        { batch := batch, first := firstFolds
          root := roots.headD (Vector.replicate 32 0)
          pinPoints := pinPoints, pinClaims := pinClaims
          opening := firstOpening, join := join, second := secondFolds
          final := final }
      if !folded.opens (· * ·) p claim extended bindingPoints then
        refuseFor .equation
      else
        Beep.queries attempts p.queryWork second folded.root
          (foldPoint secondFolds)
          (folded.secondClaim (· * ·) claim.target claim.bindingValues)
          (fun indices =>
            finalRows (· * ·) (Bitz.eqTable (· * ·) (foldPoint secondFolds)).toList
              (indices.map fun position =>
                dot (· * ·) final
                  ((NovelBasis.new (· * ·) p.packedLog).weights (· * ·) p.finalLog
                    (fieldOfNat position))))
          >>= fun secondOpening =>
          get >>= fun e =>
            if e.bytes.isEmpty then
              Pure.pure { folded := folded, opening := secondOpening }
            else refuseFor .leftover

/-- **The exchange from the second level's folds on accepts an honest prover**, if what it read
before is an honest prover's: the first level's folds are `honestFolds` of themselves, the
evaluations that bind the second level are the folded message's, the opening of the first level is
the honest one, and the second root is the root of the honest commitment. The conditions are those
of `honest_exchange`. -/
theorem honest_secondPart (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) (attempts : ℕ)
    {p : Policy} (hfolds : p.first.lanesLog + p.second.lanesLog ≤ p.packedLog)
    {second : Security} (hpow2 : second.positions = 2 ^ second.positions.log2)
    (hq2 : 0 < second.queries) {claim : PackedClaim} {extended bindingPoints message : List F128}
    (hextended : extended.length = 2 ^ p.packedLog) (hmessage : message.length = 2 ^ p.packedLog)
    (hholds : HoldsOf extended claim.target message)
    (hbinding : evaluationsAt p bindingPoints message = bindingClaims claim.bindingValues)
    {firstSalt secondSalt : ℕ → Digest} {batch : List F128} {firstFolds : List Fold}
    (hfirstFolds : firstFolds = honestFolds (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
      (some (p.first.lanesLog - 1))
      (batchWeights (· * ·) extended batch (Analysis.pins p bindingPoints))
      message firstFolds)
    (hfirstLength : firstFolds.length = p.first.lanesLog) {roots : List Digest}
    (hroots : roots.headD (Vector.replicate 32 0)
      = tree O (rowLeaf O secondSalt (rowsAfter p firstFolds message)) second.positions.log2 0)
    {pinPoints pinClaims : List F128}
    (hpins : pinClaims = pinPoints.map fun z => dot (· * ·)
      (bindAll (· * ·) (foldPoint firstFolds) message)
      ((NovelBasis.new (· * ·) p.packedLog).weights (· * ·) p.secondLog z))
    {firstOpening : Merkle.Opening} {height : ℕ} {ps : List ℕ}
    (hopening : firstOpening = honestOpening O firstSalt (firstRow p message) height ps)
    (join : List F128) (e : Exchange) :
    HonestRest O (secondStep attempts p second claim extended bindingPoints batch firstFolds roots
        pinPoints pinClaims firstOpening join)
      (Prover.secondPart O nonce attempts p second claim extended bindingPoints message secondSalt
        batch firstFolds (roots.headD (Vector.replicate 32 0)) pinPoints pinClaims firstOpening
        join) e [] := by
  unfold secondStep Prover.secondPart
  refine honestRest_bind (honest_folds O nonce _ _ _ _ false _ _ _ _ _) fun _ => ?_
  generalize hS : Prover.folds O nonce second.foldWork second.batchWork
    (NovelBasis.new (· * ·) p.packedLog) (foldSamples second p.secondLog p.second.lanesLog) false
    p.secondLog none
    (joinWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.secondLog
      (foldsWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
        (some (p.first.lanesLog - 1))
      (batchWeights (· * ·) extended batch (Analysis.pins p bindingPoints))
        firstFolds)
      join pinPoints (firstOpening.rows.map (·.position)))
    (bindAll (· * ·) (foldPoint firstFolds) message) e = S
  have hsecondFolds := value_folds O nonce second.foldWork second.batchWork
    (NovelBasis.new (· * ·) p.packedLog) (foldSamples second p.secondLog p.second.lanesLog) false
    p.secondLog none
    (joinWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.secondLog
      (foldsWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
        (some (p.first.lanesLog - 1))
      (batchWeights (· * ·) extended batch (Analysis.pins p bindingPoints))
        firstFolds)
      join pinPoints (firstOpening.rows.map (·.position)))
    (bindAll (· * ·) (foldPoint firstFolds) message) e
  have hsecondLength := length_folds O nonce second.foldWork second.batchWork
    (NovelBasis.new (· * ·) p.packedLog) (foldSamples second p.secondLog p.second.lanesLog) false
    p.secondLog none
    (joinWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.secondLog
      (foldsWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
        (some (p.first.lanesLog - 1))
      (batchWeights (· * ·) extended batch (Analysis.pins p bindingPoints))
        firstFolds)
      join pinPoints (firstOpening.rows.map (·.position)))
    (bindAll (· * ·) (foldPoint firstFolds) message) e
  rw [hS] at hsecondFolds hsecondLength
  rw [length_foldSamples] at hsecondLength
  have hfinalLen : (bindAll (· * ·) (foldPoint S.value)
      (bindAll (· * ·) (foldPoint firstFolds) message)).length = 2 ^ p.finalLog := by
    have hp1 : (foldPoint firstFolds).length = p.first.lanesLog := by
      rw [foldPoint, List.length_map, hfirstLength]
    have hp2 : (foldPoint S.value).length = p.second.lanesLog := by
      rw [foldPoint, List.length_map, hsecondLength]
    have hinner := length_bindAll (foldPoint firstFolds) (by omega) hmessage
    rw [length_bindAll (foldPoint S.value) (log := p.packedLog - (foldPoint firstFolds).length)
      (by omega) hinner, hp1, hp2, Policy.finalLog]
    congr 1
    omega
  have hfinal := honest_fields O (bindAll (· * ·) (foldPoint S.value)
    (bindAll (· * ·) (foldPoint firstFolds) message))
  rw [hfinalLen] at hfinal
  refine honestRest_bind (hfinal _) fun _ => ?_
  set F : Folded :=
    { batch := batch, first := firstFolds, root := roots.headD (Vector.replicate 32 0)
      pinPoints := pinPoints, pinClaims := pinClaims, opening := firstOpening, join := join
      second := S.value
      final := (BeepStream.Prover.fields (bindAll (· * ·) (foldPoint S.value)
        (bindAll (· * ·) (foldPoint firstFolds) message)) S.next).value }
    with hF
  have hhonest : F.honest (· * ·) p extended bindingPoints message = F :=
    honest_folded O (f := F) hfirstFolds hpins hopening hsecondFolds rfl
  have hopens : F.opens (· * ·) p claim extended bindingPoints = true := by
    have h := Folded.opens_honest hfolds hextended hmessage hholds hbinding (f := F) hfirstLength
      hsecondLength
    rwa [hhonest] at h
  simp only [hopens, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨omitted, homit, hlenRow, hrebuild⟩ :=
    rebuild_secondRows hfolds extended bindingPoints hmessage (f := F) hfirstLength hsecondLength
  rw [hhonest] at homit hlenRow hrebuild
  change omittedLane (Bitz.eqTable (· * ·) (foldPoint S.value)).toList = some omitted at homit
  simp only [homit]
  refine honestRest_bind (honest_queries O nonce attempts p.queryWork hpow2 hq2 _ _
    (root := F.root) (row := rowsAfter p firstFolds message) (salt := secondSalt) hroots
    (fun indices _ => honest_finalRows O homit (by simp) (fun r hr => by
      obtain ⟨position, -, rfl⟩ := List.mem_map.mp hr
      exact hlenRow position))
    (fun indices _ e' => hrebuild indices) _) fun _ => ?_
  exact honestRest_leftover O _ _

/-- Every row of the code of a message has a lane for each of its lanes. -/
theorem length_codeRow (basis : NovelBasis) (rowsLog lanes : ℕ) (message : List F128)
    (position : ℕ) : (codeRow (· * ·) basis rowsLog lanes message position).length = lanes := by
  simp [codeRow]

/-- **The opening's exchange accepts an honest prover's stream.** Fix the oracles, a message of
`2 ^ packedLog` words of which the packed claim holds with the extended weights, whose evaluations
at the binding points are the claim's binding values, and salts for the rows of the two levels;
let the claim's root be the root of the honest commitment to the rows of the code of the message.
For a policy whose folds leave a message and two levels whose numbers of positions are powers of
two and that ask for one position at least, the exchange accepts the stream that the honest prover
writes, and leaves none of it, under the conditions of the run (`Sent.ok`): each nonce passes at
the transcript that the run reaches, the very first fold challenge is not zero, and the positions
of each level are found within the limit on samples. -/
theorem honest_exchange (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) (attempts : ℕ)
    {p : Policy} (hfolds : p.first.lanesLog + p.second.lanesLog ≤ p.packedLog)
    {first second : Security}
    (hpow1 : first.positions = 2 ^ first.positions.log2) (hq1 : 0 < first.queries)
    (hpow2 : second.positions = 2 ^ second.positions.log2) (hq2 : 0 < second.queries)
    {claim : PackedClaim} {extended bindingPoints message : List F128}
    (hextended : extended.length = 2 ^ p.packedLog) (hmessage : message.length = 2 ^ p.packedLog)
    (hholds : HoldsOf extended claim.target message)
    (hbinding : evaluationsAt p bindingPoints message = bindingClaims claim.bindingValues)
    {firstSalt secondSalt : ℕ → Digest}
    (hroot : claim.root = tree O (rowLeaf O firstSalt (firstRow p message)) first.positions.log2 0)
    (e : Exchange) :
    HonestRest O (exchange (· * ·) attempts p first second claim extended bindingPoints)
      (Prover.exchange O nonce attempts p first second claim extended bindingPoints message
        firstSalt secondSalt) e [] := by
  have hfirstRows := fun (indices : List ℕ) (hlen : indices.length = first.queries) =>
    honest_firstRows O (row := firstRow p message) (lanes := 2 ^ p.first.lanesLog)
      (fun position => length_codeRow _ _ _ _ _) hlen
  unfold exchange Prover.exchange
  refine honestRest_bind (honest_work O nonce _ e) fun _ => ?_
  refine honestRest_bind (honest_points O _ _) fun _ => ?_
  refine honestRest_bind (honest_folds O nonce _ _ _ _ true _ _ _ _ _) fun _ => ?_
  refine honestRest_bind (honest_hashes O [_] _) fun _ => ?_
  refine honestRest_bind (honest_points O _ _) fun _ => ?_
  refine honestRest_bind (honest_fields_map O _ _ _) fun _ => ?_
  refine honestRest_bind (honest_queries O nonce attempts p.queryWork hpow1 hq1 _ _ hroot
    (fun indices hlen => (hfirstRows indices hlen).1)
    (fun indices hlen => (hfirstRows indices hlen).2) _) fun hfirstOk => ?_
  refine honestRest_bind (honest_work O nonce _ _) fun _ => ?_
  refine honestRest_bind (honest_points O _ _) fun _ => ?_
  obtain ⟨ps, hps⟩ := value_queries O nonce attempts p.queryWork first claim.root _ _ firstSalt
    (fun indices hlen => (hfirstRows indices hlen).2) _ hfirstOk
  exact honest_secondPart O nonce attempts hfolds hpow2 hq2 hextended hmessage
    hholds hbinding (value_folds O nonce _ _ _ _ _ _ _ _ _ _)
    (by rw [length_folds, length_foldSamples]) rfl rfl hps _ _

/-! ## The opening on its stream -/

/-- The state of the opening's exchange after its header, as `Beep.runExchange` starts it, without
its stream. -/
def startOf (p : Policy) (claim : PackedClaim) (extended : List F128) : Exchange :=
  { start [] with transcript := (Transcript.new .opening).absorbAll (header p claim extended) }

/-- **The opening accepts an honest prover's stream.** Let the claim's weights extend to the
committed message (`Mask.extend`, with the mixer's stream and the bound on a scale), and let the
stream be what the honest prover writes from the state after the header, for the binding points
that the transcript of the witness binding samples. Under the conditions of `honest_exchange`, and
of its run, `Beep.runExchange` accepts. -/
theorem runExchange_accepts (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64)
    {mixer : Digest → ℕ → Block} {bounds : Bounds} {p : Policy} {first second : Security}
    {claim : PackedClaim} {extended : Array F128}
    (hextend : Mask.extend (· * ·) p.maskLayout (mixer claim.mixerSeed) bounds.scales
      claim.weights = .ok extended)
    (hfolds : p.first.lanesLog + p.second.lanesLog ≤ p.packedLog)
    (hpow1 : first.positions = 2 ^ first.positions.log2) (hq1 : 0 < first.queries)
    (hpow2 : second.positions = 2 ^ second.positions.log2) (hq2 : 0 < second.queries)
    {message : List F128} (hmessage : message.length = 2 ^ p.packedLog)
    (hholds : HoldsOf extended.toList claim.target message)
    (hbinding : evaluationsAt p ((bindingPoints p claim).runTables O).points message
      = bindingClaims claim.bindingValues)
    {firstSalt secondSalt : ℕ → Digest}
    (hroot : claim.root = tree O (rowLeaf O firstSalt (firstRow p message)) first.positions.log2 0)
    {bytes : List UInt8}
    (hbytes : bytes = (Prover.exchange O nonce bounds.samples p first second claim extended.toList
      ((bindingPoints p claim).runTables O).points message firstSalt secondSalt
      (startOf p claim extended.toList)).bytes)
    (hok : (Prover.exchange O nonce bounds.samples p first second claim extended.toList
      ((bindingPoints p claim).runTables O).points message firstSalt secondSalt
      (startOf p claim extended.toList)).ok) :
    ∃ output, (runExchange (· * ·) mixer bounds p first second claim bytes).runTables O
      = .ok output := by
  have hextended : extended.toList.length = 2 ^ p.packedLog := by
    rw [Array.length_toList, Mask.size_extend hextend]
    rfl
  have h := honest_exchange O nonce bounds.samples hfolds hpow1 hq1 hpow2 hq2 hextended hmessage
    hholds hbinding hroot (startOf p claim extended.toList) hok
  rw [List.append_nil, ← hbytes] at h
  unfold runExchange
  rw [hextend]
  simp only [runTables_bind]
  have hres : ((exchange (· * ·) bounds.samples p first second claim extended.toList
      ((bindingPoints p claim).runTables O).points).run
      { start bytes with
        transcript := (Transcript.new .opening).absorbAll (header p claim extended.toList) }
      ).run.runTables O = .ok (_, _) := h
  rw [hres]
  exact ⟨_, rfl⟩

/-! ## The opening of a key -/

/-- **The levels of a policy fit the honest prover's queries**: each level has a power of two of
positions, two at least, and asks for one position at least. -/
def _root_.PQZcash.Hinoki.Beep.Policy.levelsCheck (p : Policy) : Bool :=
  p.firstSecurity.positions == 2 ^ p.firstSecurity.positions.log2
    && decide (2 ≤ p.firstSecurity.positions) && decide (0 < p.firstSecurity.queries)
    && p.secondSecurity.positions == 2 ^ p.secondSecurity.positions.log2
    && decide (2 ≤ p.secondSecurity.positions) && decide (0 < p.secondSecurity.queries)

/-- **What the check of the levels says.** -/
theorem _root_.PQZcash.Hinoki.Beep.Policy.levelsCheck_iff (p : Policy) :
    p.levelsCheck = true ↔
      p.firstSecurity.positions = 2 ^ p.firstSecurity.positions.log2
        ∧ 2 ≤ p.firstSecurity.positions ∧ 0 < p.firstSecurity.queries
        ∧ p.secondSecurity.positions = 2 ^ p.secondSecurity.positions.log2
        ∧ 2 ≤ p.secondSecurity.positions ∧ 0 < p.secondSecurity.queries := by
  simp only [Policy.levelsCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

/-- **The opening of a key accepts an honest prover's stream.** For a key with a policy, let the
ring switch's claim hold of the data words that the prover holds (`Packing.PackedHolds`), as many
as the policy has, and let the claim's weights extend with BLAKE3's mixer within the verifier's
four reads of a scale. The prover commits to the data hidden under its pads
(`honestMessage`); the claim's root is the honest commitment to the rows of the code of that
message, and its binding values are that message's evaluations at the binding points. For a policy
that passes the check of its levels (`Policy.levelsCheck`), if the stream is what the honest
prover writes and the conditions of its run hold, the verifier's opening
(`Key.beepOpening`, with `F128.mulFast`) accepts. -/
theorem Key.beepOpening_accepts (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) {key : Key}
    {p : Policy} (hpolicy : key.policy? = some p) (hlevels : p.levelsCheck = true)
    {claim : PackedClaim} {extended : Array F128}
    (hextend : Mask.extend (· * ·) p.maskLayout (blake3Mixer claim.mixerSeed) bounds.scales
      claim.weights = .ok extended)
    (pad : ℕ → F128) {data : List F128} (hdata : data.length = p.dataWords)
    (hpacked : RingSwitch.Packing.PackedHolds claim.weights claim.target data)
    (hbinding : evaluationsAt p ((bindingPoints p claim).runTables O).points
      (honestMessage p claim.mixerSeed pad data) = bindingClaims claim.bindingValues)
    {firstSalt secondSalt : ℕ → Digest}
    (hroot : claim.root = tree O (rowLeaf O firstSalt
      (firstRow p (honestMessage p claim.mixerSeed pad data))) p.firstSecurity.positions.log2 0)
    {stream : List UInt8}
    (hstream : stream = (Prover.exchange O nonce bounds.samples p p.firstSecurity p.secondSecurity
      claim extended.toList ((bindingPoints p claim).runTables O).points
      (honestMessage p claim.mixerSeed pad data) firstSalt secondSalt
      (startOf p claim extended.toList)).bytes)
    (hok : (Prover.exchange O nonce bounds.samples p p.firstSecurity p.secondSecurity claim
      extended.toList ((bindingPoints p claim).runTables O).points
      (honestMessage p claim.mixerSeed pad data) firstSalt secondSalt
      (startOf p claim extended.toList)).ok) :
    ∃ output, (key.beepOpening claim stream).runTables O = some (.ok output) := by
  obtain ⟨hpow1, -, hq1, hpow2, -, hq2⟩ := (Policy.levelsCheck_iff p).mp hlevels
  obtain ⟨hlength, hholds⟩ := holdsOf_honestMessage hextend pad hdata hpacked
  obtain ⟨output, hrun⟩ := runExchange_accepts O nonce hextend
    (Key.lanesLog_add_le_of_policy? hpolicy) hpow1 hq1 hpow2 hq2 hlength hholds hbinding hroot
    hstream hok
  refine ⟨output, ?_⟩
  unfold PQZcash.Hinoki.Key.beepOpening PQZcash.Hinoki.Key.beepOpeningWithin
  rw [hpolicy]
  simp only [runTables_bind, runTables_pure]
  rw [show (F128.mulFast : F128 → F128 → F128) = (· * ·) from F128.mulFast_eq_mul, hrun]

end PQZcash.Hinoki.Complete.Opening
