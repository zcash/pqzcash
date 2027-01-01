module

public import PQZcash.Hinoki.Bitz.Claim
public import PQZcash.Hinoki.Soundness.Composition.Verifier.OwnQueries.Pallas

@[expose] public section

/-!
# The queries of the BitZ reduction

The BitZ reduction asks only the transcript oracle: the sample of its context, its three primes,
and its blocks of challenges, each behind a proof of work of two queries. A prime is sampled
until a candidate will do, within `attempts` candidates.

* `Bitz.within_challenge`: a block of `c` challenges is at most `2 + c` queries.
* `Bitz.exchangeQueries attempts grid` and `Bitz.within_exchange`: the exchange is within
  `3 * attempts` queries for the primes, and the blocks of the root point, of the layers of the
  product tree over the grid and of the batch of the masks.
* `bitzQueries key attempts` and `queryBound_bitzReductionUsing`: the stage for a key, with the
  sample of the context, for any function for its claim.

## What is proved

The bound, for every key, every bound on the candidates, every input and every path of the
oracles' answers. Every prime is counted at its limit, and every block as if its proof of work
passed.
-/

namespace PQZcash.Hinoki.OwnQueries

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-- The proof of work of the reductions and the opening is two queries: the digest of the
transcript, and the hash of the work. -/
theorem queryBound_checkWork (t : Transcript) (bits : ℕ) (nonce : UInt64) :
    (t.checkWork bits nonce).QueryBound (only .transcript 2) := by
  unfold Transcript.checkWork
  refine queryBound_mono (queryBound_bind (queryBound_hashInContext _) fun _ =>
    queryBound_bind (queryBound_hashInContext _) fun _ => queryBound_pure _) ?_
  budget

namespace Bitz

/-- The invariant of the BitZ reduction's steps: none. -/
abbrev Any (_ : Hinoki.Bitz.Exchange) : Prop := True

/-- Reading a message makes no query. -/
theorem within_read (length : ℕ) : Within Any (Hinoki.Bitz.read length) 0 fun _ => True := by
  unfold Hinoki.Bitz.read
  apply Within.weaken
  · apply within_bind within_get
    intro _ _
    show Within _ _ 0 _
    split
    · exact within_bind (within_set (I := Any) trivial) fun _ _ => within_ret
    · exact within_refuse
  · budget

/-- Reading a field element makes no query. -/
theorem within_field : Within Any Hinoki.Bitz.field 0 fun _ => True := by
  unfold Hinoki.Bitz.field
  exact (within_bind (within_read _) fun _ _ => within_ret).weaken (by budget)

/-- Reading an integer makes no query. -/
theorem within_integer (width : ℕ) : Within Any (Hinoki.Bitz.integer width) 0 fun _ => True := by
  unfold Hinoki.Bitz.integer
  exact (within_bind (within_read _) fun _ _ => within_ret).weaken (by budget)

/-- Sampling `count` field elements is `count` samples. -/
theorem within_fields (count : ℕ) :
    Within Any (Hinoki.Bitz.fields count) (only .transcript count) fun _ => True := by
  induction count with
  | zero =>
    rw [Hinoki.Bitz.fields]
    exact within_ret.weaken (by budget)
  | succ count ih =>
    rw [Hinoki.Bitz.fields]
    apply Within.weaken
    · apply within_bind within_get
      intro _ _
      apply within_bind (within_lift' (queryBound_sample _ _ _))
      rintro ⟨bytes, sampled⟩ _
      apply within_bind (within_set (I := Any) trivial)
      intro _ _
      exact within_bind ih fun _ _ => within_ret
    · budget

/-- **A block of `coordinates` challenges** is at most `2 + coordinates` queries: its proof of
work, and the samples. -/
theorem within_challenge (coordinates : ℕ) :
    Within Any (Hinoki.Bitz.challenge coordinates) (only .transcript (2 + coordinates))
      fun _ => True := by
  unfold Hinoki.Bitz.challenge
  split
  · exact within_ret.weaken (by budget)
  · apply Within.weaken
    · apply within_bind within_get
      intro _ _
      show Within _ _ (only .transcript (2 + coordinates)) _
      split
      · apply Within.weaken
        · apply within_bind (within_liftM (queryBound_checkWork _ _ _))
          intro _ _
          show Within _ _ (only .transcript coordinates) _
          split
          · exact (within_bind (within_set (I := Any) trivial) fun _ _ =>
              within_fields coordinates).weaken (by budget)
          · exact within_throw
        · budget
      · exact within_refuse
    · budget

/-- One challenge behind its proof of work is three queries. -/
theorem within_scalar : Within Any Hinoki.Bitz.scalar (only .transcript 3) fun _ => True := by
  unfold Hinoki.Bitz.scalar
  exact (within_bind (within_challenge 1) fun _ _ => within_ret).weaken (by budget)

/-- **A prime is at most `attempts` samples.** -/
theorem within_prime (earlier : List ℕ) (attempts : ℕ) :
    Within Any (Hinoki.Bitz.prime earlier attempts) (only .transcript attempts)
      fun _ => True := by
  induction attempts with
  | zero =>
    rw [Hinoki.Bitz.prime]
    exact within_refuse
  | succ attempts ih =>
    rw [Hinoki.Bitz.prime]
    apply Within.weaken
    · apply within_bind within_get
      intro _ _
      apply within_bind (within_lift' (queryBound_sample _ _ _))
      rintro ⟨bytes, sampled⟩ _
      dsimp only
      show Within _ _ (only .transcript attempts) _
      split
      · exact (within_bind (within_set (I := Any) trivial) fun _ _ => within_ret).weaken (by budget)
      · exact (within_bind (within_set (I := Any) trivial) fun _ _ => ih).weaken (by budget)
    · budget

/-- `count` primes are at most `count * attempts` samples. -/
theorem within_primes (attempts count : ℕ) (found : List ℕ) :
    Within Any (Hinoki.Bitz.primes attempts count found)
      (only .transcript (count * attempts)) fun _ => True := by
  induction count generalizing found with
  | zero =>
    rw [Hinoki.Bitz.primes]
    exact within_ret.weaken (by budget)
  | succ count ih =>
    rw [Hinoki.Bitz.primes]
    exact (within_bind (within_prime found attempts) fun _ _ => ih _).weaken (by budget)

/-- A round of the product tree is one challenge behind its proof of work. -/
theorem within_round : Within Any Hinoki.Bitz.round (only .transcript 3) fun _ => True := by
  unfold Hinoki.Bitz.round
  exact (within_bind within_field fun _ _ => within_bind within_field fun _ _ =>
    within_bind within_scalar fun _ _ => within_ret).weaken (by budget)

/-- `count` rounds are three queries each. -/
theorem within_rounds (count : ℕ) :
    Within Any (Hinoki.Bitz.rounds count) (only .transcript (3 * count)) fun _ => True := by
  induction count with
  | zero =>
    rw [Hinoki.Bitz.rounds]
    exact within_ret.weaken (by budget)
  | succ count ih =>
    rw [Hinoki.Bitz.rounds]
    exact (within_bind within_round fun _ _ => within_bind ih fun _ _ => within_ret).weaken
      (by budget)

/-- **A layer of `count` rounds** is its rounds, the challenge of the sacrifice and the challenge
that joins the children. -/
theorem within_layer (count : ℕ) :
    Within Any (Hinoki.Bitz.layer count) (only .transcript (3 * count + 6)) fun _ => True := by
  unfold Hinoki.Bitz.layer
  apply Within.weaken
  · apply within_bind (within_rounds count)
    intro _ _
    apply within_bind within_field
    intro _ _
    apply within_bind within_field
    intro _ _
    apply within_bind within_scalar
    intro _ _
    show Within _ _ (only .transcript 3) _
    split
    · exact within_refuse
    · exact (within_bind within_field fun _ _ => within_bind within_field fun _ _ =>
        within_bind within_scalar fun _ _ => within_ret).weaken (by budget)
  · budget

/-- Layers are their rounds and two challenges each. -/
theorem within_layers (counts : List ℕ) :
    Within Any (Hinoki.Bitz.layers counts)
      (only .transcript (3 * counts.sum + 6 * counts.length)) fun _ => True := by
  induction counts with
  | nil =>
    rw [Hinoki.Bitz.layers]
    exact within_ret.weaken (by budget)
  | cons count counts ih =>
    rw [Hinoki.Bitz.layers]
    exact (within_bind (within_layer count) fun _ _ => within_bind ih fun _ _ =>
      within_ret).weaken (by budget)

/-- Reading integers makes no query. -/
theorem within_integers (width bound count : ℕ) :
    Within Any (Hinoki.Bitz.integers width bound count) 0 fun _ => True := by
  induction count with
  | zero =>
    rw [Hinoki.Bitz.integers]
    exact within_ret
  | succ count ih =>
    rw [Hinoki.Bitz.integers]
    apply Within.weaken
    · apply within_bind (within_integer width)
      intro _ _
      show Within _ _ 0 _
      split
      · exact within_refuse
      · exact (within_bind ih fun _ _ => within_ret).weaken (by budget)
    · budget

/-- **The queries of the BitZ exchange** over a grid, with `attempts` candidates for a prime at
most: three primes, the block of the root point, the layers of the product tree and the block
that batches the masks. -/
def exchangeQueries (attempts : ℕ) (grid : Grid) : ℕ :=
  3 * attempts + (2 + (grid.logColumns + 2))
    + (3 * (Hinoki.Bitz.layerRounds grid).sum + 6 * (Hinoki.Bitz.layerRounds grid).length)
    + (2 + 4 * (grid.logRows + 1))

/-- **The BitZ exchange is within its count**, for every state. -/
theorem within_exchange (attempts : ℕ) (layout : BitzLayout) (fits : List ℕ → Bool) :
    Within Any (Hinoki.Bitz.exchange attempts layout fits)
      (only .transcript (exchangeQueries attempts layout.grid)) fun _ => True := by
  unfold Hinoki.Bitz.exchange
  apply Within.weaken
  · apply within_bind (within_integers _ _ _)
    intro _ _
    apply within_bind (within_integers _ _ _)
    intro _ _
    apply within_bind (within_primes attempts 3 [])
    intro _ _
    apply within_bind (within_integers _ _ _)
    intro _ _
    show Within _ _ (only .transcript ((2 + (layout.grid.logColumns + 2))
      + (3 * (Hinoki.Bitz.layerRounds layout.grid).sum
        + 6 * (Hinoki.Bitz.layerRounds layout.grid).length)
      + (2 + 4 * (layout.grid.logRows + 1)))) _
    split
    · exact within_refuse
    · apply Within.weaken
      · apply within_bind (within_challenge _)
        intro _ _
        apply within_bind (within_layers _)
        intro _ _
        apply within_bind (within_challenge _)
        intro _ _
        apply within_bind within_get
        intro _ _
        show Within _ _ 0 _
        split
        · exact within_ret
        · exact within_refuse
      · budget
  · unfold exchangeQueries
    budget

/-- The exchange of the reduction from the circuit transcript: the sample of the context, and
the exchange. -/
theorem queryBound_runExchange (attempts : ℕ) (layout : BitzLayout) (fits : List ℕ → Bool)
    (frame : Vector UInt8 6) (compactWork : Bool) (proof : Proof) (circuit : Transcript) :
    (Hinoki.Bitz.runExchange attempts layout fits frame compactWork proof circuit).QueryBound
      (only .transcript (1 + exchangeQueries attempts layout.grid)) := by
  unfold Hinoki.Bitz.runExchange
  refine queryBound_mono (queryBound_bind (queryBound_sample _ _ _) fun p => ?_)
    (le_of_eq (only_add _ _ _))
  exact queryBound_mono (queryBound_bind ((within_exchange _ _ _).queryBound trivial) fun _ =>
    queryBound_pure _) (by budget)

end Bitz

/-- **The queries of the BitZ reduction for a key**, with `attempts` candidates for a prime at
most: none for a key without a layout, and the sample of the context and the exchange over the
layout's grid for one with it. -/
def bitzQueries (key : Key) (attempts : ℕ) : ℕ :=
  match key.bitz? with
  | none => 0
  | some layout => 1 + Bitz.exchangeQueries attempts layout.grid

/-- **The BitZ reduction for a key is within its count**, for every input and every function
for its claim. -/
theorem queryBound_bitzReductionUsing (key : Key)
    (claimOf : BitzLayout → Hinoki.Bitz.Inputs → Hinoki.Bitz.Messages → Hinoki.Bitz.SumClaim)
    (attempts : ℕ) (pallas : Hinoki.Pallas.Claim) (terminal : Hinoki.BitSumcheck.Terminal)
    (proof : Proof) (circuit : Transcript) :
    (key.bitzReductionUsing claimOf attempts pallas terminal proof circuit).QueryBound
      (only .transcript (bitzQueries key attempts)) := by
  unfold Key.bitzReductionUsing bitzQueries
  cases key.bitz? with
  | none => exact queryBound_mono (queryBound_pure _) (by budget)
  | some layout =>
    dsimp only
    exact queryBound_mono (queryBound_bind (Bitz.queryBound_runExchange _ _ _ _ _ _ _) fun _ =>
      queryBound_pure _) (by budget)

end PQZcash.Hinoki.OwnQueries
