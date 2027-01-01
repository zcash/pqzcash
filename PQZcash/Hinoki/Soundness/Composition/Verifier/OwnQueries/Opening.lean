module

public import PQZcash.Hinoki.Beep.Opening
public import PQZcash.Hinoki.Soundness.Composition.Verifier.OwnQueries.Bitz

@[expose] public section

/-!
# The queries of the BEEP opening

The opening asks the transcript oracle, and the two oracles of the Merkle trees: a query for
the salted leaf of each opened row, and a query for each node that the check of a level climbs
to. The positions of a level are sampled until there are enough distinct ones, within
`attempts` samples.

* `Merkle.queryBound_verify`: the check of an opening of at most `k` rows in a tree of height
  `h` is at most `k` queries for the leaves and `h * k` for the nodes, as a height of the climb
  has no more nodes than the height below.
* `Beep.within_positions`: the positions of a level are at most `attempts` samples, and at most
  as many as the level asks for.
* `Beep.within_queries`: the queries of a level: its proof of work, its positions, and the check
  of its rows, of which there are at most as many as the level has queries.
* `Beep.exchangeQueries` and `Beep.within_exchange`: the exchange, with its two levels and their
  folds.
* `openingQueries key attempts` and `queryBound_beepOpeningWithin`: the opening for a key, with
  the two binding points.

## What is proved

The bound, for every key, every bound on the samples of the positions, every input and every
path of the oracles' answers. The positions are counted at their limit, and both levels as if
the opening got to their queries.
-/

namespace PQZcash.Hinoki.OwnQueries

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Merkle

/-- Hashing rows is one query for the salted leaf of each, and gives a node for each. -/
theorem queryBound_hashRows (rows : List Hinoki.Merkle.OpenedRow) :
    (rows.mapM' Hinoki.Merkle.OpenedRow.hash).QueryBound (only .merkleSaltedLeaf rows.length)
      ∧ Post (rows.mapM' Hinoki.Merkle.OpenedRow.hash) fun nodes => nodes.length = rows.length := by
  induction rows with
  | nil => exact ⟨queryBound_mono (queryBound_pure _) (by budget), Post.pure rfl⟩
  | cons row rows ih =>
    have hrow : row.hash.QueryBound (only .merkleSaltedLeaf 1) := by
      unfold Hinoki.Merkle.OpenedRow.hash
      have h : (ask (spec := blake3) Blake3Oracle.merkleSaltedLeaf row.bytes).QueryBound
          (Function.update 0 .merkleSaltedLeaf ((0 : Blake3Oracle → ℕ) .merkleSaltedLeaf + 1)) :=
        QueryBound.query fun r => QueryBound.pure r 0
      refine queryBound_mono (queryBound_bind h fun _ => queryBound_pure _) ?_
      intro j
      cases j <;> simp [only, Function.update]
    refine ⟨queryBound_mono (queryBound_bind hrow fun _ =>
      queryBound_bind ih.1 fun _ => queryBound_pure _) (by budget), ?_⟩
    exact (post_true _).bind fun _ _ => ih.2.bind fun _ h =>
      Post.pure (by simp [h])

/-- Hashing parents is one query for the node of each, and gives a node for each. -/
theorem queryBound_hashParents (parents : List Hinoki.Merkle.Parent) :
    (parents.mapM' Hinoki.Merkle.Parent.hash).QueryBound (only .merkleNode parents.length)
      ∧ Post (parents.mapM' Hinoki.Merkle.Parent.hash)
        fun nodes => nodes.length = parents.length := by
  induction parents with
  | nil => exact ⟨queryBound_mono (queryBound_pure _) (by budget), Post.pure rfl⟩
  | cons parent parents ih =>
    have hparent : parent.hash.QueryBound (only .merkleNode 1) := by
      unfold Hinoki.Merkle.Parent.hash
      have h : (ask (spec := blake3) Blake3Oracle.merkleNode parent.bytes).QueryBound
          (Function.update 0 .merkleNode ((0 : Blake3Oracle → ℕ) .merkleNode + 1)) :=
        QueryBound.query fun r => QueryBound.pure r 0
      refine queryBound_mono (queryBound_bind h fun _ => queryBound_pure _) ?_
      intro j
      cases j <;> simp [only, Function.update]
    refine ⟨queryBound_mono (queryBound_bind hparent fun _ =>
      queryBound_bind ih.1 fun _ => queryBound_pure _) (by budget), ?_⟩
    exact (post_true _).bind fun _ _ => ih.2.bind fun _ h =>
      Post.pure (by simp [h])

/-- A height of the climb has no more parents than nodes. -/
theorem length_pairUp_le : ∀ (nodes : List Hinoki.Merkle.Node) (siblings : List Digest)
    {parents : List Hinoki.Merkle.Parent} {rest : List Digest},
    Hinoki.Merkle.pairUp nodes siblings = some (parents, rest) →
      parents.length ≤ nodes.length
  | [], siblings, parents, rest, h => by
    simp only [Hinoki.Merkle.pairUp, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    simp
  | [n], s :: siblings, parents, rest, h => by
    simp only [Hinoki.Merkle.pairUp, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    simp
  | [_], [], parents, rest, h => by simp [Hinoki.Merkle.pairUp] at h
  | n :: m :: nodes, siblings, parents, rest, h => by
    rw [Hinoki.Merkle.pairUp.eq_def] at h
    simp only at h
    split at h
    · obtain ⟨⟨parents', rest'⟩, hrec, heq⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at heq
      rw [← heq.1]
      have := length_pairUp_le nodes siblings hrec
      simp only [List.length_cons]
      omega
    · split at h
      · simp at h
      · obtain ⟨⟨parents', rest'⟩, hrec, heq⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at heq
        rw [← heq.1]
        simp only [List.length_cons]
        have h' : parents'.length ≤ nodes.length + 1 := length_pairUp_le (m :: nodes) _ hrec
        omega

/-- **The climb of `height` heights from at most `k` nodes** is at most `height * k` queries for
the nodes. -/
theorem queryBound_climb (height : ℕ) {nodes : List Hinoki.Merkle.Node} {k : ℕ}
    (hk : nodes.length ≤ k) (siblings : List Digest) :
    (Hinoki.Merkle.climb height nodes siblings).QueryBound (only .merkleNode (height * k)) := by
  induction height generalizing nodes siblings with
  | zero =>
    rw [Hinoki.Merkle.climb]
    exact queryBound_mono (queryBound_pure _) (by budget)
  | succ height ih =>
    rw [Hinoki.Merkle.climb]
    split
    · exact queryBound_mono (queryBound_pure _) (by budget)
    · rename_i parents rest hpair
      have hparents := length_pairUp_le _ _ hpair
      refine queryBound_mono (queryBound_bind_post (queryBound_hashParents parents).1
        (queryBound_hashParents parents).2 fun nodes' hnodes' => ih (by omega) _) ?_
      refine le_trans (le_of_eq (only_add _ _ _)) (only_mono _ ?_)
      rw [Nat.succ_mul]
      omega

/-- **The check of an opening of at most `k` rows** in a tree of height `height`: a query for
the salted leaf of each row, and at most `height * k` for the nodes. -/
theorem queryBound_verify (o : Hinoki.Merkle.Opening) (root : Digest) (height : ℕ) {k : ℕ}
    (hk : o.rows.length ≤ k) :
    (o.verify root height).QueryBound
      (only .merkleSaltedLeaf k + only .merkleNode (height * k)) := by
  unfold Hinoki.Merkle.Opening.verify
  refine queryBound_mono (queryBound_bind_post (q₂ := only .merkleNode (height * k))
    (queryBound_hashRows o.rows).1 (queryBound_hashRows o.rows).2 fun nodes hnodes => ?_) ?_
  · unfold Hinoki.Merkle.verify
    split
    · refine queryBound_mono (queryBound_bind (q₂ := 0)
        (queryBound_climb height (k := k) (by omega) _) fun r => ?_) (by budget)
      split <;> exact queryBound_pure _
    · exact queryBound_mono (queryBound_pure _) (by budget)
  · budget

end Merkle

namespace Beep

open Hinoki.Beep (Security Policy)

/-- The invariant of the opening's steps: none. -/
abbrev Any (_ : Hinoki.Beep.Exchange) : Prop := True

/-- A refusal for a reason makes no query and accepts nothing. -/
theorem within_refuseFor {α : Type} (reason : Hinoki.Beep.Reason) {q : Blake3Oracle → ℕ}
    {P : α → Prop} : Within Any (Hinoki.Beep.refuseFor reason) q P := fun _ _ =>
  ⟨QueryBound.pure _ _, OwnQueries.Post.pure fun _ _ he => absurd he (by simp)⟩

/-- Reading `count` messages makes no query, and gives `count` of them. -/
theorem within_pieces (width count : ℕ) :
    Within Any (Hinoki.Beep.pieces width count) 0 fun read => read.length = count := by
  unfold Hinoki.Beep.pieces
  apply Within.mono
  · apply within_bind within_get
    intro _ _
    show Within _ _ 0 fun read : List (List UInt8) => read.length = count
    split
    · exact (within_bind (within_set (I := Any) trivial) fun _ _ =>
        within_pure (P := fun read : List (List UInt8) => read.length = count)
          (Hinoki.Beep.length_cut _ _ _)).mono (by budget) fun _ h => h
    · exact within_refuseFor _
  · budget
  · exact fun _ h => h

/-- Reading `count` field elements makes no query, and gives `count` of them. -/
theorem within_fields (count : ℕ) :
    Within Any (Hinoki.Beep.fields count) 0 fun read => read.length = count := by
  unfold Hinoki.Beep.fields
  apply Within.mono
  · exact within_bind (within_pieces 16 count) fun read h =>
      within_pure (P := fun l : List Fields.F128 => l.length = count) (by simp [h])
  · budget
  · exact fun _ h => h

/-- Reading `count` hashes makes no query. -/
theorem within_hashes (count : ℕ) : Within Any (Hinoki.Beep.hashes count) 0 fun _ => True := by
  unfold Hinoki.Beep.hashes
  exact (within_bind (within_pieces 32 count) fun _ _ => within_ret).weaken (by budget)

/-- A proof of work is two queries: the digest of the transcript and the hash of the work. -/
theorem within_work (bits : ℕ) :
    Within Any (Hinoki.Beep.work bits) (only .transcript 2) fun _ => True := by
  unfold Hinoki.Beep.work
  apply Within.weaken
  · apply within_bind within_get
    intro _ _
    show Within _ _ (only .transcript 2) _
    split
    · apply Within.weaken
      · apply within_bind (within_liftM (queryBound_checkWork _ _ _))
        intro _ _
        show Within _ _ 0 _
        split
        · exact within_set trivial
        · exact within_throw
      · budget
    · exact within_refuseFor _
  · budget

/-- Sampling `count` points is `count` samples, and gives `count` of them. -/
theorem within_points (count : ℕ) :
    Within Any (Hinoki.Beep.points count) (only .transcript count)
      fun read => read.length = count := by
  induction count with
  | zero =>
    rw [Hinoki.Beep.points]
    exact (within_pure (P := fun l : List Fields.F128 => l.length = 0) rfl).mono (by budget)
      fun _ h => h
  | succ count ih =>
    rw [Hinoki.Beep.points]
    apply Within.mono
    · apply within_bind within_get
      intro _ _
      apply within_bind (within_liftM (queryBound_sample _ _ _))
      rintro ⟨bytes, sampled⟩ _
      apply within_bind (within_set (I := Any) trivial)
      intro _ _
      exact within_bind ih fun rest h =>
        within_pure (P := fun l : List Fields.F128 => l.length = count + 1) (by simp [h])
    · budget
    · exact fun _ h => h

/-- **The positions of a level** are at most `attempts` samples, and at most `count` of them,
if no more were found before. -/
theorem within_positions (modulus count : ℕ) (found : List ℕ) (attempts : ℕ)
    (hfound : found.length ≤ count) :
    Within Any (Hinoki.Beep.positions modulus count found attempts) (only .transcript attempts)
      fun indices => indices.length ≤ count := by
  induction attempts generalizing found with
  | zero =>
    rw [Hinoki.Beep.positions]
    split
    · exact (within_pure (P := fun l : List ℕ => l.length ≤ count) hfound).mono (by budget)
        fun _ h => h
    · exact within_refuseFor _
  | succ attempts ih =>
    rw [Hinoki.Beep.positions]
    split
    · exact (within_pure (P := fun l : List ℕ => l.length ≤ count) hfound).mono (by budget)
        fun _ h => h
    · rename_i hless
      apply Within.mono
      · apply within_bind within_get
        intro _ _
        apply within_bind (within_liftM (queryBound_sample _ _ _))
        rintro ⟨bytes, sampled⟩ _
        apply within_bind (within_set (I := Any) trivial)
        intro _ _
        exact ih _ (by
          have := Hinoki.Beep.length_insertPosition_le
            (CompPoly.Bytes.ofListLE bytes.toList % modulus) found
          omega)
      · budget
      · exact fun _ h => h

/-- Opened rows are no more than their positions. -/
theorem length_openedRows_le : ∀ (positions : List ℕ) (rows : List (List Fields.F128))
    (salts : List Digest), (Hinoki.Beep.openedRows positions rows salts).length ≤ positions.length
  | position :: positions, row :: rows, salt :: salts => by
    rw [Hinoki.Beep.openedRows, List.length_cons, List.length_cons]
    exact Nat.succ_le_succ (length_openedRows_le positions rows salts)
  | [], _, _ => by simp [Hinoki.Beep.openedRows]
  | _ :: _, [], _ => by simp [Hinoki.Beep.openedRows]
  | _ :: _, _ :: _, [] => by simp [Hinoki.Beep.openedRows]

/-- **The queries of a level, as a budget**: its proof of work and its positions, a salted leaf
for each of its queries, and the nodes of a tree of its height above them. -/
def levelQueries (attempts : ℕ) (security : Security) : Blake3Oracle → ℕ :=
  only .transcript (2 + attempts) + only .merkleSaltedLeaf security.queries
    + only .merkleNode (security.positions.log2 * security.queries)

/-- **The queries of a level** are within its budget, for rows that are read with no query, and
the opening that it accepts has at most as many rows as the level has queries. -/
theorem within_queries (attempts queryWork : ℕ) (security : Security) (root : Digest)
    (foldPoint : List Fields.F128) (claim : Fields.F128)
    (rows : List ℕ → Hinoki.Beep.Step (List (List Fields.F128)))
    (hrows : ∀ indices, Within Any (rows indices) 0 fun _ => True) :
    Within Any (Hinoki.Beep.queries attempts queryWork security root foldPoint claim rows)
      (levelQueries attempts security)
      fun opening => opening.rows.length ≤ security.queries := by
  unfold Hinoki.Beep.queries levelQueries
  apply Within.mono
  · apply within_bind (within_work _)
    intro _ _
    apply within_bind (within_positions _ _ [] attempts (Nat.zero_le _))
    intro indices hindices
    apply within_bind (within_modify (I := Any) fun _ _ => trivial)
    intro _ _
    apply within_bind (hrows indices)
    intro opened _
    apply within_bind (within_hashes _)
    intro siblings _
    apply within_bind (within_hashes _)
    intro salts _
    dsimp only
    have hlength := (length_openedRows_le indices opened salts).trans hindices
    apply within_bind (within_liftM (Merkle.queryBound_verify _ root _ hlength))
    intro authentic _
    apply within_bind (within_modify (I := Any) fun _ _ => trivial)
    intro _ _
    show Within _ _ 0 _
    split
    · exact within_pure (P := fun o : Hinoki.Merkle.Opening => o.rows.length ≤ security.queries)
        hlength
    · exact within_refuseFor _
  · budget
  · exact fun _ h => h

/-- Reading the rows of the final level makes no query. -/
theorem within_finalRows (mul : Fields.F128 → Fields.F128 → Fields.F128)
    (foldBasis expected : List Fields.F128) :
    Within Any (Hinoki.Beep.finalRows mul foldBasis expected) 0 fun _ => True := by
  unfold Hinoki.Beep.finalRows
  split
  · exact within_refuseFor _
  · apply Within.weaken
    · apply within_bind within_get
      intro _ _
      show Within _ _ 0 _
      split
      · exact within_refuseFor _
      · exact within_bind (within_set trivial) fun _ _ => within_ret
    · budget

/-- **A fold** with `samples` sampled points: the points, two proofs of work with their
challenges, and the challenges of its batch. -/
theorem within_fold (foldWork batchWork samples : ℕ) (first : Bool) :
    Within Any (Hinoki.Beep.fold foldWork batchWork samples first)
      (only .transcript (2 * samples + 6)) fun _ => True := by
  unfold Hinoki.Beep.fold
  apply Within.weaken
  · apply within_bind (within_points samples)
    intro _ _
    apply within_bind (within_fields _)
    intro _ _
    apply within_bind (within_fields 2)
    intro _ _
    apply within_bind (within_work _)
    intro _ _
    apply within_bind (within_points 1)
    intro _ _
    show Within _ _ (only .transcript (2 + (samples + 1))) _
    split
    · exact within_refuseFor _
    · exact (within_bind (within_work _) fun _ _ => within_bind (within_points (samples + 1))
        fun _ _ => within_ret).weaken (by budget)
  · budget

/-- The folds of a level are each within the budget of its number of points. -/
theorem within_folds (foldWork batchWork : ℕ) (samples : List ℕ) (first : Bool) :
    Within Any (Hinoki.Beep.folds foldWork batchWork samples first)
      (only .transcript (samples.map fun n => 2 * n + 6).sum) fun _ => True := by
  induction samples generalizing first with
  | nil =>
    rw [Hinoki.Beep.folds]
    exact within_ret.weaken (by budget)
  | cons n samples ih =>
    rw [Hinoki.Beep.folds]
    exact (within_bind (within_fold _ _ n first) fun _ _ => within_bind (ih false) fun _ _ =>
      within_ret).weaken (by budget)

/-- The queries of the folds of a level, from a message of `2 ^ log` words. -/
def foldsQueries (security : Security) (log lanesLog : ℕ) : ℕ :=
  ((Hinoki.Beep.foldSamples security log lanesLog).map fun n => 2 * n + 6).sum

/-- **The queries of the opening's exchange**, for a policy, the numbers of its two levels, and
`bindings` binding points: the first proof of work and batch, the folds of the two levels, the
points that bind the second level's message, the batch between the levels, and the queries of
the two levels. -/
def exchangeQueries (attempts : ℕ) (p : Policy) (first second : Security) (bindings : ℕ) :
    Blake3Oracle → ℕ :=
  only .transcript (2 + (bindings + 1) + foldsQueries first p.packedLog p.first.lanesLog
      + second.bindingSamples p.secondLog
      + (2 + (1 + second.bindingSamples p.secondLog + first.queries))
      + foldsQueries second p.secondLog p.second.lanesLog)
    + levelQueries attempts first + levelQueries attempts second

/-- **The opening's exchange is within its count**, for every state. -/
theorem within_exchange (mul : Fields.F128 → Fields.F128 → Fields.F128) (attempts : ℕ)
    (p : Policy) (first second : Security) (claim : Hinoki.RingSwitch.PackedClaim)
    (extended bindingPoints : List Fields.F128) :
    Within Any (Hinoki.Beep.exchange mul attempts p first second claim extended bindingPoints)
      (exchangeQueries attempts p first second bindingPoints.length) fun _ => True := by
  unfold Hinoki.Beep.exchange exchangeQueries foldsQueries
  apply Within.weaken
  · apply within_bind (within_work _)
    intro _ _
    apply within_bind (within_points _)
    intro _ _
    apply within_bind (within_folds _ _ _ _)
    intro _ _
    apply within_bind (within_hashes 1)
    intro _ _
    apply within_bind (within_points _)
    intro pinPoints hpin
    apply within_bind (within_fields _)
    intro pinClaims hclaims
    apply within_bind (within_queries _ _ _ _ _ _ _ fun _ =>
      within_bind (within_fields _) fun _ _ => within_ret)
    intro firstOpening hfirst
    show Within _ _ (only .transcript (2 + (1 + second.bindingSamples p.secondLog
      + first.queries)
      + ((Hinoki.Beep.foldSamples second p.secondLog p.second.lanesLog).map
        fun n => 2 * n + 6).sum) + levelQueries attempts second) _
    apply Within.weaken
    · apply within_bind (within_work _)
      intro _ _
      apply within_bind (within_points _)
      intro _ _
      apply within_bind (within_folds _ _ _ _)
      intro _ _
      apply within_bind (within_fields _)
      intro _ _
      dsimp only
      show Within _ _ (levelQueries attempts second) _
      split
      · exact within_refuseFor _
      · apply Within.weaken
        · apply within_bind (within_queries _ _ _ _ _ _ _ fun _ => within_finalRows _ _ _)
          intro _ _
          apply within_bind within_get
          intro _ _
          show Within _ _ 0 _
          split
          · exact within_ret
          · exact within_refuseFor _
        · budget
    · unfold levelQueries
      budget
  · unfold levelQueries
    budget

/-- Sampling `count` points from a transcript is `count` samples, and gives `count` points. -/
theorem queryBound_samplePoints (count : ℕ) (t : Transcript) :
    (Hinoki.Beep.samplePoints count t).QueryBound (only .transcript count)
      ∧ Post (Hinoki.Beep.samplePoints count t) fun b => b.points.length = count := by
  induction count generalizing t with
  | zero =>
    rw [Hinoki.Beep.samplePoints]
    exact ⟨queryBound_mono (queryBound_pure _) (by budget), Post.pure rfl⟩
  | succ count ih =>
    rw [Hinoki.Beep.samplePoints]
    refine ⟨queryBound_mono (queryBound_bind (queryBound_sample _ _ _) fun s =>
      queryBound_bind (ih s.2).1 fun _ => queryBound_pure _) (by budget), ?_⟩
    exact (post_true _).bind fun s _ => (ih s.2).2.bind fun _ h => Post.pure (by simp [h])

/-- **The opening of a packed claim is within its count**, for every stream: the two binding
points, and the exchange. -/
theorem queryBound_runExchange (mul : Fields.F128 → Fields.F128 → Fields.F128)
    (mixer : Digest → ℕ → Block) (bounds : Hinoki.Beep.Bounds) (p : Policy)
    (first second : Security) (claim : Hinoki.RingSwitch.PackedClaim) (bytes : List UInt8) :
    (Hinoki.Beep.runExchange mul mixer bounds p first second claim bytes).QueryBound
      (only .transcript 2 + exchangeQueries bounds.samples p first second 2) := by
  unfold Hinoki.Beep.runExchange
  split
  · exact queryBound_mono (queryBound_pure _) fun _ => Nat.zero_le _
  · exact queryBound_mono (queryBound_pure _) fun _ => Nat.zero_le _
  · refine queryBound_bind_post (queryBound_samplePoints 2 _).1
      (queryBound_samplePoints 2 _).2 fun binding hbinding => ?_
    refine queryBound_mono (queryBound_bind (q₂ := 0)
      ((within_exchange mul _ p first second claim _ binding.points).queryBound trivial)
      fun _ => queryBound_pure _) ?_
    rw [hbinding, add_zero]

end Beep

/-- **The queries of the opening for a key**, with `attempts` samples of a level's positions at
most: none for a key without a policy, and for one with it, the two binding points and the
exchange with the numbers of the policy's two levels. -/
def openingQueries (key : Key) (attempts : ℕ) : Blake3Oracle → ℕ :=
  match key.policy? with
  | none => 0
  | some policy =>
    only .transcript 2
      + Beep.exchangeQueries attempts policy policy.firstSecurity policy.secondSecurity 2

/-- **The opening for a key is within its count**, for every claim and every stream. -/
theorem queryBound_beepOpeningWithin (key : Key) (bounds : Hinoki.Beep.Bounds)
    (claim : Hinoki.RingSwitch.PackedClaim) (stream : List UInt8) :
    (key.beepOpeningWithin bounds claim stream).QueryBound (openingQueries key bounds.samples) := by
  unfold Key.beepOpeningWithin openingQueries
  cases key.policy? with
  | none => exact queryBound_pure _
  | some policy =>
    dsimp only
    exact queryBound_mono (queryBound_bind (Beep.queryBound_runExchange _ _ _ _ _ _ _ _) fun _ =>
      queryBound_pure _) (by simp)

end PQZcash.Hinoki.OwnQueries
