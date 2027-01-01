module

public import PQZcash.Hinoki.Soundness.Beep.Binding

@[expose] public section

/-!
# A batch of claims about the messages of a list

A batch joins claims about one message into one claim, with a challenge for each. The claims are
sums of the message with weights: the claim that the opening has got to, and one for each row of
weights that the batch adds (`batchWeights`). An honest prover's message satisfies each claim,
and so the batched one (`dot_batchWeights`). This file is about the other direction, for a list
of at most `L` messages: outside a small set of challenges, a message of the list that satisfies
the batched claim satisfies each claim.

## The count

A message that fails one of the claims satisfies the batched claim only if the challenges solve
a linear equation whose coefficients are not all zero: the differences between the message's
sums and the claims. Of the `(2 ^ 128) ^ (k + 1)` lists of `k + 1` challenges,
`(2 ^ 128) ^ k` at most solve it (`encard_dot_eq_zero_le`). `batchSet` is the challenges for
which some message of a list satisfies the batched claim without satisfying each claim.
`encard_batchSet_le`: for a list of at most `L` messages it has at most `L * (2 ^ 128) ^ k`
challenges. That is the error `L / 2 ^ 128` of the paper's batching rounds.

## The first batch of the opening

The first batch joins the packed claim with the two binding evaluations. Its set is that of the
list of the committed word, the extended weights, and the weights of the two binding points.
The word, the claim and the points are all fixed before the batch is sampled.
`candidate_of_firstBatch` is the round in the common form: if a message of the list satisfies
the batched claim, then *either* it is a candidate of which the packed claim holds, *or* the
batch is in its set. `candidate_of_firstClaim` is the same with the verifier's `firstClaim`.

## What is proved, and what is not

Proved: the count, for any list with a bound, and the first batch of the opening in the common
form, for the list of the committed word.

Not proved in this file: the batches of the folds and the batch between the levels, whose lists
are those of words that the exchange has folded. `PQZcash/Hinoki/Soundness/Beep/Analysis.lean`
proves them, with the whole of `RoundByRound.sound`.
-/

namespace PQZcash.Hinoki.Beep

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Coding

/-! ## Lists of challenges -/

/-- There are `(2 ^ 128) ^ n` lists of `n` field elements. -/
theorem encard_length_eq (n : ℕ) :
    {gamma : List F128 | gamma.length = n}.encard = ((2 ^ 128) ^ n : ℕ) := by
  have h : ENat.card (List.Vector F128 n) = ((2 ^ 128) ^ n : ℕ) := by
    rw [ENat.card_eq_coe_fintype_card, card_vector, F128.card]
  exact h

/-- **A linear equation holds for few lists of challenges.** If the coefficients are not all
zero, the lists of as many challenges whose sum with the coefficients is zero are
`(2 ^ 128) ^ k` at most, for `k + 1` coefficients. -/
theorem encard_dot_eq_zero_le : ∀ coefficients : List F128,
    (∃ x ∈ coefficients, x ≠ 0) →
      {gamma : List F128 | gamma.length = coefficients.length
          ∧ dot (· * ·) gamma coefficients = 0}.encard
        ≤ ((2 ^ 128) ^ (coefficients.length - 1) : ℕ)
  | [], h => by
    obtain ⟨x, hx, -⟩ := h
    simp at hx
  | a :: rest, h => by
    by_cases ha : a = 0
    · -- The first coefficient is zero: the first challenge is free, and the others solve the
      -- equation of the other coefficients.
      subst ha
      have hrest : ∃ x ∈ rest, x ≠ 0 := by
        obtain ⟨x, hx, hzero⟩ := h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd rfl hzero
        · exact ⟨x, hx, hzero⟩
      have ih := encard_dot_eq_zero_le rest hrest
      have hpos : 1 ≤ rest.length := by
        obtain ⟨x, hx, -⟩ := hrest
        exact List.length_pos_of_mem hx
      have hsub : {gamma : List F128 | gamma.length = (0 :: rest).length
            ∧ dot (· * ·) gamma (0 :: rest) = 0}
          ⊆ (fun pair : F128 × List F128 => pair.1 :: pair.2) ''
            (Set.univ ×ˢ {gamma : List F128 | gamma.length = rest.length
              ∧ dot (· * ·) gamma rest = 0}) := by
        rintro gamma ⟨hlength, hdot⟩
        cases gamma with
        | nil => simp at hlength
        | cons first others =>
          rw [dot_cons, mul_zero, zero_add] at hdot
          exact ⟨(first, others), ⟨Set.mem_univ _, by simpa using hlength, hdot⟩, rfl⟩
      calc _ ≤ ((fun pair : F128 × List F128 => pair.1 :: pair.2) ''
            (Set.univ ×ˢ {gamma : List F128 | gamma.length = rest.length
              ∧ dot (· * ·) gamma rest = 0})).encard := Set.encard_le_encard hsub
        _ ≤ ((Set.univ : Set F128) ×ˢ {gamma : List F128 | gamma.length = rest.length
              ∧ dot (· * ·) gamma rest = 0}).encard := Set.encard_image_le _ _
        _ = (Set.univ : Set F128).encard * {gamma : List F128 | gamma.length = rest.length
              ∧ dot (· * ·) gamma rest = 0}.encard := Set.encard_prod
        _ ≤ ((2 ^ 128 : ℕ) : ℕ∞) * (((2 ^ 128) ^ (rest.length - 1) : ℕ) : ℕ∞) :=
            mul_le_mul'
              (by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, F128.card]) ih
        _ = ((2 ^ 128) ^ ((0 :: rest).length - 1) : ℕ) := by
            rw [← Nat.cast_mul, ← pow_succ', List.length_cons, Nat.add_sub_cancel,
              Nat.sub_add_cancel hpos]
    · -- The first coefficient is not zero: the other challenges fix the first one.
      have hmaps : Set.MapsTo List.tail
          {gamma : List F128 | gamma.length = (a :: rest).length
            ∧ dot (· * ·) gamma (a :: rest) = 0}
          {others : List F128 | others.length = rest.length} := by
        rintro gamma ⟨hlength, -⟩
        show gamma.tail.length = rest.length
        rw [List.length_tail, hlength, List.length_cons, Nat.add_sub_cancel]
      have hinj : Set.InjOn List.tail
          {gamma : List F128 | gamma.length = (a :: rest).length
            ∧ dot (· * ·) gamma (a :: rest) = 0} := by
        rintro gamma ⟨hlength, hdot⟩ other ⟨hlength', hdot'⟩ htail
        cases gamma with
        | nil => simp at hlength
        | cons first others =>
          cases other with
          | nil => simp at hlength'
          | cons first' others' =>
            rw [List.tail_cons, List.tail_cons] at htail
            subst htail
            rw [dot_cons] at hdot hdot'
            have hfirst : first * a = first' * a := add_right_cancel (hdot.trans hdot'.symm)
            rw [mul_right_cancel₀ ha hfirst]
      calc _ ≤ {others : List F128 | others.length = rest.length}.encard :=
            Set.encard_le_encard_of_injOn hmaps hinj
        _ = ((2 ^ 128) ^ rest.length : ℕ) := encard_length_eq _
        _ = ((2 ^ 128) ^ ((a :: rest).length - 1) : ℕ) := by
            rw [List.length_cons, Nat.add_sub_cancel]

/-! ## A batch -/

/-- **The set of a batch**, for a list of messages: the challenges for which some message of the
list satisfies the batched claim without satisfying each of the claims that the batch joins.
The claims are the sum of the message with `weights`, which is to be `target`, and its sum with
each of `rows`, which are to be `claims`. The set does not depend on the challenges. -/
def batchSet (list : Set (List F128)) (weights : List F128) (target : F128)
    (rows : List (List F128)) (claims : List F128) : Set (List F128) :=
  {gamma | gamma.length = rows.length + 1 ∧ ∃ message ∈ list,
    ¬(dot (· * ·) weights message = target
        ∧ rows.map (dot (· * ·) · message) = claims)
      ∧ dot (· * ·) (batchWeights (· * ·) weights gamma rows) message
        = gamma.headD 0 * target + dot (· * ·) gamma.tail claims}

/-- **Outside the set of a batch, the batched claim gives each claim.** For challenges outside
the set, a message of the list that satisfies the batched claim satisfies each of the claims
that the batch joins. -/
theorem holds_of_batch {list : Set (List F128)} {weights : List F128} {target : F128}
    {rows : List (List F128)} {claims gamma : List F128}
    (hgamma : gamma.length = rows.length + 1)
    (hset : gamma ∉ batchSet list weights target rows claims) {message : List F128}
    (hmessage : message ∈ list)
    (hbatched : dot (· * ·) (batchWeights (· * ·) weights gamma rows) message
      = gamma.headD 0 * target + dot (· * ·) gamma.tail claims) :
    dot (· * ·) weights message = target ∧ rows.map (dot (· * ·) · message) = claims := by
  by_contra hnot
  exact hset ⟨hgamma, message, hmessage, hnot, hbatched⟩

/-- **A message that fails a claim gets through few batches.** If a message does not satisfy
each of the claims that a batch joins, it satisfies the batched claim for `(2 ^ 128) ^ k` at
most of the lists of `k + 1` challenges, with `k` rows. Every row is as long as the weights, and
there is a claim for each row. -/
theorem encard_batched_le {weights : List F128} {target : F128} {rows : List (List F128)}
    {claims : List F128} (hrows : ∀ row ∈ rows, row.length = weights.length)
    (hclaims : claims.length = rows.length) {message : List F128}
    (hnot : ¬(dot (· * ·) weights message = target
      ∧ rows.map (dot (· * ·) · message) = claims)) :
    {gamma : List F128 | gamma.length = rows.length + 1
        ∧ dot (· * ·) (batchWeights (· * ·) weights gamma rows) message
          = gamma.headD 0 * target + dot (· * ·) gamma.tail claims}.encard
      ≤ ((2 ^ 128) ^ rows.length : ℕ) := by
  have hsums : (rows.map (dot (· * ·) · message)).length = claims.length := by
    rw [List.length_map, hclaims]
  set coefficients : List F128 :=
    (dot (· * ·) weights message - target)
      :: List.zipWith (· - ·) (rows.map (dot (· * ·) · message)) claims with hcoefficients
  have hlength : coefficients.length = rows.length + 1 := by
    rw [hcoefficients, List.length_cons, List.length_zipWith, List.length_map, hclaims,
      Nat.min_self]
  have hsome : ∃ x ∈ coefficients, x ≠ 0 := by
    by_cases htarget : dot (· * ·) weights message = target
    · obtain ⟨x, hx, hzero⟩ := exists_ne_zero_of_ne hsums fun hsame => hnot ⟨htarget, hsame⟩
      exact ⟨x, List.mem_cons_of_mem _ hx, hzero⟩
    · exact ⟨_, List.mem_cons_self, sub_ne_zero.mpr htarget⟩
  have hsub : {gamma : List F128 | gamma.length = rows.length + 1
        ∧ dot (· * ·) (batchWeights (· * ·) weights gamma rows) message
          = gamma.headD 0 * target + dot (· * ·) gamma.tail claims}
      ⊆ {gamma : List F128 | gamma.length = coefficients.length
        ∧ dot (· * ·) gamma coefficients = 0} := by
    rintro gamma ⟨hgamma, hbatched⟩
    refine ⟨hgamma.trans hlength.symm, ?_⟩
    rw [dot_batchWeights gamma hrows message] at hbatched
    cases gamma with
    | nil => simp at hgamma
    | cons first others =>
      rw [List.headD_cons, List.tail_cons] at hbatched
      rw [hcoefficients, dot_cons, dot_zipWith_sub _ hsums]
      linear_combination hbatched
  calc _ ≤ {gamma : List F128 | gamma.length = coefficients.length
        ∧ dot (· * ·) gamma coefficients = 0}.encard := Set.encard_le_encard hsub
    _ ≤ ((2 ^ 128) ^ (coefficients.length - 1) : ℕ) := encard_dot_eq_zero_le _ hsome
    _ = ((2 ^ 128) ^ rows.length : ℕ) := by rw [hlength, Nat.add_sub_cancel]

/-- **The set of a batch is small, for a list with a bound.** If the list has at most `L`
messages, the challenges for which one of them satisfies the batched claim without satisfying
each claim are `L * (2 ^ 128) ^ k` at most, of the `(2 ^ 128) ^ (k + 1)` lists of `k + 1`
challenges, with `k` rows. That is the error `L / 2 ^ 128` of a batching round. -/
theorem encard_batchSet_le {list : Set (List F128)} {L : ℕ} (hlist : list.encard ≤ L)
    {weights : List F128} (target : F128) {rows : List (List F128)} {claims : List F128}
    (hrows : ∀ row ∈ rows, row.length = weights.length)
    (hclaims : claims.length = rows.length) :
    (batchSet list weights target rows claims).encard
      ≤ (L * (2 ^ 128) ^ rows.length : ℕ) := by
  classical
  have hfinite : list.Finite := Set.finite_of_encard_le_coe hlist
  have hcard : hfinite.toFinset.card ≤ L := by
    rw [hfinite.encard_eq_coe_toFinset_card] at hlist
    exact_mod_cast hlist
  set through : List F128 → Set (List F128) := fun message =>
    {gamma | gamma.length = rows.length + 1
      ∧ ¬(dot (· * ·) weights message = target
          ∧ rows.map (dot (· * ·) · message) = claims)
      ∧ dot (· * ·) (batchWeights (· * ·) weights gamma rows) message
        = gamma.headD 0 * target + dot (· * ·) gamma.tail claims} with hthrough
  have hsub : batchSet list weights target rows claims
      ⊆ ⋃ message ∈ hfinite.toFinset, through message := by
    rintro gamma ⟨hgamma, message, hmessage, hnot, hbatched⟩
    exact Set.mem_iUnion₂.mpr
      ⟨message, hfinite.mem_toFinset.mpr hmessage, hgamma, hnot, hbatched⟩
  have hone : ∀ message ∈ hfinite.toFinset,
      (through message).encard ≤ ((2 ^ 128) ^ rows.length : ℕ) := by
    intro message _
    by_cases hnot : dot (· * ·) weights message = target
        ∧ rows.map (dot (· * ·) · message) = claims
    · refine (Set.encard_le_encard (t := ∅) ?_).trans (by simp)
      rintro gamma ⟨-, hfails, -⟩
      exact absurd hnot hfails
    · refine (Set.encard_le_encard ?_).trans (encard_batched_le hrows hclaims hnot)
      rintro gamma ⟨hgamma, -, hbatched⟩
      exact ⟨hgamma, hbatched⟩
  calc (batchSet list weights target rows claims).encard
      ≤ (⋃ message ∈ hfinite.toFinset, through message).encard := Set.encard_le_encard hsub
    _ ≤ ∑ message ∈ hfinite.toFinset, (through message).encard :=
        Finset.set_encard_biUnion_le _ _
    _ ≤ hfinite.toFinset.card • (((2 ^ 128) ^ rows.length : ℕ) : ℕ∞) :=
        Finset.sum_le_card_nsmul _ _ _ hone
    _ = ((hfinite.toFinset.card * (2 ^ 128) ^ rows.length : ℕ) : ℕ∞) := by
        rw [nsmul_eq_mul, Nat.cast_mul]
    _ ≤ (L * (2 ^ 128) ^ rows.length : ℕ) :=
        Nat.cast_le.mpr (Nat.mul_le_mul_right _ hcard)

/-! ## The first batch of the opening -/

/-- The powers of a point from a power on are as many as asked for. -/
theorem length_powersFrom (z : F128) : ∀ (count : ℕ) (power : F128),
    (powersFrom (· * ·) z count power).length = count
  | 0, _ => rfl
  | count + 1, power => by
    rw [powersFrom, List.length_cons, length_powersFrom z count]

/-- The weights of one evaluation of a whole message of `2 ^ log` words, in rows of
`2 ^ lanesLog` lanes, are `2 ^ log`, for a basis that has the coordinates. -/
theorem length_interleavedWeights {size log lanesLog : ℕ} (hlanes : lanesLog ≤ log)
    (hlog : log ≤ size) (z : F128) :
    (interleavedWeights (· * ·) (NovelBasis.new (· * ·) size) log lanesLog z).length
      = 2 ^ log := by
  have hrows : ∀ weights : List F128,
      (weights.flatMap fun weight =>
        (powersFrom (· * ·) z (2 ^ lanesLog) 1).map (weight * ·)).length
        = weights.length * 2 ^ lanesLog := by
    intro weights
    induction weights with
    | nil => simp
    | cons weight weights ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_map, length_powersFrom,
        List.length_cons]
      ring
  rw [interleavedWeights, hrows,
    NovelBasis.length_weights (· * ·) ((Nat.sub_le _ _).trans hlog), ← pow_add,
    Nat.sub_add_cancel hlanes]

/-- **The first batch, in the common form.** For a word of the first level, weights, a target,
two binding points with values for the evaluations there, and a batch of three challenges: if a
message of the word's list satisfies the batched claim, then *either* it is a candidate of which
the packed claim holds, *or* the batch is in its set. The set is that of the word's list, and
does not depend on the batch. -/
theorem candidate_of_firstBatch {p : Policy}
    {word : Fin (Johnson.firstCode p).positions → List F128}
    {extended bindingPoints values batch : List F128} {target : F128}
    (hbatch : batch.length = bindingPoints.length + 1) {message : List F128}
    (hmessage : message ∈ listOf p word)
    (hbatched : dot (· * ·)
        (batchWeights (· * ·) extended batch
          (bindingPoints.map
            (interleavedWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
              p.first.lanesLog)))
        message
      = batch.headD 0 * target + dot (· * ·) batch.tail values) :
    (message ∈ candidates p word bindingPoints values ∧ HoldsOf extended target message)
      ∨ batch ∈ batchSet (listOf p word) extended target
        (bindingPoints.map
          (interleavedWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
            p.first.lanesLog))
        values := by
  by_cases hset : batch ∈ batchSet (listOf p word) extended target
      (bindingPoints.map
        (interleavedWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
          p.first.lanesLog))
      values
  · exact Or.inr hset
  · obtain ⟨htarget, hvalues⟩ :=
      holds_of_batch (by rw [List.length_map]; exact hbatch) hset hmessage hbatched
    rw [List.map_map] at hvalues
    exact Or.inl ⟨⟨hmessage, hvalues⟩, htarget⟩

/-- **The first batch, with the verifier's own claim.** The batched claim is `firstClaim` before
any fold, and the weights are those that `Folded.weights` starts from: if a message of the
word's list satisfies that claim, then *either* it has the proof's binding evaluations at the
binding points and the packed claim holds of it, *or* the batch is in its set. -/
theorem candidate_of_firstClaim {p : Policy}
    {word : Fin (Johnson.firstCode p).positions → List F128}
    {extended bindingPoints batch : List F128} {target : F128}
    {bindingValues : Vector UInt8 32} (hbatch : batch.length = bindingPoints.length + 1)
    {message : List F128} (hmessage : message ∈ listOf p word)
    (hbatched : dot (· * ·)
        (batchWeights (· * ·) extended batch
          (bindingPoints.map
            (interleavedWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
              p.first.lanesLog)))
        message
      = firstClaim (· * ·) target bindingValues batch []) :
    (message ∈ candidates p word bindingPoints (bindingClaims bindingValues)
        ∧ HoldsOf extended target message)
      ∨ batch ∈ batchSet (listOf p word) extended target
        (bindingPoints.map
          (interleavedWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
            p.first.lanesLog))
        (bindingClaims bindingValues) :=
  candidate_of_firstBatch hbatch hmessage hbatched

end PQZcash.Hinoki.Beep
