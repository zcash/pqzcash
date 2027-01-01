module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Reading
public import PQZcash.Hinoki.Soundness.Composition.Work
public import PQZcash.Oracle.Guess

@[expose] public section

/-!
# The events of two queries

The bound of the composition has a term `C(budget, 2) / 2 ^ 256` for each event of two queries
(`pairError`). This file states the events of the verifier as properties of a log, and bounds
the chance of each.

* `DigestGuess targetOf`: an answer of the salted leaf oracle or of the node oracle is the
  digest that `targetOf` reads from an earlier query. `digestGuess_prob_le` bounds its chance
  for any `targetOf`, which gives at most one digest for a query.
* `rootOf`, `leftOf` and `rightOf` are three such readings: the root that a query to the
  transcript oracle holds (`commitmentOfQuery?`: of the state that it samples from or whose
  digest it asks for), and the left and the right half of the bytes of a query to the node
  oracle.
* `SeedGuess`: an answer of the transcript oracle starts with a seed that the keyed oracle of
  the binding weights was asked for before. `seedGuess_prob_le` bounds its chance.
* `pairEvents` lists the eight events that `pairs` counts
  (`PQZcash/Hinoki/Soundness/Composition/Verifier/Terms.lean`): two answers of the transcript
  oracle that agree in 32 bytes, a proof of work that is hashed before its digest, a collision
  of the salted leaf oracle, a collision of the node oracle, the three guesses of a digest, and
  the guess of a seed. `pairEvents_le` bounds the chance of each by `pairError budget`, for a
  computation that asks at most `budget` queries in all.
* `events_of_unstable`: an unstable Merkle extraction (`Beep.Join.Unstable`), at a cut of a log
  at a sample from a state that holds the root, is one of five of these events.
  `events_of_unstable_entry` is the same for a cut at the query for such a state's digest, and
  `events_of_unstable_of_root` for a cut at any query of the transcript oracle that holds the
  root.

## What is proved, and what is not

The bounds hold for every computation with a query budget, so for the game and for the game
that asks for the binding points first. `events_of_unstable` is for the proof's root, which the
states of the verifier's four transcripts hold. The opening has a second root, of its second
level, which its own transcript absorbs later: an unstable extraction for that root is a
`DigestGuess` for another reading, with the same bound, and it is not among the eight.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal NNReal NNRat

/-! ## A digest that an earlier query fixed -/

/-- The digests that `targetOf` reads from the queries of a log. -/
def guessTargets (targetOf : blake3.Query → Option Digest) (log : blake3.Log) : List Digest :=
  log.filterMap fun e => targetOf e.1

/-- **A Merkle hash came out as a digest that an earlier query fixed.** An answer of the salted
leaf oracle or of the node oracle is a digest that `targetOf` reads from a query before it. -/
def DigestGuess (targetOf : blake3.Query → Option Digest) (log : blake3.Log) : Prop :=
  ∃ (after : blake3.Log) (z : blake3.Query) (r : blake3.range z.1) (before : blake3.Log),
    log = after ++ (⟨z, r⟩ : Σ x : blake3.Query, blake3.range x.1) :: before
      ∧ r ∈ Beep.digestTargets (guessTargets targetOf before) z

/-- There are `2 ^ 256` digests. -/
theorem card_digest : Fintype.card Digest = 2 ^ 256 := by
  rw [card_vector_uint8]
  norm_num

/-- A uniform digest is one of a list with probability at most the length of the list over
`2 ^ 256`. -/
theorem uniform_mem_list_le (digests : List Digest) :
    (uniform Digest).toOuterMeasure {digest | digest ∈ digests}
      ≤ (digests.length : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
  have hset : {digest : Digest | digest ∈ digests} = (digests.toFinset : Set Digest) := by
    ext digest
    simp
  rw [uniform_apply_set, hset, Set.ncard_coe_finset, card_digest]
  exact ENNReal.div_le_div_right (by exact_mod_cast List.toFinset_card_le digests) _

/-- **The chance of a guess of a digest.** For a reading that gives at most one digest for a
query, a computation with `Q` queries in all gets a Merkle hash that an earlier query fixed
with probability at most `C(Q, 2) / 2 ^ 256`. -/
theorem digestGuess_prob_le {α : Type} (targetOf : blake3.Query → Option Digest)
    {A : Blake3Comp α} {q : Blake3Oracle → ℕ} (hq : A.QueryBound q) :
    (A.runRandom []).toOuterMeasure {y | DigestGuess targetOf y.2}
      ≤ ((∑ i, q i).choose 2 : ℝ≥0∞) / 2 ^ 256 := by
  have hbad (log : blake3.Log) (x : blake3.Query) :
      (uniform (blake3.range x.1)).toOuterMeasure
          (Beep.digestTargets (guessTargets targetOf log) x)
        ≤ (log.length : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
    have hlength : ((guessTargets targetOf log).length : ℝ≥0∞) / (2 ^ 256 : ℕ)
        ≤ (log.length : ℝ≥0∞) / (2 ^ 256 : ℕ) :=
      ENNReal.div_le_div_right (by exact_mod_cast List.length_filterMap_le _ _) _
    obtain ⟨i, input⟩ := x
    cases i
    case merkleSaltedLeaf => exact (uniform_mem_list_le _).trans hlength
    case merkleNode => exact (uniform_mem_list_le _).trans hlength
    all_goals
      show (uniform _).toOuterMeasure (∅ : Set _) ≤ _
      rw [MeasureTheory.measure_empty]
      exact zero_le
  have hits_of_guess (log : blake3.Log) (h : DigestGuess targetOf log) :
      log.Hits fun log x => Beep.digestTargets (guessTargets targetOf log) x := by
    obtain ⟨after, z, r, before, rfl, hr⟩ := h
    exact OracleSpec.Log.hits_append_cons after z r before hr
  refine (MeasureTheory.measure_mono fun y hy => hits_of_guess y.2 hy).trans
    ((guess_prob_le hbad hq).trans_eq ?_)
  rw [Nat.cast_pow, Nat.cast_ofNat]

/-! ## The three readings -/

/-- The root that a query to the transcript oracle holds: that of the commitment of the valid
state that it samples from, or whose digest it asks for (`commitmentOfQuery?`). -/
def rootOf : blake3.Query → Option Digest
  | ⟨.transcript, input⟩ => (commitmentOfQuery? input).map (·.root)
  | _ => none

/-- The left half of the bytes of a query to the node oracle. -/
def leftOf : blake3.Query → Option Digest
  | ⟨.merkleNode, bytes⟩ => (Beep.halves bytes).map (·.1)
  | _ => none

/-- The right half of the bytes of a query to the node oracle. -/
def rightOf : blake3.Query → Option Digest
  | ⟨.merkleNode, bytes⟩ => (Beep.halves bytes).map (·.2)
  | _ => none

/-- The root of a sample from a valid state that holds a commitment is the commitment's. -/
theorem rootOf_sampleQuery {s : Transcript} (hs : s.Valid) {len : ℕ} (hlen : len < 2 ^ 64)
    {c : Commitment} (hc : commitment? s = some c) :
    rootOf ⟨.transcript, s.sampleQuery len⟩ = some c.root := by
  change (commitmentOfQuery? (s.sampleQuery len)).map (·.root) = _
  rw [commitmentOfQuery?_sampleQuery hs hlen hc, Option.map_some]

/-- The root of the query for the digest of a valid state that holds a commitment is the
commitment's. -/
theorem rootOf_digestQuery {t : Transcript} (ht : t.Valid) {c : Commitment}
    (hc : commitment? t = some c) : rootOf ⟨.transcript, t.digestQuery⟩ = some c.root := by
  change (commitmentOfQuery? t.digestQuery).map (·.root) = _
  rw [commitmentOfQuery?_digestQuery ht hc, Option.map_some]

/-! ## A seed that the keyed oracle was asked for before -/

/-- **A transcript sampled a seed that was asked for before.** An answer of the transcript
oracle starts with 32 bytes that are the seed of an earlier query to the keyed oracle of the
binding weights. -/
def SeedGuess (log : blake3.Log) : Prop :=
  ∃ (after : blake3.Log) (input : Context × List UInt8) (block : Block) (before : blake3.Log),
    log = after
        ++ (⟨⟨.transcript, input⟩, block⟩ : Σ x : blake3.Query, blake3.range x.1) :: before
      ∧ ∃ k : ℕ, (⟨.bindingWeights, (Transcript.half block, k)⟩ : blake3.Query) ∈ before.keys

/-- The seed of a query to the keyed oracle of the binding weights. -/
def seedOf : blake3.Query → Option Digest
  | ⟨.bindingWeights, input⟩ => some input.1
  | _ => none

/-- **The chance of a guess of a seed.** A computation with `Q` queries in all gets an answer
of the transcript oracle that starts with a seed asked for before with probability at most
`C(Q, 2) / 2 ^ 256`. -/
theorem seedGuess_prob_le {α : Type} {A : Blake3Comp α} {q : Blake3Oracle → ℕ}
    (hq : A.QueryBound q) :
    (A.runRandom []).toOuterMeasure {y | SeedGuess y.2}
      ≤ ((∑ i, q i).choose 2 : ℝ≥0∞) / 2 ^ 256 := by
  let bad : (log : blake3.Log) → (x : blake3.Query) → Set (blake3.range x.1) :=
    onTranscript fun log _ => {block : Block | ∃ k : ℕ,
      (⟨.bindingWeights, (Transcript.half block, k)⟩ : blake3.Query) ∈ log.keys}
  have hbad (log : blake3.Log) (x : blake3.Query) :
      (uniform (blake3.range x.1)).toOuterMeasure (bad log x)
        ≤ (log.length : ℝ≥0∞) / (2 ^ 256 : ℕ) := by
    obtain ⟨i, input⟩ := x
    cases i
    case transcript =>
      have hsub : {block : Block | ∃ k : ℕ,
            (⟨.bindingWeights, (Transcript.half block, k)⟩ : blake3.Query) ∈ log.keys}
          ⊆ {b : Block | Transcript.half b
            ∈ ((guessTargets seedOf log).toFinset : Set (Vector UInt8 32))} := by
        rintro block ⟨k, hmem⟩
        obtain ⟨answer, hanswer⟩ := List.exists_of_mem_keys hmem
        refine Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_filterMap.mpr ?_))
        exact ⟨⟨⟨.bindingWeights, (Transcript.half block, k)⟩, answer⟩, hanswer, rfl⟩
      have hcard : ((guessTargets seedOf log).toFinset : Set (Vector UInt8 32)).ncard
          ≤ log.length := by
        rw [Set.ncard_coe_finset]
        exact (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)
      exact (MeasureTheory.measure_mono hsub).trans (uniform_half_le hcard)
    all_goals
      show (uniform _).toOuterMeasure (∅ : Set _) ≤ _
      rw [MeasureTheory.measure_empty]
      exact zero_le
  have hits_of_guess (log : blake3.Log) (h : SeedGuess log) : log.Hits bad := by
    obtain ⟨after, input, block, before, rfl, hseed⟩ := h
    exact OracleSpec.Log.hits_append_cons after ⟨.transcript, input⟩ block before hseed
  refine (MeasureTheory.measure_mono fun y hy => hits_of_guess y.2 hy).trans
    ((guess_prob_le hbad hq).trans_eq ?_)
  rw [Nat.cast_pow, Nat.cast_ofNat]

/-! ## The eight events -/

/-- **The events of two queries of the verifier's bound**, as properties of a log, in the
order of `pairs`. -/
def pairEvents : List (blake3.Log → Prop) :=
  [ fun log => log.HasProjCollision .transcript Transcript.half,
    WorkGuess,
    fun log => log.HasCollision .merkleSaltedLeaf,
    fun log => log.HasCollision .merkleNode,
    DigestGuess rootOf,
    DigestGuess leftOf,
    DigestGuess rightOf,
    SeedGuess ]

/-- There are as many events as `pairs` counts. -/
theorem length_pairEvents : pairEvents.length = 8 := rfl

/-- A collision of an oracle with digests for answers has chance at most `C(q, 2) / 2 ^ 256`,
for `q` queries to it. -/
theorem digestCollision_prob_le {α : Type} {A : Blake3Comp α} {q : Blake3Oracle → ℕ}
    (hq : A.QueryBound q) (i : Blake3Oracle)
    (hi : (Fintype.card (blake3.range i) : ℝ≥0∞) = 2 ^ 256) :
    (A.runRandom []).toOuterMeasure {y | y.2.HasCollision i}
      ≤ ((q i).choose 2 : ℝ≥0∞) / 2 ^ 256 := by
  refine (collision_prob_le hq i).trans_eq ?_
  rw [hi]

/-- The salted leaf oracle and the node oracle answer with one of `2 ^ 256` digests. -/
theorem card_range_digest :
    (Fintype.card (blake3.range .merkleSaltedLeaf) : ℝ≥0∞) = 2 ^ 256
      ∧ (Fintype.card (blake3.range .merkleNode) : ℝ≥0∞) = 2 ^ 256 := by
  have hcard : ((Fintype.card Digest : ℕ) : ℝ≥0∞) = 2 ^ 256 := by
    rw [card_digest]
    norm_num
  exact ⟨hcard, hcard⟩

/-- **The chance of each event of two queries** is at most `pairError budget`, for a
computation whose queries to all the oracles are at most `budget`. -/
theorem pairEvents_le {α : Type} {G : Blake3Comp α} {q : Blake3Oracle → ℕ}
    (hq : G.QueryBound q) {budget : ℕ} (hbudget : ∑ i, q i ≤ budget) :
    ∀ B ∈ pairEvents, (G.runRandom []).toOuterMeasure {y | B y.2}
      ≤ bound (pairError budget) := by
  have hone : ∀ i, q i ≤ budget := fun i =>
    (Finset.single_le_sum (fun j _ => Nat.zero_le (q j)) (Finset.mem_univ i)).trans hbudget
  intro B hB
  simp only [pairEvents, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (halfCollision_prob_le hq).trans (choose_div_le_pairError (hone _))
  · exact (workGuess_prob_le hq).trans (choose_div_le_pairError (hone _))
  · exact (digestCollision_prob_le hq .merkleSaltedLeaf card_range_digest.1).trans
      (choose_div_le_pairError (hone _))
  · exact (digestCollision_prob_le hq .merkleNode card_range_digest.2).trans
      (choose_div_le_pairError (hone _))
  · exact (digestGuess_prob_le rootOf hq).trans (choose_div_le_pairError hbudget)
  · exact (digestGuess_prob_le leftOf hq).trans (choose_div_le_pairError hbudget)
  · exact (digestGuess_prob_le rightOf hq).trans (choose_div_le_pairError hbudget)
  · exact (seedGuess_prob_le hq).trans (choose_div_le_pairError hbudget)

/-! ## An unstable extraction is one of the events -/

/-- A collision among queries of a log, against oracles that answered the log as it says, is
a collision of the log. -/
theorem hasCollision_of_collision {O : blake3.Tables} {log : blake3.Log}
    (hlog : ∀ e ∈ log, O e.1.1 e.1.2 = e.2) {i : Blake3Oracle} {queries : List blake3.Query}
    (hqueries : queries ⊆ log.keys) (c : Collision O i queries) : log.HasCollision i := by
  obtain ⟨rx, hx⟩ := List.exists_of_mem_keys (hqueries c.mem_x)
  obtain ⟨ry, hy⟩ := List.exists_of_mem_keys (hqueries c.mem_y)
  have hrx : O i c.x = rx := hlog _ hx
  have hry : O i c.y = ry := hlog _ hy
  refine ⟨c.x, c.y, rx, c.ne, hx, ?_⟩
  rw [← hrx, c.eq, hry]
  exact hy

/-- **An unstable extraction is one of the events.** Cut a log, which the oracles answered as
it says, at the entry of a query to the transcript oracle that holds a root (`rootOf`). If the
Merkle extraction for that root is unstable from the log before the entry, then the log has a
collision of the salted leaf oracle or of the node oracle, or a Merkle hash in it is the root
that the earlier query holds, or the left or the right half of an earlier query to the node
oracle: five of the eight events. -/
theorem events_of_unstable_of_root {O : blake3.Tables} {input : Context × List UInt8}
    {root : Digest} (hroot : rootOf ⟨.transcript, input⟩ = some root)
    {after before : blake3.Log} {block : Block}
    (hlog : ∀ e ∈ after
        ++ (⟨⟨.transcript, input⟩, block⟩ : Σ x : blake3.Query, blake3.range x.1)
          :: before, O e.1.1 e.1.2 = e.2)
    (h : Beep.Join.Unstable O before
      (after ++ [(⟨⟨.transcript, input⟩, block⟩
        : Σ x : blake3.Query, blake3.range x.1)]) root) :
    ∃ B ∈ pairEvents, B (after
      ++ (⟨⟨.transcript, input⟩, block⟩ : Σ x : blake3.Query, blake3.range x.1)
        :: before) := by
  have hleaf : (fun log : blake3.Log => log.HasCollision .merkleSaltedLeaf) ∈ pairEvents :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hnode : (fun log : blake3.Log => log.HasCollision .merkleNode) ∈ pairEvents :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hroot : DigestGuess rootOf ∈ pairEvents :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hleft : DigestGuess leftOf ∈ pairEvents :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hright : DigestGuess rightOf ∈ pairEvents :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)))))
  have hkeys : before.keys ++ (after ++ [(⟨⟨.transcript, input⟩, block⟩
        : Σ x : blake3.Query, blake3.range x.1)]).keys
      ⊆ (after ++ (⟨⟨.transcript, input⟩, block⟩
        : Σ x : blake3.Query, blake3.range x.1) :: before).keys := by
    intro x hx
    simp only [List.keys_append, List.keys_cons, List.keys_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx ⊢
    tauto
  obtain ⟨hbreak⟩ := h
  rcases hbreak with collision | collision | hit
  · exact ⟨_, hleaf, hasCollision_of_collision hlog hkeys collision⟩
  · exact ⟨_, hnode, hasCollision_of_collision hlog hkeys collision⟩
  · -- The query that hit is a Merkle query after the sample.
    obtain ⟨z, hmem, -, hhit⟩ := hit
    have hafter : z ∈ after.keys := by
      simp only [List.keys_append, List.keys_cons, List.keys_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with hmem | rfl
      · exact hmem
      · exact absurd hhit (by simp [Beep.digestTargets])
    obtain ⟨r, hr⟩ := List.exists_of_mem_keys hafter
    obtain ⟨first, second, hsplit⟩ := List.append_of_mem hr
    have hanswer : O z.1 z.2 = r :=
      hlog _ (List.mem_append_left _ hr)
    rw [hanswer] at hhit
    have hwhole : after ++ (⟨⟨.transcript, input⟩, block⟩
          : Σ x : blake3.Query, blake3.range x.1) :: before
        = first ++ (⟨z, r⟩ : Σ x : blake3.Query, blake3.range x.1)
          :: (second ++ (⟨⟨.transcript, input⟩, block⟩
            : Σ x : blake3.Query, blake3.range x.1) :: before) := by
      rw [hsplit, List.append_assoc, List.cons_append]
    -- The digest that it hit is the root, or a half of an earlier query to the node oracle.
    have hdigest : ∀ digest : Digest, digest ∈ Beep.fixedDigests before root →
        digest ∈ guessTargets rootOf
            (second ++ (⟨⟨.transcript, input⟩, block⟩
              : Σ x : blake3.Query, blake3.range x.1) :: before)
          ∨ digest ∈ guessTargets leftOf
            (second ++ (⟨⟨.transcript, input⟩, block⟩
              : Σ x : blake3.Query, blake3.range x.1) :: before)
          ∨ digest ∈ guessTargets rightOf
            (second ++ (⟨⟨.transcript, input⟩, block⟩
              : Σ x : blake3.Query, blake3.range x.1) :: before) := by
      intro digest hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact .inl (List.mem_filterMap.mpr ⟨_, List.mem_append_right _ List.mem_cons_self,
          hroot⟩)
      · obtain ⟨⟨bytes, parent⟩, hentry, hhalf⟩ := List.mem_flatMap.mp hmem
        have hbefore := OracleSpec.Log.mem_entriesOf.mp hentry
        have hin : (⟨⟨.merkleNode, bytes⟩, parent⟩ : Σ x : blake3.Query, blake3.range x.1)
            ∈ second ++ (⟨⟨.transcript, input⟩, block⟩
              : Σ x : blake3.Query, blake3.range x.1) :: before :=
          List.mem_append_right _ (List.mem_cons_of_mem _ hbefore)
        unfold Beep.halvesList at hhalf
        split at hhalf
        · rename_i children hchildren
          rcases List.mem_cons.mp hhalf with rfl | hhalf
          · exact .inr (.inl (List.mem_filterMap.mpr ⟨_, hin, by
              change (Beep.halves bytes).map (·.1) = _
              rw [hchildren, Option.map_some]⟩))
          · rw [List.mem_singleton] at hhalf
            subst hhalf
            exact .inr (.inr (List.mem_filterMap.mpr ⟨_, hin, by
              change (Beep.halves bytes).map (·.2) = _
              rw [hchildren, Option.map_some]⟩))
        · exact absurd hhalf (by simp)
    obtain ⟨i, input⟩ := z
    cases i
    case merkleSaltedLeaf =>
      rcases hdigest r hhit with h | h | h
      · exact ⟨_, hroot, first, _, r, _, hwhole, h⟩
      · exact ⟨_, hleft, first, _, r, _, hwhole, h⟩
      · exact ⟨_, hright, first, _, r, _, hwhole, h⟩
    case merkleNode =>
      rcases hdigest r hhit with h | h | h
      · exact ⟨_, hroot, first, _, r, _, hwhole, h⟩
      · exact ⟨_, hleft, first, _, r, _, hwhole, h⟩
      · exact ⟨_, hright, first, _, r, _, hwhole, h⟩
    all_goals exact absurd hhit (by simp [Beep.digestTargets])

/-- **An unstable extraction at a sample is one of the events**: `events_of_unstable_of_root`
for a cut at the entry of a sample from a valid state that holds a commitment, and that
commitment's root. -/
theorem events_of_unstable {O : blake3.Tables} {s : Transcript} (hs : s.Valid) {len : ℕ}
    (hlen : len < 2 ^ 64) {c : Commitment} (hc : commitment? s = some c)
    {after before : blake3.Log} {block : Block}
    (hlog : ∀ e ∈ after
        ++ (⟨⟨.transcript, s.sampleQuery len⟩, block⟩ : Σ x : blake3.Query, blake3.range x.1)
          :: before, O e.1.1 e.1.2 = e.2)
    (h : Beep.Join.Unstable O before
      (after ++ [(⟨⟨.transcript, s.sampleQuery len⟩, block⟩
        : Σ x : blake3.Query, blake3.range x.1)]) c.root) :
    ∃ B ∈ pairEvents, B (after
      ++ (⟨⟨.transcript, s.sampleQuery len⟩, block⟩ : Σ x : blake3.Query, blake3.range x.1)
        :: before) :=
  events_of_unstable_of_root (rootOf_sampleQuery hs hlen hc) hlog h

/-- **An unstable extraction at any query that holds the commitment is one of the events**:
for a cut at the entry of a sample from a valid state that holds a commitment, or of the query
for that state's digest. -/
theorem events_of_unstable_entry {O : blake3.Tables} {s : Transcript} (hs : s.Valid)
    {c : Commitment} (hc : commitment? s = some c)
    {input : Context × List UInt8}
    (hinput : (∃ len, len < 2 ^ 64 ∧ input = s.sampleQuery len) ∨ input = s.digestQuery)
    {after before : blake3.Log} {block : Block}
    (hlog : ∀ e ∈ after
        ++ (⟨⟨.transcript, input⟩, block⟩ : Σ x : blake3.Query, blake3.range x.1)
          :: before, O e.1.1 e.1.2 = e.2)
    (h : Beep.Join.Unstable O before
      (after ++ [(⟨⟨.transcript, input⟩, block⟩
        : Σ x : blake3.Query, blake3.range x.1)]) c.root) :
    ∃ B ∈ pairEvents, B (after
      ++ (⟨⟨.transcript, input⟩, block⟩ : Σ x : blake3.Query, blake3.range x.1)
        :: before) := by
  rcases hinput with ⟨len, hlen, rfl⟩ | rfl
  · exact events_of_unstable_of_root (rootOf_sampleQuery hs hlen hc) hlog h
  · exact events_of_unstable_of_root (rootOf_digestQuery hs hc) hlog h

end PQZcash.Hinoki.Composition
