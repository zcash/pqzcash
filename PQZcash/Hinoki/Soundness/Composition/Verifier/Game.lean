module

public import PQZcash.Hinoki.Soundness.Composition
public import PQZcash.Hinoki.Soundness.Composition.Counted
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Commitment
public import PQZcash.Hinoki.Soundness.Join.Opening.Log
public import PQZcash.Oracle.Intercept

@[expose] public section

/-!
# The game that asks for the binding points first

The committed message is fixed by the root, the seed and the binding evaluations of a proof,
with the two binding points. The points are sampled from a transcript of their own
(`Beep.bindingPoints`), and nothing makes a prover ask for them before it asks for a challenge.
A set that depends on the committed message is then not a function of the log before its
challenge's query.

This file bounds the chance in a game that asks for the points first.

* `bindingPre key` is what is asked before a query: before a sample from a valid state of a
  transcript that holds a commitment (`commitment?`), and before the query for the digest of
  such a state, the two queries of the binding points of that root and seed, for the key's
  policy. Before any other query, nothing. The digest is there because a block behind a proof
  of work can be first touched by the work's query, which holds the digest and no header: the
  query for the digest is then the first that holds the state.
* `pointsFirst scales key A` is the game of soundness with those queries
  (`MultiOracleComp.intercept`). Against fixed oracles it has the result of the game
  (`MultiOracleComp.runTables_intercept`) and the game's queries (`mem_queries_pointsFirst`). It
  asks at most three times as many queries to the transcript oracle, and as many to the others
  (`queryBound_pointsFirst`). The queries of the binding points are in the context of the
  witness binding, so its counted queries (`Counted`) are at most the queries of the game
  itself (`chargeBound_pointsFirst`).
* `bindingPoints_before`, `bindingPoints_before_digest` and `bindingPoints_before_entry`: in
  its log, the two queries of the binding points come before the entry of a sample from a
  state that holds their root and seed, and before the entry of the query for that state's
  digest.
* `ReductionsAsking pre scales key A classError budget Message` is what the composition takes from
  the lemmas of the reductions, with the log and the chances of the game that asks `pre` before each
  query, for any `pre`: the committed message as a function of the log, the lemmas of the four
  reductions and of the opening, the classes with the chance `classError` that the log is bad in
  one, and the events of two answers with their chances. Its lemmas are about the verifier's run in
  the game. `ReductionsAsking.soundness_prob_le` is the bound, for the game itself: the chance that
  the adversary gets a false statement accepted is at most `classError` and `pairError budget` for
  each event of two answers. It follows from `ReductionsAsking.committed_prob_le`, the same bound in
  the game that asks more for the event that the statement does not hold of the committed message,
  read by `committed` from the log of the run (`ReductionsAsking.breaks_of_accepts_committed`).

## What is proved, and what is not

The bound holds for every `pre`: against random oracles, asking more does not change the
distribution of the result (`MultiOracleComp.intercept_prob_eq`). The `budget` of
`ReductionsAsking` counts the queries of the game with those of `pre`.

Not proved here: an instance of `ReductionsAsking` for Hinoki's verifier, and that a sample of
the verifier comes from a state that holds the proof's commitment.
-/

namespace PQZcash.Hinoki.Composition

open CompElliptic.Fields.Pasta
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal NNReal NNRat

variable {scales : ℕ}

/-! ## The queries of the binding points -/

/-- A sample is one query to the transcript oracle. -/
theorem queryBound_sample (t : Transcript) (n : ℕ) (hn : n ≤ 64) :
    (t.sample n hn).QueryBound fun j => if j = .transcript then 1 else 0 := by
  have hask : (hashInContext (t.sampleQuery n)).QueryBound
      (Function.update (fun _ => 0) .transcript ((fun _ => 0) Blake3Oracle.transcript + 1)) :=
    QueryBound.query fun r => QueryBound.pure r _
  refine (QueryBound.bind hask fun block => QueryBound.pure _ fun _ => 0).mono fun j => ?_
  rcases eq_or_ne j .transcript with rfl | hj
  · simp
  · simp [hj]

/-- Sampling `count` points is `count` queries to the transcript oracle. -/
theorem queryBound_samplePoints (count : ℕ) (t : Transcript) :
    (Beep.samplePoints count t).QueryBound fun j => if j = .transcript then count else 0 := by
  induction count generalizing t with
  | zero => exact QueryBound.pure _ _
  | succ count ih =>
    refine (QueryBound.bind (queryBound_sample t 16 (by decide)) fun sampled =>
      QueryBound.bind (ih sampled.2) fun rest => QueryBound.pure _ fun _ => 0).mono fun j => ?_
    rcases eq_or_ne j .transcript with rfl | hj
    · simp
      omega
    · simp [hj]

/-- The queries that sample points are queries to the transcript oracle, in the context of the
transcript that they are sampled from. -/
theorem context_of_mem_queries_samplePoints (O : blake3.Tables) (count : ℕ) (t : Transcript)
    {z : blake3.Query} (hz : z ∈ (Beep.samplePoints count t).queries O) :
    ∃ input : Context × List UInt8, z = ⟨.transcript, input⟩ ∧ input.1 = t.context := by
  induction count generalizing t with
  | zero => exact absurd hz (by simp [Beep.samplePoints])
  | succ count ih =>
    unfold Beep.samplePoints at hz
    rw [queries_bind, Transcript.queries_sample, List.mem_append] at hz
    rcases hz with hz | hz
    · exact ⟨t.sampleQuery 16, List.mem_singleton.mp hz, rfl⟩
    · rw [queries_bind, queries_pure, List.append_nil] at hz
      obtain ⟨input, hinput, hcontext⟩ := ih _ hz
      exact ⟨input, hinput, hcontext⟩

/-! ## What is asked before a query -/

/-- **What is asked before a query**, for a key. Before a query to the transcript oracle that
holds a commitment (`commitmentOfQuery?`), which is a sample from a valid state that holds
one, or the query for the digest of such a state: the two queries of the binding points of its
root and seed, for the key's policy. Before any other query, and for a key without a policy:
nothing. -/
def bindingPre (key : Key) : blake3.Query → Blake3Comp Unit
  | ⟨.transcript, input⟩ =>
    match key.policy?, commitmentOfQuery? input with
    | some policy, some c =>
      Beep.bindingPoints policy (Beep.Join.seededClaim c.root c.mixerSeed) >>= fun _ => Pure.pure ()
    | _, _ => Pure.pure ()
  | _ => Pure.pure ()

/-- Before a sample from a valid state that holds a commitment, the binding points of its root
and seed are asked for. -/
theorem bindingPre_sampleQuery {key : Key} {policy : Beep.Policy}
    (hpolicy : key.policy? = some policy) {s : Transcript} (hs : s.Valid) {len : ℕ}
    (hlen : len < 2 ^ 64) {c : Commitment} (hc : commitment? s = some c) :
    bindingPre key ⟨.transcript, s.sampleQuery len⟩
      = Beep.bindingPoints policy (Beep.Join.seededClaim c.root c.mixerSeed)
        >>= fun _ => Pure.pure () := by
  change (match key.policy?, commitmentOfQuery? (s.sampleQuery len) with
    | some policy, some c =>
      Beep.bindingPoints policy (Beep.Join.seededClaim c.root c.mixerSeed) >>= fun _ => Pure.pure ()
    | _, _ => (Pure.pure () : Blake3Comp Unit)) = _
  rw [commitmentOfQuery?_sampleQuery hs hlen hc, hpolicy]

/-- Before the query for the digest of a valid state that holds a commitment, the binding
points of its root and seed are asked for. -/
theorem bindingPre_digestQuery {key : Key} {policy : Beep.Policy}
    (hpolicy : key.policy? = some policy) {t : Transcript} (ht : t.Valid)
    {c : Commitment} (hc : commitment? t = some c) :
    bindingPre key ⟨.transcript, t.digestQuery⟩
      = Beep.bindingPoints policy (Beep.Join.seededClaim c.root c.mixerSeed)
        >>= fun _ => Pure.pure () := by
  change (match key.policy?, commitmentOfQuery? t.digestQuery with
    | some policy, some c =>
      Beep.bindingPoints policy (Beep.Join.seededClaim c.root c.mixerSeed) >>= fun _ => Pure.pure ()
    | _, _ => (Pure.pure () : Blake3Comp Unit)) = _
  rw [commitmentOfQuery?_digestQuery ht hc, hpolicy]

/-- What is asked before a query to the transcript oracle is at most two queries to it, and
before a query to another oracle nothing. -/
theorem queryBound_bindingPre (key : Key) (x : blake3.Query) :
    (bindingPre key x).QueryBound fun j =>
      if x.1 = .transcript ∧ j = .transcript then 2 else 0 := by
  obtain ⟨i, input⟩ := x
  cases i
  case transcript =>
    change (match key.policy?, commitmentOfQuery? input with
      | some policy, some c =>
        Beep.bindingPoints policy (Beep.Join.seededClaim c.root c.mixerSeed)
          >>= fun _ => Pure.pure ()
      | _, _ => (Pure.pure () : Blake3Comp Unit)).QueryBound _
    split
    · refine (QueryBound.bind (queryBound_samplePoints 2 _) fun _ =>
        QueryBound.pure () fun _ => 0).mono fun j => ?_
      rcases eq_or_ne j .transcript with rfl | hj
      · simp
      · simp [hj]
    · exact QueryBound.pure _ _
  all_goals exact QueryBound.pure _ _

/-- What is asked before a query is asked in the context of the witness binding. -/
theorem witnessBinding_of_mem_queries_bindingPre (key : Key) (O : blake3.Tables)
    (x : blake3.Query) {z : blake3.Query} (hz : z ∈ (bindingPre key x).queries O) :
    ∃ input : Context × List UInt8, z = ⟨.transcript, input⟩
      ∧ input.1 = .witnessBinding := by
  obtain ⟨i, input⟩ := x
  cases i
  case transcript =>
    change z ∈ (match key.policy?, commitmentOfQuery? input with
      | some policy, some c =>
        Beep.bindingPoints policy (Beep.Join.seededClaim c.root c.mixerSeed)
          >>= fun _ => Pure.pure ()
      | _, _ => (Pure.pure () : Blake3Comp Unit)).queries O at hz
    split at hz
    · rw [queries_bind, queries_pure, List.append_nil] at hz
      exact context_of_mem_queries_samplePoints O 2 _ hz
    · exact absurd hz (by simp)
  all_goals exact absurd hz (by simp [bindingPre])

/-! ## The game -/

/-- **The game of soundness that asks for the binding points first**: the game for the key, in
which each query comes after the queries of `bindingPre` of it. -/
def pointsFirst (scales : ℕ) (key : Key) (A : Adversary) :
    Blake3Comp (Outcome (List (List Fp)) (List UInt8)) :=
  intercept (bindingPre key) (game scales key A)

/-- A query of the game is a query of the game that asks for the binding points first. -/
theorem mem_queries_pointsFirst (key : Key) (A : Adversary) (O : blake3.Tables)
    {x : blake3.Query} (hx : x ∈ (game scales key A).queries O) :
    x ∈ (pointsFirst scales key A).queries O := by
  rw [pointsFirst, queries_intercept]
  exact List.mem_flatMap.mpr ⟨x, hx, List.mem_append_right _ List.mem_cons_self⟩

/-- **The budget of the game that asks for the binding points first**: three times the game's
queries to the transcript oracle, and the game's queries to each other oracle. -/
theorem queryBound_pointsFirst {key : Key} {A : Adversary} {q : Blake3Oracle → ℕ}
    (hq : (game scales key A).QueryBound q) :
    (pointsFirst scales key A).QueryBound fun j => if j = .transcript then 3 * q .transcript else
        q j := by
  refine (QueryBound.intercept (p := fun i j => if i = .transcript ∧ j = .transcript then 2 else 0)
    (queryBound_bindingPre key) hq).mono fun j => le_of_eq ?_
  rcases eq_or_ne j .transcript with rfl | hj
  · simp only [and_true, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega
  · simp [hj]

/-- The whole budget of the game that asks for the binding points first: the game's, and two
more queries for each of its queries to the transcript oracle. -/
theorem sum_pointsFirst_budget (q : Blake3Oracle → ℕ) :
    (∑ j, if j = .transcript then 3 * q .transcript else q j)
      = (∑ j, q j) + 2 * q .transcript := by
  have hterm : ∀ j : Blake3Oracle, (if j = .transcript then 3 * q .transcript else q j)
      = q j + if j = .transcript then 2 * q .transcript else 0 := by
    intro j
    rcases eq_or_ne j .transcript with rfl | hj
    · simp only [↓reduceIte]
      omega
    · simp [hj]
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ]
  simp

/-- Sampling points from a state in the context of the witness binding asks no counted
query. -/
theorem chargeBound_samplePoints (count : ℕ) {t : Transcript}
    (ht : t.context = .witnessBinding) : (Beep.samplePoints count t).ChargeBound Counted 0 := by
  induction count generalizing t with
  | zero => exact ChargeBound.pure _ _
  | succ count ih =>
    refine ChargeBound.free (P := Counted) (i := Blake3Oracle.transcript)
      (t := t.sampleQuery 16) (not_counted_sampleQuery ht 16) fun block => ?_
    exact ChargeBound.bind (ih (by exact ht)) fun rest => ChargeBound.pure _ 0

/-- What is asked before a query has no counted query: the binding points are sampled in the
context of the witness binding. -/
theorem chargeBound_bindingPre (key : Key) (x : blake3.Query) :
    (bindingPre key x).ChargeBound Counted 0 := by
  obtain ⟨i, input⟩ := x
  cases i
  case transcript =>
    change (match key.policy?, commitmentOfQuery? input with
      | some policy, some c =>
        Beep.bindingPoints policy (Beep.Join.seededClaim c.root c.mixerSeed)
          >>= fun _ => Pure.pure ()
      | _, _ => (Pure.pure () : Blake3Comp Unit)).ChargeBound Counted 0
    split
    · exact ChargeBound.bind (chargeBound_samplePoints 2 rfl) fun _ => ChargeBound.pure () 0
    · exact ChargeBound.pure _ _
  all_goals exact ChargeBound.pure _ _

/-- **The counted queries of the game that asks for the binding points first** are at most the
queries of the game itself: the binding points are asked in the context of the witness binding,
and such a query is not counted. -/
theorem chargeBound_pointsFirst {key : Key} {A : Adversary} {q : Blake3Oracle → ℕ}
    (hq : (game scales key A).QueryBound q) : (pointsFirst scales key A).ChargeBound Counted (∑ i,
        q i) :=
  ChargeBound.intercept (chargeBound_bindingPre key) hq

/-- **The binding points come first.** Take a sample of the game from a valid state that holds
a commitment. In the log of the game that asks for the binding points first, against fixed
oracles, the two queries of the binding points of that root and seed have their entries before
the entry of the sample. -/
theorem bindingPoints_before {key : Key} {A : Adversary} {O : blake3.Tables}
    {policy : Beep.Policy} (hpolicy : key.policy? = some policy) {s : Transcript}
    (hs : s.Valid) {len : ℕ} (hlen : len < 2 ^ 64) {c : Commitment}
    (hc : commitment? s = some c)
    (hx : (⟨.transcript, s.sampleQuery len⟩ : blake3.Query) ∈ (game scales key A).queries O)
    {after before : blake3.Log} {r : Block}
    (hlog : (pointsFirst scales key A).logFrom O []
      = after ++ ⟨⟨.transcript, s.sampleQuery len⟩, r⟩ :: before) :
    ∀ z ∈ (Beep.bindingPoints policy (Beep.Join.seededClaim c.root c.mixerSeed)).queries O,
      z ∈ before.keys := by
  intro z hz
  refine pre_mem_keys_of_intercept (bindingPre key) (game scales key A) O hx ?_ hlog z ?_
  · intro y _ hmem
    obtain ⟨input, hinput, hcontext⟩ := witnessBinding_of_mem_queries_bindingPre key O y hmem
    have hquery : s.sampleQuery len = input := eq_of_heq (Sigma.mk.inj hinput).2
    have hwitness : s.context = .witnessBinding := by
      rw [← hcontext, ← hquery]
      rfl
    rw [commitment?_witnessBinding hwitness] at hc
    exact absurd hc (by simp)
  · rw [bindingPre_sampleQuery hpolicy hs hlen hc, queries_bind]
    exact List.mem_append_left _ hz

/-- **The binding points come before a digest too.** Take a query of the game for the digest
of a valid state that holds a commitment, as a proof of work asks. In the log of the game that
asks for the binding points first, the two queries of the binding points of that root and seed
have their entries before the entry of the digest's query. -/
theorem bindingPoints_before_digest {key : Key} {A : Adversary} {O : blake3.Tables}
    {policy : Beep.Policy} (hpolicy : key.policy? = some policy) {t : Transcript}
    (ht : t.Valid) {c : Commitment} (hc : commitment? t = some c)
    (hx : (⟨.transcript, t.digestQuery⟩ : blake3.Query) ∈ (game scales key A).queries O)
    {after before : blake3.Log} {r : Block}
    (hlog : (pointsFirst scales key A).logFrom O []
      = after ++ ⟨⟨.transcript, t.digestQuery⟩, r⟩ :: before) :
    ∀ z ∈ (Beep.bindingPoints policy (Beep.Join.seededClaim c.root c.mixerSeed)).queries O,
      z ∈ before.keys := by
  intro z hz
  refine pre_mem_keys_of_intercept (bindingPre key) (game scales key A) O hx ?_ hlog z ?_
  · intro y _ hmem
    obtain ⟨input, hinput, hcontext⟩ := witnessBinding_of_mem_queries_bindingPre key O y hmem
    have hquery : t.digestQuery = input := eq_of_heq (Sigma.mk.inj hinput).2
    have hwitness : t.context = .witnessBinding := by
      rw [← hcontext, ← hquery]
      rfl
    rw [commitment?_witnessBinding hwitness] at hc
    exact absurd hc (by simp)
  · rw [bindingPre_digestQuery hpolicy ht hc, queries_bind]
    exact List.mem_append_left _ hz

/-- **The binding points come before every query that holds their commitment.** In the log of
the game that asks for the binding points first, against fixed oracles, take an entry whose
query is a sample from a valid state that holds a commitment, or the query for the digest of
such a state. The two queries of the binding points of that root and seed have their entries
before it. The entry is not asked to be of a query of the game: an entry of the log that is no
query of the game is a query of the binding points, whose states hold no commitment. -/
theorem bindingPoints_before_entry {key : Key} {A : Adversary} {O : blake3.Tables}
    {policy : Beep.Policy} (hpolicy : key.policy? = some policy) {t : Transcript}
    (ht : t.Valid) {c : Commitment} (hc : commitment? t = some c)
    {input : Context × List UInt8}
    (hinput : (∃ len, len < 2 ^ 64 ∧ input = t.sampleQuery len) ∨ input = t.digestQuery)
    {after before : blake3.Log} {r : Block}
    (hlog : (pointsFirst scales key A).logFrom O [] = after ++ ⟨⟨.transcript, input⟩, r⟩ ::
        before) :
    ∀ z ∈ (Beep.bindingPoints policy (Beep.Join.seededClaim c.root c.mixerSeed)).queries O,
      z ∈ before.keys := by
  have hcontext : input.1 = t.context := by
    rcases hinput with ⟨len, -, rfl⟩ | rfl <;> rfl
  -- The entry is of a query of the game: a query of the binding points holds no commitment.
  have hgame : (⟨.transcript, input⟩ : blake3.Query) ∈ (game scales key A).queries O := by
    have hmem : (⟨⟨.transcript, input⟩, r⟩ : Σ x : blake3.Query, blake3.range x.1)
        ∈ (pointsFirst scales key A).logFrom O [] := by
      rw [hlog]
      exact List.mem_append_right _ List.mem_cons_self
    rcases mem_queries_of_mem_logFrom_intercept (bindingPre key) (game scales key A) O hmem with
      h | ⟨y, -, h⟩
    · exact h
    · obtain ⟨input', hinput', hwitness⟩ := witnessBinding_of_mem_queries_bindingPre key O y h
      have hsame : input = input' := eq_of_heq (Sigma.mk.inj hinput').2
      rw [← hsame, hcontext] at hwitness
      rw [commitment?_witnessBinding hwitness] at hc
      exact absurd hc (by simp)
  rcases hinput with ⟨len, hlen, rfl⟩ | rfl
  · exact bindingPoints_before hpolicy ht hlen hc hgame hlog
  · exact bindingPoints_before_digest hpolicy ht hc hgame hlog

/-! ## The reductions, in a game that asks more -/

/-- **What the composition takes from the reductions, in a game that asks more**: the
hypotheses for a key, an adversary and a budget, each as a named field, with the log and the
chances of the game in which each query comes after the queries of `pre`. The message is
`committed`, a function of that game's log and of what the adversary output. The claims and the
lemmas are about the verifier's run against fixed oracles, which the queries of `pre` do not
change. -/
structure ReductionsAsking (pre : blake3.Query → Blake3Comp Unit) (scales : ℕ) (key : Key)
    (A : Adversary)
    (classError : ℚ≥0) (budget : ℕ) (Message : Type) where
  /-- **The committed message** of a run, read from the log of the game that asks more and from
  the public inputs and the bytes of the proof. -/
  committed : blake3.Log → List (List Fp) × List UInt8 → Message
  /-- The statement holds of the message. -/
  relation : List (List Fp) → Message → Prop
  /-- The claim that the masked Pallas reduction leaves holds of the message. -/
  pallasClaim : blake3.Tables → Message → Prop
  /-- The claim that the fp64 bit sumcheck leaves holds of the message. -/
  bitSumcheckClaim : blake3.Tables → Message → Prop
  /-- The claim that the BitZ reduction leaves holds of the message. -/
  bitzClaim : blake3.Tables → Message → Prop
  /-- The packed claim that the ring switch leaves holds of the message. -/
  packedClaim : blake3.Tables → Message → Prop
  /-- The classes of challenges, each a way for a run to go wrong. -/
  classes : List Way
  /-- The events of two answers. -/
  pairs : List (blake3.Log → Prop)
  /-- The chance that the log is bad in a class, in the game that asks more, is at most
  `classError`. -/
  classes_le :
    ((intercept pre (game scales key A)).runRandom []).toOuterMeasure {y | ∃ w ∈ classes, w.Bad y.2}
      ≤ bound classError
  /-- The chance of an event of two answers, in the game that asks more, is at most
  `C(budget, 2) / 2 ^ 256`. -/
  pairs_le : ∀ B ∈ pairs,
    ((intercept pre (game scales key A)).runRandom []).toOuterMeasure {y | B y.2}
      ≤ bound (pairError budget)
  /-- The lemma of the masked Pallas reduction: its claim holds of the message only if the
  statement does, or the run went wrong. -/
  pallas : ∀ O, Accepts scales key A O →
    pallasClaim O (committed ((intercept pre (game scales key A)).logFrom O []) (A.runTables O)) →
    relation (A.runTables O).1
        (committed ((intercept pre (game scales key A)).logFrom O []) (A.runTables O))
      ∨ Breaks classes pairs ((intercept pre (game scales key A)).logFrom O [])
  /-- The lemma of the fp64 bit sumcheck. -/
  bitSumcheck : ∀ O, Accepts scales key A O →
    bitSumcheckClaim O (committed ((intercept pre (game scales key A)).logFrom O []) (A.runTables
        O)) →
    pallasClaim O (committed ((intercept pre (game scales key A)).logFrom O []) (A.runTables O))
      ∨ Breaks classes pairs ((intercept pre (game scales key A)).logFrom O [])
  /-- The lemma of the BitZ reduction. -/
  bitz : ∀ O, Accepts scales key A O →
    bitzClaim O (committed ((intercept pre (game scales key A)).logFrom O []) (A.runTables O)) →
    bitSumcheckClaim O (committed ((intercept pre (game scales key A)).logFrom O []) (A.runTables
        O))
      ∨ Breaks classes pairs ((intercept pre (game scales key A)).logFrom O [])
  /-- The lemma of the ring switch. -/
  ringSwitch : ∀ O, Accepts scales key A O →
    packedClaim O (committed ((intercept pre (game scales key A)).logFrom O []) (A.runTables O)) →
    bitzClaim O (committed ((intercept pre (game scales key A)).logFrom O []) (A.runTables O))
      ∨ Breaks classes pairs ((intercept pre (game scales key A)).logFrom O [])
  /-- The lemma of the opening: when the verifier accepts, the packed claim holds of the
  message, or the run went wrong. -/
  opening : ∀ O, Accepts scales key A O →
    packedClaim O (committed ((intercept pre (game scales key A)).logFrom O []) (A.runTables O))
      ∨ Breaks classes pairs ((intercept pre (game scales key A)).logFrom O [])

namespace ReductionsAsking

variable {pre : blake3.Query → Blake3Comp Unit} {key : Key} {A : Adversary}
  {classError : ℚ≥0} {budget : ℕ} {Message : Type}

/-- **The reductions together, for the committed message.** If the verifier accepts, against
fixed oracles, a statement that does not hold of the committed message of the run, the run of
the game that asks more went wrong. -/
theorem breaks_of_accepts_committed (R : ReductionsAsking pre scales key A classError budget
    Message)
    {O : blake3.Tables} (haccepts : Accepts scales key A O)
    (hfalse : ¬R.relation (A.runTables O).1
      (R.committed ((intercept pre (game scales key A)).logFrom O []) (A.runTables O))) :
    Breaks R.classes R.pairs ((intercept pre (game scales key A)).logFrom O []) := by
  rcases R.opening O haccepts with hpacked | h
  · rcases R.ringSwitch O haccepts hpacked with hbitz | h
    · rcases R.bitz O haccepts hbitz with hbits | h
      · rcases R.bitSumcheck O haccepts hbits with hpallas | h
        · rcases R.pallas O haccepts hpallas with hrelation | h
          · exact absurd hrelation hfalse
          · exact h
        · exact h
      · exact h
    · exact h
  · exact h

/-- **Soundness with the extractor's message, from the lemmas of the reductions in a game that asks
more.** Under the hypotheses of `ReductionsAsking`, in the game that asks `pre` before each query,
the verifier accepts a statement that does not hold of the committed message, read by `committed`
from the log of the run and from what the adversary output, with probability at most
`classError` and `pairError budget` for each event of two answers. -/
theorem committed_prob_le (R : ReductionsAsking pre scales key A classError budget Message) :
    ((intercept pre (game scales key A)).runRandom []).toOuterMeasure
        {y | y.1.accepted = true
          ∧ ¬R.relation y.1.statement (R.committed y.2 (y.1.statement, y.1.proof))}
      ≤ bound (classError + R.pairs.length * pairError budget) := by
  have hpairs := toOuterMeasure_exists_mem_le ((intercept pre (game scales key A)).runRandom [])
    R.pairs (fun B => {y | B y.2}) (fun _ => bound (pairError budget)) R.pairs_le
  have h := event_prob_le_of_breaks (A := intercept pre (game scales key A))
    (Finset.univ : Finset Bool)
    (Bad := fun k log => if k then ∃ w ∈ R.classes, w.Bad log else ∃ B ∈ R.pairs, B log)
    (δ := fun k => if k then bound classError
      else (R.pairs.map fun _ => bound (pairError budget)).sum)
    (fun k _ => by
      cases k
      · exact hpairs
      · exact R.classes_le)
    (E := {y | y.1.accepted = true
      ∧ ¬R.relation y.1.statement (R.committed y.2 (y.1.statement, y.1.proof))}) fun O hO => by
      rw [runTables_intercept, game, runTables_soundnessGame] at hO
      rcases R.breaks_of_accepts_committed hO.1 hO.2 with h | h
      · exact ⟨true, Finset.mem_univ _, h⟩
      · exact ⟨false, Finset.mem_univ _, h⟩
  refine h.trans_eq ?_
  rw [bound_add, bound_mul, bound_natCast, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, List.map_const', List.sum_replicate, nsmul_eq_mul]

/-- **Soundness, from the lemmas of the reductions in a game that asks more.** Under the
hypotheses of `ReductionsAsking`, the adversary gets the verifier of the key to accept public
inputs for which the statement holds of no message with probability at most `classError` and
`pairError budget` for each event of two answers. The chance is that of the game itself: asking
more does not change the distribution of what the adversary outputs and of what the verifier
decides. It follows from `committed_prob_le`, whose event contains this one. -/
theorem soundness_prob_le (R : ReductionsAsking pre scales key A classError budget Message) :
    ((game scales key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ ¬∃ message, R.relation y.1.statement message}
      ≤ bound (classError + R.pairs.length * pairError budget) :=
  (intercept_prob_eq pre (game scales key A) {r : Outcome (List (List Fp)) (List UInt8) |
      r.accepted = true ∧ ¬∃ message, R.relation r.statement message}).symm.trans_le
    ((PMF.toOuterMeasure_mono _ fun _ hy => And.intro hy.1.1 fun h => hy.1.2 ⟨_, h⟩).trans
      R.committed_prob_le)

end ReductionsAsking

end PQZcash.Hinoki.Composition
