module

public import PQZcash.Hinoki.Soundness.Composition.Replay
public import PQZcash.Hinoki.Soundness.Composition.Verifier.BreakData
public import PQZcash.Hinoki.Transcript.Decode
public import PQZcash.Oracle.Preamble

@[expose] public section

/-!
# The search that finds a class behind a test

The classes behind a proof of work or a test have a property of the form: there are a
transcript, functions `O` that give the answers of the log, and an entry of the log with the
log before it, such that conditions hold. None of the three is given by the log directly. This
file has what makes the three a search through the log:

* `answersOf log` are the answers of the log as functions, and stand for `O`: the conditions of
  a class ask `O` only at queries that the log holds (`answersOf_of_mem`, `run_answersOf`).
* `splitsOf log` are the entries of the log, each with the log before it (`mem_splitsOf`).
* The transcript is one of a list that is read from the queries of the log, which the class
  gives (`digestStates`, `sampledStates`, `prefixStates`, `workNonces`, `circuitNonces`).
* `Finder.ofSearch` is the finder of a property that holds exactly when a candidate of a list
  passes a test that is decided, and `Finder.ofSplits` the finder of a property of the form
  above (`exists_split_iff`). `Finder.andNot` adds a condition that is decided, and
  `Finder.withoutHalfCollision` the condition that no two answers of the transcript oracle agree
  in their first 32 bytes.

The witness of such a finder is the candidate that passed, with its entry of the log. The
search goes through every candidate and every entry: its cost is their product.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Oracle PQZcash.Oracle.OracleSpec PQZcash.Oracle.MultiOracleComp

/-! ## The answers of a log, as functions -/

/-- The answer that stands for a query which a log does not hold: zero bytes. -/
def zeroAnswer : (i : Blake3Oracle) → blake3.range i
  | .transcript => Vector.replicate 64 0
  | .merkleLeaf => Vector.replicate 32 0
  | .merkleSaltedLeaf => Vector.replicate 32 0
  | .merkleNode => Vector.replicate 32 0
  | .bindingWeights => Vector.replicate 64 0

/-- **The answers of a log, as functions**: the answer of the newest entry of the log with the
query, and zero bytes for a query that the log does not hold. -/
def answersOf (log : blake3.Log) : blake3.Tables := patched log fun i _ => zeroAnswer i

/-- The functions `O` give the answers of the log. -/
def Agrees (O : blake3.Tables) (log : blake3.Log) : Prop :=
  ∀ e ∈ log, O e.fst.fst e.fst.snd = e.snd

/-- Whether functions give the answers of a log is decided entry by entry. -/
instance Agrees.decidable (O : blake3.Tables) (log : blake3.Log) : Decidable (Agrees O log) :=
  inferInstanceAs (Decidable (∀ e ∈ log, O e.fst.fst e.fst.snd = e.snd))

/-- **At a query that the log holds, its answers are those of any functions that give its
answers.** -/
theorem answersOf_of_mem {log : blake3.Log} {O : blake3.Tables} (hO : Agrees O log)
    {x : blake3.Query} (hx : x ∈ log.keys) : answersOf log x.fst x.snd = O x.fst x.snd := by
  obtain ⟨i, t⟩ := x
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (List.dlookup_isSome.mpr hx)
  have hmem : (⟨⟨i, t⟩, r⟩ : Σ x : blake3.Query, blake3.range x.fst) ∈ log := List.of_mem_dlookup hr
  change (log.dlookup (⟨i, t⟩ : blake3.Query)).getD _ = O i t
  rw [hr, Option.getD_some]
  exact (hO _ hmem).symm

/-- If some functions give the answers of a log, the answers of the log as functions do. -/
theorem agrees_answersOf {log : blake3.Log} {O : blake3.Tables} (hO : Agrees O log) :
    Agrees (answersOf log) log := fun e he =>
  (answersOf_of_mem hO (List.mem_keys_of_mem he)).trans (hO e he)

/-- **A computation whose queries the log holds runs the same against the answers of the log**
as against any functions that give them: the same result and the same queries. -/
theorem run_answersOf {α : Type} (C : Blake3Comp α) {log : blake3.Log} {O : blake3.Tables}
    (hO : Agrees O log) (hqueries : ∀ x ∈ C.queries O, x ∈ log.keys) :
    C.runTables (answersOf log) = C.runTables O ∧ C.queries (answersOf log) = C.queries O :=
  run_eq_of_agree C (answersOf log) O fun x hx => answersOf_of_mem hO (hqueries x hx)

/-! ## The entries of a log, each with the log before it -/

/-- An element of a list with the elements on its two sides. In a log the newest entry is first:
the elements before the entry in the list were asked after it. -/
structure Split (α : Type) where
  /-- The elements before the entry in the list: in a log, those asked after it. -/
  after : List α
  /-- The element. -/
  entry : α
  /-- The elements after the entry in the list: in a log, the log before the entry. -/
  before : List α

/-- The elements of a list, each with the elements on its two sides. -/
def splitsOf {α : Type} : List α → List (Split α)
  | [] => []
  | e :: l => ⟨[], e, l⟩ :: (splitsOf l).map fun s => ⟨e :: s.after, s.entry, s.before⟩

/-- The splits of a list are the ways to write it as elements, an element, and elements. -/
theorem mem_splitsOf {α : Type} : ∀ {l : List α} {s : Split α},
    s ∈ splitsOf l ↔ l = s.after ++ s.entry :: s.before
  | [], s => by simp [splitsOf]
  | e :: l, ⟨after, entry, before⟩ => by
    rw [splitsOf, List.mem_cons, List.mem_map]
    constructor
    · rintro (h | ⟨s', hs', h⟩)
      · obtain ⟨rfl, rfl, rfl⟩ := Split.mk.inj h
        rfl
      · obtain ⟨rfl, rfl, rfl⟩ := Split.mk.inj h
        exact congrArg (e :: ·) (mem_splitsOf.mp hs')
    · intro h
      cases after with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact Or.inl rfl
      | cons a after =>
        obtain ⟨rfl, h⟩ := List.cons.inj h
        exact Or.inr ⟨⟨after, entry, before⟩, mem_splitsOf.mpr h, rfl⟩

/-- A property of an entry of a list and the list after it holds somewhere exactly when it holds
at one of the splits: so it is decided. -/
theorem exists_split_iff_mem {α : Type} {l : List α} {P : Split α → Prop} :
    (∃ after e before, l = after ++ e :: before ∧ P ⟨after, e, before⟩)
      ↔ ∃ s ∈ splitsOf l, P s :=
  ⟨fun ⟨after, e, before, h, hp⟩ => ⟨⟨after, e, before⟩, mem_splitsOf.mpr h, hp⟩,
    fun ⟨s, hs, hp⟩ => ⟨s.after, s.entry, s.before, mem_splitsOf.mp hs, hp⟩⟩

/-! ## The finder of a search -/

/-- **The finder of a property that a search decides**: the property holds exactly when a
candidate of a list, computed from the log, has a property that is decided. The witness is the
candidate. The search goes through the whole list. -/
def Finder.ofSearch {Bad : blake3.Log → Prop} {γ : Type} (cands : blake3.Log → List γ)
    (P : blake3.Log → γ → Prop) [∀ log c, Decidable (P log c)]
    (hBad : ∀ log, Bad log ↔ ∃ c ∈ cands log, P log c) : Finder Bad where
  Witness log := {c : γ // c ∈ cands log ∧ P log c}
  find log := (cands log).attach.findSome? fun c =>
    if h : P log c.val then some ⟨c.val, c.property, h⟩ else none
  sound w := (hBad _).mpr ⟨w.val, w.property.left, w.property.right⟩
  complete h := by
    obtain ⟨c, hc, hp⟩ := (hBad _).mp h
    rw [List.findSome?_isSome_iff]
    exact ⟨⟨c, hc⟩, List.mem_attach _ _, by simp [hp]⟩

/-- **A property with functions and an entry of the log, as a search.** Suppose that the
candidate of a property is always in a list, and that the property holds for the answers of the
log when it holds for functions that give them. Then there are a candidate, functions that give
the answers of the log, and an entry of the log with the property, exactly when a candidate of
the list and a split of the log have it for the answers of the log, which give themselves. -/
theorem exists_split_iff {γ : Type}
    {S : γ → blake3.Tables → Split (Σ x : blake3.Query, blake3.range x.fst) → Prop}
    {cands : List γ} {log : blake3.Log}
    (hcand : ∀ c O s, log = s.after ++ s.entry :: s.before → Agrees O log → S c O s → c ∈ cands)
    (hS : ∀ c O s, log = s.after ++ s.entry :: s.before → Agrees O log → S c O s →
      S c (answersOf log) s) :
    (∃ c O after e before, log = after ++ e :: before ∧ Agrees O log ∧ S c O ⟨after, e, before⟩)
      ↔ ∃ p ∈ cands.product (splitsOf log),
        Agrees (answersOf log) log ∧ S p.fst (answersOf log) p.snd := by
  constructor
  · rintro ⟨c, O, after, e, before, hsplit, hO, h⟩
    exact ⟨(c, ⟨after, e, before⟩),
      List.pair_mem_product.mpr ⟨hcand c O _ hsplit hO h, mem_splitsOf.mpr hsplit⟩,
      agrees_answersOf hO, hS c O _ hsplit hO h⟩
  · rintro ⟨⟨c, s⟩, hmem, hO, h⟩
    exact ⟨c, answersOf log, s.after, s.entry, s.before,
      mem_splitsOf.mp (List.pair_mem_product.mp hmem).right, hO, h⟩

/-- **The finder of a property with functions and an entry of the log.** The property is that
there are a candidate, functions that give the answers of the log, and an entry of the log,
with a condition `S`. The candidate is always in a list that is computed from the log, the
condition passes to the answers of the log, and there it is decided. The witness is the
candidate with the entry, between the entries after and before it. -/
def Finder.ofSplits {Bad : blake3.Log → Prop} {γ : Type}
    (S : blake3.Log → γ → blake3.Tables → Split (Σ x : blake3.Query, blake3.range x.fst) → Prop)
    (cands : blake3.Log → List γ) [∀ log c s, Decidable (S log c (answersOf log) s)]
    (hBad : ∀ log, Bad log ↔ ∃ c O after e before,
      log = after ++ e :: before ∧ Agrees O log ∧ S log c O ⟨after, e, before⟩)
    (hcand : ∀ log c O s, log = s.after ++ s.entry :: s.before → Agrees O log → S log c O s →
      c ∈ cands log)
    (hS : ∀ log c O s, log = s.after ++ s.entry :: s.before → Agrees O log → S log c O s →
      S log c (answersOf log) s) : Finder Bad :=
  Finder.ofSearch (fun log => (cands log).product (splitsOf log))
    (fun log p => Agrees (answersOf log) log ∧ S log p.fst (answersOf log) p.snd)
    fun log => (hBad log).trans (exists_split_iff (hcand log) (hS log))

/-- A finder of a property is a finder of any property that the same logs have. -/
def Finder.ofIff {Bad Bad' : blake3.Log → Prop} (F : Finder Bad)
    (h : ∀ log, Bad' log ↔ Bad log) : Finder Bad' where
  Witness := F.Witness
  find := F.find
  sound w := (h _).mpr (F.sound w)
  complete hbad := F.complete ((h _).mp hbad)

/-- Whether a value that may be missing is there and has a property is decided by a look at
it. -/
instance decidableExistsSome {α : Type} (o : Option α) (P : α → Prop) [DecidablePred P] :
    Decidable (∃ a, o = some a ∧ P a) :=
  match o with
  | some a =>
    decidable_of_iff (P a) ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, h, hp⟩ => Option.some.inj h ▸ hp⟩
  | none => isFalse fun ⟨a, h, _⟩ => absurd h (Option.some_ne_none a).symm

/-- **A finder with a condition that is decided.** The finder of a property is that of the
property with the condition that another, which is decided, does not hold. -/
def Finder.andNot {Bad : blake3.Log → Prop} (F : Finder Bad) (N : blake3.Log → Prop)
    [DecidablePred N] : Finder fun log => Bad log ∧ ¬N log where
  Witness log := {_w : F.Witness log // ¬N log}
  find log := if h : N log then none else (F.find log).map fun w => ⟨w, h⟩
  sound w := ⟨F.sound w.val, w.property⟩
  complete h := by
    have hfind := F.complete h.left
    simp only [h.right, ↓reduceDIte, Option.isSome_map]
    exact hfind

/-- Whether two answers of the transcript oracle in a log agree in their first 32 bytes is
decided by the scan of the log for two such answers. -/
instance decidableHalfCollision (log : blake3.Log) :
    Decidable (log.HasProjCollision .transcript Transcript.half) :=
  decidable_of_iff _ (Log.isSome_findProjCollision_iff log .transcript Transcript.half)

/-- **A finder in a log where no two digests agree in their first 32 bytes**: the finder of a
property with that condition, which the scan of the log for two such answers decides. -/
def Finder.withoutHalfCollision {Bad : blake3.Log → Prop} (F : Finder Bad) :
    Finder fun log => Bad log ∧ ¬log.HasProjCollision .transcript Transcript.half :=
  F.andNot fun log => log.HasProjCollision .transcript Transcript.half

/-! ## The candidates that a log gives -/

/-- The inputs of the queries to the transcript oracle that a log holds. -/
def transcriptInputs (log : blake3.Log) : List (Context × List UInt8) :=
  log.filterMap fun e =>
    match e with
    | ⟨⟨.transcript, input⟩, _⟩ => some input
    | ⟨⟨.merkleLeaf, _⟩, _⟩ => none
    | ⟨⟨.merkleSaltedLeaf, _⟩, _⟩ => none
    | ⟨⟨.merkleNode, _⟩, _⟩ => none
    | ⟨⟨.bindingWeights, _⟩, _⟩ => none

/-- The inputs are those of the queries to the transcript oracle among the keys of the log. -/
theorem mem_transcriptInputs {log : blake3.Log} {input : Context × List UInt8} :
    input ∈ transcriptInputs log ↔ (⟨.transcript, input⟩ : blake3.Query) ∈ log.keys := by
  rw [transcriptInputs, List.mem_filterMap, List.mem_keys]
  constructor
  · rintro ⟨⟨⟨i, t⟩, r⟩, hmem, h⟩
    cases i
    case transcript =>
      obtain rfl : t = input := Option.some.inj h
      exact ⟨r, hmem⟩
    all_goals exact absurd h (Option.some_ne_none input).symm
  · rintro ⟨r, hr⟩
    exact ⟨⟨⟨.transcript, input⟩, r⟩, hr, rfl⟩

/-- The answer, if its query has the given input. -/
def answerIf (input input' : Context × List UInt8) (answer : Block) : Option Block :=
  if input' = input then some answer else none

/-- The answers that a log has to a query to the transcript oracle. -/
def transcriptAnswers (log : blake3.Log) (input : Context × List UInt8) : List Block :=
  log.filterMap fun e =>
    match e with
    | ⟨⟨.transcript, input'⟩, answer⟩ => answerIf input input' answer
    | ⟨⟨.merkleLeaf, _⟩, _⟩ => none
    | ⟨⟨.merkleSaltedLeaf, _⟩, _⟩ => none
    | ⟨⟨.merkleNode, _⟩, _⟩ => none
    | ⟨⟨.bindingWeights, _⟩, _⟩ => none

/-- The answers are those of the entries of the log with the query. -/
theorem mem_transcriptAnswers {log : blake3.Log} {input : Context × List UInt8} {answer : Block} :
    answer ∈ transcriptAnswers log input
      ↔ (⟨⟨.transcript, input⟩, answer⟩ : Σ x : blake3.Query, blake3.range x.fst) ∈ log := by
  rw [transcriptAnswers, List.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨i, t⟩, r⟩, hmem, h⟩
    cases i
    case transcript =>
      change answerIf input t r = some answer at h
      unfold answerIf at h
      split at h
      · next heq =>
        obtain rfl : r = answer := Option.some.inj h
        exact heq ▸ hmem
      · exact absurd h (Option.some_ne_none answer).symm
    all_goals exact absurd h (Option.some_ne_none answer).symm
  · intro h
    refine ⟨_, h, ?_⟩
    change answerIf input input answer = some answer
    simp [answerIf]

/-- The answer of an entry of a log, if the entry is the query to the transcript oracle with the
given input. -/
def answerAt? (input : Context × List UInt8) :
    (Σ x : blake3.Query, blake3.range x.fst) → Option Block
  | ⟨⟨.transcript, input'⟩, answer⟩ => answerIf input input' answer
  | ⟨⟨.merkleLeaf, _⟩, _⟩ => none
  | ⟨⟨.merkleSaltedLeaf, _⟩, _⟩ => none
  | ⟨⟨.merkleNode, _⟩, _⟩ => none
  | ⟨⟨.bindingWeights, _⟩, _⟩ => none

/-- The reader gives an answer exactly when the entry is the query with that answer. -/
theorem answerAt?_eq_some_iff {input : Context × List UInt8}
    {e : Σ x : blake3.Query, blake3.range x.fst} {answer : Block} :
    answerAt? input e = some answer ↔ e = ⟨⟨.transcript, input⟩, answer⟩ := by
  constructor
  · obtain ⟨⟨i, t⟩, r⟩ := e
    cases i
    case transcript =>
      intro h
      change answerIf input t r = some answer at h
      unfold answerIf at h
      split at h
      · next heq =>
        obtain rfl : r = answer := Option.some.inj h
        exact heq ▸ rfl
      · exact absurd h (Option.some_ne_none answer).symm
    all_goals
      intro h
      exact absurd h (Option.some_ne_none answer).symm
  · rintro rfl
    change answerIf input input answer = some answer
    simp [answerIf]

/-- The valid transcripts whose digests a log asks for. -/
def digestStates (log : blake3.Log) : List Transcript :=
  (transcriptInputs log).filterMap Transcript.digestState?

/-- A valid transcript whose digest the log asks for is among `digestStates`. -/
theorem mem_digestStates {log : blake3.Log} {t : Transcript} (ht : t.Valid)
    (h : (⟨.transcript, t.digestQuery⟩ : blake3.Query) ∈ log.keys) : t ∈ digestStates log :=
  List.mem_filterMap.mpr ⟨_, mem_transcriptInputs.mpr h,
    Transcript.digestState?_eq_some_iff.mpr ⟨ht, rfl⟩⟩

/-- The valid states that a log samples from, fewer than `2 ^ 64` bytes. -/
def sampledStates (log : blake3.Log) : List Transcript :=
  (transcriptInputs log).filterMap fun input =>
    (Transcript.sampledState? input).map fun p => p.fst

/-- A valid state that the log samples from is among `sampledStates`. -/
theorem mem_sampledStates {log : blake3.Log} {s : Transcript} (hs : s.Valid) {len : ℕ}
    (hlen : len < 2 ^ 64)
    (h : (⟨.transcript, s.sampleQuery len⟩ : blake3.Query) ∈ log.keys) : s ∈ sampledStates log :=
  List.mem_filterMap.mpr ⟨_, mem_transcriptInputs.mpr h, by
    rw [Transcript.sampledState?_eq_some_iff.mpr ⟨hs, hlen, rfl⟩]
    rfl⟩

/-- The states that a transcript went through: those with its context and the first steps of
its history. -/
def prefixesOf (s : Transcript) : List Transcript :=
  (List.range (s.history.length + 1)).map fun n => ⟨s.context, s.history.take n⟩

/-- A state with more steps after it is one of the states that the longer one went through. -/
theorem mem_prefixesOf (context : Context) (history more : List Transcript.Entry) :
    (⟨context, history⟩ : Transcript) ∈ prefixesOf ⟨context, history ++ more⟩ := by
  refine List.mem_map.mpr ⟨history.length, List.mem_range.mpr ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · simp

/-- The states that the states which a log samples from went through. -/
def prefixStates (log : blake3.Log) : List Transcript :=
  (sampledStates log).flatMap prefixesOf

/-- A state is among `prefixStates` if the log samples from a valid state that has more steps
after it. -/
theorem mem_prefixStates {log : blake3.Log} {s : Transcript} {more : List Transcript.Entry}
    (hvalid : (⟨s.context, s.history ++ more⟩ : Transcript).Valid) {len : ℕ} (hlen : len < 2 ^ 64)
    (h : (⟨.transcript, (⟨s.context, s.history ++ more⟩ : Transcript).sampleQuery len⟩ :
      blake3.Query) ∈ log.keys) : s ∈ prefixStates log :=
  List.mem_flatMap.mpr ⟨_, mem_sampledStates hvalid hlen h, mem_prefixesOf s.context s.history more⟩

/-- The nonces of the proofs of work that a log asks for. -/
def workNonces (log : blake3.Log) : List UInt64 :=
  (transcriptInputs log).filterMap fun input =>
    (Transcript.workParts? input).map fun p => p.nonce

/-- The query of a proof of work is read as the first 32 bytes of its digest, its bits below
`2 ^ 32`, which are all that its four bytes hold, and its nonce. -/
theorem workParts?_workQuery_mod (digest : Block) (bits : ℕ) (nonce : UInt64) :
    Transcript.workParts? (Transcript.workQuery digest bits nonce)
      = some { half := Transcript.half digest, bits := bits % 2 ^ 32, nonce := nonce } := by
  have hbytes : CompPoly.Bytes.toListLE 4 (bits % 2 ^ 32) = CompPoly.Bytes.toListLE 4 bits := by
    have := CompPoly.Bytes.toListLE_ofListLE (CompPoly.Bytes.toListLE 4 bits)
    rwa [CompPoly.Bytes.length_toListLE, CompPoly.Bytes.ofListLE_toListLE,
      show (256 : ℕ) ^ 4 = 2 ^ 32 by norm_num] at this
  rw [← Transcript.workParts?_workQuery digest (Nat.mod_lt bits (by norm_num)) nonce,
    Transcript.workQuery, Transcript.workQuery, hbytes]

/-- The nonce of a proof of work that the log asks for is among `workNonces`. -/
theorem mem_workNonces {log : blake3.Log} {digest : Block} {bits : ℕ} {nonce : UInt64}
    (h : (⟨.transcript, Transcript.workQuery digest bits nonce⟩ : blake3.Query) ∈ log.keys) :
    nonce ∈ workNonces log :=
  List.mem_filterMap.mpr ⟨_, mem_transcriptInputs.mpr h, by
    rw [workParts?_workQuery_mod]
    rfl⟩

/-- The nonces of the proofs of work of the circuit transcript that a log asks for. -/
def circuitNonces (log : blake3.Log) : List UInt64 :=
  (transcriptInputs log).filterMap fun input =>
    (Transcript.circuitWorkParts? input).map fun p => p.snd

/-- The nonce of a proof of work of the circuit transcript that the log asks for is among
`circuitNonces`. -/
theorem mem_circuitNonces {log : blake3.Log} {seed : Vector UInt8 32} {nonce : UInt64}
    (h : (⟨.transcript, Transcript.circuitWorkQuery seed nonce⟩ : blake3.Query) ∈ log.keys) :
    nonce ∈ circuitNonces log :=
  List.mem_filterMap.mpr ⟨_, mem_transcriptInputs.mpr h, by
    rw [Transcript.circuitWorkParts?_eq_some_iff.mpr rfl]
    rfl⟩

/-! ## The queries for the weights of a seed -/

/-- Whether the input of a query to the keyed oracle is for the given seed. -/
def seedIs (seed : Digest) (input : Digest × ℕ) : Bool := decide (input.fst = seed)

/-- Whether a query is to the keyed oracle for a weight of the given seed. -/
def isSeedQuery (seed : Digest) : blake3.Query → Bool
  | ⟨.bindingWeights, input⟩ => seedIs seed input
  | ⟨.transcript, _⟩ => false
  | ⟨.merkleLeaf, _⟩ => false
  | ⟨.merkleSaltedLeaf, _⟩ => false
  | ⟨.merkleNode, _⟩ => false

/-- A log has a query for a weight of a seed exactly when the scan of its queries finds one. -/
theorem exists_seedQuery_iff {log : blake3.Log} {seed : Digest} :
    (∃ k : ℕ, (⟨.bindingWeights, (seed, k)⟩ : blake3.Query) ∈ log.keys)
      ↔ log.keys.any (isSeedQuery seed) = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨_, hk, ?_⟩
    change seedIs seed (seed, k) = true
    simp [seedIs]
  · rintro ⟨⟨i, input⟩, hmem, h⟩
    cases i
    case bindingWeights =>
      change seedIs seed input = true at h
      obtain ⟨seed', k⟩ := input
      obtain rfl : seed' = seed := by simpa [seedIs] using h
      exact ⟨k, hmem⟩
    all_goals exact absurd h Bool.false_ne_true

end PQZcash.Hinoki.Composition
