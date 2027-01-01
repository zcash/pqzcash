module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Blocks
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Terms
public import PQZcash.Hinoki.Soundness.Join.Opening.Log

@[expose] public section

/-!
# The class of a round of the opening

The opening's step says that a challenge of the exchange is in its set
(`Beep.Sets.Hit`), for the explicit sets of the analysis (`Beep.Join.setsOf`). The composition
counts answers of the oracles. This file is the step between the two that every round of field
elements shares: the set of a round as a function of the log before a query and of the state
that the round's block is sampled from, the class, the bound on its chance with the round's
term, and the tie from a block of a run.

## What a set depends on

The set of a round depends on six things, apart from the round.

* Three are read from the log, and are parameters here (`Reading`): the word that the proof's
  root commits to, the two binding points, and the word that the root of the second level
  commits to. `Reading.ofLog` is the reading of the opening's step.
* Three are fixed by the state of the opening's transcript (`Fixed`): the root, the seed, the
  binding evaluations, the target and the extended weights, which the header holds, and what
  the exchange read and sampled before the round.

`Gives p parse d s` says that the state `s` is the opening's header for `d`, with weights for
the whole committed message, followed by more entries, and that `parse` reads from the history
of `s` what the exchange read before. A state gives one `d` at most (`Gives.eq`): the header is
read back message by message, and `parse` is a function. So the set of a state is one set
(`roundSet`), and it has
at most `Round.setSize` blocks (`ncard_roundAccept_le`), by `Beep.Join.setsOf_bounded`, for a
policy within the ranges.

## The classes

* `workWay read round parse` is the class of a round whose block is behind a proof of work:
  the first batch, the challenge and the batch of a fold, and the batch between the levels. Its
  event is that of `Way.ofWorkBlocks`.
* `blockWay read round parse` is the class of a round whose block has no proof of work and
  starts after a message: the points that bind the second level.

Both have the term `roundTerm p round`, which is the term of the round in `Counts.opening`.
`workWay_le` and `blockWay_le` bound their chances by the number of queries times that term.
The first asks that the round's set size is a multiple of `(2 ^ 128) ^ (k - 1)` for a block of
`k` elements, which it is for the four kinds of round behind a proof of work, and that the work
is 64 bits at most.

## The ties

`workWay_bad` and `blockWay_bad`: if a run asks the queries of a round's block (`Worked`,
`Sampled`), the state of the block gives `d`, and the block is in the set of `d` for the log
before each query that touches the block, then the log of the run is bad in the class. For a
block behind a proof of work it may instead have a work that was asked before its digest, or
two digests that agree in their first 32 bytes, which are pair events of the composition.

## What is proved, and what is not

Proved: the bounds, for every computation with a budget, every reading and every `parse`, and
the ties, for every run. Not proved here: which state a round's block is sampled from, and
that the reading gives the words and the points of the opening's step at the log before a
query. The files beside this one say the first for the rounds that they tie.
-/

namespace PQZcash.Hinoki.Composition.Opening

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open RingSwitch (PackedClaim)
open Beep (Policy Round Messages RoundByRound header policyHeader committedWord)
open Bitz (fieldBytes)
open Beep.Join (setsOf setsOf_bounded pointsOf)

/-! ## What the log gives, and what the state fixes -/

/-- **What a log gives the set of a round**: the word of the first level for a root, the two
binding points for a root and a seed, and the word of the second level for its root. -/
structure Reading (p : Policy) where
  /-- The word that a root commits to, for the first level's code. -/
  first : blake3.Log → Digest → Fin (Beep.Johnson.firstCode p).positions → List F128
  /-- The binding points of a root and a seed. -/
  points : blake3.Log → Digest → Digest → List F128
  /-- The word that a root commits to, for the second level's code. -/
  second : blake3.Log → Digest → Fin (Beep.Johnson.secondCode p).positions → List F128

/-- **The reading of the opening's step**: the words that the log gives the roots
(`Beep.committedWord`), and the binding points that it holds (`Beep.Join.pointsOf`). -/
def Reading.ofLog (p : Policy) : Reading p where
  first log root := committedWord log root (Beep.Johnson.firstCode p)
  points log root seed := pointsOf p log root seed
  second log root := committedWord log root (Beep.Johnson.secondCode p)

/-- **What a state of the opening's transcript fixes of a round's set**: the parts of the claim
that the header holds, the extended weights, and what the exchange read and sampled before the
round. -/
structure Fixed where
  /-- The root of the proof's commitment. -/
  root : Digest
  /-- The seed of the mixer. -/
  seed : Digest
  /-- The two binding evaluations. -/
  values : Vector UInt8 32
  /-- The target of the packed claim. -/
  target : F128
  /-- The weights of the claim, extended to the committed message. -/
  extended : List F128
  /-- What the exchange read and sampled before the round. -/
  before : Messages

/-- A packed claim with the parts that the opening's header holds, and no weights. -/
def Fixed.claim (d : Fixed) (context : Vector UInt8 32) : PackedClaim :=
  { root := d.root, mixerSeed := d.seed, bindingValues := d.values, context := context
    weights := #[], target := d.target }

/-- The state of the opening's transcript after its header and the entries `trail`. -/
def openingState (p : Policy) (d : Fixed) (context : Vector UInt8 32)
    (trail : List Transcript.Entry) : Transcript :=
  ⟨.opening, (header p (d.claim context) d.extended).map .absorbed ++ trail⟩

/-- **A state gives what it fixes**: the state is the opening's header for `d`, with weights
for the whole committed message, followed by more entries, and `parse` reads from its history
what the exchange read before. -/
def Gives (p : Policy) (parse : List Transcript.Entry → Messages) (d : Fixed)
    (s : Transcript) : Prop :=
  d.extended.length = 2 ^ p.packedLog
    ∧ (∃ context trail, s = openingState p d context trail) ∧ d.before = parse s.history

/-- The 16 bytes of an element determine it. -/
theorem fieldBytes_injective : Function.Injective fieldBytes :=
  Function.LeftInverse.injective Bitz.fieldOfBytes_fieldBytes

/-- **A state gives one thing at most.** The header's messages are the root, the seed, the
binding evaluations, the weights and the target, in places that the policy fixes. -/
theorem Gives.eq {p : Policy} {parse : List Transcript.Entry → Messages} {d d' : Fixed}
    {s : Transcript} (h : Gives p parse d s) (h' : Gives p parse d' s) : d = d' := by
  obtain ⟨root, seed, values, target, extended, before⟩ := d
  obtain ⟨root', seed', values', target', extended', before'⟩ := d'
  obtain ⟨hlength, ⟨context, trail, hs⟩, hbefore⟩ := h
  obtain ⟨hlength', ⟨context', trail', hs'⟩, hbefore'⟩ := h'
  dsimp only at hlength hlength' hbefore hbefore'
  have hhistory := congrArg Transcript.history (hs.symm.trans hs')
  simp only [openingState, Fixed.claim] at hhistory
  obtain ⟨hheader, -⟩ := List.append_inj hhistory (by
    simp [header, policyHeader, hlength, hlength'])
  have hmessages := List.map_injective_iff.mpr
    (fun (a b : List UInt8) (hab : Transcript.Entry.absorbed a = .absorbed b) => by
      injection hab) hheader
  unfold header policyHeader at hmessages
  obtain ⟨hrest, htarget⟩ := List.append_inj' hmessages rfl
  obtain ⟨hfront, hextended⟩ := List.append_inj' hrest (by
    rw [List.length_map, List.length_map, hlength, hlength'])
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at hfront htarget
  obtain ⟨hroot, -, -, hseed, hvalues, -⟩ := hfront
  obtain rfl := Vector.toList_inj.mp hroot
  obtain rfl := Vector.toList_inj.mp hseed
  obtain rfl := Vector.toList_inj.mp hvalues
  obtain rfl := fieldBytes_injective htarget
  obtain rfl := List.map_injective_iff.mpr fieldBytes_injective hextended
  rw [hbefore, hbefore']

/-! ## The set of a round -/

/-- **The set of a round**, for a reading of the log and what a state fixes: the set of the
analysis for the round (`Beep.Join.setsOf`), for the word and the binding points that the
log gives the root and the seed, and for what the exchange read before the round. -/
def roundSet {p : Policy} (read : Reading p)
    (round : Round) (log : blake3.Log) (d : Fixed) : Set (List F128) :=
  (setsOf (read.first log d.root) d.root d.values d.target d.extended
      (read.points log d.root d.seed)).elements round
    ⟨d.before, if round.afterRoot then some (read.second log d.before.folded.root) else none⟩

/-- The set of a round is finite, with at most `Round.setSize` challenges. -/
theorem ncard_roundSet_le {p : Policy} (hr : Beep.Analysis.Ranges p) (read : Reading p)
    (round : Round) (log : blake3.Log) (d : Fixed) :
    (roundSet read round log d).Finite
      ∧ (roundSet read round log d).ncard ≤ round.setSize p :=
  Set.encard_le_coe_iff_finite_ncard_le.mp ((setsOf_bounded hr _ _ _ _ _ _).1 round _)

open Classical in
/-- **Whether a block is in the set of the state that it is sampled from**, for the log before
it: the state gives something, and the block is in the round's set for it. -/
noncomputable def roundAccept {p : Policy} (read : Reading p)
    (round : Round) (parse : List Transcript.Entry → Messages) (log : blake3.Log)
    (s : Transcript) (block : List F128) : Bool :=
  decide (∃ d, Gives p parse d s ∧ block ∈ roundSet read round log d)

open Classical in
/-- A block is accepted exactly if the state gives something for which the block is in the
round's set. -/
theorem roundAccept_iff {p : Policy} (read : Reading p) (round : Round)
    (parse : List Transcript.Entry → Messages) (log : blake3.Log) (s : Transcript)
    (block : List F128) :
    roundAccept read round parse log s block = true
      ↔ ∃ d, Gives p parse d s ∧ block ∈ roundSet read round log d := by
  unfold roundAccept
  exact decide_eq_true_iff

/-- **The set of a state has at most `Round.setSize` blocks**: a state gives one thing at most,
and the hypothesis bounds the set for it. -/
theorem ncard_roundAccept_le {p : Policy} (hr : Beep.Analysis.Ranges p) (read : Reading p)
    (round : Round) (parse : List Transcript.Entry → Messages) (count : ℕ) (log : blake3.Log)
    (s : Transcript) :
    {q : Fin count → F128 | roundAccept read round parse log s (List.ofFn q) = true}.ncard
      ≤ round.setSize p := by
  by_cases hgives : ∃ d, Gives p parse d s
  · obtain ⟨d, hd⟩ := hgives
    obtain ⟨hfinite, hcard⟩ := ncard_roundSet_le hr read round log d
    refine (Set.ncard_le_ncard_of_injOn (fun q : Fin count → F128 => List.ofFn q) ?_
      List.ofFn_injective.injOn hfinite).trans hcard
    intro q hq
    obtain ⟨d', hd', hmem⟩ := (roundAccept_iff read round parse log s _).mp hq
    rwa [hd'.eq hd] at hmem
  · have hempty : {q : Fin count → F128 |
        roundAccept read round parse log s (List.ofFn q) = true} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun q hq => hgives ?_
      obtain ⟨d, hd, -⟩ := (roundAccept_iff read round parse log s _).mp hq
      exact ⟨d, hd⟩
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le _

/-! ## The classes -/

/-- **The class of a round whose block is behind a proof of work.** The run goes wrong when the
work passes and the block is in the set of the state that it is sampled from, for the log
before the block was touched, and no two digests agree in their first 32 bytes. -/
def workWay {p : Policy} (read : Reading p) (round : Round)
    (parse : List Transcript.Entry → Messages) : Way :=
  ⟨(Way.ofWorkSets (roundAccept read round parse) (round.work p) (round.length p)
    (round.setSize p)).Bad, roundTerm p round⟩

/-- **The chance of the class of a round behind a proof of work.** Take a round of `k + 1`
field elements whose set has `m * (2 ^ 128) ^ k` challenges at most, and whose work is 64 bits
at most. A computation with `q i` queries to each oracle `i` goes wrong in the round's class
with probability at most the number of its queries times the round's term. -/
theorem workWay_le {α : Type} {p : Policy} (hr : Beep.Analysis.Ranges p) (read : Reading p)
    {round : Round} (parse : List Transcript.Entry → Messages) {count m : ℕ}
    (hlength : round.length p = count + 1)
    (hspace : round.space p = (2 ^ 128) ^ round.length p)
    (hsize : round.setSize p = m * (2 ^ 128) ^ count) (hbits : round.work p ≤ 64)
    {G : Blake3Comp α} {q : Blake3Oracle → ℕ} (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure {y | (workWay read round parse).Bad y.2}
      ≤ bound ((∑ i, q i : ℕ) * (workWay read round parse).term.error) := by
  have h := Way.ofWorkSets_le (accept := roundAccept read round parse) (count := count)
    (m := m) hbits (fun before s => by
      rw [← hsize]
      exact ncard_roundAccept_le hr read round parse (count + 1) before s) hq
  unfold workWay roundTerm
  rw [hspace, hlength, hsize]
  exact h

/-- **The class of a round whose block has no proof of work**, and is sampled from a state that
ends with a message. The run goes wrong when the block is in the set of that state, for the log
before the block was touched. -/
def blockWay {p : Policy} (read : Reading p)
    (round : Round) (parse : List Transcript.Entry → Messages) : Way :=
  ⟨BlockHit (roundAccept read round parse) (round.length p), roundTerm p round⟩

/-- **The chance of the class of a round with no proof of work.** A computation with `q i`
queries to each oracle `i` goes wrong in the round's class with probability at most the number
of its queries times the round's term. -/
theorem blockWay_le {α : Type} {p : Policy} (hr : Beep.Analysis.Ranges p) (read : Reading p)
    {round : Round} (parse : List Transcript.Entry → Messages)
    (hspace : round.space p = (2 ^ 128) ^ round.length p) (hwork : round.work p = 0)
    {G : Blake3Comp α} {q : Blake3Oracle → ℕ} (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure {y | (blockWay read round parse).Bad y.2}
      ≤ bound ((∑ i, q i : ℕ) * (blockWay read round parse).term.error) := by
  have h := Way.ofBlockSets_le (accept := roundAccept read round parse)
    (count := round.length p) (n := round.setSize p)
    (fun before s => ncard_roundAccept_le hr read round parse _ before s) hq
  unfold blockWay roundTerm
  rw [hspace, hwork]
  exact h

/-! ## The blocks of a run -/

/-- **A block of a run behind its proof of work**: among the queries `asked` are the digest of
the transcript `t`, the work for `bits` bits and the nonce, which passes, and the queries that
sample `count` elements after the nonce was absorbed, and those elements are `block`. -/
structure Worked (O : blake3.Tables) (asked : List blake3.Query) (bits count : ℕ)
    (t : Transcript) (nonce : UInt64) (block : List F128) : Prop where
  /-- The digest of the transcript was asked. -/
  digest : (⟨.transcript, t.digestQuery⟩ : blake3.Query) ∈ asked
  /-- The work was asked. -/
  work : (⟨.transcript, Transcript.workQuery (O .transcript t.digestQuery) bits nonce⟩ :
    blake3.Query) ∈ asked
  /-- The work passes. -/
  pass : bits ≤ Transcript.leadingZeros 8
    (O .transcript (Transcript.workQuery (O .transcript t.digestQuery) bits nonce))
  /-- The queries of the block were asked. -/
  queries : ∀ x ∈ blockQueries O (afterWork t nonce) count, x ∈ asked
  /-- The block is what those queries give. -/
  block_eq : blockOf O (afterWork t nonce) count = block

/-- A block of a run stays one among more queries. -/
theorem Worked.mono {O : blake3.Tables} {asked asked' : List blake3.Query} {bits count : ℕ}
    {t : Transcript} {nonce : UInt64} {block : List F128}
    (h : Worked O asked bits count t nonce block) (hsub : ∀ x ∈ asked, x ∈ asked') :
    Worked O asked' bits count t nonce block :=
  ⟨hsub _ h.digest, hsub _ h.work, h.pass, fun x hx => hsub x (h.queries x hx), h.block_eq⟩

/-- **A block of a run with no proof of work**: among the queries `asked` are those that sample
`count` elements from the state `s`, and those elements are `block`. -/
structure Sampled (O : blake3.Tables) (asked : List blake3.Query) (count : ℕ) (s : Transcript)
    (block : List F128) : Prop where
  /-- The queries of the block were asked. -/
  queries : ∀ x ∈ blockQueries O s count, x ∈ asked
  /-- The block is what those queries give. -/
  block_eq : blockOf O s count = block

/-- A block of a run stays one among more queries. -/
theorem Sampled.mono {O : blake3.Tables} {asked asked' : List blake3.Query} {count : ℕ}
    {s : Transcript} {block : List F128} (h : Sampled O asked count s block)
    (hsub : ∀ x ∈ asked, x ∈ asked') : Sampled O asked' count s block :=
  ⟨fun x hx => hsub x (h.queries x hx), h.block_eq⟩

/-! ## The ties -/

/-- **A block behind a proof of work in its set makes the log bad.** Suppose that a run against
the functions `O` asks the queries of a round's block behind its proof of work, that the state
of the block gives `d`, and that the block is in the round's set for `d` and the log before
each query that touches the block. Then the log of the run is bad in the round's class, *or* a
work in it was asked before its digest came out, *or* two digests in it agree in their first 32
bytes. -/
theorem workWay_bad {α : Type} {p : Policy} (read : Reading p)
    {round : Round} (parse : List Transcript.Entry → Messages) (G : Blake3Comp α)
    (O : blake3.Tables) {t : Transcript} {nonce : UInt64} (ht : t.Valid)
    (hcontext : t.context ≠ .openingWork) (hcount : 0 < round.length p) {block : List F128}
    (hworked : Worked O (G.queries O) (round.work p) (round.length p) t nonce block)
    {d : Fixed} (hgives : Gives p parse d (afterWork t nonce))
    (hmem : ∀ after e before, G.logFrom O [] = after ++ e :: before →
      TouchesWork (round.work p) (round.length p) before (t, nonce) e.1 →
      block ∈ roundSet read round before d) :
    (workWay read round parse).Bad (G.logFrom O []) ∨ WorkGuess (G.logFrom O [])
      ∨ (G.logFrom O []).HasProjCollision .transcript Transcript.half := by
  rcases workHit_logFrom (accept := roundAccept read round parse) G O ht hcontext hcount
      hworked.digest hworked.work hworked.pass hworked.queries
      (fun after e before hlog htouch => (roundAccept_iff read round parse _ _ _).mpr
        ⟨d, hgives, by
          rw [hworked.block_eq]
          exact hmem after e before hlog htouch⟩) with hhit | hguess
  · by_cases hcollision : (G.logFrom O []).HasProjCollision .transcript Transcript.half
    · exact Or.inr (Or.inr hcollision)
    · exact Or.inl ⟨hhit, hcollision⟩
  · exact Or.inr (Or.inl hguess)

/-- **A block with no proof of work in its set makes the log bad.** Suppose that a run against
the functions `O` asks the queries of a round's block from a valid state that ends with a
message, that the state gives `d`, and that the block is in the round's set for `d` and the log
before each query of the block. Then the log of the run is bad in the round's class. -/
theorem blockWay_bad {α : Type} {p : Policy} (read : Reading p)
    {round : Round} (parse : List Transcript.Entry → Messages) (G : Blake3Comp α)
    (O : blake3.Tables) {s : Transcript} (hs : s.Valid) (hstart : StartsBlock s)
    (hcount : 0 < round.length p) {block : List F128}
    (hsampled : Sampled O (G.queries O) (round.length p) s block)
    {d : Fixed} (hgives : Gives p parse d s)
    (hmem : ∀ after e before, G.logFrom O [] = after ++ e :: before →
      InBlock (round.length p) s e.1 → block ∈ roundSet read round before d) :
    (blockWay read round parse).Bad (G.logFrom O []) :=
  blockHit_logFrom (accept := roundAccept read round parse) G O hs hstart hcount
    hsampled.queries fun after e before hlog hin =>
      (roundAccept_iff read round parse _ _ _).mpr ⟨d, hgives, by
        rw [hsampled.block_eq]
        exact hmem after e before hlog hin⟩

end PQZcash.Hinoki.Composition.Opening
