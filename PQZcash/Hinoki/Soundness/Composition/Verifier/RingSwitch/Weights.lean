module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Contexts
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Expansion
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Fixed
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Message
import all Init.Data.String.Defs

@[expose] public section

/-!
# The weights of the bound bits: their class, and their reading

For a binary circuit that is placed apart, the sixth stage absorbs a tag, samples a seed of 32
bytes with no proof of work, and expands the seed with the keyed oracle into a weight for each
bound bit (`bindingExchange`). Two things of the composition rest on these weights.

## The class

The lemma of the binary circuit leaves the case that the weights are on a hyperplane which the
committed message and the messages of the sumcheck over the products fix. This file gives the
class of that case, with the term of one field element.

* `weightsTest`: the test that a sample of 32 bytes starts. It asks for the sample, which is
  the seed. If the log before has a query to the keyed oracle for that seed it says no. If not
  it asks for the weights, and says whether they are in the set for the log before and the
  state.
* `WeightsHit`: a log has a seed that a valid state sampled, with no weight of it asked for
  before, whose weights are in the set. `weightsHit_charged`: if every set is on a hyperplane,
  the event has the charge `1 / 2 ^ 128` for the sample of a state whose set is not empty.
  `weightsWay` is the class, and `weightsWay_stage` its charge: its term for a query of the
  sixth stage, nothing for another.
* `weightsHit_logFrom`: a run that sampled a seed and asked for its weights has `WeightsHit`,
  if the weights are in the set for the log before the sample, or a weight of the seed was asked
  for before the seed was sampled (`SeedGuess`, one of the eight events of two queries).

The test must say no for a seed that was asked for before: an adversary may ask the keyed
oracle for the weights of many seeds first, and the chance that the sample is one of them is
the chance of `SeedGuess`, which the bound counts apart.

## The set of the stage

`weightsAccept M key setup c`: the weights are on the hyperplane of the differences of the
bound bits, for the message that the log before gives the state (`messageAt`), with the target that
the messages of the sumcheck over the products give. Those messages are spelled by the history of
the state (`spelled_seedLead`), so the state fixes one hyperplane (`plane_weightsAccept`).
`bad_of_weightsHit` is the tie: weights of an accepted run on their hyperplane, for the committed
message of the run, make the log of the game bad in the class, or one of the eight events happened.

## The reading

The sets of the challenges after the weights depend on them. `weightsAsk` is their reading: it
takes the seed from its place in the history of the state (`seedAt`), and asks the keyed oracle
for the weights. It asks nothing of the transcript oracle (`apart_weightsAsk`), and at every
state after the weights of an accepted run it returns the weights of the run, with queries of
the run (`answers_weightsAsk`).

## What is proved

The chance of the class, the tie, and the reading, with no hypothesis about the adversary.
The dual basis and the lemma of the binary circuit are not used here.
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Join
open PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing
open PQZcash.Hinoki.Composition.BitzTie (Runs)
open PQZcash.Hinoki.Step (asked asked_bind)
open scoped ENNReal NNReal NNRat

variable {M : StageModel}

variable {α : Type} {key : Key} {A : Adversary} {O : blake3.Tables} {Q : List blake3.Query}

/-! ## The test of the weights of a seed -/

/-- The log has a query to the keyed oracle for a weight of the seed. -/
def SeedAsked (log : blake3.Log) (seed : Digest) : Prop :=
  ∃ k : ℕ, (⟨.bindingWeights, (seed, k)⟩ : blake3.Query) ∈ log.keys

open Classical in
/-- **The test of the weights of a seed**, for the log before a sample of 32 bytes and the state
that it is sampled from. It asks for the sample, whose first 32 bytes are the seed. It says no
if the log before has a query to the keyed oracle for the seed. If not, it asks for the weights
of `count` bound bits, and says whether `accept` holds of them. -/
noncomputable def weightsTest (accept : blake3.Log → Transcript → Array F128 → Bool)
    (count : ℕ) (start : blake3.Log × Transcript) : Blake3Comp Bool :=
  MultiOracleComp.query (spec := blake3) .transcript (start.2.sampleQuery 32) fun block =>
    if SeedAsked start.1 (Transcript.half block) then MultiOracleComp.pure false
    else weightsFrom (Transcript.half block) count 0 (Array.mkEmpty count) >>= fun w =>
      (Pure.pure (accept start.1 start.2 w) : Blake3Comp Bool)

open Classical in
/-- What the test says against fixed functions, for a seed that was not asked for before. -/
theorem runTables_weightsTest {accept : blake3.Log → Transcript → Array F128 → Bool}
    {count : ℕ} {before : blake3.Log} {u : Transcript} (O : blake3.Tables)
    (h : ¬SeedAsked before (Transcript.half (O .transcript (u.sampleQuery 32)))) :
    (weightsTest accept count (before, u)).runTables O
      = accept before u
        ((weightsFrom (Transcript.half (O .transcript (u.sampleQuery 32))) count 0
          (Array.mkEmpty count)).runTables O) := by
  show (if SeedAsked before (Transcript.half (O .transcript (u.sampleQuery 32))) then
      MultiOracleComp.pure false
    else weightsFrom (Transcript.half (O .transcript (u.sampleQuery 32))) count 0
        (Array.mkEmpty count) >>= fun w =>
      (Pure.pure (accept before u w) : Blake3Comp Bool)).runTables O = _
  rw [ite_eq_right h, runTables_bind]
  rfl

open Classical in
/-- The queries of the test against fixed functions, for a seed that was not asked for before:
the sample, and the queries of the weights. -/
theorem queries_weightsTest {accept : blake3.Log → Transcript → Array F128 → Bool}
    {count : ℕ} {before : blake3.Log} {u : Transcript} (O : blake3.Tables)
    (h : ¬SeedAsked before (Transcript.half (O .transcript (u.sampleQuery 32)))) :
    (weightsTest accept count (before, u)).queries O
      = (⟨.transcript, u.sampleQuery 32⟩ : blake3.Query)
        :: (weightsFrom (Transcript.half (O .transcript (u.sampleQuery 32))) count 0
          (Array.mkEmpty count)).queries O := by
  show (⟨.transcript, u.sampleQuery 32⟩ : blake3.Query)
    :: (if SeedAsked before (Transcript.half (O .transcript (u.sampleQuery 32))) then
        MultiOracleComp.pure false
      else weightsFrom (Transcript.half (O .transcript (u.sampleQuery 32))) count 0
          (Array.mkEmpty count) >>= fun w =>
        (Pure.pure (accept before u w) : Blake3Comp Bool)).queries O = _
  rw [ite_eq_right h, queries_bind]
  exact congrArg _ (List.append_nil _)

open Classical in
/-- The test that a query starts: that of the valid state which the query is a sample of 32
bytes from, with the log. There is at most one such state. -/
noncomputable def seedStarts (log : blake3.Log) (x : blake3.Query) :
    List (blake3.Log × Transcript) :=
  if h : ∃ u : Transcript, u.Valid ∧ x = ⟨.transcript, u.sampleQuery 32⟩ then
    [(log, Classical.choose h)]
  else []

/-- A sample of 32 bytes from a valid state starts the test of that state. -/
theorem mem_seedStarts (log : blake3.Log) {u : Transcript} (hu : u.Valid) :
    (log, u) ∈ seedStarts log ⟨.transcript, u.sampleQuery 32⟩ := by
  have hex : ∃ u' : Transcript, u'.Valid
      ∧ (⟨.transcript, u.sampleQuery 32⟩ : blake3.Query) = ⟨.transcript, u'.sampleQuery 32⟩ :=
    ⟨u, hu, rfl⟩
  have hchoose : Classical.choose hex = u := by
    obtain ⟨hu', hq⟩ := Classical.choose_spec hex
    have hinput : u.sampleQuery 32 = (Classical.choose hex).sampleQuery 32 :=
      eq_of_heq (Sigma.mk.inj hq).2
    exact (Transcript.sampleQuery_inj hu' hu (by norm_num) (by norm_num) hinput.symm).1
  unfold seedStarts
  split
  · exact List.mem_singleton.mpr (congrArg (Prod.mk log) hchoose.symm)
  · next h => exact absurd hex h

/-! ## The class -/

/-- **A seed whose weights are in their set.** The log has a sample of 32 bytes from a valid
state `u`, and no query to the keyed oracle for its seed before the sample. It has the answers
to the queries of the weights of `count` bound bits of the seed, and `accept` holds of the
weights, for the log before the sample and the state. The functions `O` are any that give the
answers of the log. -/
def WeightsHit (accept : blake3.Log → Transcript → Array F128 → Bool) (count : ℕ)
    (log : blake3.Log) : Prop :=
  ∃ (u : Transcript) (O : blake3.Tables) (after : blake3.Log) (block : Block)
    (before : blake3.Log),
    u.Valid
      ∧ log = after
        ++ (⟨⟨.transcript, u.sampleQuery 32⟩, block⟩ : Σ x : blake3.Query, blake3.range x.1)
          :: before
      ∧ (∀ e ∈ log, O e.1.1 e.1.2 = e.2)
      ∧ ¬SeedAsked before (Transcript.half block)
      ∧ (∀ x ∈ (weightsFrom (Transcript.half block) count 0 (Array.mkEmpty count)).queries O,
        x ∈ log.keys)
      ∧ accept before u
        ((weightsFrom (Transcript.half block) count 0 (Array.mkEmpty count)).runTables O) = true

/-- **A seed whose weights are in their set, as a charge for each query.** Suppose that every
set is on a hyperplane: for each log and state there are values, and a target, such that the
weights in the set times the values add up to the target, and the values are not all zero if
the set has a point. Take a charge that is at least `1 / 2 ^ 128` for the sample of 32 bytes
from a valid state whose set is not empty. Then the event that such a seed has its weights in
their set has that charge. -/
theorem weightsHit_charged {accept : blake3.Log → Transcript → Array F128 → Bool} {count : ℕ}
    (hplane : ∀ before u, ∃ (d : Fin count → F128) (target : F128),
      ∀ w, accept before u w = true → d ≠ 0 ∧ ∑ i, w.getD i.val 0 * d i = target)
    {c : blake3.Log → blake3.Query → ℝ≥0∞}
    (hc : ∀ before u, u.Valid → (∃ w, accept before u w = true) →
      ((1 : ℕ) : ℝ≥0∞) / (2 ^ 128 : ℕ) ≤ c before ⟨.transcript, u.sampleQuery 32⟩) :
    Charged (WeightsHit accept count) c := by
  refine (tests_charged (weightsTest accept count) seedStarts (Excl := fun _ => False) (c := c)
    (fun _ _ h => h) ?_).mono ?_ fun _ _ _ _ => le_rfl
  · intro log x hnodup hx _
    unfold seedStarts
    split
    · next h =>
      obtain ⟨hvalid, hquery⟩ := Classical.choose_spec h
      generalize Classical.choose h = u at hvalid hquery ⊢
      subst hquery
      rw [List.map_singleton, List.sum_singleton]
      have hsum : ∑ r, uniform (blake3.range .transcript) r = 1 :=
        (tsum_fintype fun r => uniform (blake3.range .transcript) r).symm.trans
          (PMF.tsum_coe _)
      refine (chance_query_of_none (spec := blake3) (i := .transcript)
        (t := u.sampleQuery 32) _ hx).trans_le ?_
      by_cases hset : ∃ w, accept log u w = true
      · refine ((Finset.sum_le_sum fun r _ => mul_le_mul_right
          (?_ : _ ≤ ((1 : ℕ) : ℝ≥0∞) / (2 ^ 128 : ℕ)) _).trans_eq ?_).trans
            (hc log u hvalid hset)
        · dsimp only
          split
          · exact (chance_pure false _).le.trans (by simp)
          · next hasked =>
            obtain ⟨d, target, hd⟩ := hplane log u
            refine chance_weightsFrom_le _ count (accept log u) d target hd
              (List.nodupKeys_cons.mpr ⟨List.dlookup_eq_none.mp hx, hnodup⟩) fun k hmem => ?_
            rcases List.mem_cons.mp hmem with heq | hmem
            · exact absurd (congrArg Sigma.fst heq)
                (show Blake3Oracle.bindingWeights ≠ Blake3Oracle.transcript by decide)
            · exact hasked ⟨k, hmem⟩
        · rw [← Finset.sum_mul, hsum, one_mul]
      · -- The set of the state is empty, so the test never passes.
        refine (Finset.sum_le_sum fun r _ => mul_le_mul_right
          (?_ : _ ≤ (0 : ℝ≥0∞)) _).trans (by simp)
        dsimp only
        split
        · exact (chance_pure false _).le.trans (by simp)
        · refine chance_bind_le _ _ _ fun w rest _ => ?_
          have hfalse : accept log u w = false :=
            Bool.eq_false_iff.mpr fun hw => hset ⟨w, hw⟩
          show chance (MultiOracleComp.pure (accept log u w)) _ ≤ 0
          rw [hfalse]
          exact (chance_pure false _).le.trans (by simp)
    · exact zero_le
  · rintro log ⟨u, O, after, block, before, hu, hlog, hagrees, hasked, hqueries, hacc⟩
    have hmem : (⟨⟨.transcript, u.sampleQuery 32⟩, block⟩
        : Σ x : blake3.Query, blake3.range x.1) ∈ log := by
      rw [hlog]
      exact List.mem_append_right _ List.mem_cons_self
    have hblock : O .transcript (u.sampleQuery 32) = block := hagrees _ hmem
    rw [← hblock] at hasked hqueries hacc
    refine ⟨not_false, (before, u), ?_, ?_⟩
    · rw [hlog]
      exact mem_startedBy_append _ after _ before (mem_seedStarts before hu)
    · rw [chance_of_agrees _ O hagrees (by
          rw [queries_weightsTest O hasked]
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_keys_of_mem hmem
          · exact hqueries x hx),
        runTables_weightsTest O hasked, hacc]
      rfl

/-- **The class of the weights of a seed in their set**, for sets on hyperplanes. Its term is
that of one field element. -/
def weightsWay (accept : blake3.Log → Transcript → Array F128 → Bool)
    (count : ℕ) : Way :=
  ⟨WeightsHit accept count, Term.bytes16 1⟩

/-- **The class of the weights charges the queries of the sixth stage.** If every set is on a
hyperplane, and the set of a state is empty unless the state is in the context of the ring
switch, the class charges a query of that stage its term, `1 / 2 ^ 128`, and any other query
nothing. -/
theorem weightsWay_stage {accept : blake3.Log → Transcript → Array F128 → Bool} {count : ℕ}
    (hplane : ∀ before u, ∃ (d : Fin count → F128) (target : F128),
      ∀ w, accept before u w = true → d ≠ 0 ∧ ∑ i, w.getD i.val 0 * d i = target)
    (hstage : ∀ before u w, accept before u w = true → u.context = .ringSwitch) :
    (weightsWay accept count).OfStage .ringSwitch := by
  refine weightsHit_charged hplane fun before u _ ⟨w, hw⟩ => ?_
  have hk : u.context = .ringSwitch := hstage before u w hw
  have hstageOf : stageOf before ⟨.transcript, u.sampleQuery 32⟩ = some .ringSwitch :=
    (stageOf_sampleQuery (by rw [hk]; decide) (by rw [hk]; decide) before 32).trans
      (congrArg some hk)
  rw [stageCharge_of_stageOf hstageOf]
  exact (bound_bytes16_error 1 0).symm.le.trans' (by simp)

/-- **The weights of a run in their set.** Suppose that a computation, run against the
functions `O`, asks for a sample of 32 bytes from a valid state, and for the weights of the
seed that the sample gives. Suppose that `accept` holds of the weights, for the log before the
sample. Then the log of the run has the seed with its weights in their set, or a weight of the
seed was asked for before the seed was sampled. -/
theorem weightsHit_logFrom {accept : blake3.Log → Transcript → Array F128 → Bool} {count : ℕ}
    (G : Blake3Comp α) (O : blake3.Tables) {u : Transcript} (hu : u.Valid)
    (hsample : (⟨.transcript, u.sampleQuery 32⟩ : blake3.Query) ∈ G.queries O)
    (hqueries : ∀ x ∈ (weightsFrom (Transcript.half (O .transcript (u.sampleQuery 32))) count 0
      (Array.mkEmpty count)).queries O, x ∈ G.queries O)
    (hacc : ∀ after before : blake3.Log,
      G.logFrom O [] = after
        ++ (⟨⟨.transcript, u.sampleQuery 32⟩, O .transcript (u.sampleQuery 32)⟩
          : Σ x : blake3.Query, blake3.range x.1) :: before →
      accept before u
        ((weightsFrom (Transcript.half (O .transcript (u.sampleQuery 32))) count 0
          (Array.mkEmpty count)).runTables O) = true) :
    WeightsHit accept count (G.logFrom O []) ∨ SeedGuess (G.logFrom O []) := by
  have hspec := G.logFrom_spec O (log := []) fun _ he => by cases he
  obtain ⟨after, before, hlog⟩ := List.append_of_mem (G.mem_logFrom O hsample)
  by_cases hasked : SeedAsked before (Transcript.half (O .transcript (u.sampleQuery 32)))
  · exact Or.inr ⟨after, _, _, before, hlog, hasked⟩
  · exact Or.inl ⟨u, O, after, _, before, hu, hlog, hspec.2.2, hasked,
      fun x hx => List.mem_keys_of_mem (G.mem_logFrom O (hqueries x hx)), hacc after before hlog⟩

/-! ## The exchange of the weights -/

/-- The tag that the transcript absorbs before it samples the seed of the weights. -/
def bindingTag : List UInt8 := "Halo2 BitZ binary cell bindings v1".toUTF8.toList

/-- **What an accepted exchange of the weights did**, from the exchange `e`: the weights are
those of the seed that the transcript sampled after the tag, the history has the tag and the
seed after what it had, and the sample and the queries of the weights are queries of the
exchange. -/
theorem of_bindingExchange {count : ℕ} {e last : Bitz.Exchange} {bindings : Bindings}
    (h : (bindingExchange count).result O e = .ok (bindings, last)) :
    bindings.weights
        = (weightsFrom (Transcript.half (O .transcript
            ((e.transcript.absorb bindingTag).sampleQuery 32))) count 0
          (Array.mkEmpty count)).runTables O
      ∧ last.transcript.history = e.transcript.history
        ++ [.absorbed bindingTag, .sampled (Transcript.half (O .transcript
          ((e.transcript.absorb bindingTag).sampleQuery 32))).toList]
      ∧ ∀ x : blake3.Query,
        (x = ⟨.transcript, (e.transcript.absorb bindingTag).sampleQuery 32⟩
          ∨ x ∈ (weightsFrom (Transcript.half (O .transcript
              ((e.transcript.absorb bindingTag).sampleQuery 32))) count 0
            (Array.mkEmpty count)).queries O) →
          x ∈ asked (bindingExchange count) O e := by
  have hqueries : asked (bindingExchange count) O e
      = (⟨.transcript, (e.transcript.absorb bindingTag).sampleQuery 32⟩ : blake3.Query)
        :: (weightsFrom (Transcript.half (O .transcript
            ((e.transcript.absorb bindingTag).sampleQuery 32))) count 0
          (Array.mkEmpty count)).queries O := by
    unfold bindingExchange
    have h₁ : (RingSwitch.absorb "Halo2 BitZ binary cell bindings v1".toUTF8.toList).result O e
        = .ok ((), { e with transcript := e.transcript.absorb bindingTag }) := rfl
    have h₂ : sampleContext.result O { e with transcript := e.transcript.absorb bindingTag }
        = .ok (Transcript.half (O .transcript
            ((e.transcript.absorb bindingTag).sampleQuery 32)),
          { e with transcript :=
            (((e.transcript.absorb bindingTag).sample 32).runTables O).2 }) := rfl
    rw [asked_bind, h₁]
    dsimp only
    rw [asked_bind, h₂]
    dsimp only
    rw [asked_bind, asked_lift, result_lift]
    dsimp only
    show (⟨.transcript, (e.transcript.absorb bindingTag).sampleQuery 32⟩ : blake3.Query)
      :: (_ ++ []) = _
    rw [List.append_nil]
  unfold bindingExchange at h
  obtain ⟨u, e₁, h₁, h⟩ := Step.of_result_bind h
  have h₁' : (Except.ok ((), ({ e with transcript := e.transcript.absorb bindingTag }
      : Bitz.Exchange)) : Except Bitz.Exchange (Unit × Bitz.Exchange)) = .ok (u, e₁) := h₁
  rw [Except.ok.injEq, Prod.mk.injEq] at h₁'
  obtain ⟨-, rfl⟩ := h₁'
  obtain ⟨seed, e₂, h₂, h⟩ := Step.of_result_bind h
  have h₂' : (Except.ok (Transcript.half (O .transcript
        ((e.transcript.absorb bindingTag).sampleQuery 32)),
      ({ e with transcript := (((e.transcript.absorb bindingTag).sample 32).runTables O).2 }
        : Bitz.Exchange)) : Except Bitz.Exchange (Vector UInt8 32 × Bitz.Exchange))
      = .ok (seed, e₂) := h₂
  rw [Except.ok.injEq, Prod.mk.injEq] at h₂'
  obtain ⟨rfl, rfl⟩ := h₂'
  obtain ⟨weights, e₃, h₃, h⟩ := Step.of_result_bind h
  rw [result_lift, Except.ok.injEq, Prod.mk.injEq] at h₃
  obtain ⟨rfl, rfl⟩ := h₃
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨rfl, ?_, fun x hx => ?_⟩
  · show (((e.transcript.absorb bindingTag).sample 32).runTables O).2.history = _
    rw [Transcript.history_sample, Transcript.history_absorb, List.append_assoc]
    rfl
  rw [hqueries]
  exact hx.elim (fun hx => hx ▸ List.mem_cons_self) fun hx => List.mem_cons_of_mem _ hx

/-- The queries of the exchange of the weights are queries of the step of the weights, for a
circuit that is placed apart. -/
theorem mem_asked_bindingStep {c : Circuit} (hplaced : c.placement.isSome)
    {e : Bitz.Exchange} {x : blake3.Query}
    (hx : x ∈ asked (bindingExchange c.boundBits) O e) :
    x ∈ asked (bindingStep c) O e := by
  unfold bindingStep
  split
  · rw [asked_bind]
    exact List.mem_append_left _ hx
  · next hnone =>
    rw [hnone] at hplaced
    cases hplaced

/-! ## The seed, in a state of the transcript -/

/-- The place of the seed of the weights in the history of the ring switch's transcript: after
the header, the reduction stream, the entries of the sumcheck over the products, and the
tag. -/
def seedIndex (compactWork : Bool) (c : Circuit) : ℕ :=
  BitzTie.headerLength compactWork + 1 + binaryEntries c.gates c.products + 1

/-- The seed that a state of the ring switch's transcript holds, for a binary circuit that is
placed apart: the 32 bytes that were sampled at the seed's place. It is the zero seed if the
state has no such entry. -/
def seedAt (compactWork : Bool) (c : Circuit) (t : Transcript) : Digest :=
  match t.history[seedIndex compactWork c]? with
  | some (.sampled bytes) => (digest? bytes).getD (Vector.replicate 32 0)
  | _ => Vector.replicate 32 0

/-- **The state holds the seed**, after the sumcheck over the products of an accepted stage,
the tag and the seed. -/
theorem seedAt_eq {context : Vector UInt8 32} {proof : Proof} {grid : Grid}
    {frame : Vector UInt8 6} {compactWork : Bool} {c : Circuit} {m : BinaryMessages}
    {summed : Bitz.Exchange} {seed : Digest} {t : Transcript}
    (hsum : (binaryExchange c.gates c.products).result O
      (start context proof grid frame compactWork) = .ok (m, summed))
    (ht : summed.transcript.history ++ [.absorbed bindingTag, .sampled seed.toList]
      <+: t.history) :
    seedAt compactWork c t = seed := by
  obtain ⟨entries, hlength, hadded⟩ :=
    (spelled_binaryExchange (κ := Unit) c.gates c.products).adds () O _ m summed hsum
  obtain ⟨more, hmore⟩ := ht
  have hstart : (start context proof grid frame compactWork).transcript.history.length
      = BitzTie.headerLength compactWork + 1 := by
    change ((([] : List Transcript.Entry)
      ++ (Bitz.header context proof grid frame compactWork).map Transcript.Entry.absorbed)
      ++ [Transcript.Entry.absorbed proof.reduction]).length = _
    rw [List.length_append, List.nil_append, List.length_map, BitzTie.length_header]
    rfl
  have hhistory : t.history
      = ((start context proof grid frame compactWork).transcript.history ++ entries
          ++ [.absorbed bindingTag]) ++ .sampled seed.toList :: more := by
    rw [← hmore, hadded.history]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hlen : ((start context proof grid frame compactWork).transcript.history ++ entries
      ++ [Transcript.Entry.absorbed bindingTag]).length = seedIndex compactWork c := by
    rw [List.length_append, List.length_append, hstart, hlength]
    rfl
  unfold seedAt
  rw [hhistory, List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self]
  show (digest? seed.toList).getD _ = seed
  rw [digest?_toList, Option.getD_some]

/-! ## The reading of the weights -/

/-- **The weights of the bound bits, asked for from a state of the ring switch's transcript**:
the weights that the keyed oracle gives the seed which the state holds, for a binary circuit
that is placed apart, and none for another setup. -/
def weightsAsk (compactWork : Bool) (circuit : Option Circuit) (t : Transcript) :
    Blake3Comp (Array F128) :=
  match circuit with
  | some c =>
    if c.placement.isSome then
      weightsFrom (seedAt compactWork c t) c.boundBits 0 (Array.mkEmpty c.boundBits)
    else Pure.pure #[]
  | none => Pure.pure #[]

/-- The weights are asked of the keyed oracle. -/
theorem of_reaches_weightsFrom {seed : Digest} {count index : ℕ} {found : Array F128}
    {x : blake3.Query} (h : (weightsFrom seed count index found).Reaches x) :
    ∃ k : ℕ, x = ⟨.bindingWeights, (seed, k)⟩ := by
  induction count generalizing index found with
  | zero => exact absurd h (not_reaches_pure _ _)
  | succ count ih =>
    rcases reaches_query_iff.mp h with rfl | ⟨r, hr⟩
    · exact ⟨_, rfl⟩
    · exact ih hr

/-- **The reading of the weights asks for no sample of a block.** Its queries are to the keyed
oracle, and a block is sampled from the transcript oracle. -/
theorem apart_weightsAsk (compactWork : Bool) (circuit : Option Circuit) :
    Apart fun _ t => weightsAsk compactWork circuit t := by
  rintro count before t x hreach ⟨blocks, -, rfl⟩
  unfold weightsAsk at hreach
  split at hreach
  · split at hreach
    · obtain ⟨k, hk⟩ := of_reaches_weightsFrom hreach
      exact absurd (congrArg Sigma.fst hk)
        (show Blake3Oracle.transcript ≠ Blake3Oracle.bindingWeights by decide)
    · exact absurd hreach (not_reaches_pure _ _)
  · exact absurd hreach (not_reaches_pure _ _)

/-- **The reading of the weights is right after the weights of an accepted stage.** Take the
steps of an accepted stage, with their queries among those of a computation `G`, and a state of
the transcript whose history extends that of the state after the weights. Then `weightsAsk`
returns the weights that the stage read, and asks only queries of `G`. -/
theorem answers_weightsAsk {G : Blake3Comp α} {setup : Setup} {arithmetic : Bitz.SumClaim}
    {context : Vector UInt8 32} {proof : Proof} {frame : Vector UInt8 6} {compactWork : Bool}
    {output : Output} {steps : Steps}
    (hasks : Asks O Q setup arithmetic (start context proof setup.grid frame compactWork)
      output steps)
    (hQ : ∀ x ∈ Q, x ∈ G.queries O) {t : Transcript}
    (ht : ∀ b, steps.binary = some b → b.weighed.transcript.history <+: t.history) :
    Answers G O (weightsAsk compactWork setup.circuit t) (weightsOf steps.binary) := by
  cases hb : steps.binary with
  | none =>
    have hreduces := hasks.ran.reduces
    rw [hb] at hreduces
    have hnone : setup.circuit = none := hreduces.1
    rw [hnone]
    exact Answers.pure _ _ rfl
  | some b =>
    have hbin := hasks.ran.binaryRan hb
    rw [hbin.circuit]
    show Answers G O (weightsAsk compactWork (some b.circuit) t) b.weights
    unfold weightsAsk
    rcases of_bindingStep hbin.bindings with ⟨hnone, hweights, -⟩
      | ⟨bindings, hplaced, hexchange, hweights⟩
    · have hplaced : ¬b.circuit.placement.isSome = true := by rw [hnone]; simp
      dsimp only
      rw [ite_eq_right hplaced]
      exact Answers.pure _ _ hweights.symm
    · obtain ⟨hw, hhistory, hasked⟩ := of_bindingExchange hexchange
      have hseed := seedAt_eq (t := t) hbin.sumcheck (by rw [← hhistory]; exact ht b hb)
      dsimp only
      rw [ite_eq_left hplaced, hseed]
      exact ⟨by rw [hweights, hw], fun x hx => hQ x (hasks.weights b hb x
        (mem_asked_bindingStep hplaced (hasked x (Or.inr hx))))⟩

/-! ## The set of the stage -/

/-- **What leads to the seed of the weights**: the sumcheck over the products, and the tag. It
returns the messages of the sumcheck. -/
def seedLead (c : Circuit) (_ : Unit) : Bitz.Step BinaryMessages :=
  binaryExchange c.gates c.products >>= fun m =>
    RingSwitch.absorb bindingTag >>= fun _ => Pure.pure m

/-- What leads to the seed is spelled: the entries of the sumcheck, and the tag. -/
theorem spelled_seedLead (c : Circuit) :
    Spelled (binaryEntries c.gates c.products + (1 + 0)) (seedLead c) :=
  Spelled.bind (spelled_binaryExchange _ _) fun m =>
    Spelled.bind (spelled_absorb fun _ => bindingTag) fun _ => Spelled.pure m

/-- What leads to the seed keeps the transcript. -/
theorem keeps_seedLead (c : Circuit) : Keeps (seedLead c ()) :=
  Keeps.bind (keeps_binaryExchange _ _) fun _ =>
    Keeps.bind (keeps_absorb (by decide +kernel)) fun _ => Keeps.pure _

/-- What leads to the seed leaves the transcript with the tag, after an accepted sumcheck over
the products. -/
theorem result_seedLead {c : Circuit} {first summed : Bitz.Exchange} {m : BinaryMessages}
    (hsum : (binaryExchange c.gates c.products).result O first = .ok (m, summed)) :
    (seedLead c ()).result O first
      = .ok (m, { summed with transcript := summed.transcript.absorb bindingTag }) :=
  (result_bind_of hsum).trans rfl

/-- **The target of the hyperplane of the weights**, for a message and the messages of the
sumcheck over the products: the gap of the joined claim, and the four values of the end with
the challenges of the block of four. -/
def weightsTarget (setup : Setup) (c : Circuit) (message : List F128)
    (m : BinaryMessages) : F128 :=
  joinedGap c (bitsOf setup.masks.witnessWords (wordOf message)) (binaryMasks setup message)
      m.point m.linear m.layer
    + ∑ i : Fin 4, m.batch.getD i 0
      * checkValues m.linear m.layer (binaryMasks setup message) i

open Classical in
/-- **The set of the weights of the bound bits**, for the log before the seed's sample and the
state that it is sampled from: the weights on the hyperplane of the differences of the bound
bits, for the message that the log gives the state, with the target of a run that leads to the
state. -/
noncomputable def weightsAccept (M : StageModel) (key : Key) (setup : Setup) (c : Circuit)
    (before : blake3.Log) (u : Transcript) (w : Array F128) : Bool :=
  decide (∃ i : Lead (seedLead c), i.exchange.transcript = u
    ∧ (fun t : Fin (boundList c).length => w.getD t 0)
      ∈ hyperplane
        (differences c (bitsOf setup.masks.witnessWords (wordOf (M.read key before u))))
        (weightsTarget setup c (M.read key before u) i.data))

open Classical in
/-- The weights are in the set if a run leads to the state and they are on its hyperplane. -/
theorem weightsAccept_iff {setup : Setup} {c : Circuit} {before : blake3.Log} {u : Transcript}
    {w : Array F128} :
    weightsAccept M key setup c before u w = true
      ↔ ∃ i : Lead (seedLead c), i.exchange.transcript = u
        ∧ (fun t : Fin (boundList c).length => w.getD t 0)
          ∈ hyperplane
            (differences c (bitsOf setup.masks.witnessWords (wordOf (M.read key before
                u))))
            (weightsTarget setup c (M.read key before u) i.data) :=
  decide_eq_true_iff

/-- A state with a weight in its set is in the context of the ring switch: a run leads to
it. -/
theorem stage_weightsAccept {setup : Setup} {c : Circuit} {before : blake3.Log}
    {u : Transcript} {w : Array F128} (h : weightsAccept M key setup c before u w = true) :
    u.context = .ringSwitch := by
  obtain ⟨i, hi, -⟩ := weightsAccept_iff.mp h
  exact (congrArg Transcript.context hi).symm.trans i.stage

/-- **The state fixes one hyperplane.** The set of a log and a state is on a hyperplane: two
runs that lead to the state read the same messages, so they have the same target. -/
theorem plane_weightsAccept (key : Key) (setup : Setup) (c : Circuit) (before : blake3.Log)
    (u : Transcript) :
    ∃ (d : Fin (boundList c).length → F128) (target : F128),
      ∀ w, weightsAccept M key setup c before u w = true →
        d ≠ 0 ∧ ∑ i, w.getD i.val 0 * d i = target := by
  by_cases hex : ∃ i : Lead (seedLead c), i.exchange.transcript = u
  · obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨differences c (bitsOf setup.masks.witnessWords (wordOf (M.read key before
        u))),
      weightsTarget setup c (M.read key before u) i₀.data, fun w hw => ?_⟩
    obtain ⟨i, hi, hmem⟩ := weightsAccept_iff.mp hw
    have hdata : i.data = i₀.data :=
      data_eq_of_spelled (spelled_seedLead c) i.reaches i₀.reaches (hi.trans hi₀.symm)
    rw [hdata, hyperplane, Finset.mem_filter] at hmem
    exact hmem.2
  · exact ⟨0, 0, fun w hw => by
      obtain ⟨i, hi, -⟩ := weightsAccept_iff.mp hw
      exact absurd ⟨i, hi⟩ hex⟩

/-! ## The tie -/

/-- **The reading of the message before the seed is sampled**, for a valid state that holds the
proof's commitment: it is the committed message of the run, or one of the eight events of two
queries happened. -/
theorem message_or_pair_of_seed {proof : Proof}
    (stable : M.Stable key A O proof)
    {u : Transcript} (hu : u.Valid) (hholds : HoldsProof proof u) {after before : blake3.Log}
    {block : Block}
    (hlog : M.log key A O = after
      ++ (⟨⟨.transcript, u.sampleQuery 32⟩, block⟩ : Σ x : blake3.Query, blake3.range x.1)
        :: before) :
    M.read key before u = M.message key A O ∨ ∃ B ∈ pairEvents, B (M.log key A O) := by
  have hinput : (∃ len, len < 2 ^ 64 ∧ u.sampleQuery 32 = u.sampleQuery len)
      ∨ u.sampleQuery 32 = u.digestQuery := Or.inl ⟨32, by norm_num, rfl⟩
  exact stable hu hholds hinput hlog rfl List.mem_cons_self hholds

/-- **Weights of a run on their hyperplane make the log bad.** Take the steps of an accepted
stage of the game, for a key with a binary circuit, with their queries among those of the game
that asks for the binding points first. If the weights of the bound bits are on the hyperplane
of the committed message of the run, the circuit is placed apart and the log is bad in the
class of the weights, or one of the eight events of two queries happened. -/
theorem bad_of_weightsHit (P : StageParts key) {s : Stages}
    (hrun : s.Checked O key M A (A.runTables O).1 (A.runTables O).2) {steps : Steps}
    (hasks : Asks O Q P.setup s.reduction.claim
      (start s.reduction.exchange.context s.proof P.setup.grid key.frame
        key.relation.compactWork) s.switched steps)
    (hQ : ∀ x ∈ Q, x ∈ (M.ordered key A).queries O) {b : BinarySteps}
    (hb : steps.binary = some b)
    (hmem : (fun t : Fin (boundList b.circuit).length => b.weights.getD t 0)
      ∈ hyperplane
        (differences b.circuit
          (bitsOf P.setup.masks.witnessWords (wordOf (M.message key A O))))
        (weightsTarget P.setup b.circuit (M.message key A O) b.messages)) :
    (b.circuit.placement.isSome
        ∧ (weightsWay (weightsAccept M key P.setup b.circuit)
          (boundList b.circuit).length).Bad (M.log key A O))
      ∨ ∃ B ∈ pairEvents, B (M.log key A O) := by
  have hbin := hasks.ran.binaryRan hb
  have hd : differences b.circuit
      (bitsOf P.setup.masks.witnessWords (wordOf (M.message key A O))) ≠ 0 := by
    rw [hyperplane, Finset.mem_filter] at hmem
    exact hmem.2.1
  rcases of_bindingStep hbin.bindings with ⟨hnone, -, -⟩
    | ⟨bindings, hplaced, hexchange, hweights⟩
  · -- A circuit that is not placed apart has no bound bit.
    exfalso
    obtain ⟨t, -⟩ := Function.ne_iff.mp hd
    have hlength : (boundList b.circuit).length = 0 := by
      rw [length_boundList, Circuit.boundBits, Circuit.bindings, hnone]
      rfl
    exact absurd (lt_of_lt_of_eq t.isLt hlength) (Nat.not_lt_zero _)
  by_cases hevent : ∃ B ∈ pairEvents, B (M.log key A O)
  · exact Or.inr hevent
  refine Or.inl ⟨hplaced, ?_⟩
  obtain ⟨hw, -, hasked⟩ := of_bindingExchange hexchange
  rw [← length_boundList] at hw hasked
  -- The state that the seed is sampled from.
  have hlead := result_seedLead hbin.sumcheck
  have hkept := keeps_seedLead b.circuit O _ _ _ hlead
  have hvalid : (b.summed.transcript.absorb bindingTag).Valid :=
    hkept.valid (valid_start_of_run hrun _ _ _ _)
  have hgame : ∀ x ∈ asked (bindingExchange (boundList b.circuit).length) O b.summed,
      x ∈ (M.ordered key A).queries O := by
    intro x hx
    rw [length_boundList] at hx
    exact hQ x (hasks.weights b hb x (mem_asked_bindingStep hplaced hx))
  -- The log before the sample gives the committed message of the run.
  have hacc : ∀ after before : blake3.Log,
      M.log key A O = after
        ++ (⟨⟨.transcript, (b.summed.transcript.absorb bindingTag).sampleQuery 32⟩,
            O .transcript ((b.summed.transcript.absorb bindingTag).sampleQuery 32)⟩
          : Σ x : blake3.Query, blake3.range x.1) :: before →
      weightsAccept M key P.setup b.circuit before (b.summed.transcript.absorb bindingTag)
        b.weights = true := by
    intro after before hlog
    have hmessage : M.read key before (b.summed.transcript.absorb bindingTag)
        = M.message key A O :=
      (message_or_pair_of_seed hrun.stable hvalid
        (holdsProof_of_start hkept.context hkept.history) hlog).resolve_right hevent
    refine weightsAccept_iff.mpr ⟨⟨O, (), _, b.messages, _, hlead, hkept.context⟩, rfl, ?_⟩
    rw [hmessage]
    exact hmem
  rw [hweights, hw] at hacc
  rcases weightsHit_logFrom (accept := weightsAccept M key P.setup b.circuit)
      (count := (boundList b.circuit).length) (M.ordered key A) O hvalid
      (hgame _ (hasked _ (Or.inl rfl))) (fun x hx => hgame x (hasked x (Or.inr hx)))
      hacc with hhit | hguess
  · exact hhit
  · exact absurd ⟨SeedGuess, by simp [pairEvents], hguess⟩ hevent

end PQZcash.Hinoki.Composition.RingSwitchTie
