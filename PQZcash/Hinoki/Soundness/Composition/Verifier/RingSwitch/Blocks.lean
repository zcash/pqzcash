module

public import PQZcash.Hinoki.Soundness.Composition.Preamble
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Steps

@[expose] public section

/-!
# Classes of blocks of challenges, by the run that leads to them

A challenge of the sixth stage is a block of field elements that the transcript samples: behind
a proof of work (`Bitz.challenge`, and `Bitz.scalar` for a block of one), or with none
(`Bitz.fields`). The composition has the class of such blocks whose sets are given by a
computation with the oracles, for the log before the block and the state that the block is
sampled from (`Way.ofAskedWorkBlocks`, `Way.ofAskedBlocks`). The lemma of a stage gives the set
by what the stage read and sampled before the block. This file is the step between the two,
once for every block of the stage.

## The construction

A block is given by the steps that lead to it: `lead p`, a step over the exchange that returns
what was read and sampled, for a parameter `p` of the run. `Mem d r block` says that the block
is in its set, for the data `d` that the lead returned and a reading `r` of what the transcript
does not hold: the committed message, and what the stages before left.

A reading is a computation: `reading before s` may ask the oracles, for the log before the
block and the state of the block, and returns the reading. The test of a block runs it. So a
reading may depend on answers that are not in the log when the block is first touched.
`Answers G O C r` says what a tie needs of it at the end of a run: against the oracles the
computation `C` returns `r`, and asks only queries of the run `G`.

* `Reach count lead` is an accepted run of the lead and of the block behind its proof of work.
  `Blocks.ofWork count lead Mem` is the family of these runs, each with the state that its block
  is sampled from, the transcript after the nonce, and its set.
* `Blocks.accept B r` gives a state the blocks that are in the set of a run of the family with
  that state, for the reading `r`. This is the function that the composition's classes take.
* `Blocks.Fixed B` is the hypothesis that makes this one set for each state: **two runs whose blocks
  are sampled from the same state have the same set**. It is proved for the nine families of the
  sixth stage in `PQZcash/Hinoki/Soundness/Composition/Verifier/RingSwitch/Fixed.lean`. It holds
  when the transcript records what the lead read and sampled, which is what
  `PQZcash/Hinoki/Soundness/Composition/Recorded.lean` is for.
* `Blocks.Dense B count m`: each set has density `m / 2 ^ 128` at most.
* `Blocks.workWay` and `Blocks.plainWay` are the classes, and `Blocks.workWay_stage` and
  `Blocks.plainWay_stage` give their charge: the term for a query of the sixth stage and
  nothing for another, under `Fixed` and `Dense`, for a reading that makes no query of a block
  (`Apart`) and states in the context of the ring switch, which the families of a lead have
  (`Blocks.stage_ofWork`, `Blocks.stage_ofPlain`).
* `bad_of_challenge` and `bad_of_fields` are the tie: if a run of a computation asks the queries
  of a block of the family, the block is in its set, and the reading is right when the block is
  first touched, then the log is bad in the class, *or* a work in it was asked before its
  digest, *or* two digests agree in their first 32 bytes. The tie takes no hypothesis about the
  family: `Fixed` is for the chance alone.

## What is proved, and what is not

The bounds and the ties, for every family. That a family is `Fixed`, that a reading makes no query
of a block, and that a reading is right at the end of a run are hypotheses here. For the sixth stage
they are proved in `PQZcash/Hinoki/Soundness/Composition/Verifier/RingSwitch/Fixed.lean` and in
`PQZcash/Hinoki/Soundness/Composition/Verifier/RingSwitch.lean` (`apart_sixthReading`,
`reads_sixthReading`).
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Composition.BitzTie (Runs Sampled)
open PQZcash.Hinoki.Step (asked)
open scoped ENNReal NNReal NNRat

variable {α ρ δ π : Type}

/-! ## Families of blocks -/

/-- **A family of blocks of challenges**: situations, each with the state that its block is
sampled from, and with its set of blocks for a reading of what the transcript does not hold. -/
structure Blocks (ρ : Type) where
  /-- The situations. -/
  ι : Type
  /-- The state that the block of a situation is sampled from. -/
  state : ι → Transcript
  /-- The block is in the set of the situation, for a reading. -/
  mem : ι → ρ → List F128 → Prop

/-- **A reading makes no query of a block**: whatever the log before and the state, the
computation asks for no sample of a block from that state. The chance of a class needs it: the
answers of the block have to be fresh after those of the reading. -/
def Apart (reading : blake3.Log → Transcript → Blake3Comp ρ) : Prop :=
  ∀ (count : ℕ) (before : blake3.Log) (s : Transcript) (x : blake3.Query),
    (reading before s).Reaches x → ¬InBlock count s x

/-- A reading that asks nothing makes no query of a block. -/
theorem Apart.pure (reading : blake3.Log → Transcript → ρ) :
    Apart fun before s => (Pure.pure (reading before s) : Blake3Comp ρ) :=
  fun _ _ _ _ h => absurd h (not_reaches_pure _ _)

namespace Blocks

open Classical in
/-- **The blocks of a state**, for a reading: those in the set of a situation with that state,
for the reading. -/
noncomputable def accept (B : Blocks ρ) (r : ρ) (s : Transcript) (block : List F128) : Bool :=
  decide (∃ i, B.state i = s ∧ B.mem i r block)

/-- **The state fixes the set**: two situations whose blocks are sampled from the same state
have the same set, for every reading. This is a hypothesis of the bounds.
`PQZcash/Hinoki/Soundness/Composition/Verifier/RingSwitch/Fixed.lean` proves it for the families of
the sixth stage. -/
def Fixed (B : Blocks ρ) : Prop :=
  ∀ i j, B.state i = B.state j → ∀ r block, B.mem i r block ↔ B.mem j r block

/-- **The sets are thin**: each set of blocks of `count` elements has at most
`m * (2 ^ 128) ^ count / 2 ^ 128` blocks, which is density `m / 2 ^ 128`. -/
def Dense (B : Blocks ρ) (count m : ℕ) : Prop :=
  ∀ i r, {p : Fin count → F128 | B.mem i r (List.ofFn p)}.ncard * 2 ^ 128
    ≤ m * (2 ^ 128) ^ count

/-- **The blocks of a state are one set of the family**, if the state fixes the set. So they
are as thin as the sets. -/
theorem density {B : Blocks ρ} {count m : ℕ} (hfixed : B.Fixed) (hdense : B.Dense count m)
    (r : ρ) (s : Transcript) :
    {p : Fin count → F128 | B.accept r s (List.ofFn p) = true}.ncard * 2 ^ 128
      ≤ m * (2 ^ 128) ^ count := by
  by_cases hstate : ∃ i, B.state i = s
  · obtain ⟨i, hi⟩ := hstate
    have hset : {p : Fin count → F128 | B.accept r s (List.ofFn p) = true}
        = {p : Fin count → F128 | B.mem i r (List.ofFn p)} := by
      ext p
      simp only [accept, decide_eq_true_eq, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, hj, hmem⟩
        exact (hfixed j i (hj.trans hi.symm) _ _).mp hmem
      · exact fun hmem => ⟨i, hi, hmem⟩
    rw [hset]
    exact hdense i _
  · have hempty : {p : Fin count → F128 | B.accept r s (List.ofFn p) = true} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun p hp => ?_
      simp only [accept, decide_eq_true_eq, Set.mem_ofPred_eq] at hp
      obtain ⟨i, hi, -⟩ := hp
      exact hstate ⟨i, hi⟩
    rw [hempty, Set.ncard_empty, Nat.zero_mul]
    exact Nat.zero_le _

/-- **The class of a family of blocks behind a proof of work**, for blocks of `count` elements
and sets of density `m / 2 ^ 128`, with the reading that the test of a block runs. Its term is
`Term.block count m`. -/
noncomputable def workWay (B : Blocks ρ) (reading : blake3.Log → Transcript → Blake3Comp ρ)
    (count m : ℕ) : Way :=
  Way.ofAskedWorkBlocks reading B.accept (arity (3 * count)) count m

/-- **The class of a family behind a proof of work charges the queries of the sixth stage.**
If the state fixes the set, the sets are thin, the reading makes no query of the block, and the
states of the family are in the context of the ring switch, the class charges a query of that
stage `Term.block count m`, and any other query nothing. -/
theorem workWay_stage {B : Blocks ρ} {count m : ℕ} (hfixed : B.Fixed) (hdense : B.Dense count m)
    (hbits : arity (3 * count) ≤ 64) {reading : blake3.Log → Transcript → Blake3Comp ρ}
    (hapart : Apart reading) (hstage : ∀ i, (B.state i).context = .ringSwitch) :
    (B.workWay reading count m).OfStage .ringSwitch :=
  Way.ofAskedWorkBlocks_stage hbits (density hfixed hdense) (hapart count) (by decide)
    fun r t nonce block h => by
      simp only [accept, decide_eq_true_eq] at h
      obtain ⟨i, hi, -⟩ := h
      exact (congrArg Transcript.context hi).symm.trans (hstage i)

/-- **The class of a family of blocks with no proof of work.** Its term is `Term.bytes16 m`. -/
noncomputable def plainWay (B : Blocks ρ) (reading : blake3.Log → Transcript → Blake3Comp ρ)
    (count m : ℕ) : Way :=
  Way.ofAskedBlocks reading B.accept count m

/-- **The class of a family with no proof of work charges the queries of the sixth stage**:
`Term.bytes16 m` for a query of that stage and nothing for another, for a reading that makes no
query of the block and states in the context of the ring switch. -/
theorem plainWay_stage {B : Blocks ρ} {count m : ℕ} (hfixed : B.Fixed) (hdense : B.Dense count m)
    {reading : blake3.Log → Transcript → Blake3Comp ρ} (hapart : Apart reading)
    (hstage : ∀ i, (B.state i).context = .ringSwitch) :
    (B.plainWay reading count m).OfStage .ringSwitch :=
  Way.ofAskedBlocks_stage (density hfixed hdense) (hapart count) (by decide) (by decide)
    fun r s block h => by
      simp only [accept, decide_eq_true_eq] at h
      obtain ⟨i, hi, -⟩ := h
      exact (congrArg Transcript.context hi).symm.trans (hstage i)

end Blocks

/-! ## A reading at the end of a run -/

/-- **A reading is right at the end of a run**: against the functions `O`, the computation `C`
returns `r`, and every query that it asks is a query of the run `G`. -/
def Answers (G : Blake3Comp α) (O : blake3.Tables) (C : Blake3Comp ρ) (r : ρ) : Prop :=
  C.runTables O = r ∧ ∀ x ∈ C.queries O, x ∈ G.queries O

/-- A reading that asks nothing is right if it is the value. -/
theorem Answers.pure (G : Blake3Comp α) (O : blake3.Tables) {a r : ρ} (h : a = r) :
    Answers G O (Pure.pure a) r :=
  ⟨h, fun _ hx => by cases hx⟩

/-- Two readings in sequence are right, if the first is and the second is for what the first
returns. -/
theorem Answers.bind {G : Blake3Comp α} {O : blake3.Tables} {C : Blake3Comp ρ}
    {k : ρ → Blake3Comp δ} {a : ρ} {b : δ} (h : Answers G O C a) (hk : Answers G O (k a) b) :
    Answers G O (C >>= k) b := by
  refine ⟨?_, fun x hx => ?_⟩
  · rw [runTables_bind, h.1]
    exact hk.1
  · rw [queries_bind, h.1] at hx
    exact (List.mem_append.mp hx).elim (h.2 x) (hk.2 x)

/-! ## Sets of blocks of one challenge -/

/-- **A set of one challenge is thin.** If the challenges that are in the set are in a finite
set of at most `n` elements, the blocks of one element in the set have density `n / 2 ^ 128`. -/
theorem dense_one {P : List F128 → Prop} (S : Finset F128) {n : ℕ} (hcard : S.card ≤ n)
    (h : ∀ c, P [c] → c ∈ S) :
    {p : Fin 1 → F128 | P (List.ofFn p)}.ncard * 2 ^ 128 ≤ n * (2 ^ 128) ^ 1 := by
  have hsub : {p : Fin 1 → F128 | P (List.ofFn p)} ⊆ (fun p : Fin 1 → F128 => p 0) ⁻¹' ↑S := by
    intro p hp
    have hlist : List.ofFn p = [p 0] := by simp [List.ofFn_succ]
    rw [Set.mem_ofPred_eq, hlist] at hp
    exact h _ hp
  have hinj : Function.Injective fun p : Fin 1 → F128 => p 0 := by
    intro p p' hpp
    funext i
    rw [Fin.fin_one_eq_zero i]
    exact hpp
  have hle : {p : Fin 1 → F128 | P (List.ofFn p)}.ncard ≤ n :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_preimage_of_injective_subset_range hinj (by
        intro c _
        exact ⟨fun _ => c, rfl⟩)).le.trans (by rw [Set.ncard_coe_finset]; exact hcard))
  rw [pow_one]
  exact Nat.mul_le_mul_right _ hle

/-! ## The runs that lead to a block -/

/-- **A run that leads to a block behind its proof of work.** The lead, for a parameter of the
run, is accepted from some exchange, returns the data, and leaves the transcript in the context
of the ring switch. The block of `count` challenges is accepted after it, with the nonce of its
proof of work. -/
structure Reach (count : ℕ) (lead : π → Bitz.Step δ) where
  /-- The oracles. -/
  O : blake3.Tables
  /-- The parameter of the run. -/
  param : π
  /-- The exchange that the lead runs from. -/
  first : Bitz.Exchange
  /-- What the lead read and sampled. -/
  data : δ
  /-- The exchange after the lead. -/
  exchange : Bitz.Exchange
  /-- The lead is accepted. -/
  reaches : (lead param).result O first = .ok (data, exchange)
  /-- The nonce of the proof of work. -/
  nonce : UInt64
  /-- The block. -/
  block : List F128
  /-- The exchange after the block. -/
  last : Bitz.Exchange
  /-- The block is accepted after the lead. -/
  sampled : (Bitz.challenge count).result O exchange = .ok (block, last)
  /-- The block was sampled from the transcript after the nonce. -/
  left : last.transcript = afterBlock O (afterWork exchange.transcript nonce) count
  /-- The lead leaves the transcript in the context of the ring switch. -/
  stage : exchange.transcript.context = .ringSwitch

/-- **The family of the blocks behind a proof of work that a lead leads to**, with the set
`Mem` of the data that the lead returned. A block is sampled from the transcript after the
nonce. -/
def Blocks.ofWork (count : ℕ) (lead : π → Bitz.Step δ) (Mem : δ → ρ → List F128 → Prop) :
    Blocks ρ where
  ι := Reach count lead
  state i := afterWork i.exchange.transcript i.nonce
  mem i := Mem i.data

/-- The states of the family of a lead are in the context of the ring switch. -/
theorem Blocks.stage_ofWork (count : ℕ) (lead : π → Bitz.Step δ)
    (Mem : δ → ρ → List F128 → Prop) (i : Reach count lead) :
    ((Blocks.ofWork count lead Mem).state i).context = .ringSwitch :=
  i.stage

/-- The sets of the family of a lead are thin, if `Mem` is. -/
theorem Blocks.dense_ofWork {count m : ℕ} (lead : π → Bitz.Step δ)
    {Mem : δ → ρ → List F128 → Prop}
    (h : ∀ d r, {p : Fin count → F128 | Mem d r (List.ofFn p)}.ncard * 2 ^ 128
      ≤ m * (2 ^ 128) ^ count) : (Blocks.ofWork count lead Mem).Dense count m :=
  fun i r => h i.data r

/-- **A block of the stage in its set makes the log bad.** Take a computation `G` and oracles
`O`. Suppose that the lead is accepted from an exchange and leaves a valid transcript in the
context of the ring switch, that the block of `count` challenges runs after it, with queries
that are queries of `G`, and that the block is in the set of the data for the reading `r`.
Suppose that `reading` is right, with `r`, for the log of `G` before the block is first touched
(`Answers`). Then *either* the log of `G` is bad in the class of the family, *or* a work in it
was asked before its digest, *or* two digests in it agree in their first 32 bytes. -/
theorem bad_of_challenge {count m : ℕ} (hcount : count ≠ 0) (lead : π → Bitz.Step δ)
    (Mem : δ → ρ → List F128 → Prop) (reading : blake3.Log → Transcript → Blake3Comp ρ)
    (G : Blake3Comp α) {O : blake3.Tables} {param : π} {first e last : Bitz.Exchange} {d : δ}
    {block : List F128} (hlead : (lead param).result O first = .ok (d, e))
    (hrun : Runs (Bitz.challenge count) O (G.queries O) e block last)
    (hvalid : e.transcript.Valid) (hcontext : e.transcript.context = .ringSwitch) {r : ρ}
    (hmem : Mem d r block)
    (hreading : ∀ (nonce : UInt64) (after : blake3.Log)
      (x : Σ x : blake3.Query, blake3.range x.1) (before : blake3.Log),
      G.logFrom O [] = after ++ x :: before →
      TouchesWork (arity (3 * count)) count before (e.transcript, nonce) x.1 →
        Answers G O (reading before (afterWork e.transcript nonce)) r) :
    ((Blocks.ofWork count lead Mem).workWay reading count m).Bad (G.logFrom O [])
      ∨ WorkGuess (G.logFrom O [])
      ∨ (G.logFrom O []).HasProjCollision .transcript Transcript.half := by
  obtain ⟨nonce, hsampled, hblock, hleft, -⟩ := BitzTie.of_challenge hcount hrun
  by_cases hcollision : (G.logFrom O []).HasProjCollision .transcript Transcript.half
  · exact Or.inr (Or.inr hcollision)
  rcases askedWorkHit_logFrom (ask := reading)
    (accept := (Blocks.ofWork count lead Mem).accept) G O hvalid
    (by rw [hcontext]; decide) (Nat.pos_of_ne_zero hcount) hsampled.digest hsampled.work
    hsampled.passes
    hsampled.block (fun after x before hlog htouches => by
      obtain ⟨hresult, hasked⟩ := hreading nonce after x before hlog htouches
      refine ⟨hasked, ?_⟩
      simp only [Blocks.accept, decide_eq_true_eq]
      refine ⟨⟨O, param, first, d, e, hlead, nonce, block, last, hrun.1, hleft, hcontext⟩, rfl,
        ?_⟩
      show Mem d ((reading before (afterWork e.transcript nonce)).runTables O) _
      rw [hresult, ← hblock]
      exact hmem) with hhit | hguess
  · exact Or.inl ⟨hhit, hcollision⟩
  · exact Or.inr (Or.inl hguess)

/-! ## Blocks with no proof of work -/

/-- **A run that leads to a block with no proof of work**: the lead is accepted from some
exchange, and the block is sampled from the transcript that it leaves, which is in the context
of the ring switch. -/
structure Lead (lead : π → Bitz.Step δ) where
  /-- The oracles. -/
  O : blake3.Tables
  /-- The parameter of the run. -/
  param : π
  /-- The exchange that the lead runs from. -/
  first : Bitz.Exchange
  /-- What the lead read and sampled. -/
  data : δ
  /-- The exchange after the lead. -/
  exchange : Bitz.Exchange
  /-- The lead is accepted. -/
  reaches : (lead param).result O first = .ok (data, exchange)
  /-- The lead leaves the transcript in the context of the ring switch. -/
  stage : exchange.transcript.context = .ringSwitch

/-- **The family of the blocks with no proof of work that a lead leads to.** A block is sampled
from the transcript that the lead leaves. -/
def Blocks.ofPlain (lead : π → Bitz.Step δ) (Mem : δ → ρ → List F128 → Prop) : Blocks ρ where
  ι := Lead lead
  state i := i.exchange.transcript
  mem i := Mem i.data

/-- The states of the family of a lead are in the context of the ring switch. -/
theorem Blocks.stage_ofPlain (lead : π → Bitz.Step δ) (Mem : δ → ρ → List F128 → Prop)
    (i : Lead lead) : ((Blocks.ofPlain lead Mem).state i).context = .ringSwitch :=
  i.stage

/-- The sets of the family of a lead are thin, if `Mem` is. -/
theorem Blocks.dense_ofPlain {count m : ℕ} (lead : π → Bitz.Step δ)
    {Mem : δ → ρ → List F128 → Prop}
    (h : ∀ d r, {p : Fin count → F128 | Mem d r (List.ofFn p)}.ncard * 2 ^ 128
      ≤ m * (2 ^ 128) ^ count) : (Blocks.ofPlain lead Mem).Dense count m :=
  fun i r => h i.data r

/-- **A block with no proof of work in its set makes the log bad.** As `bad_of_challenge`, for a
block that `Bitz.fields` samples from the transcript that the lead leaves, which is valid, in
the context of the ring switch, and does not end with a sample. -/
theorem bad_of_fields {count m : ℕ} (hcount : count ≠ 0) (lead : π → Bitz.Step δ)
    (Mem : δ → ρ → List F128 → Prop) (reading : blake3.Log → Transcript → Blake3Comp ρ)
    (G : Blake3Comp α) {O : blake3.Tables} {param : π} {first e : Bitz.Exchange} {d : δ}
    (hlead : (lead param).result O first = .ok (d, e))
    (hqueries : ∀ x ∈ blockQueries O e.transcript count, x ∈ G.queries O)
    (hvalid : e.transcript.Valid) (hcontext : e.transcript.context = .ringSwitch)
    (hstart : StartsBlock e.transcript) {r : ρ}
    (hmem : Mem d r (blockOf O e.transcript count))
    (hreading : ∀ (after : blake3.Log) (x : Σ x : blake3.Query, blake3.range x.1)
      (before : blake3.Log), G.logFrom O [] = after ++ x :: before →
      InBlock count e.transcript x.1 → Answers G O (reading before e.transcript) r) :
    ((Blocks.ofPlain lead Mem).plainWay reading count m).Bad (G.logFrom O []) :=
  askedHit_logFrom (ask := reading) (accept := (Blocks.ofPlain lead Mem).accept) G O hvalid
    hstart (Nat.pos_of_ne_zero hcount) hqueries fun after x before hlog hx => by
      obtain ⟨hresult, hasked⟩ := hreading after x before hlog hx
      refine ⟨hasked, ?_⟩
      simp only [Blocks.accept, decide_eq_true_eq]
      refine ⟨⟨O, param, first, d, e, hlead, hcontext⟩, rfl, ?_⟩
      show Mem d ((reading before e.transcript).runTables O) _
      rw [hresult]
      exact hmem

end PQZcash.Hinoki.Composition.RingSwitchTie
