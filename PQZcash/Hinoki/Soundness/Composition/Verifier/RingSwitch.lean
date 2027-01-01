module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Shared
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Point
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Claim
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Weights

@[expose] public section

/-!
# The ties of the sixth stage, for the verifier

The composition's theorem for `Key.verify` takes the ties of each stage as one structure,
`StageTies`. For the sixth stage it is `StageWays M key A (sixthClasses P.counts)
(StageModel.ringSwitchWrongOf M key A P)`: a class for each term of the stage, the chance of each, and
that a challenge of the stage in its set makes the log of the game bad. This file builds it
(`sixthWays`), from the ties of the classes that
`PQZcash/Hinoki/Soundness/Composition/Verifier/RingSwitch/` proves.

## The two halves

A challenge of the stage in its set (`Join.Hit`) is one of the binary circuit, or the scalar of
the batch, or one of the opening's sumcheck or of the trace packing.

* `binaryWrongOf`: the first two. Their classes are `BinaryCounts.classes`. `binaryTies` builds
  their ties: the point that batches the gates, the rounds over the products, the sacrifice,
  the join, the block of four and the scalar of the batch, from
  `Verifier/RingSwitch/Binary.lean`, around the tie of the weights of the bound bits
  (`weightsWrongOf`, `weightsClasses`), which it takes.
* `weightsTies`: the tie of the weights of the bound bits, from
  `Verifier/RingSwitch/Weights.lean`. Its class is that of a seed whose weights, which the
  keyed oracle gives, are on the hyperplane of the committed message.
* `switchWrongOf`: the last. Its classes are `Counts.ringSwitch`. `switchTies` builds their
  ties: the rounds of the opening's sumcheck, the 128 weights of the trace packing and its last
  scalar, from `Verifier/RingSwitch/Switch.lean`.
* `ringSwitchTies`: the ties of the stage from the ties of the two halves.

## The readings

A reading is a computation with the oracles, for the log before a query and a state of the
transcript. The test of a block runs it before it samples the block. The two halves take that
it makes no query of a block (`Apart`), and that it is right where a block is first touched, or
an event happened (`BinaryHypotheses`, `SwitchHypotheses`). The events are the eight of
`pairEvents` and those of a list `extra`, each with the chance of a pair of queries.

* For the blocks of the sumcheck over the products it is the reading of the committed message.
  `sixthWays` takes `M.read key`, which asks nothing, and for which it is proved
  (`reads_message`).
* For the blocks from the scalar of the batch on it is the reading of the message, of the claim
  of the BitZ reduction and of the weights of the bound bits. `sixthWays` takes `sixthReading`:
  `M.read key`, the claim that `claimAsk key P` asks the oracles for, and the weights that
  `weightsAsk` asks the keyed oracle for. `reads_sixthReading` proves it right.

## What is proved, and what is not

`sixthWays` takes the parts of the key, and that the key's domain is shorter than `2 ^ 64`
bytes. It takes no hypothesis about the adversary, and no tie. It adds one event of two queries
to the eight: a context that was used before it was sampled (`BitzTie.ContextGuess`), with its
chance (`BitzTie.contextGuess_le`).

The readings of the claim and of the weights take no order of the queries of the game: each
asks the oracles itself, in the test of the block. The class of the weights takes no order
either: its test says no for a seed that was asked for before it was sampled, and that case is
`SeedGuess`, one of the eight events.

`ringSwitchTies`, `binaryTies` and `switchTies` are proved from what they take. The lemmas that
a challenge in its set contradicts an accepted stage (`Join.Hit`), and the bound that the ties
give, are in other files.
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Join
open PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing
open PQZcash.Hinoki.Composition.BitzTie (Runs)
open PQZcash.Hinoki.Step (asked)
open scoped ENNReal NNReal NNRat

variable {M : StageModel}

variable {O : blake3.Tables}

/-! ## The steps of an accepted stage are its own -/

/-- An accepted first part of the stage has one list of steps, and leaves one state. -/
theorem reduces_unique {setup : Setup} {arithmetic : Bitz.SumClaim}
    {first last last' : Bitz.Exchange} {reduced : Reduced} {binary binary' : Option BinarySteps}
    (h : Reduces O setup arithmetic first last reduced binary)
    (h' : Reduces O setup arithmetic first last' reduced binary') :
    binary = binary' ∧ last = last' := by
  cases binary with
  | none =>
    cases binary' with
    | none => exact ⟨rfl, h.2.1.trans h'.2.1.symm⟩
    | some b' =>
      have hran' : BinaryRan O setup arithmetic first last' reduced b' := h'
      exact absurd (h.1.symm.trans hran'.circuit) (by simp)
  | some b =>
    have hran : BinaryRan O setup arithmetic first last reduced b := h
    cases binary' with
    | none => exact absurd (h'.1.symm.trans hran.circuit) (by simp)
    | some b' =>
      have hran' : BinaryRan O setup arithmetic first last' reduced b' := h'
      obtain ⟨c, m, summed, weights, weighed, beta⟩ := b
      obtain ⟨c', m', summed', weights', weighed', beta'⟩ := b'
      have hc : c = c' := Option.some.inj (hran.circuit.symm.trans hran'.circuit)
      subst hc
      have hsum := hran.sumcheck.symm.trans hran'.sumcheck
      rw [Except.ok.injEq, Prod.mk.injEq] at hsum
      dsimp only at hsum
      obtain ⟨hm, hsummed⟩ := hsum
      subst hm hsummed
      have hbind := hran.bindings.symm.trans hran'.bindings
      rw [Except.ok.injEq, Prod.mk.injEq] at hbind
      dsimp only at hbind
      obtain ⟨hweights, hweighed⟩ := hbind
      subst hweights hweighed
      have hscalar := hran.scalar.symm.trans hran'.scalar
      rw [Except.ok.injEq, Prod.mk.injEq] at hscalar
      dsimp only at hscalar
      obtain ⟨hbeta, hlast⟩ := hscalar
      subst hbeta hlast
      exact ⟨rfl, rfl⟩

/-- **An accepted stage has one list of steps.** -/
theorem steps_eq_of_ran {setup : Setup} {arithmetic : Bitz.SumClaim} {first : Bitz.Exchange}
    {output : Output} {s s' : Steps} (h : Ran O setup arithmetic first output s)
    (h' : Ran O setup arithmetic first output s') : s = s' := by
  obtain ⟨binary, batched, rounds, folded, traced, last⟩ := s
  obtain ⟨binary', batched', rounds', folded', traced', last'⟩ := s'
  obtain ⟨hbinary, hbatched⟩ := reduces_unique h.reduces h'.reduces
  dsimp only at hbinary hbatched
  subst hbinary hbatched
  have hrounds := h.rounds.symm.trans h'.rounds
  rw [Except.ok.injEq, Prod.mk.injEq] at hrounds
  dsimp only at hrounds
  obtain ⟨hr, hfolded⟩ := hrounds
  subst hr hfolded
  have htrace := h.trace.symm.trans h'.trace
  rw [Except.ok.injEq, Prod.mk.injEq] at htrace
  dsimp only at htrace
  obtain ⟨-, htraced⟩ := htrace
  subst htraced
  have hcontext := h.context.symm.trans h'.context
  rw [Except.ok.injEq, Prod.mk.injEq] at hcontext
  dsimp only at hcontext
  obtain ⟨-, hlast⟩ := hcontext
  subst hlast
  rfl

/-- **The steps of an accepted stage for a key ask queries of the stage**, whichever way the
steps are given. -/
theorem asks_of_ran {key : Key} {setup : Setup} (hsetup : key.ringSwitchSetup? = some setup)
    {reduction : Bitz.Reduction} {proof : Proof} {output : Output}
    (h : (key.ringSwitch reduction proof).runTables O = some (.ok output)) {steps : Steps}
    (hran : Ran O setup reduction.claim
      (start reduction.exchange.context proof setup.grid key.frame key.relation.compactWork)
      output steps) :
    Asks O ((key.ringSwitch reduction proof).queries O) setup reduction.claim
      (start reduction.exchange.context proof setup.grid key.frame key.relation.compactWork)
      output steps := by
  obtain ⟨setup', steps', hsetup', hasks⟩ := asks_of_ringSwitch h
  rw [hsetup, Option.some.injEq] at hsetup'
  subst hsetup'
  rw [steps_eq_of_ran hran hasks.ran]
  exact hasks

/-! ## The two halves of the stage -/

variable {key : Key} {A : Adversary}

/-- **A challenge of the binary circuit is in its set, or the scalar of the batch is**, for the
committed message of the run: the first two cases of `Join.Hit`. -/
def binaryWrongOf (M : StageModel) (key : Key) (A : Adversary) (P : StageParts key)
    (O : blake3.Tables) (s : Stages) : Prop :=
  ∃ steps : Steps,
    Ran O P.setup s.reduction.claim
        (start s.reduction.exchange.context s.proof P.setup.grid key.frame
          key.relation.compactWork)
        s.switched steps
      ∧ ∃ b, steps.binary = some b
        ∧ (Gates.Hit b.circuit
            (bitsOf P.setup.masks.witnessWords (wordOf (M.message key A O)))
            (fun k => masksOf P.setup.masks.witnessWords (wordOf (M.message key A O))
              (P.setup.masks.gkr.words + k))
            b.messages b.weights
          ∨ b.beta ∈ batchSet P.setup s.reduction.claim (b.claim P.setup.masks.gkr.words)
            (bitsOf P.setup.masks.witnessWords (wordOf (M.message key A O)))
            (masksOf P.setup.masks.witnessWords (wordOf (M.message key A O))))

/-- **A challenge of the opening's sumcheck or of the trace packing is in its set**, for the
committed message of the run: the last case of `Join.Hit`. -/
def switchWrongOf (M : StageModel) (key : Key) (A : Adversary) (P : StageParts key)
    (O : blake3.Tables) (s : Stages) : Prop :=
  ∃ steps : Steps,
    Ran O P.setup s.reduction.claim
        (start s.reduction.exchange.context s.proof P.setup.grid key.frame
          key.relation.compactWork)
        s.switched steps
      ∧ SwitchHit (dualBasis (· * ·)) P.setup s.switched.reduced.batched steps.rounds
        s.switched.trace (M.message key A O)

/-- **The ties of the sixth stage, from those of its two halves.** The classes of the stage are
those of the binary circuit and then those of the ring switch, and a challenge of the stage in
its set is one of the first half or one of the second. The events of the second half are among
those of the first, so that none is counted twice. -/
def ringSwitchTies (P : StageParts key)
    (binary : StageWays M key A ((P.counts.binary.map BinaryCounts.classes).getD [])
      (binaryWrongOf M key A P))
    (switch : StageWays M key A P.counts.ringSwitch (switchWrongOf M key A P))
    (hswitch : ∀ B ∈ switch.extra, B ∈ binary.extra) :
    StageWays M key A (sixthClasses P.counts) (StageModel.ringSwitchWrongOf M key A P) where
  ways := binary.ways ++ switch.ways
  terms_eq := by
    rw [List.map_append, binary.terms_eq, switch.terms_eq, sixthClasses, Class.terms_append]
  le := fun w hw {_} hq =>
    (List.mem_append.mp hw).elim (fun h => binary.le w h hq) (fun h => switch.le w h hq)
  extra := binary.extra
  extra_le := binary.extra_le
  bad := by
    rintro O s hrun ⟨steps, hran, hhit⟩
    cases hhit with
    | gates b hb h =>
      exact Breaks.mono (binary.bad O s hrun ⟨steps, hran, b, hb, Or.inl h⟩)
        (fun w hw => List.mem_append_left _ hw) fun B hB => hB
    | batch b hb h =>
      exact Breaks.mono (binary.bad O s hrun ⟨steps, hran, b, hb, Or.inr h⟩)
        (fun w hw => List.mem_append_left _ hw) fun B hB => hB
    | switch h =>
      refine Breaks.mono (switch.bad O s hrun ⟨steps, hran, h⟩)
        (fun w hw => List.mem_append_right _ hw) fun B hB => ?_
      rcases List.mem_append.mp hB with hB | hB
      · exact List.mem_append_left _ hB
      · exact List.mem_append_right _ (hswitch B hB)

/-- The ways of the sixth stage's ties charge the queries of one stage, if those of its two
halves do. -/
theorem ringSwitchTies_stage (P : StageParts key)
    (binary : StageWays M key A ((P.counts.binary.map BinaryCounts.classes).getD [])
      (binaryWrongOf M key A P))
    (switch : StageWays M key A P.counts.ringSwitch (switchWrongOf M key A P))
    (hswitch : ∀ B ∈ switch.extra, B ∈ binary.extra) {k : Context}
    (hfirst : binary.OfStage k) (hsecond : switch.OfStage k) :
    (ringSwitchTies P binary switch hswitch).OfStage k :=
  fun w hw => (List.mem_append.mp hw).elim (hfirst w) (hsecond w)

/-! ## The ties of the ring switch -/

/-- **What the ties of the ring switch take**, for a reading of what the transcript does not hold,
and a list of events beyond the eight of two queries. `sixthWays` proves it for the reading
`sixthReading` (`reads_sixthReading`). -/
structure SwitchHypotheses (M : StageModel) (key : Key) (A : Adversary) (P : StageParts key)
    (reading : blake3.Log → Transcript → Blake3Comp Reading)
    (extra : List (blake3.Log → Prop)) : Prop where
  /-- The reading is right where a block after the first part of the stage is first touched, in
  the log of the game that asks for the binding points first: it gives the committed message of
  the run, the claim of the BitZ reduction, and the weights of the bound bits that the stage
  read. Or one of the events happened. -/
  reads : ∀ (O : blake3.Tables) (s : Stages),
    s.Checked O key M A (A.runTables O).1 (A.runTables O).2 → ∀ steps : Steps,
      Ran O P.setup s.reduction.claim
          (start s.reduction.exchange.context s.proof P.setup.grid key.frame
            key.relation.compactWork)
          s.switched steps →
        Reads (M.ordered key A) O reading steps.batched.transcript
            ⟨M.message key A O, s.reduction.claim, weightsOf steps.binary⟩
          ∨ ∃ B ∈ pairEvents ++ extra, B (M.log key A O)

/-- **The classes of the ring switch charge the queries of the sixth stage**: each charges
such a query its term, and any other query nothing, for a reading that makes no query of a
block. -/
theorem switchWays_stage (setup : Setup)
    {reading : blake3.Log → Transcript → Blake3Comp Reading} (hapart : Apart reading) :
    ∀ w ∈ ((List.range setup.grid.logBits).map fun j => (roundBlocks setup j).workWay reading 1 2)
      ++ [(deltaBlocks setup).workWay reading 128 128, (etaBlocks setup).workWay reading 1 1],
      w.OfStage .ringSwitch := by
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    exact roundWay_stage (fixed_roundBlocks setup j) hapart
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact deltaWay_stage (fixed_deltaBlocks setup) hapart
    · rw [List.mem_singleton.mp hw]
      exact etaWay_stage (fixed_etaBlocks setup) hapart

/-- **The ties of the ring switch**: the classes of the rounds of the opening's sumcheck, of the
128 weights of the trace packing and of its last scalar, with the chance of each, and that a
challenge of the second part of the stage in its set makes the log bad in one of them, or is one
of the events. It takes a reading that makes no query of a block, `SwitchHypotheses`, and the
chance of each event beyond the eight. -/
noncomputable def switchTies (P : StageParts key)
    (reading : blake3.Log → Transcript → Blake3Comp Reading) (hapart : Apart reading)
    (extra : List (blake3.Log → Prop))
    (hextra : ∀ B ∈ extra, ∀ {q : Blake3Oracle → ℕ}, (M.ordered key A).QueryBound q →
      ((M.ordered key A).runRandom []).toOuterMeasure {y | B y.2}
        ≤ bound (pairError (∑ i, q i)))
    (h : SwitchHypotheses M key A P reading extra) :
    StageWays M key A P.counts.ringSwitch (switchWrongOf M key A P) where
  ways := ((List.range P.setup.grid.logBits).map fun j =>
      (roundBlocks P.setup j).workWay reading 1 2)
    ++ [(deltaBlocks P.setup).workWay reading 128 128, (etaBlocks P.setup).workWay reading 1 1]
  terms_eq := by
    have hrounds : ((List.range P.setup.grid.logBits).map fun j =>
        (roundBlocks P.setup j).workWay reading 1 2).map Way.term
        = List.replicate P.setup.grid.logBits (Term.block 1 2) :=
      List.eq_replicate_iff.mpr ⟨by simp, fun t ht => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hw
        rfl⟩
    rw [List.map_append, hrounds]
    rfl
  le := fun w hw {_} hq => (switchWays_stage P.setup hapart w hw).le hq
  extra := extra
  extra_le := hextra
  bad := by
    rintro O s hrun ⟨steps, hran, hhit⟩
    have hasks := asks_of_ran P.setup_eq hrun.switched hran
    have hQ : ∀ x ∈ (key.ringSwitch s.reduction s.proof).queries O,
        x ∈ (M.ordered key A).queries O := by
      intro x hx
      refine M.mem_ordered key A O (M.mem_game key A O ?_)
      rw [hrun.queries_verify]
      exact List.mem_append_left _ (List.mem_append_right _ hx)
    have hpairs : ∀ B ∈ pairEvents, B ∈ pairEvents ++ extra :=
      fun B hB => List.mem_append_left _ hB
    rcases h.reads O s hrun steps hran with hreads | hevent
    · have hcontext : (start s.reduction.exchange.context s.proof P.setup.grid key.frame
          key.relation.compactWork).transcript.context = .ringSwitch := rfl
      rcases bad_of_switchHit hasks hQ (valid_start_of_run hrun _ _ _ _) hcontext reading hreads
          hhit with
        ⟨j, hj, hbad⟩ | hbad | hbad | hguess | hcollision
      · exact Or.inl ⟨_, List.mem_append_left _
          (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), hbad⟩
      · exact Or.inl ⟨_, List.mem_append_right _ List.mem_cons_self, hbad⟩
      · exact Or.inl ⟨_, List.mem_append_right _
          (List.mem_cons_of_mem _ List.mem_cons_self), hbad⟩
      · exact Or.inr ⟨WorkGuess, hpairs _ (List.mem_cons_of_mem _ List.mem_cons_self), hguess⟩
      · exact Or.inr ⟨_, hpairs _ List.mem_cons_self, hcollision⟩
    · exact Or.inr hevent

/-- The ways of the ring switch's ties charge the queries of the sixth stage. -/
theorem switchTies_stage (P : StageParts key)
    (reading : blake3.Log → Transcript → Blake3Comp Reading) (hapart : Apart reading)
    (extra : List (blake3.Log → Prop))
    (hextra : ∀ B ∈ extra, ∀ {q : Blake3Oracle → ℕ}, (M.ordered key A).QueryBound q →
      ((M.ordered key A).runRandom []).toOuterMeasure {y | B y.2}
        ≤ bound (pairError (∑ i, q i)))
    (h : SwitchHypotheses M key A P reading extra) :
    (switchTies P reading hapart extra hextra h).OfStage .ringSwitch :=
  switchWays_stage P.setup hapart

/-! ## The ties of the binary circuit -/

/-- **The weights of the bound bits are in their hyperplane**, for the committed message of the
run: the last case of `Gates.Hit`. -/
def weightsWrongOf (M : StageModel) (key : Key) (A : Adversary) (P : StageParts key)
    (O : blake3.Tables) (s : Stages) : Prop :=
  ∃ steps : Steps,
    Ran O P.setup s.reduction.claim
        (start s.reduction.exchange.context s.proof P.setup.grid key.frame
          key.relation.compactWork)
        s.switched steps
      ∧ ∃ b, steps.binary = some b
        ∧ (fun t : Fin (boundList b.circuit).length => b.weights.getD t 0)
          ∈ hyperplane
            (differences b.circuit
              (bitsOf P.setup.masks.witnessWords (wordOf (M.message key A O))))
            (joinedGap b.circuit
                (bitsOf P.setup.masks.witnessWords (wordOf (M.message key A O)))
                (binaryMasks P.setup (M.message key A O)) b.messages.point
                    b.messages.linear
                b.messages.layer
              + ∑ i : Fin 4, b.messages.batch.getD i 0
                * checkValues b.messages.linear b.messages.layer
                  (binaryMasks P.setup (M.message key A O)) i)

/-- The class of the weights of the bound bits, for a key: one, with the term of one field
element, for a binary circuit that is placed apart, and none for another key. -/
def weightsClasses (P : StageParts key) : List Class :=
  (P.setup.circuit.map fun c =>
    [(⟨if c.placement.isSome then 1 else 0, Term.bytes16 1⟩ : Class)]).getD []

/-- The class of the weights of the bound bits, for a key, charges the queries of the sixth
stage. -/
theorem weightsWays_stage (P : StageParts key) :
    ∀ w ∈ (P.setup.circuit.map fun c =>
      if c.placement.isSome then
        [weightsWay (weightsAccept M key P.setup c) (boundList c).length]
      else []).getD [], w.OfStage .ringSwitch := by
  intro w hw
  cases hc : P.setup.circuit with
  | none =>
    rw [hc] at hw
    cases hw
  | some c =>
    rw [hc] at hw
    simp only [Option.map_some, Option.getD_some] at hw
    split at hw
    · rw [List.mem_singleton.mp hw]
      exact weightsWay_stage (plane_weightsAccept key P.setup c) fun _ _ _ h =>
        stage_weightsAccept h
    · cases hw

/-- **The tie of the weights of the bound bits.** For a binary circuit that is placed apart it
has one class: a seed that a valid state sampled, with no weight of it asked for before, whose
weights are on the hyperplane that the state fixes (`weightsWay`, `weightsAccept`). Weights of
an accepted run on the hyperplane of the committed message make the log of the game bad in it,
or one of the eight events of two queries happened. It adds no event. -/
noncomputable def weightsTies (P : StageParts key) :
    StageWays M key A (weightsClasses P) (weightsWrongOf M key A P) where
  ways := (P.setup.circuit.map fun c =>
    if c.placement.isSome then
      [weightsWay (weightsAccept M key P.setup c) (boundList c).length]
    else []).getD []
  terms_eq := by
    unfold weightsClasses
    cases P.setup.circuit with
    | none => rfl
    | some c =>
      by_cases hplaced : c.placement.isSome
      · simp [hplaced, Class.terms, weightsWay]
      · simp [hplaced, Class.terms]
  le := fun w hw {_} hq => (weightsWays_stage P w hw).le hq
  extra := []
  extra_le := fun _ hB => by cases hB
  bad := by
    rintro O s hrun ⟨steps, hran, b, hb, hmem⟩
    have hQ : ∀ x ∈ (key.ringSwitch s.reduction s.proof).queries O,
        x ∈ (M.ordered key A).queries O := by
      intro x hx
      refine M.mem_ordered key A O (M.mem_game key A O ?_)
      rw [hrun.queries_verify]
      exact List.mem_append_left _ (List.mem_append_right _ hx)
    rcases bad_of_weightsHit P hrun (asks_of_ran P.setup_eq hrun.switched hran) hQ hb hmem
      with ⟨hplaced, hbad⟩ | ⟨B, hB, hevent⟩
    · refine Or.inl ⟨_, ?_, hbad⟩
      rw [(hran.binaryRan hb).circuit]
      simp [hplaced]
    · exact Or.inr ⟨B, List.mem_append_left _ hB, hevent⟩

/-- **What the ties of the binary circuit take**, for a reading of the message, a reading of what
else the transcript does not hold, and a list of events beyond the eight of two queries. `sixthWays`
proves it for the readings `M.read key` and `sixthReading` (`reads_message`,
`reads_sixthReading`). -/
structure BinaryHypotheses (M : StageModel) (key : Key) (A : Adversary) (P : StageParts key)
    (message : blake3.Log → Transcript → Blake3Comp (List F128))
    (reading : blake3.Log → Transcript → Blake3Comp Reading)
    (extra : List (blake3.Log → Prop)) : Prop where
  /-- The reading of the message is right where a block of the stage is first touched, in the
  log of the game that asks for the binding points first, or one of the events happened. -/
  reads : ∀ (O : blake3.Tables) (s : Stages),
    s.Checked O key M A (A.runTables O).1 (A.runTables O).2 →
      Reads (M.ordered key A) O message
          (start s.reduction.exchange.context s.proof P.setup.grid key.frame
            key.relation.compactWork).transcript (M.message key A O)
        ∨ ∃ B ∈ pairEvents ++ extra, B (M.log key A O)
  /-- The reading is right before the first query of a block after the weights of the bound
  bits: it gives the committed message, the claim of the BitZ reduction and those weights. Or
  one of the events happened. -/
  readsBatch : ∀ (O : blake3.Tables) (s : Stages),
    s.Checked O key M A (A.runTables O).1 (A.runTables O).2 → ∀ steps : Steps,
      Ran O P.setup s.reduction.claim
          (start s.reduction.exchange.context s.proof P.setup.grid key.frame
            key.relation.compactWork)
          s.switched steps →
        ∀ b, steps.binary = some b →
          Reads (M.ordered key A) O reading b.weighed.transcript
              ⟨M.message key A O, s.reduction.claim, b.weights⟩
            ∨ ∃ B ∈ pairEvents ++ extra, B (M.log key A O)

/-- The ways of the binary circuit's classes, for a circuit, around those of the weights of the
bound bits: the point that batches the gates, if it has a coordinate, the rounds over the
products, the sacrifice, the join, the block of four, the weights, and the scalar of the
batch. -/
noncomputable def binaryWays (setup : Setup) (c : Circuit)
    (message : blake3.Log → Transcript → Blake3Comp (List F128))
    (reading : blake3.Log → Transcript → Blake3Comp Reading) (weights : List Way) : List Way :=
  (if arity c.gates = 0 then []
    else [(gatesBlocks setup c).workWay message (arity c.gates) (arity c.gates)])
    ++ ((List.range (arity c.products)).map fun j => (productBlocks setup c j).workWay message 1 2)
    ++ [(tauBlocks setup c).workWay message 1 1, (joinBlocks setup c).workWay message 1 2,
      (fourBlocks setup c).workWay message 4 1]
    ++ weights ++ [(betaBlocks setup c).plainWay reading 1 1]

/-- **A class of the binary circuit is one of the weights' or charges the queries of the sixth
stage** its term, and any other query nothing, for readings that make no query of a block and a
proof of work of at most 64 bits for the point that batches the gates. -/
theorem binaryWays_stage {setup : Setup} {c : Circuit} (hwork : arity (3 * arity c.gates) ≤ 64)
    {message : blake3.Log → Transcript → Blake3Comp (List F128)}
    {reading : blake3.Log → Transcript → Blake3Comp Reading} (hmessage : Apart message)
    (hreading : Apart reading) {weights : List Way} {w : Way}
    (hw : w ∈ binaryWays setup c message reading weights) :
    w ∈ weights ∨ w.OfStage .ringSwitch := by
  simp only [binaryWays, List.mem_append] at hw
  rcases hw with (((hw | hw) | hw) | hw) | hw
  · split at hw
    · cases hw
    · rw [List.mem_singleton.mp hw]
      exact Or.inr (Blocks.workWay_stage (fixed_gatesBlocks setup c) (dense_gatesBlocks setup c)
        hwork hmessage (Blocks.stage_ofWork _ _ _))
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    exact Or.inr (Blocks.workWay_stage (fixed_productBlocks setup c j)
      (dense_productBlocks setup c j) (by decide) hmessage (Blocks.stage_ofWork _ _ _))
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Blocks.workWay_stage (fixed_tauBlocks setup c) (dense_tauBlocks setup c)
        (by decide) hmessage (Blocks.stage_ofWork _ _ _))
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Blocks.workWay_stage (fixed_joinBlocks setup c) (dense_joinBlocks setup c)
          (by decide) hmessage (Blocks.stage_ofWork _ _ _))
      · rw [List.mem_singleton.mp hw]
        exact Or.inr (Blocks.workWay_stage (fixed_fourBlocks setup c) (dense_fourBlocks setup c)
          (by decide) hmessage (Blocks.stage_ofWork _ _ _))
  · exact Or.inl hw
  · rw [List.mem_singleton.mp hw]
    exact Or.inr (Blocks.plainWay_stage (fixed_betaBlocks setup c) (dense_betaBlocks setup c)
      hreading (Blocks.stage_ofPlain _ _))

/-- **The ties of the binary circuit's classes**, from the tie of the weights of the bound bits:
a class for each term of `BinaryCounts.classes`, the chance of each, and that a challenge of the
sumcheck over the products or the scalar of the batch in its set makes the log bad in one of
them, or is one of the events. It takes two readings that make no query of a block,
`BinaryHypotheses`, the chance of each event beyond the eight, and the ties of the weights of
the bound bits (`weightsTies`). -/
noncomputable def binaryTies (P : StageParts key)
    (message : blake3.Log → Transcript → Blake3Comp (List F128))
    (reading : blake3.Log → Transcript → Blake3Comp Reading) (hmessage : Apart message)
    (hreading : Apart reading) (extra : List (blake3.Log → Prop))
    (hextra : ∀ B ∈ extra, ∀ {q : Blake3Oracle → ℕ}, (M.ordered key A).QueryBound q →
      ((M.ordered key A).runRandom []).toOuterMeasure {y | B y.2}
        ≤ bound (pairError (∑ i, q i)))
    (h : BinaryHypotheses M key A P message reading extra)
    (weights : StageWays M key A (weightsClasses P) (weightsWrongOf M key A P)) :
    StageWays M key A ((P.counts.binary.map BinaryCounts.classes).getD [])
      (binaryWrongOf M key A P) where
  ways := (P.setup.circuit.map fun c =>
    binaryWays P.setup c message reading weights.ways).getD []
  terms_eq := by
    have hterms := weights.terms_eq
    unfold StageParts.counts
    cases hc : P.setup.circuit with
    | none => rfl
    | some c =>
      have hclasses : weightsClasses P
          = [(⟨if c.placement.isSome then 1 else 0, Term.bytes16 1⟩ : Class)] := by
        unfold weightsClasses
        rw [hc]
        rfl
      have hweights := hterms.trans (congrArg Class.terms hclasses)
      have hrounds : ((List.range (arity c.products)).map fun j =>
          (productBlocks P.setup c j).workWay message 1 2).map Way.term
          = List.replicate (arity c.products) (Term.block 1 2) :=
        List.eq_replicate_iff.mpr ⟨by simp, fun t ht => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
          obtain ⟨j, -, rfl⟩ := List.mem_map.mp hw
          rfl⟩
      simp only [Option.map_some, Option.getD_some, binaryWays, List.map_append, hrounds,
        hweights]
      by_cases hzero : arity c.gates = 0
      · simp [hzero, Class.terms, BinaryCounts.classes]
        exact ⟨rfl, rfl, rfl, rfl⟩
      · simp [hzero, Class.terms, BinaryCounts.classes]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  le := by
    intro w hw q hq
    cases hc : P.setup.circuit with
    | none =>
      rw [hc] at hw
      cases hw
    | some c =>
      rw [hc] at hw
      rcases binaryWays_stage (work_of_ringSwitchSetup? P.setup_eq hc) hmessage hreading hw
        with hw | hstage
      · exact weights.le w hw hq
      · exact hstage.le hq
  extra := weights.extra ++ extra
  extra_le := fun B hB {_} hq =>
    (List.mem_append.mp hB).elim (fun hB => weights.extra_le B hB hq) fun hB => hextra B hB hq
  bad := by
    rintro O s hrun ⟨steps, hran, b, hb, hhit⟩
    have hasks := asks_of_ran P.setup_eq hrun.switched hran
    have hc := (hran.binaryRan hb).circuit
    have hQ : ∀ x ∈ (key.ringSwitch s.reduction s.proof).queries O,
        x ∈ (M.ordered key A).queries O := by
      intro x hx
      refine M.mem_ordered key A O (M.mem_game key A O ?_)
      rw [hrun.queries_verify]
      exact List.mem_append_left _ (List.mem_append_right _ hx)
    have hcontext : (start s.reduction.exchange.context s.proof P.setup.grid key.frame
        key.relation.compactWork).transcript.context = .ringSwitch := rfl
    have hpairs : ∀ B ∈ pairEvents, B ∈ pairEvents ++ (weights.extra ++ extra) :=
      fun B hB => List.mem_append_left _ hB
    have hmore : ∀ B ∈ pairEvents ++ extra, B ∈ pairEvents ++ (weights.extra ++ extra) :=
      fun B hB => (List.mem_append.mp hB).elim (fun hB => List.mem_append_left _ hB)
        fun hB => List.mem_append_right _ (List.mem_append_right _ hB)
    have hless : ∀ B ∈ pairEvents ++ weights.extra, B ∈ pairEvents ++ (weights.extra ++ extra) :=
      fun B hB => (List.mem_append.mp hB).elim (fun hB => List.mem_append_left _ hB)
        fun hB => List.mem_append_right _ (List.mem_append_left _ hB)
    have hways : ∀ w ∈ binaryWays P.setup b.circuit message reading weights.ways,
        w ∈ (P.setup.circuit.map fun c =>
          binaryWays P.setup c message reading weights.ways).getD [] := by
      intro w hw
      rw [hc]
      exact hw
    rcases hhit with hgates | hbatch
    · rcases h.reads O s hrun with hreads | ⟨B, hB, hevent⟩
      · rcases bad_of_gatesHit hasks hQ (valid_start_of_run hrun _ _ _ _) hcontext message
            hreads hb hgates
          with ⟨hzero, hbad⟩ | ⟨j, hj, hbad⟩ | hbad | hbad | hbad | hbind | hguess | hcollision
        · refine Or.inl ⟨_, hways _ ?_, hbad⟩
          simp [binaryWays, hzero]
        · refine Or.inl ⟨_, hways _ ?_, hbad⟩
          simp only [binaryWays, List.mem_append]
          exact Or.inl (Or.inl (Or.inl (Or.inr
            (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))))
        · refine Or.inl ⟨_, hways _ ?_, hbad⟩
          simp [binaryWays]
        · refine Or.inl ⟨_, hways _ ?_, hbad⟩
          simp [binaryWays]
        · refine Or.inl ⟨_, hways _ ?_, hbad⟩
          simp [binaryWays]
        · refine Breaks.mono (weights.bad O s hrun ⟨steps, hran, b, hb, hbind⟩)
            (fun w hw => hways w ?_) hless
          simp only [binaryWays, List.mem_append]
          exact Or.inl (Or.inr hw)
        · exact Or.inr ⟨WorkGuess, hpairs _ (List.mem_cons_of_mem _ List.mem_cons_self), hguess⟩
        · exact Or.inr ⟨_, hpairs _ List.mem_cons_self, hcollision⟩
      · exact Or.inr ⟨B, hmore B hB, hevent⟩
    · rcases h.readsBatch O s hrun steps hran b hb with hreads | ⟨B, hB, hevent⟩
      · refine Or.inl ⟨_, hways _ ?_,
          bad_of_batchHit hasks hQ (valid_start_of_run hrun _ _ _ _) hcontext reading hb hreads
            hbatch⟩
        simp [binaryWays]
      · exact Or.inr ⟨B, hmore B hB, hevent⟩

/-- The ways of the binary circuit's ties charge the queries of the sixth stage, if those of
the weights of the bound bits do. -/
theorem binaryTies_stage (P : StageParts key)
    (message : blake3.Log → Transcript → Blake3Comp (List F128))
    (reading : blake3.Log → Transcript → Blake3Comp Reading) (hmessage : Apart message)
    (hreading : Apart reading) (extra : List (blake3.Log → Prop))
    (hextra : ∀ B ∈ extra, ∀ {q : Blake3Oracle → ℕ}, (M.ordered key A).QueryBound q →
      ((M.ordered key A).runRandom []).toOuterMeasure {y | B y.2}
        ≤ bound (pairError (∑ i, q i)))
    (h : BinaryHypotheses M key A P message reading extra)
    (weights : StageWays M key A (weightsClasses P) (weightsWrongOf M key A P))
    (hweights : weights.OfStage .ringSwitch) :
    (binaryTies P message reading hmessage hreading extra hextra h weights).OfStage
      .ringSwitch := by
  intro w hw
  have hw' : w ∈ (P.setup.circuit.map fun c =>
      binaryWays P.setup c message reading weights.ways).getD [] := hw
  cases hc : P.setup.circuit with
  | none =>
    rw [hc] at hw'
    cases hw'
  | some c =>
    rw [hc] at hw'
    exact (binaryWays_stage (work_of_ringSwitchSetup? P.setup_eq hc) hmessage hreading hw').elim
      (hweights w) id

/-! ## The reading of the stage -/

/-- **The reading of the sixth stage**, for the log before a query and a state of the ring
switch's transcript: the message that the log gives the state's commitment, the claim of the
BitZ reduction, which the reading asks the oracles for from the start that the state holds
(`claimAsk`), and the weights of the bound bits, which it asks the keyed oracle for with the
seed that the state holds (`weightsAsk`). -/
def sixthReading (M : StageModel) (key : Key) (P : StageParts key) (before : blake3.Log)
    (t : Transcript) : Blake3Comp Reading :=
  claimAsk key P before t >>= fun claim =>
    weightsAsk key.relation.compactWork P.setup.circuit t >>= fun weights =>
      Pure.pure ⟨M.read key before t, claim, weights⟩

/-- The reading of the sixth stage asks for no sample of a block of its state. -/
theorem apart_sixthReading (key : Key) (P : StageParts key) : Apart (sixthReading M key P) := by
  intro count before t x hreach
  rcases reaches_bind hreach with h | ⟨claim, h⟩
  · exact apart_claimAsk key P count before t x h
  · rcases reaches_bind h with h | ⟨weights, h⟩
    · exact apart_weightsAsk key.relation.compactWork P.setup.circuit count before t x h
    · exact absurd h (not_reaches_pure _ _)

/-- The first part of an accepted stage keeps the transcript. -/
theorem kept_batched {setup : Setup} {arithmetic : Bitz.SumClaim} {first : Bitz.Exchange}
    {output : Output} {steps : Steps} (hran : Ran O setup arithmetic first output steps) :
    Kept first steps.batched :=
  keeps_firstLead setup arithmetic O first _ steps.batched (firstLead_of_reduces hran.reduces)

/-- The sumcheck over the products and the weights of the bound bits keep the transcript. -/
theorem kept_weighed {setup : Setup} {arithmetic : Bitz.SumClaim} {first : Bitz.Exchange}
    {output : Output} {steps : Steps} (hran : Ran O setup arithmetic first output steps)
    {b : BinarySteps} (hb : steps.binary = some b) : Kept first b.weighed :=
  (keeps_binaryExchange _ _ O first _ _ (hran.binaryRan hb).sumcheck).trans
    (keeps_bindingStep _ O _ _ _ (hran.binaryRan hb).bindings)

/-- **The reading of the stage is right where a block is first touched**, from a state after
the weights of the bound bits of an accepted stage, or one of the events happened. The message
is read from the commitment that the state holds. The claim is asked for from the start of the
fifth stage that it holds, and the weights with the seed that it holds. The events are the
eight of two queries, and a context that was used before it was sampled. -/
theorem reads_sixthReading (P : StageParts key) (hdomain : key.header.domain.length < 2 ^ 64)
    {s : Stages} (hrun : s.Checked O key M A (A.runTables O).1 (A.runTables O).2) {steps : Steps}
    (hran : Ran O P.setup s.reduction.claim
      (start s.reduction.exchange.context s.proof P.setup.grid key.frame
        key.relation.compactWork) s.switched steps)
    {from' : Transcript} (hcontext : from'.context = .ringSwitch)
    (hprefix : (start s.reduction.exchange.context s.proof P.setup.grid key.frame
      key.relation.compactWork).transcript.history <+: from'.history)
    (hweighed : ∀ b, steps.binary = some b →
      b.weighed.transcript.history <+: from'.history) :
    Reads (M.ordered key A) O (sixthReading M key P) from'
        ⟨M.message key A O, s.reduction.claim, weightsOf steps.binary⟩
      ∨ ∃ B ∈ pairEvents ++ [BitzTie.ContextGuess], B (M.log key A O) := by
  by_cases hevent : ∃ B ∈ pairEvents ++ [BitzTie.ContextGuess], B (M.log key A O)
  · exact Or.inr hevent
  have hm := (reads_message (A := A) hrun.stable s.reduction.exchange.context
    P.setup.grid key.frame key.relation.compactWork hcontext hprefix).resolve_right
      fun ⟨B, hB, h⟩ => hevent ⟨B, List.mem_append_left _ hB, h⟩
  have hc := (reads_claim P hdomain hrun hcontext hprefix).resolve_right hevent
  have hQ : ∀ x ∈ (key.ringSwitch s.reduction s.proof).queries O,
      x ∈ (M.ordered key A).queries O := by
    intro x hx
    refine M.mem_ordered key A O (M.mem_game key A O ?_)
    rw [hrun.queries_verify]
    exact List.mem_append_left _ (List.mem_append_right _ hx)
  have hw : ∀ t : Transcript, from'.history <+: t.history →
      Answers (M.ordered key A) O (weightsAsk key.relation.compactWork P.setup.circuit t)
        (weightsOf steps.binary) := fun t ht =>
    answers_weightsAsk (asks_of_ran P.setup_eq hrun.switched hran) hQ
      fun b hb => (hweighed b hb).trans ht
  refine Or.inl ⟨fun t nonce count ht hcx hp after x before hlog htouch => ?_,
    fun u count hu hcx hp after x before hlog hx => ?_⟩
  · have hmessage : M.read key before (afterWork t nonce) = M.message key A O :=
      (hm.work t nonce count ht hcx hp after x before hlog htouch).1
    have hafter : from'.history <+: (afterWork t nonce).history :=
      hp.trans (List.prefix_append _ _)
    refine Answers.bind (hc.work t nonce count ht hcx hp after x before hlog htouch)
      (Answers.bind (hw _ hafter) (Answers.pure _ _ ?_))
    rw [hmessage]
  · have hmessage : M.read key before u = M.message key A O :=
      (hm.plain u count hu hcx hp after x before hlog hx).1
    refine Answers.bind (hc.plain u count hu hcx hp after x before hlog hx)
      (Answers.bind (hw _ hp) (Answers.pure _ _ ?_))
    rw [hmessage]

/-! ## The ties of the stage -/

/-- The event that the sixth stage adds has the chance of two answers that agree: a context
that was used before it was sampled. -/
theorem contextGuess_le_pair :
    ∀ B ∈ [BitzTie.ContextGuess], ∀ {q : Blake3Oracle → ℕ},
      (M.ordered key A).QueryBound q →
      ((M.ordered key A).runRandom []).toOuterMeasure {y | B y.2}
        ≤ bound (pairError (∑ i, q i)) := by
  intro B hB q hq
  rw [List.mem_singleton.mp hB]
  exact BitzTie.contextGuess_le hq

/-- **The ties of the sixth stage.** The stage's entry of the verifier's theorem, for a key
whose domain is shorter than `2 ^ 64` bytes: a class for each term of the stage's classes, the
chance of each, and that a challenge of the stage in its set, for the committed message of the
run, makes the log of the game that asks for the binding points first bad in a class, or is one
of the events. It is built from the ties of the stage's ten kinds of class, at the reading
`sixthReading`, with no hypothesis about the adversary. It adds one event to the eight: a
context that was used before it was sampled. -/
noncomputable def sixthWays (P : StageParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    StageWays M key A (sixthClasses P.counts) (StageModel.ringSwitchWrongOf M key A P) :=
  ringSwitchTies P
    (binaryTies P (fun before t => Pure.pure (M.read key before t))
      (sixthReading M key P) (Apart.pure _) (apart_sixthReading key P)
      [BitzTie.ContextGuess] contextGuess_le_pair
      ⟨fun _ s hrun =>
          (reads_message (A := A) hrun.stable s.reduction.exchange.context
            P.setup.grid key.frame key.relation.compactWork rfl (List.prefix_refl _)).imp_right
              fun ⟨B, hB, h⟩ => ⟨B, List.mem_append_left _ hB, h⟩,
        fun O s hrun steps hran b hb => by
          have hreads := reads_sixthReading P hdomain hrun hran (kept_weighed hran hb).context
            (kept_weighed hran hb).history fun b' hb' => by
              rw [Option.some.inj (hb.symm.trans hb')]
          rw [hb] at hreads
          exact hreads⟩
      (weightsTies P))
    (switchTies P (sixthReading M key P) (apart_sixthReading key P)
      [BitzTie.ContextGuess] contextGuess_le_pair
      ⟨fun O s hrun steps hran =>
        reads_sixthReading P hdomain hrun hran (kept_batched hran).context
          (kept_batched hran).history fun b hb =>
            (keeps_batchExchange _ _ O _ _ _ (hran.binaryRan hb).scalar).history⟩)
    fun _ hB => List.mem_append_right _ hB

/-- **The ways of the sixth stage charge only the queries of the ring switch's transcript**:
each charges such a query its term, and any other query nothing. -/
theorem sixthWays_stage (P : StageParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    (sixthWays (M := M) (A := A) P hdomain).OfStage .ringSwitch :=
  ringSwitchTies_stage P _ _ _
    (binaryTies_stage P _ _ _ _ _ _ _ _ (weightsWays_stage P))
    (switchTies_stage P _ _ _ _ _)

variable {scales : ℕ}

noncomputable def sixthTies (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    StageTies scales key A (sixthClasses P.counts) (ringSwitchWrongOf scales key A P) :=
  (sixthWays (M := .original scales) (A := A) P.toStageParts hdomain).original P

theorem sixthTies_stage (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64) :
    (sixthTies (scales := scales) (A := A) P hdomain).OfStage .ringSwitch :=
  sixthWays_stage (M := .original scales) (A := A) P.toStageParts hdomain

end PQZcash.Hinoki.Composition.RingSwitchTie
