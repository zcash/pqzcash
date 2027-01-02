module

public import PQZcash.Hinoki.ZK.ClaimLocal
public import PQZcash.Hinoki.ZK.CompactS
public import PQZcash.Hinoki.ZK.GoodS
public import PQZcash.Hinoki.ZK.Sampling

@[expose] public section

/-!
# The Recovery step list with the compact opening of the placement S

This file joins two layers that exist separately. `ClaimLocal` simulates the Recovery step list
up to trace packing, from hypotheses on single steps. `CompactS` simulates a compact opening of
the placement S after any simulated prefix. Here the prefix is the Recovery step list, and the
committed vector of the step list is the data of the placement.

## Objects

* `Schedule.publicGame R sch` is the prefix game of a schedule with no prover: its witness type
  is `Empty`. Every simulator of this file is built from it, so none takes a prover model.
* `DataIdx p words` indexes the committed vector `Recovery.Data`: the witness words, the mask
  words, the trace seeds, the blind and its square. `flatIdx` numbers it in that order, and
  `recoveryLayout` puts word `i` at the physical word `32768 - dataWords + i` of `recoveryS`.
* `attemptLaw` is one attempt of the prover: the step list, then the pin solve, the late check
  `good` and the later rows. `publishedLaw` retries up to `c` times and publishes the first
  passing attempt. `attemptSimulator` and `retrySimulator` are their simulators.

## Results

The hiding endpoints for these laws are in `PruneCompact.lean`. All use one prefix simulator,
that of `publicGame`. This file proves what they need of the step list:
`simulated_of_stepFacts`, `query_blindSq_of_simReachable` and, for the sampled Pallas pads,
`sampledProverLaw_recovery_close`.

## Named assumptions

* `H : StepFacts …`: the facts about single steps of the clear prover. They are not proved for a
  model of Hinoki's prover. Rows 1 to 17 of the schedule enter them only through the public data
  `Compiled.root`, `leafConst` and `weightAt`.
* `hall`: every header value is the header of possible header coins. `PrefixGame.Simulated`
  speaks of every header and `Schedule.Honest` of the possible ones.
* `F : CompactS.Frame …` and `ν'`: how the coins of the opening are read from the header and
  the opening coins `OC`, and the law of `OC`. The binding points are a function of the header.
* `hgood`: on every completed simulated prefix and all possible opening coins, the Boolean check
  `good` implies `Prune.GoodSPruned` for the coins of the frame and the extended query weights.
* `hwords` (Recovery instance): the committed vector has at most `30720` words, so that it
  starts at or after the physical word `2048`.

The unit hypothesis of `CompactS` is proved: `replay_query_blindSq`. The pivots `piv` and the cap
`c` are free parameters.

## What is not covered

* **The hash layer.** The header is a value drawn from public coins, the trees are not
  modelled, and the game is interactive. There is no random oracle and no Fiat–Shamir step.
* **How often an attempt fails.** No theorem of this file or of `PruneCompact.lean` bounds the
  probability that `good` fails or that the pin solve returns `none`. For the public check
  `Prune.goodCheckPruned` that is in `PruneComplete.lean` and `RecoveryComplete.lean`.
* **A failed attempt of an interleaved prover.** The prover of `attemptLaw` may have shown any
  public function `part` of the later rows when `good` fails. Only the first passing attempt is
  published, and nothing is said about a view that contains a failed attempt of that prover.
  `PruneCompact.lean` covers the whole view for the coins-first order, in which a failed attempt
  shows no later row. See `CompactS`, `§ Which order of messages the theorems model`.
* **Rows 1 to 17.** Their affine forms are not replayed (`Replay.lean`).
* **The Rust.** That the prover of zakura-core is `attemptLaw` for some `ProverModel` is not
  proved, and the placement S is not the pad placement of the pinned revision, which mixes the
  pads from a seed (`pcs/beep/compact_mask.rs:63-77`). That the committed vector is laid out in
  the order of `flatIdx` (`pcs/mod.rs:198-200`, `:254-278`) at the end of the physical words
  (`compact_mask.rs:79-93`) is a reading of the Rust, and so is the flat index
  `j + 16 j' + 128 B` of `RecoveryS.recoveryPos`.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle

/-! ## The log of a completed simulated schedule -/

namespace Schedule

section SimLog

variable {Φ Γ : Type} {𝔖 : Sorts Φ Γ}

/-- A completed simulated step appended one record to the log. -/
theorem Kind.sim_done {Ev X Ctx Why : Type} {k : Kind Φ Γ} {rec : k.Record 𝔖 → Ev}
    {stop : k.Stopped 𝔖 Why → X} {rule : k.Rule 𝔖 (Log Ev Ctx) Why} {q q' : Log Ev Ctx}
    {c : k.SimCoin 𝔖} (h : k.sim rec stop rule q c = .done q') : ∃ e, q' = q.push [rec e] := by
  cases k with
  | coins _ =>
    simp only [Kind.sim] at h
    cases hr : rule q c with
    | some e => rw [hr] at h; cases h
    | none => rw [hr] at h; exact ⟨c, (Result.done.inj h).symm⟩
  | free _ _ => exact ⟨(), (Result.done.inj h).symm⟩
  | mask _ _ _ =>
    have h' := Result.mapAbort_eq_done.mp h
    simp only [Mask.simStage, Mask.advance, Mask.simulate] at h'
    cases hr : rule q c.1 c.2 with
    | some e => simp [hr, verdict] at h'
    | none =>
      simp only [hr, verdict] at h'
      exact ⟨(c.1, c.2), (Result.done.inj h').symm⟩
  | xor _ _ _ =>
    have h' := Result.mapAbort_eq_done.mp h
    simp only [Xor.simStage, Xor.advance] at h'
    cases hr : rule q c.1 c.2 with
    | some e => simp [hr, verdict] at h'
    | none =>
      simp only [hr, verdict] at h'
      exact ⟨(c.1, c.2), (Result.done.inj h').symm⟩
  | triple _ _ =>
    have h' := Result.mapAbort_eq_done.mp h
    simp only [Triple.simStage, Triple.advance] at h'
    split at h'
    · exact ⟨_, (Result.done.inj h').symm⟩
    · cases h'
  | trace _ _ _ =>
    have h' := Result.mapAbort_eq_done.mp h
    simp only [Trace.simStage, Trace.advance] at h'
    split at h'
    · exact ⟨_, (Result.done.inj h').symm⟩
    · cases h'

variable {L : Type} {kind : L → Kind Φ Γ} {Stmt HC Hd Pins Why Data : Type} [AddCommGroup Data]
  [Module 𝔖.B Data]

/-- **The log of a completed simulated schedule.** The simulator appended one record for each
label of the list, in order. So the shape of a simulated log is that of a real one, and a public
function of the log can be evaluated on it without a witness. -/
theorem simulate_done (R : Replay 𝔖 kind Stmt HC Hd Pins Why Data) :
    ∀ (sch : List L) {q q' : Pub 𝔖 kind Stmt Hd Pins} {c : SimTape 𝔖 kind sch},
      simulate R sch q c = .done q' →
        ∃ es : List (Ev 𝔖 kind), q' = q.push es ∧ es.map Sigma.fst = sch
  | [], q, q', _, h => by
    obtain rfl := Result.done.inj h
    exact ⟨[], by simp [Log.push], rfl⟩
  | l :: r, q, q', c, h => by
    have h' : (simStep R l q c.1).bind (fun q₁ => simulate R r q₁ c.2) = .done q' := h
    cases h₁ : simStep R l q c.1 with
    | abort e => rw [h₁] at h'; cases h'
    | done q₁ =>
      rw [h₁, Result.bind_done] at h'
      obtain ⟨e, rfl⟩ := Kind.sim_done h₁
      obtain ⟨es, rfl, hes⟩ := simulate_done R r h'
      exact ⟨⟨l, e⟩ :: es, by simp [Log.push], by simp [hes]⟩

/-- The public side of the prefix game of a schedule: the game with no prover. Its witness type is
`Empty`, so its real prefix and its data are never evaluated. The header, the simulated prefix, the
query and the target are those of `game M R sch` for every prover model `M`. A simulator built from
`publicGame` takes the `Replay` and the list of labels, and no witness, prover model or data. -/
def publicGame (R : Replay 𝔖 kind Stmt HC Hd Pins Why Data) (sch : List L) :
    PrefixGame 𝔖.B Stmt Empty HC Hd Pins (ProverTape 𝔖 kind sch) (VerifierTape 𝔖 kind sch)
      (SimTape 𝔖 kind sch) (Halt 𝔖 kind Stmt Hd Pins Why) (Pub 𝔖 kind Stmt Hd Pins) Data where
  header := R.header
  real _ w := w.elim
  sim x hd pins := simulate R sch (start 𝔖 kind x hd pins)
  data _ w := w.elim
  query := R.query
  target := R.target

end SimLog

end Schedule

/-! ## Changing the prover's tape in the compact game -/

namespace Interactive

open scoped ENNReal

universe uPub uRest

variable {B Stmt Wit HC Hd Pins TP TV CS Ab : Type*} {Pub : Type uPub} {Data Pads Words : Type*}
  {Rest : Pub → Type uRest} {Out : Pub → Type*} [CommRing B]
  [AddCommGroup Data] [Module B Data] [AddCommGroup Pads] [Module B Pads]
  [AddCommGroup Words] [Module B Words] [AddCommGroup Pins] [Module B Pins]
  [∀ pub, AddCommGroup (Rest pub)] [∀ pub, Module B (Rest pub)] [Fintype Pads]

/-- **Changing the prover's tape moves one attempt by as much.** If the law `μ` is within `ε` of
`τ.prover`, the view of the prover with a pin check on `μ` is within `ε` of its view on `τ`. The
header coins, the compact pads and the verifier's coins keep their laws. -/
theorem realCheckedLaw_error_bound (G : PrefixGame B Stmt Wit HC Hd Pins TP TV CS Ab Pub Data)
    (O : OpeningLayout B Hd Pub Data Pads Words Pins Rest) (τ : Tapes HC TP TV CS)
    (disc : Disclose Hd Pins Rest Out) {μ : PMF TP} {ε : ℝ≥0∞} (h : EventClose μ τ.prover ε)
    (x : Stmt) (w : Wit) :
    EventClose (realCheckedLaw G O ⟨τ.header, μ, τ.verifier, τ.sim⟩ disc x w)
      (realCheckedLaw G O τ disc x w) ε := by
  have h' := (Retry.eventClose_prodLaw (EventClose.refl τ.header)
    (Retry.eventClose_prodLaw h
      (Retry.eventClose_prodLaw (EventClose.refl (uniform Pads))
        (EventClose.refl τ.verifier)))).map (realRunChecked G O disc x w)
  rw [zero_add, zero_add, add_zero] at h'
  exact h'

end Interactive

/-! ## The committed vector of Recovery as data of a placement -/

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS

/-- The index of the committed vector `Data p words`: a witness word, a mask word, a trace seed,
or one of the blind and its square. `Data p words` is `DataIdx p words → F128`. -/
abbrev DataIdx (p : Profile) (words : ℕ) : Type :=
  Fin words ⊕ Fin p.maskWords ⊕ Fin p.lanes ⊕ Fin 2

/-- The square of the blind, the last committed word. The packed claim weighs it by `1`
(`Claim.packedWeights_last`), so it is the unit index of the opening. -/
def blindSq (p : Profile) (words : ℕ) : DataIdx p words := .inr (.inr (.inr 1))

/-- The number of committed words: `BinaryMasks::committed_words` (`pcs/mod.rs:198-200`) with
`words` for `witness_words`. -/
def dataWords (p : Profile) (words : ℕ) : ℕ := words + (p.maskWords + (p.lanes + 2))

/-- The place of each committed word in the vector that the prover commits to: the witness
words, the mask words, the trace seeds, the blind, its square (`pcs/mod.rs:234-243`,
`:254-270`). -/
def flatIdx (p : Profile) (words : ℕ) : DataIdx p words ≃ Fin (dataWords p words) :=
  (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

/-- The first physical word of the data at the Recovery geometry: the data are the last
`dataWords` of the `32768` words (`compact_mask.rs:79-86`). -/
def dataStart (p : Profile) (words : ℕ) : ℕ := 32768 - dataWords p words

/-- The data word of a committed word at the Recovery geometry: its flat index, as an index of
`recoveryData (dataStart p words)`. -/
def physIdx (p : Profile) (words : ℕ) (h : dataWords p words ≤ 30720) (d : DataIdx p words) :
    Fin (32768 - dataStart p words) :=
  (flatIdx p words d).cast (by unfold dataStart; omega)

/-- Distinct committed words sit at distinct physical words, since the flat index is a bijection.
This is what `recoveryLayout` needs to pull the data layout back along `physIdx`. -/
theorem physIdx_injective (p : Profile) (words : ℕ) (h : dataWords p words ≤ 30720) :
    Function.Injective (physIdx p words h) :=
  fun _ _ e => (flatIdx p words).injective (Fin.cast_injective _ e)

/-- **The committed vector of Recovery as data of the placement `recoveryS`.** If there are at most
`30720` committed words, they are the last words of the `32768` physical words and none is below
word `2048`. So each sits in a lane-pad or a block-pad block. The committed word with flat index `i`
is at the physical word `dataStart p words + i`. -/
def recoveryLayout (p : Profile) (words : ℕ) (h : dataWords p words ≤ 30720) :
    LayoutS.DataLayout recoveryS (DataIdx p words) :=
  (recoveryData (dataStart p words) (by unfold dataStart; omega) (by unfold dataStart; omega)).comap
    (physIdx p words h) (physIdx_injective p words h)

/-- The Recovery profile has `867` committed words besides the witness words: `737` mask words,
`128` trace seeds, the blind and its square. -/
theorem recovery_dataWords (groups : List ℕ) (slackBits words : ℕ) :
    dataWords (Profile.recovery groups slackBits) words = words + 867 := by
  have h0 : (Profile.recovery [] 0).maskWords = 737 := by decide +kernel
  have h : (Profile.recovery groups slackBits).maskWords = (Profile.recovery [] 0).maskWords :=
    rfl
  rw [dataWords, h, h0]
  rfl

/-! ## The unit index and the simulated prefix -/

section Prefix

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt Wit HC Hd Pins Why : Type} {p : Profile} {P : Compiled p Fp Fq2 Stmt Hd Pins}

/-- **The weight of the square of the blind is one on every completed simulated prefix.** The
query of `replay` sends the vector that is `T` at `blindSq` and zero elsewhere to `T`. No witness
enters: a completed simulated log ends with a record of trace packing (`simulate_done`), which is
all the query reads. -/
theorem replay_query_blindSq {header : Stmt → HC → Hd}
    {q q' : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins}
    {c : SimTape (sorts Fp Fq2) (kind p) (schedule p)}
    (h : simulate (replay (Why := Why) P header) (schedule p) q c = .done q') (T : F128) :
    (replay (Why := Why) P header).query q' (Pi.single (blindSq p P.witnessWords) T) = T := by
  obtain ⟨pre, hpre⟩ := schedule_eq_append_trace p
  obtain ⟨es, rfl, hes⟩ := simulate_done _ _ h
  rw [hpre] at hes
  obtain ⟨a, b, rfl, -, hb⟩ := List.map_eq_append_iff.mp hes
  obtain ⟨e, rfl⟩ : ∃ e : (kind p .trace).Record (sorts Fp Fq2), b = [⟨.trace, e⟩] := by
    match b, hb with
    | [⟨l, e⟩], hb =>
      obtain rfl : l = Label.trace := by simpa using hb
      exact ⟨e, rfl⟩
  have hq : q.push (a ++ [⟨.trace, e⟩]) = (q.push a).push [⟨.trace, e⟩] := by simp [Log.push]
  rw [hq]
  simp only [replay, final_push]
  change ∑ j, packedWeights P _ _ j * (Pi.single (blindSq p P.witnessWords) T : _ → F128) j = T
  rw [Finset.sum_eq_single (blindSq p P.witnessWords)]
  · rw [blindSq, packedWeights_last, Pi.single_eq_same, one_mul]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- The unit hypothesis of `CompactS`, for the public side of the Recovery step list and any
laws of the tapes. -/
theorem query_blindSq_of_simReachable {header : Stmt → HC → Hd}
    {τ : Tapes HC (ProverTape (sorts Fp Fq2) (kind p) (schedule p))
      (VerifierTape (sorts Fp Fq2) (kind p) (schedule p))
      (SimTape (sorts Fp Fq2) (kind p) (schedule p))}
    {x : Stmt} {hd : Hd} {h : Pins} {pub : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins}
    (hr : (publicGame (replay (Why := Why) P header) (schedule p)).SimReachable τ x hd h pub) :
    (replay (Why := Why) P header).query pub (Pi.single (blindSq p P.witnessWords) 1) = 1 := by
  obtain ⟨-, c, -, hc⟩ := hr
  exact replay_query_blindSq hc 1

end Prefix

/-! ## The game, its attempts and its simulators -/

section Game

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Why : Type} {OC : Type*} {p : Profile} {words : ℕ}
  {G : Geometry} {S : Placement G}

/-- The final public state of an attempt: the header, the log of the step list, and the coins of
the opening. -/
abbrev FinalPub (p : Profile) (Fp Fq2 : Type) [Field Fp] [DecidableEq Fp] [Field Fq2]
    [DecidableEq Fq2] (Stmt Hd : Type) (G : Geometry) (OC : Type*) :=
  Hd × Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128) × OC

/-- The view of an attempt: the header, then nothing if the pin solve failed, and otherwise the
pins and either a public abort of the step list or the final public state with `Out` of it. -/
abbrev AttemptView (p : Profile) (Fp Fq2 : Type) [Field Fp] [DecidableEq Fp] [Field Fq2]
    [DecidableEq Fq2] (Stmt Hd Why : Type) (G : Geometry) {OC : Type*}
    (Out : FinalPub p Fp Fq2 Stmt Hd G OC → Type*) :=
  View Hd (Fin G.pins → F128)
    (Schedule.Halt (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128) Why) Out

/-- The coins of the simulator of one attempt: header coins, pins, the simulator's tape of the
step list with the opening coins, and pads. -/
abbrev AttemptCoins (p : Profile) (Fp Fq2 : Type) [Field Fp] [DecidableEq Fp] [Field Fq2]
    [DecidableEq Fq2] (HC : Type) {G : Geometry} (S : Placement G) (OC : Type*) :=
  HC × (Fin G.pins → F128) × (SimTape (sorts Fp Fq2) (kind p) (schedule p) × OC) ×
    (S.PadIdx → F128)

/-- The opening layout of the Recovery step list on a placement: `CompactS.layout` with the
query of the replay and the unit vector of `blindSq`. It reads public data only. -/
def opening (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd (Fin G.pins → F128) Why (Data p words))
    (D : LayoutS.DataLayout S (DataIdx p words)) (F : Frame F128 G Hd OC)
    (piv : Fin G.pins → S.PadIdx) :
    OpeningLayout F128 Hd (FinalPub p Fp Fq2 Stmt Hd G OC) (DataIdx p words → F128)
      (S.PadIdx → F128) (Disclosures.Words F128 G) (Fin G.pins → F128)
      (fun _ => Fin G.laterCount → F128) :=
  layout D F piv (blindSq p words) R.query

/-- The law of the view of one attempt of the prover, on tapes with the laws `τ` and opening
coins with the law `ν'`. The prover runs the pin solve, publishes the pins, runs the step list
with them, and shows of its later rows what the policy `disc` shows. With `lateCheck good` a
failed check shows no row. With `stagedCheck good part` it has shown `part` of them. -/
noncomputable def attemptLaw {Out : FinalPub p Fp Fq2 Stmt Hd G OC → Type*}
    (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128) (Data p words))
    (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd (Fin G.pins → F128) Why (Data p words))
    (τ : Tapes HC (ProverTape (sorts Fp Fq2) (kind p) (schedule p))
      (VerifierTape (sorts Fp Fq2) (kind p) (schedule p))
      (SimTape (sorts Fp Fq2) (kind p) (schedule p)))
    (D : LayoutS.DataLayout S (DataIdx p words)) (F : Frame F128 G Hd OC)
    (piv : Fin G.pins → S.PadIdx) (ν' : PMF OC)
    (disc : Disclose Hd (Fin G.pins → F128) (fun _ => Fin G.laterCount → F128) Out) :
    Stmt → Wit → PMF (AttemptView p Fp Fq2 Stmt Hd Why G Out) :=
  realCheckedLaw ((game M R (schedule p)).withCoins OC) (opening R D F piv) (τ.withCoins ν') disc

/-- The law of what the retrying prover publishes. Each of up to `c` attempts has the law
`attemptLaw` with `stagedCheck good part`, on fresh coins. An attempt fails when the pin solve or
the check `good` fails. The first passing attempt is published, and nothing else. -/
noncomputable def publishedLaw {Part : FinalPub p Fp Fq2 Stmt Hd G OC → Type*}
    (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128) (Data p words))
    (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd (Fin G.pins → F128) Why (Data p words))
    (τ : Tapes HC (ProverTape (sorts Fp Fq2) (kind p) (schedule p))
      (VerifierTape (sorts Fp Fq2) (kind p) (schedule p))
      (SimTape (sorts Fp Fq2) (kind p) (schedule p)))
    (D : LayoutS.DataLayout S (DataIdx p words)) (F : Frame F128 G Hd OC)
    (piv : Fin G.pins → S.PadIdx) (ν' : PMF OC)
    (good : Hd → (Fin G.pins → F128) → FinalPub p Fp Fq2 Stmt Hd G OC → Bool)
    (part : ∀ (_ : Hd) (_ : Fin G.pins → F128) (pub : FinalPub p Fp Fq2 Stmt Hd G OC),
      (Fin G.laterCount → F128) → Part pub) (c : ℕ) :
    Stmt → Wit → PMF (Option (AttemptView p Fp Fq2 Stmt Hd Why G
      fun _ : FinalPub p Fp Fq2 Stmt Hd G OC => Option (Fin G.laterCount → F128))) :=
  Retry.realLaw (attemptLaw M R τ D F piv ν' (stagedCheck good part))
    (fun v => Retry.splitBy lateFailed (coarsen v)) c Retry.successOnly

/-- The simulator of one attempt, on explicit coins. It is `Interactive.simRun` for the public
side of the step list. Its arguments are the replay, the layout, the frame, the pivots and the
check. It takes no witness, prover model or data. -/
def attemptSimRun
    (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd (Fin G.pins → F128) Why (Data p words))
    (D : LayoutS.DataLayout S (DataIdx p words)) (F : Frame F128 G Hd OC)
    (piv : Fin G.pins → S.PadIdx)
    (good : Hd → (Fin G.pins → F128) → FinalPub p Fp Fq2 Stmt Hd G OC → Bool) :
    Stmt → AttemptCoins p Fp Fq2 HC S OC →
      AttemptView p Fp Fq2 Stmt Hd Why G
        fun _ : FinalPub p Fp Fq2 Stmt Hd G OC => Option (Fin G.laterCount → F128) :=
  simRun ((publicGame R (schedule p)).withCoins OC) (opening R D F piv) (lateCheck good)

/-- The simulator of one attempt with its coins: `attemptSimRun` on header coins from `ν`,
uniform pins, the simulator's tape of the step list, opening coins from `ν'` and uniform pads. -/
noncomputable def attemptSimulator
    (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd (Fin G.pins → F128) Why (Data p words))
    (ν : Laws (sorts Fp Fq2) HC) (D : LayoutS.DataLayout S (DataIdx p words))
    (F : Frame F128 G Hd OC) (piv : Fin G.pins → S.PadIdx) (ν' : PMF OC)
    (good : Hd → (Fin G.pins → F128) → FinalPub p Fp Fq2 Stmt Hd G OC → Bool) :
    Simulator Stmt (AttemptCoins p Fp Fq2 HC S OC)
      (AttemptView p Fp Fq2 Stmt Hd Why G
        fun _ : FinalPub p Fp Fq2 Stmt Hd G OC => Option (Fin G.laterCount → F128)) :=
  Interactive.simulator ((publicGame R (schedule p)).withCoins OC) (opening R D F piv)
    ((tapes ν (schedule p)).withCoins ν') (lateCheck good)

/-- The retrying simulator: up to `c` runs of `attemptSimulator` on independent coins, of which
it publishes the first that passes. -/
noncomputable def retrySimulator
    (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd (Fin G.pins → F128) Why (Data p words))
    (ν : Laws (sorts Fp Fq2) HC) (D : LayoutS.DataLayout S (DataIdx p words))
    (F : Frame F128 G Hd OC) (piv : Fin G.pins → S.PadIdx) (ν' : PMF OC)
    (good : Hd → (Fin G.pins → F128) → FinalPub p Fp Fq2 Stmt Hd G OC → Bool) (c : ℕ) :
    Simulator Stmt (Fin c → AttemptCoins p Fp Fq2 HC S OC)
      (Option (AttemptView p Fp Fq2 Stmt Hd Why G
        fun _ : FinalPub p Fp Fq2 Stmt Hd G OC => Option (Fin G.laterCount → F128))) :=
  Retry.simulator (attemptSimulator R ν D F piv ν' good) (Retry.splitBy lateFailed) c
    Retry.successOnly

end Game

/-! ## The endpoints -/

section Endpoints

open scoped ENNReal

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Why : Type} {OC : Type*} {p : Profile} {G : Geometry}
  {S : Placement G} {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  {T : Tables p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
    (Data p P.witnessWords)}
  {C : Committed p P.witnessWords Fp Fq2 Stmt Wit} {ν : Laws (sorts Fp Fq2) HC}
  {Satisfies : Stmt → Wit → Prop} {header : Stmt → HC → Hd}

/-- **The Recovery step list is a simulated prefix, conditional on `StepFacts`.** With
`H : StepFacts …` and every header possible (`hall`), the game of the step list satisfies
`PrefixGame.Simulated`, the hypothesis of the opening layer. It is `Schedule.simulated` for the
obligations that `StepFacts` give. -/
theorem simulated_of_stepFacts
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd) :
    (game M (replay (Why := Why) P header) (schedule p)).Simulated (tapes ν (schedule p))
      Satisfies :=
  Schedule.simulated H.localFacts.obligations.honest hall

end Endpoints

/-! ## Pallas pads that are reduced bytes -/

section Sampled

open scoped ENNReal

open Sampling CompElliptic.Fields.Pasta

variable {Fq2 : Type} [Field Fq2] [Fintype Fq2] [DecidableEq Fq2] {Stmt Wit HC Hd Why : Type}
  {OC : Type*} {p : Profile}

/-- The tape of the step list with the Pallas pads of the Rust is within
`pallasPadCount p * pallasError` of the uniform tape. -/
theorem sampledProverLaw_recovery_close (p : Profile) :
    EventClose (sampledProverLaw (kind p) (recoverySampler Fq2) (schedule p))
      (proverLaw (sorts PallasBaseField Fq2) (kind p) (schedule p))
      (pallasPadCount p * pallasError) := by
  have h := sampledProverLaw_error_bound (kind := kind p) (σ := recoverySampler Fq2)
    (δ := pallasOnly pallasError) (fun φ => by
      cases φ with
      | pallas => exact pallasPadLaw_error_bound
      | fq2 => exact EventClose.refl _
      | f128 => exact EventClose.refl _) (schedule p)
  rwa [sum_padError_pallasOnly] at h

end Sampled

end Recovery

end PQZcash.Hinoki.ZK
