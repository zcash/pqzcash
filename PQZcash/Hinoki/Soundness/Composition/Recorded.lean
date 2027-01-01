module

public import PQZcash.Hinoki.Step
public import PQZcash.Hinoki.Transcript

@[expose] public section

/-!
# What a transcript records

The set of a challenge depends on what the exchange read and sampled before the challenge. It
is fixed before the challenge only if the state that the challenge is sampled from fixes all of
that. This file has the property of a step that gives it, in a form that passes through the
ways in which the exchanges are built from their steps.

## The property

A `Frame` of a state type says which transcript a state has, and when two states agree: in all
but what a run has not read yet, such as the rest of a stream of bytes.

* `Frame.Grows step`: an accepted run of the step keeps the context of the transcript and
  extends its history.
* `Frame.Same R step step'`: take accepted runs of the two steps, against any oracles, from
  states that agree. If the histories of the two transcripts at the end are `Comparable`, one a
  prefix of the other, then the results are related by `R` and the states at the end agree.
* `Frame.Recorded step` is `Grows` with `Same` of the step and itself, for equal results: what
  the step returns, and all of the state that it leaves but the unread bytes, is fixed by the
  history that it leaves.

The histories are compared as prefixes, and not for equality, so that the property passes
through `>>=`: the history after the first of two steps is a prefix of the history after both,
and two prefixes of comparable lists are comparable (`Comparable.of_prefix`).

## How it is proved of an exchange

* It passes through `pure`, `>>=` and loops over a list: `Frame.Recorded.pure`,
  `Frame.Recorded.bind`, `Frame.Recorded.forIn`, and `Frame.Same.bind`, `Frame.Same.forIn` for
  two steps with related results. A step that never accepts has it (`Frame.Recorded.of_never`).
* A step that adds a fixed number of entries to the history and returns a function of them has
  it (`Frame.Recorded.of_appended`): an absorb of bytes that were read, a sample, a proof of
  work. This is where `h ++ [x]` comparable with `h ++ [y]` gives `x = y`.
* A step that first reads the state, and then runs a step that depends only on what agreeing
  states share, has it (`Frame.Recorded.of_state`, `Frame.Recorded.get_bind`).
* Two steps that differ in a parameter, as two exchanges on two decoded proofs do, are compared
  by `Frame.Same` with a relation that says which parts of the parameters are equal.

## How it is used

`Frame.Same.of_prefixes`: if the histories after two accepted runs are both prefixes of one
list, the results are related and the states agree. So two runs that reach the same state at a
later challenge read and sampled the same before it.

## Valid transcripts

`Frame.KeepsValid step` says that an accepted run of the step from a valid transcript leaves a
valid one. It passes through the same constructions (`Frame.KeepsValid.bind`, `.forIn`,
`.of_appended`, `.of_state`, `.get_bind`), and a transcript whose history is the start of a
valid one's is valid (`valid_of_prefix`). So the states inside an accepted exchange are valid
if the transcript that it leaves is.

## What is not here

No step of an exchange is shown to have the property here. A step that reads the stream
without absorbing what it read does not have it, if its result depends on what it read.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-! ## Lists of which one is a prefix of the other -/

/-- One of two lists is a prefix of the other. -/
def Comparable {α : Type*} (l l' : List α) : Prop := l <+: l' ∨ l' <+: l

/-- Equal lists are comparable. -/
theorem Comparable.of_eq {α : Type*} {l l' : List α} (h : l = l') : Comparable l l' :=
  .inl (h ▸ List.prefix_refl l)

/-- **Prefixes of comparable lists are comparable.** -/
theorem Comparable.of_prefix {α : Type*} {l₁ l₂ l₁' l₂' : List α} (h : l₁ <+: l₂)
    (h' : l₁' <+: l₂') (hc : Comparable l₂ l₂') : Comparable l₁ l₁' := by
  rcases hc with hc | hc
  · exact List.prefix_or_prefix_of_prefix (h.trans hc) h'
  · exact List.prefix_or_prefix_of_prefix h (h'.trans hc)

/-- Two prefixes of one list are comparable. -/
theorem Comparable.of_prefixes {α : Type*} {l l' whole : List α} (h : l <+: whole)
    (h' : l' <+: whole) : Comparable l l' :=
  List.prefix_or_prefix_of_prefix h h'

/-- Comparable lists of the same length are equal. -/
theorem Comparable.eq_of_length_eq {α : Type*} {l l' : List α} (hc : Comparable l l')
    (hlength : l.length = l'.length) : l = l' := by
  rcases hc with hc | hc
  · exact hc.eq_of_length hlength
  · exact (hc.eq_of_length hlength.symm).symm

/-- What follows a common start in comparable lists is comparable. -/
theorem Comparable.of_append {α : Type*} {h l l' : List α}
    (hc : Comparable (h ++ l) (h ++ l')) : Comparable l l' := by
  rcases hc with hc | hc
  · exact .inl ((List.prefix_append_right_inj h).mp hc)
  · exact .inr ((List.prefix_append_right_inj h).mp hc)

/-- **Comparable lists that start with the same entries and then add as many are equal.** -/
theorem Comparable.append_eq {α : Type*} {h l l' : List α}
    (hc : Comparable (h ++ l) (h ++ l')) (hlength : l.length = l'.length) : l = l' :=
  hc.of_append.eq_of_length_eq hlength

/-! ## The frame of a state -/

/-- **The frame of a state type**: the transcript of a state, and when two states agree. Two
states agree when they are the same but for what a run has not read yet. -/
structure Frame (σ : Type) where
  /-- The transcript of a state. -/
  transcript : σ → Transcript
  /-- Two states agree, in all but what is not read yet. -/
  Agree : σ → σ → Prop
  /-- States that agree have the same transcript. -/
  transcript_eq : ∀ {s s' : σ}, Agree s s' → transcript s = transcript s'

namespace Frame

variable {σ α α' β β' γ : Type} (F : Frame σ)

/-- **A step only extends the history**: an accepted run keeps the context of the transcript,
and the history before is a prefix of the history after. -/
def Grows (step : Step σ α) : Prop :=
  ∀ (O : blake3.Tables) (s : σ) (a : α) (last : σ), step.result O s = .ok (a, last) →
    (F.transcript last).context = (F.transcript s).context
      ∧ (F.transcript s).history <+: (F.transcript last).history

/-- **Two steps read and sample the same, by their histories.** For accepted runs of the two
steps, against any oracles, from states that agree: if the histories at the end are
comparable, the results are related by `R` and the states at the end agree. -/
def Same (R : α → α' → Prop) (step : Step σ α) (step' : Step σ α') : Prop :=
  ∀ (O O' : blake3.Tables) (s s' : σ) (a : α) (a' : α') (last last' : σ), F.Agree s s' →
    step.result O s = .ok (a, last) → step'.result O' s' = .ok (a', last') →
    Comparable (F.transcript last).history (F.transcript last').history →
      R a a' ∧ F.Agree last last'

/-- **The history records the step**: the step only extends the history, and two accepted
runs of it from states that agree, whose histories at the end are comparable, return the same
and leave states that agree. -/
structure Recorded (step : Step σ α) : Prop where
  /-- The step only extends the history. -/
  grows : F.Grows step
  /-- Two runs with comparable histories return the same. -/
  same : F.Same Eq step step

variable {F}

/-! ## Steps that only extend the history -/

/-- A step that only returns extends the history by nothing. -/
theorem Grows.pure (a : α) : F.Grows (Pure.pure a : Step σ α) := by
  intro O s b last h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  exact ⟨rfl, List.prefix_refl _⟩

/-- A step that never accepts only extends the history. -/
theorem Grows.of_never {step : Step σ α}
    (h : ∀ (O : blake3.Tables) (s : σ) (a : α) (last : σ), step.result O s ≠ .ok (a, last)) :
    F.Grows step :=
  fun O s a last hrun => absurd hrun (h O s a last)

/-- Two steps in sequence extend the history, if each does. -/
theorem Grows.bind {step : Step σ α} {k : α → Step σ β} (hstep : F.Grows step)
    (hk : ∀ a, F.Grows (k a)) : F.Grows (step >>= k) := by
  intro O s b last h
  obtain ⟨a, mid, hrun, hrest⟩ := Step.of_result_bind h
  obtain ⟨hcontext, hprefix⟩ := hstep O s a mid hrun
  obtain ⟨hcontext', hprefix'⟩ := hk a O mid b last hrest
  exact ⟨hcontext'.trans hcontext, hprefix.trans hprefix'⟩

/-- A loop over a list extends the history, if each turn does. -/
theorem Grows.forIn (l : List γ) {f : γ → β → Step σ (ForInStep β)}
    (hf : ∀ c b, F.Grows (f c b)) (init : β) : F.Grows (forIn l init f) := by
  induction l generalizing init with
  | nil =>
    rw [List.forIn_nil]
    exact Grows.pure init
  | cons c l ih =>
    rw [List.forIn_cons]
    refine Grows.bind (hf c init) fun r => ?_
    cases r with
    | done b => exact Grows.pure b
    | yield b => exact ih b

/-! ## Two steps -/

/-- Two steps that only return are the same, if their results are related. -/
theorem Same.pure {R : α → α' → Prop} {a : α} {a' : α'} (h : R a a') :
    F.Same R (Pure.pure a : Step σ α) (Pure.pure a' : Step σ α') := by
  intro O O' s s' b b' last last' hagree hrun hrun' _
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hrun hrun'
  rw [← hrun.1, ← hrun.2, ← hrun'.1, ← hrun'.2]
  exact ⟨h, hagree⟩

/-- A weaker relation of the results. -/
theorem Same.mono {R R' : α → α' → Prop} {step : Step σ α} {step' : Step σ α'}
    (h : F.Same R step step') (hR : ∀ a a', R a a' → R' a a') : F.Same R' step step' :=
  fun O O' s s' a a' last last' hagree hrun hrun' hc =>
    ⟨hR a a' (h O O' s s' a a' last last' hagree hrun hrun' hc).1,
      (h O O' s s' a a' last last' hagree hrun hrun' hc).2⟩

/-- If one of two steps never accepts, they are the same for any relation. -/
theorem Same.of_never {R : α → α' → Prop} {step : Step σ α} {step' : Step σ α'}
    (h : ∀ (O : blake3.Tables) (s : σ) (a : α) (last : σ), step.result O s ≠ .ok (a, last)) :
    F.Same R step step' :=
  fun O _ s _ a _ last _ _ hrun _ _ => absurd hrun (h O s a last)

/-- **The property passes through `>>=`.** If the first steps are the same up to `R`, the
second steps only extend the history, and the second steps are the same for results of the
first that `R` relates, then the two sequences are the same. -/
theorem Same.bind {R : α → α' → Prop} {S : β → β' → Prop} {step : Step σ α}
    {step' : Step σ α'} {k : α → Step σ β} {k' : α' → Step σ β'} (hstep : F.Same R step step')
    (hgrow : ∀ a, F.Grows (k a)) (hgrow' : ∀ a', F.Grows (k' a'))
    (hk : ∀ a a', R a a' → F.Same S (k a) (k' a')) : F.Same S (step >>= k) (step' >>= k') := by
  intro O O' s s' b b' last last' hagree h h' hc
  obtain ⟨a, mid, hrun, hrest⟩ := Step.of_result_bind h
  obtain ⟨a', mid', hrun', hrest'⟩ := Step.of_result_bind h'
  obtain ⟨hR, hmid⟩ := hstep O O' s s' a a' mid mid' hagree hrun hrun'
    (Comparable.of_prefix (hgrow a O mid b last hrest).2 (hgrow' a' O' mid' b' last' hrest').2 hc)
  exact hk a a' hR O O' mid mid' b b' last last' hmid hrest hrest' hc

/-- The results of two turns of a loop are related: both end the loop or both go on, with
related values. -/
inductive Turns (R : β → β' → Prop) : ForInStep β → ForInStep β' → Prop
  | done {b : β} {b' : β'} : R b b' → Turns R (.done b) (.done b')
  | yield {b : β} {b' : β'} : R b b' → Turns R (.yield b) (.yield b')

/-- **The property passes through a loop.** Two loops over one list are the same up to `R`, if
their turns only extend the history and are the same from values that `R` relates. -/
theorem Same.forIn {R : β → β' → Prop} (l : List γ) {f : γ → β → Step σ (ForInStep β)}
    {f' : γ → β' → Step σ (ForInStep β')} (hgrow : ∀ c b, F.Grows (f c b))
    (hgrow' : ∀ c b, F.Grows (f' c b))
    (hf : ∀ c ∈ l, ∀ b b', R b b' → F.Same (Turns R) (f c b) (f' c b')) {init : β}
    {init' : β'} (hinit : R init init') : F.Same R (forIn l init f) (forIn l init' f') := by
  induction l generalizing init init' with
  | nil =>
    rw [List.forIn_nil, List.forIn_nil]
    exact Same.pure hinit
  | cons c l ih =>
    rw [List.forIn_cons, List.forIn_cons]
    refine Same.bind (hf c List.mem_cons_self init init' hinit) (fun r => ?_) (fun r => ?_)
      fun r r' hr => ?_
    · cases r with
      | done b => exact Grows.pure b
      | yield b => exact Grows.forIn l hgrow b
    · cases r with
      | done b => exact Grows.pure b
      | yield b => exact Grows.forIn l hgrow' b
    · cases hr with
      | done hb => exact Same.pure hb
      | yield hb => exact ih (fun c hc => hf c (List.mem_cons_of_mem _ hc)) hb

/-- **Two runs that reach one state.** If the two steps are the same up to `R`, and the
histories after two accepted runs from states that agree are both prefixes of one list, then
the results are related and the states agree. -/
theorem Same.of_prefixes {R : α → α' → Prop} {step : Step σ α} {step' : Step σ α'}
    (h : F.Same R step step') {O O' : blake3.Tables} {s s' : σ} {a : α} {a' : α'}
    {last last' : σ} (hagree : F.Agree s s') (hrun : step.result O s = .ok (a, last))
    (hrun' : step'.result O' s' = .ok (a', last')) {whole : List Transcript.Entry}
    (hprefix : (F.transcript last).history <+: whole)
    (hprefix' : (F.transcript last').history <+: whole) : R a a' ∧ F.Agree last last' :=
  h O O' s s' a a' last last' hagree hrun hrun' (Comparable.of_prefixes hprefix hprefix')

/-! ## Steps that the history records -/

/-- A step that only returns is recorded. -/
theorem Recorded.pure (a : α) : F.Recorded (Pure.pure a : Step σ α) :=
  ⟨Grows.pure a, Same.pure rfl⟩

/-- A step that never accepts is recorded. -/
theorem Recorded.of_never {step : Step σ α}
    (h : ∀ (O : blake3.Tables) (s : σ) (a : α) (last : σ), step.result O s ≠ .ok (a, last)) :
    F.Recorded step :=
  ⟨Grows.of_never h, Same.of_never h⟩

/-- A refusal is recorded. -/
theorem Recorded.refuse : F.Recorded (Step.refuse : Step σ α) :=
  Recorded.of_never fun O s a last h => by
    rw [Step.result_refuse] at h
    exact absurd h (by simp)

/-- **Two recorded steps in sequence are recorded.** -/
theorem Recorded.bind {step : Step σ α} {k : α → Step σ β} (hstep : F.Recorded step)
    (hk : ∀ a, F.Recorded (k a)) : F.Recorded (step >>= k) :=
  ⟨Grows.bind hstep.grows fun a => (hk a).grows,
    Same.bind hstep.same (fun a => (hk a).grows) (fun a => (hk a).grows) fun a a' haa => by
      subst haa
      exact (hk a).same⟩

/-- **A loop of recorded turns is recorded.** -/
theorem Recorded.forIn (l : List γ) {f : γ → β → Step σ (ForInStep β)}
    (hf : ∀ c b, F.Recorded (f c b)) (init : β) : F.Recorded (forIn l init f) :=
  ⟨Grows.forIn l (fun c b => (hf c b).grows) init,
    Same.forIn l (fun c b => (hf c b).grows) (fun c b => (hf c b).grows)
      (fun c _ b b' hb => by
        subst hb
        refine (hf c b).same.mono fun r r' hr => ?_
        subst hr
        cases r with
        | done b => exact .done rfl
        | yield b => exact .yield rfl)
      rfl⟩

/-- **A step that adds entries to the history and returns a function of them is recorded.**
Suppose that every accepted run adds `n` entries to the history, keeps the context, and
returns `decode` of the entries that it added, and that two accepted runs from states that
agree, which leave the same transcript, leave states that agree. -/
theorem Recorded.of_appended {step : Step σ α} (n : ℕ) (decode : List Transcript.Entry → α)
    (hrun : ∀ (O : blake3.Tables) (s : σ) (a : α) (last : σ), step.result O s = .ok (a, last) →
      ∃ entries : List Transcript.Entry, entries.length = n
        ∧ (F.transcript last).context = (F.transcript s).context
        ∧ (F.transcript last).history = (F.transcript s).history ++ entries
        ∧ a = decode entries)
    (hagree : ∀ (O O' : blake3.Tables) (s s' : σ) (a a' : α) (last last' : σ), F.Agree s s' →
      step.result O s = .ok (a, last) → step.result O' s' = .ok (a', last') →
      F.transcript last = F.transcript last' → F.Agree last last') : F.Recorded step := by
  constructor
  · intro O s a last h
    obtain ⟨entries, -, hcontext, hhistory, -⟩ := hrun O s a last h
    exact ⟨hcontext, hhistory ▸ List.prefix_append _ _⟩
  · intro O O' s s' a a' last last' hstates h h' hc
    obtain ⟨entries, hlength, hcontext, hhistory, rfl⟩ := hrun O s a last h
    obtain ⟨entries', hlength', hcontext', hhistory', rfl⟩ := hrun O' s' a' last' h'
    have hsame := F.transcript_eq hstates
    rw [hhistory, hhistory', ← hsame] at hc
    have hentries : entries = entries' := hc.append_eq (hlength.trans hlength'.symm)
    refine ⟨by rw [hentries], hagree O O' s s' _ _ last last' hstates h h' ?_⟩
    have hcontexts : (F.transcript last).context = (F.transcript last').context := by
      rw [hcontext, hcontext', hsame]
    have hhistories : (F.transcript last).history = (F.transcript last').history := by
      rw [hhistory, hhistory', hsame, hentries]
    cases hlast : F.transcript last with
    | mk context history =>
      cases hlast' : F.transcript last' with
      | mk context' history' =>
        rw [hlast, hlast'] at hcontexts hhistories
        cases hcontexts
        cases hhistories
        rfl

/-- **A step that reads the state first is recorded**, if what it then runs is. Suppose that
the step, from a state `s`, is the step `prog s` from the state `move s`, that `move` keeps the
transcript and takes states that agree to states that agree, and that `prog` is the same step
for states that agree. -/
theorem Recorded.of_state {step : Step σ α} (prog : σ → Step σ α) (move : σ → σ)
    (hstep : ∀ (O : blake3.Tables) (s : σ), step.result O s = (prog s).result O (move s))
    (hmove : ∀ s, F.transcript (move s) = F.transcript s)
    (hagree : ∀ s s', F.Agree s s' → F.Agree (move s) (move s') ∧ prog s = prog s')
    (hprog : ∀ s, F.Recorded (prog s)) : F.Recorded step := by
  constructor
  · intro O s a last h
    rw [hstep] at h
    have hgrows := (hprog s).grows O (move s) a last h
    rwa [hmove] at hgrows
  · intro O O' s s' a a' last last' hstates h h' hc
    rw [hstep] at h h'
    obtain ⟨hmoved, hsame⟩ := hagree s s' hstates
    rw [← hsame] at h'
    exact (hprog s).same O O' (move s) (move s') a a' last last' hmoved h h' hc

/-- **A step that reads the state and goes on is recorded**, if what it goes on with is, and is
the same step for states that agree. -/
theorem Recorded.get_bind {k : σ → Step σ α} (hagree : ∀ s s', F.Agree s s' → k s = k s')
    (hk : ∀ s, F.Recorded (k s)) : F.Recorded (get >>= k) :=
  Recorded.of_state k id
    (fun O s => by rw [Step.result_bind, Step.result_get]; rfl)
    (fun _ => rfl) (fun s s' h => ⟨h, hagree s s' h⟩) hk

/-! ## Steps that keep the transcript valid

A challenge is tied to its query only for a valid state, one whose entries are shorter than
`2 ^ 64` bytes (`Transcript.Valid`): that is when the query of a sample fixes the state. The
property passes through the same constructions. -/

variable (F) in
/-- **A step keeps the transcript valid**: after an accepted run from a state with a valid
transcript, the transcript is valid. -/
def KeepsValid (step : Step σ α) : Prop :=
  ∀ (O : blake3.Tables) (s : σ) (a : α) (last : σ), step.result O s = .ok (a, last) →
    (F.transcript s).Valid → (F.transcript last).Valid

/-- A step that only returns keeps the transcript valid. -/
theorem KeepsValid.pure (a : α) : F.KeepsValid (Pure.pure a : Step σ α) := by
  intro O s b last h hvalid
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  exact hvalid

/-- A step that never accepts keeps the transcript valid. -/
theorem KeepsValid.of_never {step : Step σ α}
    (h : ∀ (O : blake3.Tables) (s : σ) (a : α) (last : σ), step.result O s ≠ .ok (a, last)) :
    F.KeepsValid step :=
  fun O s a last hrun _ => absurd hrun (h O s a last)

/-- A refusal keeps the transcript valid. -/
theorem KeepsValid.refuse : F.KeepsValid (Step.refuse : Step σ α) :=
  KeepsValid.of_never fun O s a last h => by
    rw [Step.result_refuse] at h
    exact absurd h (by simp)

/-- Two steps in sequence keep the transcript valid, if each does. -/
theorem KeepsValid.bind {step : Step σ α} {k : α → Step σ β} (hstep : F.KeepsValid step)
    (hk : ∀ a, F.KeepsValid (k a)) : F.KeepsValid (step >>= k) := by
  intro O s b last h hvalid
  obtain ⟨a, mid, hrun, hrest⟩ := Step.of_result_bind h
  exact hk a O mid b last hrest (hstep O s a mid hrun hvalid)

/-- A loop over a list keeps the transcript valid, if each turn does. -/
theorem KeepsValid.forIn (l : List γ) {f : γ → β → Step σ (ForInStep β)}
    (hf : ∀ c b, F.KeepsValid (f c b)) (init : β) : F.KeepsValid (forIn l init f) := by
  induction l generalizing init with
  | nil =>
    rw [List.forIn_nil]
    exact KeepsValid.pure init
  | cons c l ih =>
    rw [List.forIn_cons]
    refine KeepsValid.bind (hf c init) fun r => ?_
    cases r with
    | done b => exact KeepsValid.pure b
    | yield b => exact ih b

/-- **A step that adds short entries keeps the transcript valid.** -/
theorem KeepsValid.of_appended {step : Step σ α}
    (hrun : ∀ (O : blake3.Tables) (s : σ) (a : α) (last : σ), step.result O s = .ok (a, last) →
      ∃ entries : List Transcript.Entry,
        (F.transcript last).history = (F.transcript s).history ++ entries
          ∧ ∀ e ∈ entries, e.payload.length < 2 ^ 64) : F.KeepsValid step := by
  intro O s a last h hvalid e he
  obtain ⟨entries, hhistory, hshort⟩ := hrun O s a last h
  rw [hhistory] at he
  rcases List.mem_append.mp he with he | he
  · exact hvalid e he
  · exact hshort e he

/-- A step that reads the state first keeps the transcript valid, if what it then runs
does. -/
theorem KeepsValid.of_state {step : Step σ α} (prog : σ → Step σ α) (move : σ → σ)
    (hstep : ∀ (O : blake3.Tables) (s : σ), step.result O s = (prog s).result O (move s))
    (hmove : ∀ s, F.transcript (move s) = F.transcript s) (hprog : ∀ s, F.KeepsValid (prog s)) :
    F.KeepsValid step := by
  intro O s a last h hvalid
  rw [hstep] at h
  exact hprog s O (move s) a last h (by rw [hmove]; exact hvalid)

/-- A step that reads the state and goes on keeps the transcript valid, if what it goes on
with does. -/
theorem KeepsValid.get_bind {k : σ → Step σ α} (hk : ∀ s, F.KeepsValid (k s)) :
    F.KeepsValid (get >>= k) :=
  KeepsValid.of_state k id (fun O s => by rw [Step.result_bind, Step.result_get]; rfl)
    (fun _ => rfl) hk

end Frame

/-- A transcript whose history is the start of the history of a valid transcript is valid. -/
theorem valid_of_prefix {t t' : Transcript} (h : t.history <+: t'.history) (ht' : t'.Valid) :
    t.Valid :=
  fun e he => ht' e (h.subset he)

end PQZcash.Hinoki.Composition
