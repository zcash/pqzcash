module

public import PQZcash.Hinoki.Soundness.Composition.Recorded

@[expose] public section

/-!
# Two runs that absorbed the same consumed the same

Some stages do not absorb what they read as they read it: a nonce of 2 bytes is absorbed in 8,
and a stage absorbs values that it computed or sampled. For those, the bytes that a run consumed
are not the bytes that its transcript absorbed, but they are still fixed by them. This file has
the property of a step that says so, in a form that passes through the ways in which the stages
are built from their steps, as `Frame.Recorded` does
(`PQZcash/Hinoki/Soundness/Composition/Recorded.lean`).

## The property

`Reads F bytes step`: the step only extends the history, and two accepted runs of it, against
the same oracles, from states that agree, whose histories at the end are comparable, return the
same, leave states that agree, and consumed the same bytes of their streams (`bytes`).

* It passes through `pure` and `>>=` (`Reads.pure`, `Reads.bind`), a step that never accepts has
  it (`Reads.of_never`), and two steps that leave the same from every state are alike
  (`Reads.congr`).
* A step that adds a fixed number of entries, returns a function of them, and consumes bytes that
  are a function of them has it (`Reads.of_appended`). A step that checks that its stream is used
  up has it (`Reads.ended`).
* A computation with the oracles has it (`Reads.lift`): against the same oracles it returns the
  same, as the weights that a stage expands from a sampled seed do.
* `Reads.bytes_eq`: two accepted runs from states that agree, to the end of their streams, that
  leave the same history, were on the same stream.

## What is proved, and what is not

Proved: the property and the ways it passes through the construction of a stage. No step of a
stage is shown to have it here.
-/

namespace PQZcash.Hinoki.Encoding

open PQZcash.Oracle
open PQZcash.Hinoki.Composition (Frame Comparable)

variable {σ α β : Type}

/-- **A step reads what its transcript records**: it only extends the history, and two accepted
runs of it, against the same oracles, from states that agree, whose histories at the end are
comparable, return the same, leave states that agree, and consumed the same bytes. -/
structure Reads (F : Frame σ) (bytes : σ → List UInt8) (step : Step σ α) : Prop where
  /-- The step only extends the history. -/
  grows : F.Grows step
  /-- Two runs with comparable histories return the same, agree, and consumed the same. -/
  same : ∀ (O : blake3.Tables) (s s' : σ) (a a' : α) (last last' : σ), F.Agree s s' →
    step.result O s = .ok (a, last) → step.result O s' = .ok (a', last') →
    Comparable (F.transcript last).history (F.transcript last').history →
      a = a' ∧ F.Agree last last' ∧ ∃ c, bytes s = c ++ bytes last ∧ bytes s' = c ++ bytes last'

namespace Reads

variable {F : Frame σ} {bytes : σ → List UInt8}

/-- Two steps that leave the same from every state, against any oracles, are alike. -/
theorem congr {step step' : Step σ α} (h : ∀ O s, step.result O s = step'.result O s)
    (hstep' : Reads F bytes step') : Reads F bytes step := by
  refine ⟨fun O s a last hrun => hstep'.grows O s a last (by rw [← h]; exact hrun), ?_⟩
  intro O s s' a a' last last' hagree hrun hrun' hc
  exact hstep'.same O s s' a a' last last' hagree (by rw [← h]; exact hrun)
    (by rw [← h]; exact hrun') hc

/-- A step that only returns consumes nothing. -/
theorem pure (a : α) : Reads F bytes (Pure.pure a : Step σ α) := by
  refine ⟨Frame.Grows.pure a, ?_⟩
  intro O s s' b b' last last' hagree h h' _
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h h'
  rw [← h.1, ← h'.1, ← h.2, ← h'.2]
  exact ⟨rfl, hagree, [], rfl, rfl⟩

/-- A step that never accepts has the property. -/
theorem of_never {step : Step σ α}
    (hnever : ∀ (O : blake3.Tables) (s : σ) (a : α) (last : σ), step.result O s ≠ .ok (a, last)) :
    Reads F bytes step :=
  ⟨Frame.Grows.of_never hnever, fun O s _ a _ last _ _ h => absurd h (hnever O s a last)⟩

/-- A refusal has the property. -/
theorem refuse : Reads F bytes (Step.refuse : Step σ α) :=
  of_never fun O s a last h => by
    rw [Step.result_refuse] at h
    exact absurd h (by simp)

/-- **Two steps in sequence have the property, if each does.** The history after the first is a
prefix of the history at the end, so the two runs of the first are compared at histories that are
comparable. -/
theorem bind {step : Step σ α} {k : α → Step σ β} (hstep : Reads F bytes step)
    (hk : ∀ a, Reads F bytes (k a)) : Reads F bytes (step >>= k) := by
  refine ⟨Frame.Grows.bind hstep.grows fun a => (hk a).grows, ?_⟩
  intro O s s' b b' last last' hagree h h' hc
  obtain ⟨a, mid, hrun, hrest⟩ := Step.of_result_bind h
  obtain ⟨a', mid', hrun', hrest'⟩ := Step.of_result_bind h'
  obtain ⟨rfl, hmid, c, hc₁, hc₁'⟩ := hstep.same O s s' a a' mid mid' hagree hrun hrun'
    (Comparable.of_prefix ((hk a).grows O mid b last hrest).2
      ((hk a').grows O mid' b' last' hrest').2 hc)
  obtain ⟨hb, hlast, d, hd, hd'⟩ := (hk a).same O mid mid' b b' last last' hmid hrest hrest' hc
  exact ⟨hb, hlast, c ++ d, by rw [hc₁, hd, List.append_assoc],
    by rw [hc₁', hd', List.append_assoc]⟩

/-- **A step that adds entries, returns a function of them, and consumes a function of them has
the property.** Every accepted run adds `n` entries to the history, keeps the context, returns
`decode` of the entries, and consumes `consume s` of them, where `consume` is the same for states
that agree; and two accepted runs from states that agree, which leave the same transcript, leave
states that agree. -/
theorem of_appended {step : Step σ α} (n : ℕ) (decode : List Transcript.Entry → α)
    (consume : σ → List Transcript.Entry → List UInt8)
    (hrun : ∀ (O : blake3.Tables) (s : σ) (a : α) (last : σ), step.result O s = .ok (a, last) →
      ∃ entries : List Transcript.Entry, entries.length = n
        ∧ (F.transcript last).context = (F.transcript s).context
        ∧ (F.transcript last).history = (F.transcript s).history ++ entries
        ∧ a = decode entries ∧ bytes s = consume s entries ++ bytes last)
    (hconsume : ∀ s s', F.Agree s s' → consume s = consume s')
    (hagree : ∀ (O O' : blake3.Tables) (s s' : σ) (a a' : α) (last last' : σ), F.Agree s s' →
      step.result O s = .ok (a, last) → step.result O' s' = .ok (a', last') →
      F.transcript last = F.transcript last' → F.Agree last last') : Reads F bytes step := by
  have hrecorded : F.Recorded step := Frame.Recorded.of_appended n decode
    (fun O s a last h => by
      obtain ⟨entries, hlength, hcontext, hhistory, hdecode, -⟩ := hrun O s a last h
      exact ⟨entries, hlength, hcontext, hhistory, hdecode⟩) hagree
  refine ⟨hrecorded.grows, ?_⟩
  intro O s s' a a' last last' hstates h h' hc
  obtain ⟨ha, hlast⟩ := hrecorded.same O O s s' a a' last last' hstates h h' hc
  obtain ⟨entries, hlength, -, hhistory, -, hbytes⟩ := hrun O s a last h
  obtain ⟨entries', hlength', -, hhistory', -, hbytes'⟩ := hrun O s' a' last' h'
  have hsame := F.transcript_eq hstates
  rw [hhistory, hhistory', ← hsame] at hc
  have hentries : entries = entries' := hc.append_eq (hlength.trans hlength'.symm)
  refine ⟨ha, hlast, consume s entries, hbytes, ?_⟩
  rw [hbytes', hconsume s s' hstates, hentries]

/-- **A computation with the oracles, as a step, has the property**: against the same oracles
it returns the same, it leaves the state as it is, and it consumes nothing. -/
theorem lift (c : Blake3Comp α) : Reads F bytes (liftM c : Step σ α) := by
  have hresult : ∀ (O : blake3.Tables) (s : σ) (a : α) (last : σ),
      (liftM c : Step σ α).result O s = .ok (a, last) → a = c.runTables O ∧ last = s := by
    intro O s a last h
    have hlift : (liftM c : Step σ α).result O s = .ok (c.runTables O, s) := by
      show (((Except.ok <$> c : Blake3Comp (Except σ α)) >>= ExceptT.bindCont fun a =>
        (Pure.pure (a, s) : ExceptT σ Blake3Comp (α × σ))) : Blake3Comp _).runTables O = _
      have hmap : (Except.ok <$> c : Blake3Comp (Except σ α)).runTables O
          = .ok (c.runTables O) := by
        show (c >>= fun a => Pure.pure (Except.ok a)).runTables O = _
        rw [MultiOracleComp.runTables_bind, MultiOracleComp.runTables_pure]
      rw [MultiOracleComp.runTables_bind, hmap]
      rfl
    rw [hlift, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  constructor
  · intro O s a last h
    obtain ⟨-, rfl⟩ := hresult O s a last h
    exact ⟨rfl, List.prefix_refl _⟩
  · intro O s s' a a' last last' hagree h h' _
    obtain ⟨rfl, rfl⟩ := hresult O s a last h
    obtain ⟨rfl, rfl⟩ := hresult O s' a' last' h'
    exact ⟨rfl, hagree, [], rfl, rfl⟩

/-- **A check that the stream is used up has the property**: it consumes nothing, and returns
what it was given. A stream that is not used up goes to a step that never accepts. -/
theorem ended (a : α) (fail : Step σ α)
    (hfail : ∀ (O : blake3.Tables) (s : σ) (b : α) (last : σ), fail.result O s ≠ .ok (b, last)) :
    Reads F bytes (get >>= fun s => if (bytes s).isEmpty then Pure.pure a else fail) := by
  have hresult : ∀ (O : blake3.Tables) (s : σ) (b : α) (last : σ),
      (get >>= fun s => if (bytes s).isEmpty then Pure.pure a else fail : Step σ α).result
        O s = .ok (b, last) → b = a ∧ last = s := by
    intro O s b last h
    rw [Step.result_bind, Step.result_get] at h
    dsimp only at h
    split at h
    · rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.symm, h.2.symm⟩
    · exact absurd h (hfail O s b last)
  constructor
  · intro O s b last h
    obtain ⟨-, rfl⟩ := hresult O s b last h
    exact ⟨rfl, List.prefix_refl _⟩
  · intro O s s' b b' last last' hagree h h' _
    obtain ⟨rfl, rfl⟩ := hresult O s b last h
    obtain ⟨rfl, rfl⟩ := hresult O s' b' last' h'
    exact ⟨rfl, hagree, [], rfl, rfl⟩

/-- **Two accepted runs that leave the same history were on the same stream**, if they start
from states that agree and use their streams up. -/
theorem bytes_eq {step : Step σ α} (hstep : Reads F bytes step) {O : blake3.Tables}
    {s s' last last' : σ} {a a' : α} (hagree : F.Agree s s')
    (h : step.result O s = .ok (a, last)) (h' : step.result O s' = .ok (a', last'))
    (hhistory : (F.transcript last).history = (F.transcript last').history)
    (hused : bytes last = []) (hused' : bytes last' = []) : bytes s = bytes s' := by
  obtain ⟨-, -, c, hc, hc'⟩ :=
    hstep.same O s s' a a' last last' hagree h h' (Comparable.of_eq hhistory)
  rw [hc, hc', hused, hused']

end Reads

end PQZcash.Hinoki.Encoding
