module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Steps

@[expose] public section

/-!
# The contexts of the queries of the BitZ reduction's exchange

A query to the transcript oracle has a context: that of the transcript that hashes, or the one
of the proofs of work. The exchange of the BitZ reduction runs on one transcript, and every
query that it asks is in the context of that transcript or is a proof of work.

The sixth stage needs this of the fifth. A test of a block of the ring switch's transcript runs
the fifth stage's exchange first, and the chance of the test is that of the block only if the
exchange asks for no sample of the block. The exchange's transcript has the context of the fp64
reduction, and the block's has that of the ring switch.

* `InContext c x`: `x` is a query to the transcript oracle in the context `c`, or in that of the
  proofs of work.
* `Stays step`: from every exchange, the step asks only such queries for the context of the
  exchange's transcript, and an accepted run leaves a transcript with the same context.
* `stays_exchange`: `Bitz.exchange` stays.

## What is proved

`stays_exchange`, for every layout, bound on the candidates of a prime, and test of the folds,
against all oracles. Nothing is proved here about what the exchange reads.
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Step (asked asked_bind)

variable {α β : Type} {O : blake3.Tables} {e : Bitz.Exchange}

/-! ## Steps that stay in their context -/

/-- A query to the transcript oracle in the context `c`, or in the context of the proofs of
work. -/
def InContext (c : Context) (x : blake3.Query) : Prop :=
  ∃ input : Context × List UInt8, x = ⟨.transcript, input⟩
    ∧ (input.1 = c ∨ input.1 = .openingWork)

/-- **A step stays in its context, from one exchange**: against the functions `O`, from the
exchange `e`, it asks only queries in the context of the transcript of `e` or of the proofs of
work, and if it accepts it leaves a transcript with the same context. -/
def StaysAt (step : Bitz.Step α) (O : blake3.Tables) (e : Bitz.Exchange) : Prop :=
  (∀ x ∈ asked step O e, InContext e.transcript.context x)
    ∧ ∀ a last, step.result O e = .ok (a, last) →
      last.transcript.context = e.transcript.context

/-- **A step stays in its context**: it does from every exchange, against all functions. -/
def Stays (step : Bitz.Step α) : Prop := ∀ O e, StaysAt step O e

/-- A step that only returns stays. -/
theorem StaysAt.pure (a : α) (O : blake3.Tables) (e : Bitz.Exchange) :
    StaysAt (Pure.pure a : Bitz.Step α) O e := by
  refine ⟨fun x hx => absurd hx (List.not_mem_nil), fun b last h => ?_⟩
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]

/-- A refusal stays: it asks nothing and accepts nothing. -/
theorem StaysAt.refuse (O : blake3.Tables) (e : Bitz.Exchange) :
    StaysAt (Step.refuse : Bitz.Step α) O e := by
  refine ⟨fun x hx => absurd hx (List.not_mem_nil), fun b last h => ?_⟩
  rw [Step.result_refuse] at h
  exact absurd h (by simp)

/-- A step that stops with a state stays: it asks nothing and accepts nothing. -/
theorem StaysAt.stop (stopped : Bitz.Exchange) (O : blake3.Tables) (e : Bitz.Exchange) :
    StaysAt (throw stopped : Bitz.Step α) O e := by
  refine ⟨fun x hx => absurd hx (List.not_mem_nil), fun b last h => ?_⟩
  have hresult : Step.result (throw stopped : Bitz.Step α) O e = .error stopped := rfl
  rw [hresult] at h
  exact absurd h (by simp)

/-- Two steps in sequence stay, if the first does, and the second does from the exchange that
the first leaves. -/
theorem StaysAt.bind {step : Bitz.Step α} {next : α → Bitz.Step β} (h : StaysAt step O e)
    (hnext : ∀ a mid, step.result O e = .ok (a, mid) → StaysAt (next a) O mid) :
    StaysAt (step >>= next) O e := by
  constructor
  · intro x hx
    rw [asked_bind] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.1 x hx
    · cases hresult : step.result O e with
      | error stopped =>
        rw [hresult] at hx
        exact absurd hx (List.not_mem_nil)
      | ok p =>
        obtain ⟨a, mid⟩ := p
        rw [hresult] at hx
        have hin := (hnext a mid hresult).1 x hx
        rwa [h.2 a mid hresult] at hin
  · intro b last hrun
    obtain ⟨a, mid, hstep, hrest⟩ := Step.of_result_bind hrun
    exact ((hnext a mid hstep).2 b last hrest).trans (h.2 a mid hstep)

/-- A step that reads the exchange and goes on stays, if what follows does for the exchange. -/
theorem StaysAt.get_bind {next : Bitz.Exchange → Bitz.Step α} (h : StaysAt (next e) O e) :
    StaysAt (get >>= next) O e := by
  refine StaysAt.bind ⟨fun x hx => absurd hx (List.not_mem_nil), fun a last hget => ?_⟩
    fun a mid hget => ?_
  · rw [Step.result_get, Except.ok.injEq, Prod.mk.injEq] at hget
    rw [← hget.2]
  · rw [Step.result_get, Except.ok.injEq, Prod.mk.injEq] at hget
    obtain ⟨rfl, rfl⟩ := hget
    exact h

/-- A step that sets the exchange and goes on stays, if the new exchange has a transcript with
the same context, and what follows stays from it. -/
theorem StaysAt.set_bind {next : PUnit → Bitz.Step α} {x : Bitz.Exchange}
    (hx : x.transcript.context = e.transcript.context) (h : StaysAt (next PUnit.unit) O x) :
    StaysAt (set x >>= next) O e := by
  have hresult : Step.result (set x : Bitz.Step PUnit) O e = .ok (PUnit.unit, x) := rfl
  refine StaysAt.bind ⟨fun y hy => absurd hy (List.not_mem_nil), fun a last hset => ?_⟩
    fun a mid hset => ?_
  · rw [hresult, Except.ok.injEq, Prod.mk.injEq] at hset
    rw [← hset.2]
    exact hx
  · rw [hresult, Except.ok.injEq, Prod.mk.injEq] at hset
    obtain ⟨rfl, rfl⟩ := hset
    exact h

/-- What a computation with the oracles leaves as a step: its result, and the exchange as it
was. -/
theorem result_lift (comp : Blake3Comp α) (O : blake3.Tables) (e : Bitz.Exchange) :
    Step.result (liftM comp : Bitz.Step α) O e = .ok (comp.runTables O, e) := by
  show (((comp >>= fun a => (Pure.pure (Except.ok a) : Blake3Comp (Except Bitz.Exchange α)))
    >>= ExceptT.bindCont fun a =>
      (Pure.pure (a, e) : ExceptT Bitz.Exchange Blake3Comp _).run) : Blake3Comp _).runTables O
    = _
  rw [runTables_bind, runTables_bind, runTables_pure]
  rfl

/-- A computation with the oracles asks its queries as a step. -/
theorem asked_lift (comp : Blake3Comp α) (O : blake3.Tables) (e : Bitz.Exchange) :
    asked (liftM comp : Bitz.Step α) O e = comp.queries O := by
  show (((comp >>= fun a => (Pure.pure (Except.ok a) : Blake3Comp (Except Bitz.Exchange α)))
    >>= ExceptT.bindCont fun a =>
      (Pure.pure (a, e) : ExceptT Bitz.Exchange Blake3Comp _).run) : Blake3Comp _).queries O
    = _
  rw [queries_bind, queries_bind, runTables_bind, runTables_pure, queries_pure, List.append_nil]
  exact List.append_nil _

/-- A computation with the oracles and what follows it stay, if the computation asks in the
context, and what follows its result stays. -/
theorem StaysAt.lift_bind (comp : Blake3Comp α) {next : α → Bitz.Step β}
    (hcomp : ∀ x ∈ comp.queries O, InContext e.transcript.context x)
    (h : StaysAt (next (comp.runTables O)) O e) : StaysAt (liftM comp >>= next) O e := by
  refine StaysAt.bind ⟨fun x hx => hcomp x (by rwa [asked_lift] at hx),
    fun a last hlift => ?_⟩ fun a mid hlift => ?_
  · rw [result_lift, Except.ok.injEq, Prod.mk.injEq] at hlift
    rw [← hlift.2]
  · rw [result_lift, Except.ok.injEq, Prod.mk.injEq] at hlift
    obtain ⟨rfl, rfl⟩ := hlift
    exact h

/-- A step that only returns stays. -/
theorem Stays.pure (a : α) : Stays (Pure.pure a : Bitz.Step α) := fun O e => StaysAt.pure a O e

/-- A refusal stays. -/
theorem Stays.refuse : Stays (Step.refuse : Bitz.Step α) := fun O e => StaysAt.refuse O e

/-- Two steps in sequence stay, if each does. -/
theorem Stays.bind {step : Bitz.Step α} {next : α → Bitz.Step β} (h : Stays step)
    (hnext : ∀ a, Stays (next a)) : Stays (step >>= next) :=
  fun O e => StaysAt.bind (h O e) fun a mid _ => hnext a O mid

/-- A choice between two steps stays, if each does. -/
theorem Stays.ite {c : Prop} [Decidable c] {a b : Bitz.Step α} (ha : Stays a) (hb : Stays b) :
    Stays (if c then a else b) := by
  split
  · exact ha
  · exact hb

/-! ## The steps of the exchange stay -/

/-- A message that is read stays: it asks nothing. -/
theorem stays_read (length : ℕ) : Stays (Bitz.read length) := by
  intro O e
  unfold Bitz.read
  refine StaysAt.get_bind ?_
  cases hread : readBytes length e.bytes with
  | none => exact StaysAt.refuse O e
  | some p =>
    obtain ⟨message, rest⟩ := p
    exact StaysAt.set_bind rfl (StaysAt.pure _ O _)

/-- A field that is read stays. -/
theorem stays_field : Stays Bitz.field :=
  Stays.bind (stays_read 16) fun _ => Stays.pure _

/-- An integer that is read stays. -/
theorem stays_integer (width : ℕ) : Stays (Bitz.integer width) :=
  Stays.bind (stays_read width) fun _ => Stays.pure _

/-- Integers that are read one after another stay. -/
theorem stays_integers (width bound count : ℕ) :
    Stays (Bitz.integers width bound count) := by
  induction count with
  | zero => exact Stays.pure _
  | succ count ih =>
    exact Stays.bind (stays_integer width) fun _ =>
      Stays.ite Stays.refuse (Stays.bind ih fun _ => Stays.pure _)

/-- A sample from a transcript is a query in its context. -/
theorem inContext_sampleQuery (t : Transcript) (n : ℕ) :
    InContext t.context ⟨.transcript, t.sampleQuery n⟩ :=
  ⟨_, rfl, Or.inl rfl⟩

/-- A block of samples with no proof of work stays. -/
theorem stays_fields (count : ℕ) : Stays (Bitz.fields count) := by
  intro O e
  refine ⟨fun x hx => ?_, fun block last h => ?_⟩
  · rw [BitzTie.asked_fields] at hx
    obtain ⟨blocks, -, rfl⟩ := inBlock_of_mem_blockQueries hx
    exact ⟨_, rfl, Or.inl (context_afterSamples _ _)⟩
  · rw [result_fields, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact BitzTie.context_afterBlock O _ count

/-- A block of challenges behind its proof of work stays: the digest is asked in the context of
the transcript, and the work in that of the proofs of work. -/
theorem stays_challenge (count : ℕ) : Stays (Bitz.challenge count) := by
  intro O e
  unfold Bitz.challenge
  split
  · exact StaysAt.pure _ O e
  · refine StaysAt.get_bind ?_
    cases hread : readBytes (if e.compactWork then 2 else 8) e.bytes with
    | none => exact StaysAt.refuse O e
    | some p =>
      obtain ⟨nonce, rest⟩ := p
      refine StaysAt.lift_bind _ (fun x hx => ?_) ?_
      · have hqueries : (e.transcript.checkWork (arity (3 * count))
            (UInt64.ofNat (ofListLE nonce))).queries O
            = [⟨.transcript, e.transcript.digestQuery⟩,
              ⟨.transcript, Transcript.workQuery (O .transcript e.transcript.digestQuery)
                (arity (3 * count)) (UInt64.ofNat (ofListLE nonce))⟩] := rfl
        rw [hqueries] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, rfl, Or.inl rfl⟩
        · rw [List.mem_singleton.mp hx]
          exact ⟨_, rfl, Or.inr rfl⟩
      · cases hcheck : (e.transcript.checkWork (arity (3 * count))
            (UInt64.ofNat (ofListLE nonce))).runTables O with
        | none => exact StaysAt.stop _ O e
        | some checked =>
          obtain ⟨hafter, -, -⟩ := Transcript.of_checkWork hcheck
          exact StaysAt.set_bind (by rw [hafter]; rfl) (stays_fields count O _)

/-- One challenge behind its proof of work stays. -/
theorem stays_scalar : Stays Bitz.scalar :=
  Stays.bind (stays_challenge 1) fun _ => Stays.pure _

/-- A prime that is sampled stays: each candidate is a sample of the transcript. -/
theorem stays_prime (earlier : List ℕ) (attempts : ℕ) : Stays (Bitz.prime earlier attempts) := by
  induction attempts with
  | zero => exact Stays.refuse
  | succ attempts ih =>
    intro O e
    unfold Bitz.prime
    refine StaysAt.get_bind (StaysAt.lift_bind _ (fun x hx => ?_) ?_)
    · rw [Transcript.queries_sample] at hx
      rw [List.mem_singleton.mp hx]
      exact inContext_sampleQuery _ _
    · have hcontext : ((e.transcript.sample 8).runTables O).2.context = e.transcript.context :=
        rfl
      generalize (e.transcript.sample 8).runTables O = p at hcontext ⊢
      obtain ⟨bytes, sampled⟩ := p
      dsimp only at hcontext ⊢
      split
      · exact StaysAt.set_bind hcontext (StaysAt.pure _ O _)
      · exact StaysAt.set_bind hcontext (ih O _)

/-- Primes that are sampled one after another stay. -/
theorem stays_primes (attempts count : ℕ) (found : List ℕ) :
    Stays (Bitz.primes attempts count found) := by
  induction count generalizing found with
  | zero => exact Stays.pure _
  | succ count ih => exact Stays.bind (stays_prime found attempts) fun next => ih _

/-- A round stays. -/
theorem stays_round : Stays Bitz.round :=
  Stays.bind stays_field fun _ => Stays.bind stays_field fun _ =>
    Stays.bind stays_scalar fun _ => Stays.pure _

/-- Rounds stay. -/
theorem stays_rounds (count : ℕ) : Stays (Bitz.rounds count) := by
  induction count with
  | zero => exact Stays.pure _
  | succ count ih => exact Stays.bind stays_round fun _ => Stays.bind ih fun _ => Stays.pure _

/-- A layer stays. -/
theorem stays_layer (count : ℕ) : Stays (Bitz.layer count) :=
  Stays.bind (stays_rounds count) fun _ => Stays.bind stays_field fun _ =>
    Stays.bind stays_field fun _ => Stays.bind stays_scalar fun _ =>
      Stays.ite Stays.refuse
        (Stays.bind stays_field fun _ => Stays.bind stays_field fun _ =>
          Stays.bind stays_scalar fun _ => Stays.pure _)

/-- Layers stay. -/
theorem stays_layers (counts : List ℕ) : Stays (Bitz.layers counts) := by
  induction counts with
  | nil => exact Stays.pure _
  | cons count counts ih =>
    exact Stays.bind (stays_layer count) fun _ => Stays.bind ih fun _ => Stays.pure _

/-- **The exchange of the BitZ reduction stays in its context.** From every exchange, against
all oracles, it asks only queries to the transcript oracle in the context of its transcript, or
in that of the proofs of work. -/
theorem stays_exchange (attempts : ℕ) (layout : BitzLayout) (fits : List ℕ → Bool) :
    Stays (Bitz.exchange attempts layout fits) :=
  Stays.bind (stays_integers _ _ _) fun _ => Stays.bind (stays_integers _ _ _) fun _ =>
    Stays.bind (stays_primes _ _ _) fun _ => Stays.bind (stays_integers _ _ _) fun _ =>
      Stays.ite Stays.refuse
        (Stays.bind (stays_challenge _) fun _ => Stays.bind (stays_layers _) fun _ =>
          Stays.bind (stays_challenge _) fun _ => fun O e =>
            StaysAt.get_bind (by
              split
              · exact StaysAt.pure _ O e
              · exact StaysAt.refuse O e))

end PQZcash.Hinoki.Composition.RingSwitchTie
