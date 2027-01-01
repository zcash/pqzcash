module

public import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasNamed

@[expose] public section

/-!
# The products' own sacrifices, as what the exchange sampled

Without a batch of the products, each product of the third stage's exchange has a sacrifice of
its own, whose challenge has no proof of work. The stage's lemma names those challenges as
witnesses (`Pallas.Multiplied`). This file proves the sacrifices' part beside it, with each
challenge as one that the exchange sampled.

* `SampledBetween` says that the exchange sampled a challenge between two of its states: the
  challenge is the element that the answer to a sample at a state gives, the state has the
  context of the first and a history between those of the two, and the sample's query is among
  given ones.
* `Sacrificed` is what the multiplications between two states leave: for pads that the later
  forms hold of, the triple of each product is right, or the exchange sampled a challenge that
  is in the set of the product's sacrifice. It holds of a multiplication (`Sacrificed.of_mul`),
  of the terminal products of the gate sumcheck (`sacrificed_of_gateProducts`), and of the gate
  sumcheck (`sacrificed_of_gateRounds`).

## What is proved, and what is not

Proved: the products' own sacrifices, with the set of a sacrifice fixed by the pads and the
product, and its challenge sampled from a state of the gate sumcheck. Not here: the check of
the products in one batch, and the lemma of `Pallas.reduce` with these challenges, which are
in `PallasBatched.lean`.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Polynomial
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Step (asked mem_asked_bind_left mem_asked_bind_right)
open Pallas (Exchange Affine)

variable {O : blake3.Tables}

/-! ## A challenge that the exchange sampled -/

/-- **The exchange sampled `x` between `e` and `last`.** There is a state of the transcript
with the context of `e`, whose history starts with the history of `e` and is a start of the
history of `last`. The query of a sample at that state is among `queries`, and `x` is the
element that its answer gives. -/
def SampledBetween (O : blake3.Tables) (e last : Exchange) (queries : List blake3.Query)
    (x : Fp) : Prop :=
  ∃ t : Transcript, t.context = e.transcript.context
    ∧ e.transcript.history <+: t.history
    ∧ t.history <+: last.transcript.history
    ∧ (⟨.transcript, t.sampleQuery 64⟩ : blake3.Query) ∈ queries
    ∧ x = pallasOfBlock (O .transcript (t.sampleQuery 64))

/-- A challenge that the exchange sampled between two states was sampled between an earlier
and a later one, with more queries. -/
theorem SampledBetween.mono {e e' last last' : Exchange} {queries queries' : List blake3.Query}
    {x : Fp} (h : SampledBetween O e last queries x)
    (hcontext : e.transcript.context = e'.transcript.context)
    (hfrom : e'.transcript.history <+: e.transcript.history)
    (hto : last.transcript.history <+: last'.transcript.history)
    (hqueries : ∀ q ∈ queries, q ∈ queries') : SampledBetween O e' last' queries' x := by
  obtain ⟨t, htcontext, htfrom, htto, hquery, hx⟩ := h
  exact ⟨t, htcontext.trans hcontext, hfrom.trans htfrom, htto.trans hto, hqueries _ hquery, hx⟩

/-! ## What the sacrifices leave -/

/-- **What the multiplications between two states of the exchange leave, with the challenges of
the products' own sacrifices as what the exchange sampled.** The layout and the context are the
same, the history grows, and forms that hold of the pads after held of them before. Without a
batch, for pads that the later forms hold of, *either* the triple of a product between the two
states is right, *or* the exchange sampled, between them, a challenge that is in the set of the
product's sacrifice. -/
structure Sacrificed (O : blake3.Tables) (e s : Exchange) (queries : List blake3.Query) :
    Prop where
  /-- The layout is the same. -/
  layout : s.layout = e.layout
  /-- No product is taken away. -/
  products : e.products ≤ s.products
  /-- The transcript's context is the same. -/
  context : s.transcript.context = e.transcript.context
  /-- The transcript's history grows. -/
  history : e.transcript.history <+: s.transcript.history
  /-- Forms that hold of the pads after held of them before. -/
  holds : ∀ pads, s.Holds pads → e.Holds pads
  /-- Without a batch, for pads that the later forms hold of: the triple of each product between the
  two states is right, or the exchange sampled between them a challenge that is in the set of the
  product's sacrifice. -/
  sound : e.layout.batched = false → ∀ pads, s.Holds pads →
    ∀ j, e.products ≤ j → j < s.products →
      Pallas.TripleAt pads (e.layout.productStart j)
        ∨ ∃ tau : Fp, SampledBetween O e s queries tau
          ∧ tau ∈ Pallas.sacrificeSet pads (e.layout.productStart j)

/-- Two states with the same products, of which the later keeps the forms of the earlier. -/
theorem Sacrificed.of_same {e s : Exchange} {queries : List blake3.Query}
    (hlayout : s.layout = e.layout) (hproducts : s.products = e.products)
    (hgrows : s.transcript.context = e.transcript.context
      ∧ e.transcript.history <+: s.transcript.history)
    (hholds : ∀ pads, s.Holds pads → e.Holds pads) : Sacrificed O e s queries where
  layout := hlayout
  products := hproducts.ge
  context := hgrows.1
  history := hgrows.2
  holds := hholds
  sound := fun _ _ _ j hfirst hlast => absurd hlast (by omega)

/-- A state leaves itself. -/
theorem Sacrificed.refl (e : Exchange) (queries : List blake3.Query) :
    Sacrificed O e e queries :=
  .of_same rfl rfl ⟨rfl, List.prefix_refl _⟩ fun _ h => h

/-- A part of the exchange that reads, and leaves the products, the layout and the forms. -/
theorem Sacrificed.of_reads {e s : Exchange} {queries : List blake3.Query}
    (hreads : Pallas.Reads e s)
    (hgrows : s.transcript.context = e.transcript.context
      ∧ e.transcript.history <+: s.transcript.history) : Sacrificed O e s queries :=
  .of_same hreads.layout hreads.products hgrows fun pads hs check hcheck =>
    hs check (by rw [hreads.checks]; exact hcheck)

/-- What the sacrifices leave, with more queries. -/
theorem Sacrificed.mono {e s : Exchange} {queries queries' : List blake3.Query}
    (h : Sacrificed O e s queries) (hqueries : ∀ q ∈ queries, q ∈ queries') :
    Sacrificed O e s queries' where
  layout := h.layout
  products := h.products
  context := h.context
  history := h.history
  holds := h.holds
  sound := fun hbatched pads hs j hfirst hlast =>
    (h.sound hbatched pads hs j hfirst hlast).imp id fun ⟨tau, hsampled, hmem⟩ =>
      ⟨tau, hsampled.mono rfl (List.prefix_refl _) (List.prefix_refl _) hqueries, hmem⟩

/-- What the sacrifices leave from a first state to a second and from the second to a third,
they leave from the first to the third. -/
theorem Sacrificed.trans {a b c : Exchange} {queries : List blake3.Query}
    (hab : Sacrificed O a b queries) (hbc : Sacrificed O b c queries) :
    Sacrificed O a c queries where
  layout := hbc.layout.trans hab.layout
  products := hab.products.trans hbc.products
  context := hbc.context.trans hab.context
  history := hab.history.trans hbc.history
  holds := fun pads hc => hab.holds pads (hbc.holds pads hc)
  sound := by
    intro hbatched pads hc j hfirst hlast
    by_cases hj : j < b.products
    · rcases hab.sound hbatched pads (hbc.holds pads hc) j hfirst hj with
        htriple | ⟨tau, hsampled, hmem⟩
      · exact .inl htriple
      · exact .inr ⟨tau, hsampled.mono rfl (List.prefix_refl _) hbc.history fun _ hq => hq,
          hmem⟩
    · rcases hbc.sound (by rw [hab.layout]; exact hbatched) pads hc j (by omega) hlast with
        htriple | ⟨tau, hsampled, hmem⟩
      · rw [hab.layout] at htriple
        exact .inl htriple
      · rw [hab.layout] at hmem
        exact .inr ⟨tau, hsampled.mono hab.context hab.history (List.prefix_refl _)
          fun _ hq => hq, hmem⟩

/-! ## A multiplication -/

/-- **The sacrifice of a multiplication, with its challenge as what the exchange sampled.**
Without a batch, a multiplication samples the challenge of its product's sacrifice. For pads
that the forms after it hold of, *either* the product's triple is right, *or* the challenge is
in the set of the sacrifice. -/
theorem sampled_of_mul {left right : Affine} {e last : Exchange} {product : Affine}
    (h : (Pallas.mul left right).result O e = .ok (product, last))
    (hbatched : e.layout.batched = false) :
    ∃ tau : Fp, SampledBetween O e last (asked (Pallas.mul left right) O e) tau
      ∧ ∀ pads, last.Holds pads →
        Pallas.TripleAt pads (e.layout.productStart e.products)
          ∨ tau ∈ Pallas.sacrificeSet pads (e.layout.productStart e.products) := by
  unfold Pallas.mul at h
  rw [Step.result_bind, Step.result_get] at h
  dsimp only at h
  split at h
  · obtain ⟨_, state, hrefuse, -⟩ := Step.of_result_bind h
    rw [Step.result_refuse] at hrefuse
    exact absurd hrefuse (by simp)
  · rename_i hfull
    obtain ⟨_, s1, hset, h⟩ := Step.of_result_bind h
    have hset' := hset
    rw [Pallas.result_set, Except.ok.injEq, Prod.mk.injEq] at hset
    obtain ⟨formed, s2, hproduct, h⟩ := Step.of_result_bind h
    simp only [hbatched, Bool.not_false, ↓reduceIte] at h
    obtain ⟨_, s3, hsacrifice, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨tau, after, htau, hsound⟩ := Pallas.tripleAt_or_mem_of_sacrifice hsacrifice
    obtain ⟨hx, -, hquery⟩ := pallasChallenge_state O htau
    have hgrows := (recorded_pallasMaskedProduct _ _ _).grows O s1 _ s2 hproduct
    rw [← hset.2] at hgrows
    refine ⟨tau, ⟨s2.transcript, hgrows.1, hgrows.2, ?_, ?_, hx⟩, fun pads hholds =>
      hsound pads (by rw [h.2]; exact hholds)⟩
    · rw [← h.2]
      exact ((recorded_pallasSacrifice _).grows O s2 _ s3 hsacrifice).2
    · unfold Pallas.mul
      rw [asked_get_bind]
      dsimp only
      simp only [hfull, ↓reduceIte]
      refine mem_asked_bind_right hset' (mem_asked_bind_right hproduct ?_)
      simp only [hbatched, Bool.not_false, ↓reduceIte]
      refine mem_asked_bind_left ?_
      unfold Pallas.sacrifice
      exact mem_asked_bind_left hquery

/-- A multiplication, as what the sacrifices leave. -/
theorem Sacrificed.of_mul {left right : Affine} {e last : Exchange} {product : Affine}
    (h : (Pallas.mul left right).result O e = .ok (product, last)) :
    Sacrificed O e last (asked (Pallas.mul left right) O e) := by
  obtain ⟨hproducts, hlayout, ⟨added, hchecks, -⟩, -, -⟩ := Pallas.of_mul h
  obtain ⟨hcontext, hhistory⟩ := (recorded_pallasMul left right).grows O e _ last h
  refine ⟨hlayout, by omega, hcontext, hhistory, fun pads hs check hcheck =>
    hs check (by rw [hchecks]; exact Array.mem_append_left _ hcheck), ?_⟩
  intro hbatched pads hholds j hfirst hlast
  obtain rfl : j = e.products := by omega
  obtain ⟨tau, hsampled, hsound⟩ := sampled_of_mul h hbatched
  exact (hsound pads hholds).imp id fun hmem => ⟨tau, hsampled, hmem⟩

/-! ## The gate sumcheck -/

/-- **The terminal products of the gate sumcheck, as what the sacrifices leave.** -/
theorem sacrificed_of_gateProducts {r : Relation} {state : Affine × Array Fp}
    {e last : Exchange} {res : List Fp × Array Affine}
    (h : (gateProducts r state).result O e = .ok (res, last)) :
    Sacrificed O e last (asked (gateProducts r state) O e) := by
  suffices hgen : ∀ queries : List blake3.Query,
      (∀ q ∈ asked (gateProducts r state) O e, q ∈ queries) → Sacrificed O e last queries from
    hgen _ fun _ hq => hq
  intro queries hqueries
  unfold gateProducts at h hqueries
  obtain ⟨found, before, hterminal, h⟩ := Step.of_result_bind h
  obtain ⟨u, state', hconstrain, h⟩ := Step.of_result_bind h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  have hc := Pallas.of_constrain hconstrain
  have hgrows := (recorded_pallasConstrain _).grows O before _ state' hconstrain
  rw [h.2] at hc hgrows
  have hloop := result_forIn_cut (O := O)
    (P := fun _ (_ : Array Affine × Affine) (s : Exchange) => Sacrificed O e s queries)
    _ _ ?_ (.refl e queries) hterminal
  · exact hloop.trans (.of_same hc.2.2.2 hc.2.2.1 hgrows fun pads hs check hcheck =>
      hs check (by rw [hc.1]; exact Array.mem_push_of_mem _ hcheck))
  · intro k hk b s res s' hinv hbefore hturn hasks
    obtain ⟨first, g0, hfirst, hres⟩ := Step.of_result_bind hturn
    obtain ⟨inner, s3, hinner, hres⟩ := Step.of_result_bind hres
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hres
    refine ⟨_, hres.1.symm, ?_⟩
    rw [← hres.2]
    refine hinv.trans (Sacrificed.trans (.of_reads (Pallas.reads_of_message hfirst)
      (recorded_pallasMessage.grows O s _ g0 hfirst)) ?_)
    refine result_forIn_cut (O := O)
      (P := fun _ (_ : Array Affine × Affine) (s : Exchange) => Sacrificed O g0 s queries)
      _ _ ?_ (.refl g0 queries) hinner
    intro k' hk' c state res' state' hinv' hbefore' hturn' hasks'
    obtain ⟨factor, t1, hfactor, hres'⟩ := Step.of_result_bind hturn'
    obtain ⟨multiplied, t2, hmul, hres'⟩ := Step.of_result_bind hres'
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hres'
    refine ⟨_, hres'.1.symm, ?_⟩
    rw [← hres'.2]
    exact hinv'.trans (Sacrificed.trans (.of_reads (Pallas.reads_of_message hfactor)
        (recorded_pallasMessage.grows O state _ t1 hfactor))
      ((Sacrificed.of_mul hmul).mono fun q hq => hqueries q (mem_asked_bind_left
        (hasks q (mem_asked_bind_right hfirst (mem_asked_bind_left
          (hasks' q (mem_asked_bind_right hfactor (mem_asked_bind_left hq)))))))))

/-- **The gate sumcheck, as what the sacrifices leave.** Its rounds multiply nothing, and its
terminal products have their sacrifices. -/
theorem sacrificed_of_gateRounds {r : Relation} {claim : Affine} {e last : Exchange}
    {res : List Fp × Array Affine}
    (h : (Pallas.gateRounds r claim).result O e = .ok (res, last)) :
    Sacrificed O e last (asked (Pallas.gateRounds r claim) O e) := by
  rw [gateRounds_eq] at h ⊢
  obtain ⟨found, middle, hbefore, hterminal⟩ := Step.of_result_bind h
  exact (Sacrificed.of_reads (of_gateRoundsBefore hbefore).2
      ((recorded_gateRoundsBefore r claim _).grows O e _ middle hbefore)).trans
    ((sacrificed_of_gateProducts hterminal).mono fun q hq => mem_asked_bind_right hbefore hq)

end PQZcash.Hinoki.Composition
