module

public import PQZcash.Hinoki.ZK.Replay

@[expose] public section

/-!
# The final claim of the Recovery replay, from local facts about the honest prover

`Recovery.Obligations` asks two things of trace packing: every clear word has trace zero
(`trace_zero`), and the committed vector satisfies the packed claim of the replay (`claim`). This
file reduces both, for the replay `Recovery.replay` of `Replay.lean`, to facts about single steps
of the honest prover.

## The finding on which the file rests

The packed claim `ℓ D = t` needs trace packing alone. For any incoming claim, true or false, the
weights and the target that `trace_packing::reduce` returns agree on the committed vector, when
the prover computed its words from that incoming claim (`Trace.reduce_packed_capstone`). The
earlier reductions matter for `trace_zero`: a clear word has trace zero exactly when the incoming
claim holds (`Checks.tr_clearWord`). So the chain of correction identities in `notes/schedule.md`
section (c) is the proof of `trace_zero`, not of `claim`.

## The local hypotheses

* `DataLayout P C M`: the committed vector is the words `C.words`, the masks `C.masks`, and then the
  seeds, the blind and its square of trace packing (`pcs/mod.rs:234-243`, `:256-270`).
* `TraceClear P C M R ν Satisfies`: the clear words of trace packing are `traceClear`, the words
  that `trace_packing.rs:87-115` computes from the public incoming claim, the committed witness
  words and the committed masks.
* `IncomingHolds P C M R ν Satisfies`: before trace packing, the incoming claim holds for the
  committed words and masks. This one is not about a single step. It is the composite of the
  identities 1 to 7 of `notes/schedule.md` section (c). No theorem of this file derives it.
  `ClaimLocal.lean` derives it for every profile from hypotheses on single steps.

## What is proved

* `replay_claim_capstone`: `DataLayout` and `TraceClear` give `Obligations.claim`.
* `replay_trace_zero`: `TraceClear`, `IncomingHolds` and a trace-dual basis give
  `Obligations.trace_zero`.
* `LocalFacts.obligations` collects these.
* `reach_labels` and `reach_prev` are general facts about `Schedule.Reach`: the records and the
  draws follow the schedule by position, and a reachable state comes from the state before the
  previous step by one record and one draw. The proof of `IncomingHolds` in `ClaimLocal.lean`
  and its instances use them.

## What is not proved

* `IncomingHolds`, in this file. `Checks.lean` has the correction identity of each step that the
  replay models. `ClaimChain.lean` and `ClaimLocal.lean` compose them for every profile, and derive
  `IncomingHolds` from `StepFacts`. See the module docstring of `ClaimLocal.lean` for what those
  hypotheses still contain. `MasksLayout` and `maskWordsOf` state how the mask words are tied to the
  draws by position, for that proof.
* `Checks.DualBasis`, which is a hypothesis here. `TraceBasis.lean` shows that a trace-dual basis
  with 128 lanes exists, and `RustBasis.dualBasis` proves it for the basis of the Rust.
* That `Recovery.replay` is the Rust verifier. See the module docstring of `Replay.lean`.
-/

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Oracle PQZcash.Fields Schedule Checks

/-! ## The last step of a completed run -/

section Reach

variable {Φ Γ : Type} {𝔖 : Sorts Φ Γ} [𝔖.Finite] {L : Type} {kind : L → Kind Φ Γ}
  {Stmt Wit HC Hd Pins Why Data : Type} [AddCommGroup Data] [Module 𝔖.B Data]
  {M : ProverModel 𝔖 kind Stmt Wit Hd Pins Data} {R : Replay 𝔖 kind Stmt HC Hd Pins Why Data}
  {ν : Laws 𝔖 HC} {Satisfies : Stmt → Wit → Prop} {sch : List L}

/-- The steps that remain in a reachable state are a suffix of the schedule. -/
theorem reach_suffix {r : List L} {q : Pub 𝔖 kind Stmt Hd Pins} {t : Sec 𝔖 kind Wit}
    (h : Reach M R ν Satisfies sch r q t) : r <:+ sch := by
  induction h with
  | start _ _ _ => exact List.suffix_refl _
  | step _ _ _ ih => exact (List.suffix_cons _ _).trans ih

/-- **The log and the draws follow the schedule by position.** In a reachable state the labels of
the records, and the labels of the draws, are the steps done so far: with the remaining steps they
make up the schedule. So a record is found by its position, and labels need not be distinct. -/
theorem reach_labels {r : List L} {q : Pub 𝔖 kind Stmt Hd Pins} {t : Sec 𝔖 kind Wit}
    (h : Reach M R ν Satisfies sch r q t) :
    q.events.map Sigma.fst ++ r = sch ∧ t.pads.map Sigma.fst ++ r = sch := by
  induction h with
  | start _ _ _ => exact ⟨rfl, rfl⟩
  | step _ _ hdone ih =>
    obtain ⟨v, e, -, -, -, rfl, rfl⟩ := step_done hdone
    simpa [Log.push, Priv.push] using ih

/-- **The step before a reachable state.** If the schedule is `pre ++ l :: r`, a reachable state
with `r` remaining is a reachable state before `l` with one more record, which `Kind.Sent`
describes, and one more draw. Labels need not be distinct: the position fixes the step. -/
theorem reach_prev {pre r : List L} {l : L} (hsch : sch = pre ++ l :: r)
    {q : Pub 𝔖 kind Stmt Hd Pins} {t : Sec 𝔖 kind Wit} (h : Reach M R ν Satisfies sch r q t) :
    ∃ q₀ t₀ v c e, Reach M R ν Satisfies sch (l :: r) q₀ t₀ ∧ M.clear l q₀ t₀ = some v ∧
      (kind l).Sent (R.rule l) q₀ v c e ∧ q = q₀.push [⟨l, e⟩] ∧ t = t₀.push ⟨l, c.1⟩ := by
  generalize hr : r = r' at h
  cases h with
  | start _ _ _ =>
    subst hr
    have hlen := congrArg List.length hsch
    simp only [List.length_append, List.length_cons] at hlen
    omega
  | @step l' _ q₀ _ t₀ _ c h₀ _ hdone =>
    subst hr
    obtain ⟨s, hs⟩ := reach_suffix h₀
    obtain rfl : l' = l := by
      have := (List.append_inj' (hs.trans hsch) (by simp)).2
      simpa using this
    obtain ⟨v, e, hv, -, hsent, rfl, rfl⟩ := step_done hdone
    exact ⟨q₀, t₀, v, c, e, h₀, hv, hsent, rfl, rfl⟩

/-- **A completed run ended with the last step of the schedule.** This is `reach_prev` with no
step remaining. -/
theorem reach_last {pre : List L} {l : L} (hsch : sch = pre ++ [l])
    {q : Pub 𝔖 kind Stmt Hd Pins} {t : Sec 𝔖 kind Wit} (h : Reach M R ν Satisfies sch [] q t) :
    ∃ q₀ t₀ v c e, Reach M R ν Satisfies sch [l] q₀ t₀ ∧ M.clear l q₀ t₀ = some v ∧
      (kind l).Sent (R.rule l) q₀ v c e ∧ q = q₀.push [⟨l, e⟩] ∧ t = t₀.push ⟨l, c.1⟩ :=
  reach_prev hsch h

end Reach

/-! ## The local hypotheses -/

section Claim

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Pins Why : Type} {p : Profile}

omit [Fintype Fp] [Fintype Fq2] in
/-- The schedule ends with trace packing. -/
theorem schedule_eq_append_trace (p : Profile) : ∃ pre, schedule p = pre ++ [Label.trace] :=
  ⟨.slack :: (pallasSteps p ++ bridgeSteps p ++ reductionSteps p ++
    ((if 0 < p.gateLog then [.gateBatch] else []) ++ [.gateClaim] ++
      (List.range p.productLog).map .gateRound ++
      [.gateChildren, .gateEta, .gateFinish, .bindingSeed, .batchBeta] ++
      (List.range p.logBits).map .openingRound)), by simp [schedule, ringSwitchSteps]⟩

/-- **The honest prover's view of the committed vector before trace packing**: the packed witness
words and the mask words, as functions of the statement, the witness and the draws so far. -/
structure Committed (p : Profile) (words : ℕ) (Fp Fq2 Stmt Wit : Type) [Field Fp] [DecidableEq Fp]
    [Field Fq2] [DecidableEq Fq2] where
  /-- The packed witness words. -/
  words : Stmt → Wit → List (PadEv (sorts Fp Fq2) (kind p)) → Fin words → F128
  /-- The mask words of the product trees, the binary gates and the opening rounds. -/
  masks : Stmt → Wit → List (PadEv (sorts Fp Fq2) (kind p)) → Fin p.maskWords → F128

/-! ### The mask words by position -/

/-- The six committed words of a triple: the factors, their product, the alternate factors and
their product (`transcript_masks.rs:55-61`). The two products are derived, not drawn. -/
def tripleWords (w : Triple.Factors F128) : List F128 :=
  [w.1.1, w.1.2, w.1.1 * w.1.2, w.2.1, w.2.2, w.2.1 * w.2.2]

omit [Fintype Fp] [Fintype Fq2] in
/-- The words that a draw gives to the rounds of the product trees. -/
def roundWords : PadEv (sorts Fp Fq2) (kind p) → List F128
  | ⟨.gkrRound _ _, u⟩ => [u 0, u 1]
  | _ => []

omit [Fintype Fp] [Fintype Fq2] in
/-- The words that a draw gives to the triples of the product trees. -/
def gkrTripleWords : PadEv (sorts Fp Fq2) (kind p) → List F128
  | ⟨.gkrChildren _, w⟩ => tripleWords w
  | _ => []

omit [Fintype Fp] [Fintype Fq2] in
/-- The words that a draw gives to the binary gates and to the opening rounds. -/
def tailWords : PadEv (sorts Fp Fq2) (kind p) → List F128
  | ⟨.gateClaim, u⟩ => [u 0]
  | ⟨.gateRound _, u⟩ => [u 0, u 1]
  | ⟨.gateChildren, w⟩ => tripleWords w
  | ⟨.openingRound _, u⟩ => [u 0, u 1]
  | _ => []

omit [Fintype Fp] [Fintype Fq2] in
/-- The pair of factors that a draw adds when the layers of the product trees are checked at one
point: the pads of the two children of a layer, and the pads of the two evaluations, which are
the factors of the last node. -/
def kidPairs : PadEv (sorts Fp Fq2) (kind p) → List (F128 × F128)
  | ⟨.gkrKids _, u⟩ => [(u 0, u 1)]
  | ⟨.gkrEvals, u⟩ => [(u 0, u 1)]
  | _ => []

omit [Fintype Fp] [Fintype Fq2] in
/-- Pair `i` of the factors of a list of draws, or zeros. -/
def kidWord (pads : List (PadEv (sorts Fp Fq2) (kind p))) (i : ℕ) : F128 × F128 :=
  (pads.flatMap kidPairs).getD i (0, 0)

omit [Fintype Fp] [Fintype Fq2] in
/-- The values of the product of the layers at the nodes: at each of the
`2 * (rowsLog + 1) + 1` nodes, the product of the two values interpolated from the factors
(`prepare`, `transcript_masks.rs:198-222` of `zakura-core/common` pull request 1474 at
`3d36b750e`). The Rust writes the product of the two factors at the first `rowsLog + 2` nodes,
which is the same value when the nodes are distinct (`Interpolated.products_low`). -/
def kidProducts (pads : List (PadEv (sorts Fp Fq2) (kind p))) :
    Fin (2 * (p.rowsLog + 1) + 1) → F128 :=
  Interpolated.products p.treeNodes (fun i => (kidWord pads i).1) fun i => (kidWord pads i).2

omit [Fintype Fp] [Fintype Fq2] in
/-- The words of the products of the layers of the product trees: the triples of the layers in
the order of the draws. When the layers are checked at one point (`Profile.pointTrees`): the
left factors, the right factors, then the values of the product at the nodes (`words`,
`transcript_masks.rs:110-117` at `3d36b750e`). These are not in the order of the draws: each
draw adds one left and one right factor. -/
def treeMaskWords (pads : List (PadEv (sorts Fp Fq2) (kind p))) : List F128 :=
  if p.pointTrees then
    (pads.flatMap kidPairs).map Prod.fst ++ (pads.flatMap kidPairs).map Prod.snd ++
      List.ofFn (kidProducts pads)
  else pads.flatMap gkrTripleWords

omit [Fintype Fp] [Fintype Fq2] in
/-- **The mask words of a list of draws, in the order of the Rust layout**
(`transcript_masks.rs:18-61`, `pcs/mod.rs:198-232`): the round words of all layers of the product
trees, then the words of the products of the layers (`treeMaskWords`), then the words of the
binary gates and of the opening rounds. Within a region the order is the order of the draws,
except for the products of layers checked at one point. -/
def maskWordsOf (pads : List (PadEv (sorts Fp Fq2) (kind p))) : List F128 :=
  pads.flatMap roundWords ++ treeMaskWords pads ++ pads.flatMap tailWords

omit [Fintype Fp] [Fintype Fq2] in
/-- **The mask words are the drawn pads, by position.** Mask word `k` of the committed vector is
entry `k` of `maskWordsOf` of the draws. No theorem of this file uses it. -/
def MasksLayout {words : ℕ} (C : Committed p words Fp Fq2 Stmt Wit) : Prop :=
  ∀ x w pads (k : Fin p.maskWords), C.masks x w pads k = (maskWordsOf pads).getD k 0

omit [Fintype Fp] [Fintype Fq2] in
/-- The clear words of trace packing for the incoming claim `c`, the witness words `w` and the mask
words `mask`, as `trace_packing.rs:87-115` computes them: the mask part, `rho` on each set bit of
the target, and the tensor slices of the witness words (`ring_switch/mod.rs:594-619`). -/
def traceClear (P : Compiled p Fp Fq2 Stmt Hd Pins) (c : Incoming p P.witnessWords)
    (w : Fin P.witnessWords → F128) (mask : Fin p.maskWords → F128) : Fin p.lanes → F128 :=
  Trace.clearWord P.coord P.basis P.dual c.lane P.rho c.target (∑ k, mask k * c.maskWeight k)
    (Trace.slices P.coord c.wordWeight w)

/-- The incoming claim holds for the witness words `w` and the mask words `mask`: the target is
the mask words with their weights plus the witness bits with the weights `wordWeight j * lane k`
(`trace_packing.rs:71-78`). -/
def Incoming.Holds {words : ℕ} (c : Incoming p words) (coord : F128 → Fin p.lanes → F128)
    (w : Fin words → F128) (mask : Fin p.maskWords → F128) : Prop :=
  c.target = ∑ k, mask k * c.maskWeight k + ∑ j, ∑ k, c.wordWeight j * c.lane k * coord (w j) k

variable {P : Compiled p Fp Fq2 Stmt Hd Pins}
  {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords)}
  {R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why (Data p P.witnessWords)}
  {ν : Laws (sorts Fp Fq2) HC} {Satisfies : Stmt → Wit → Prop}
  {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}

omit [Fintype Fp] [Fintype Fq2] in
/-- **The layout of the committed vector** (`pcs/mod.rs:234-243`, `:256-270`). When the last draw
is that of trace packing, the vector is the witness words and the mask words of `C` for the
earlier draws, then the seeds, the blind, and the square of the blind as a derived word. -/
def DataLayout (P : Compiled p Fp Fq2 Stmt Hd Pins) (C : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords)) : Prop :=
  ∀ x w pads (u : (Fin p.lanes → F128) × F128),
    M.data x w (pads ++ [(⟨Label.trace, u⟩ : PadEv (sorts Fp Fq2) (kind p))]) =
      Trace.committed (C.words x w pads) (C.masks x w pads) ⟨u.1, u.2, u.2 ^ 2⟩

/-- **The clear words of trace packing** (`trace_packing.rs:87-115`). On every reachable state
before trace packing, the prover's clear words are `traceClear` for the incoming claim that the
replay computes from the log, and the committed words and masks. -/
def TraceClear
    (P : Compiled p Fp Fq2 Stmt Hd Pins) (C : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords))
    (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why (Data p P.witnessWords))
    (ν : Laws (sorts Fp Fq2) HC) (Satisfies : Stmt → Wit → Prop) : Prop :=
  ∀ {r q t}, Reach M R ν Satisfies (schedule p) (.trace :: r) q t →
    M.clear .trace q t = some (traceClear P (incoming P q.reg q.events)
      (C.words q.reg.stmt t.wit t.pads) (C.masks q.reg.stmt t.wit t.pads))

/-- **The claim before trace packing holds.** On every reachable state before trace packing, the
incoming claim of the replay holds for the committed words and masks. This is the composite of the
reductions before trace packing: identities 1 to 7 of `notes/schedule.md` section (c). It is a
hypothesis of `replay_trace_zero`, and it is not local. -/
def IncomingHolds
    (P : Compiled p Fp Fq2 Stmt Hd Pins) (C : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords))
    (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why (Data p P.witnessWords))
    (ν : Laws (sorts Fp Fq2) HC) (Satisfies : Stmt → Wit → Prop) : Prop :=
  ∀ {r q t}, Reach M R ν Satisfies (schedule p) (.trace :: r) q t →
    (incoming P q.reg q.events).Holds P.coord (C.words q.reg.stmt t.wit t.pads)
      (C.masks q.reg.stmt t.wit t.pads)

/-! ## The packed claim -/

omit [Fintype Fp] [Fintype Fq2] in
/-- The replay reads a log that ends with trace packing: the claim of the log before it, and the
transcript of the last record. -/
theorem final_push (P : Compiled p Fp Fq2 Stmt Hd Pins)
    (q : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins)
    (e : (kind p .trace).Record (sorts Fp Fq2)) :
    final P (q.push [⟨.trace, e⟩]) = some (incoming P q.reg q.events, traceParts _ e) := by
  simp [final, Log.push, asTrace]

omit [Fintype Fp] [Fintype Fq2] in
/-- The weight of the last committed word, the square of the blind, is `1`
(`trace_packing.rs:158`). -/
theorem packedWeights_last (P : Compiled p Fp Fq2 Stmt Hd Pins) (c : Incoming p P.witnessWords)
    (tr : Trace.Transcript (Fin p.lanes) F128) :
    packedWeights P c tr (.inr (.inr (.inr 1))) = 1 :=
  rfl

/-- **The final claim of the replay, from two local facts.** Let the committed vector have the
layout `DataLayout`, and let the clear words of trace packing be `traceClear` (`TraceClear`). Then
on every reachable final state the committed vector satisfies the packed claim of `replay`. This
is `Obligations.claim`. The proof is `Trace.reduce_packed_capstone` for the last record. It does
not use that the incoming claim holds. -/
theorem replay_claim_capstone {header : Stmt → HC → Hd} (hdata : DataLayout P C M)
    (hclear : TraceClear P C M (replay (Why := Why) P header) ν Satisfies)
    {q : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins} {t : Sec (sorts Fp Fq2) (kind p) Wit}
    (h : Reach M (replay (Why := Why) P header) ν Satisfies (schedule p) [] q t) :
    (replay (Why := Why) P header).query q (M.data q.reg.stmt t.wit t.pads) =
      (replay (Why := Why) P header).target q := by
  obtain ⟨pre, hpre⟩ := schedule_eq_append_trace p
  obtain ⟨q₀, t₀, v, c, e, h₀, hv, hsent, rfl, rfl⟩ := reach_last hpre h
  -- The record is the honest transcript for the clear words `v` and the draws `c.1`.
  obtain ⟨δ, η, hδ, hη, rfl⟩ := hsent
  obtain rfl : c.2.1 = δ := Result.done.inj hδ
  obtain rfl : c.2.2 0 = η := Result.done.inj hη
  have hfinal := final_push P q₀ (Trace.honest v c.1 c.2.1 (c.2.2 0), c.2)
  obtain rfl := Option.some.inj ((hclear h₀).symm.trans hv)
  simp only [replay, hfinal]
  simp only [Log.push, Priv.push, hdata q₀.reg.stmt t₀.wit t₀.pads c.1, dotMap_apply,
    packedWeights]
  exact Trace.reduce_packed_capstone (t := Trace.honest _ c.1 c.2.1 (c.2.2 0))
    (m := ⟨c.1.1, c.1.2, c.1.2 ^ 2⟩) P.coord P.basis P.dual
    (incoming P q₀.reg q₀.events).lane P.rho (incoming P q₀.reg q₀.events).target
    (incoming P q₀.reg q₀.events).wordWeight (C.words q₀.reg.stmt t₀.wit t₀.pads)
    (incoming P q₀.reg q₀.events).maskWeight (C.masks q₀.reg.stmt t₀.wit t₀.pads) rfl rfl rfl

/-! ## Trace zero -/

/-- **Trace zero from the incoming claim.** Let the clear words of trace packing be `traceClear`,
let the incoming claim hold before trace packing (`IncomingHolds`), and let the basis parameters
be a trace-dual basis. Then every clear word has trace zero. This is `Obligations.trace_zero`. -/
theorem replay_trace_zero (D : DualBasis 128 P.coord P.basis P.dual P.rho)
    (hclear : TraceClear P C M R ν Satisfies) (hholds : IncomingHolds P C M R ν Satisfies)
    {r : List Label} {q : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins}
    {t : Sec (sorts Fp Fq2) (kind p) Wit} {z : Fin p.lanes → F128}
    (h : Reach M R ν Satisfies (schedule p) (.trace :: r) q t) (hz : M.clear .trace q t = some z)
    (i : Fin p.lanes) : Trace.tr 128 (z i) = 0 := by
  obtain rfl := Option.some.inj ((hclear h).symm.trans hz)
  exact tr_clearWord_eq_zero F128.card D _ _ _ _ _ (hholds h) i

/-! ## The obligations and the capstone -/

/-- **The facts about the honest prover that give `Obligations` for the Recovery replay.**
`basis`, `data` and `trace_clear` are local. `incoming_holds` is the composite of the reductions
before trace packing, and `StepFacts.localFacts` of `ClaimLocal.lean` derives it from hypotheses
on single steps. The remaining fields are the fields of `Obligations` about definedness and
widths, unchanged. -/
structure LocalFacts
    (P : Compiled p Fp Fq2 Stmt Hd Pins) (C : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords))
    (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why (Data p P.witnessWords))
    (ν : Laws (sorts Fp Fq2) HC) (Satisfies : Stmt → Wit → Prop) : Prop where
  /-- The basis parameters are a trace-dual basis. -/
  basis : DualBasis 128 P.coord P.basis P.dual P.rho
  /-- The layout of the committed vector. -/
  data : DataLayout P C M
  /-- The clear words of trace packing. -/
  trace_clear : TraceClear P C M R ν Satisfies
  /-- The claim before trace packing holds. -/
  incoming_holds : IncomingHolds P C M R ν Satisfies
  /-- The clear values of each step are defined. -/
  defined : ∀ {l r q t}, Reach M R ν Satisfies (schedule p) (l :: r) q t → (M.clear l q t).isSome
  /-- Each clear column sum fits its width. -/
  columns_fit : ∀ {r q t} {v : Fin p.columns → ℕ},
    Reach M R ν Satisfies (schedule p) (.columns :: r) q t → M.clear .columns q t = some v →
      ∀ i, v i < 2 ^ p.columnBits
  /-- Each clear column fold fits its width. -/
  folds_fit : ∀ {r q t} {v : Fin p.folds → ℕ},
    Reach M R ν Satisfies (schedule p) (.folds :: r) q t → M.clear .folds q t = some v →
      ∀ i, v i < 2 ^ p.foldBits
  /-- The quotient of the lifted Pallas equation fits its width. -/
  pallas_quotient_fits : ∀ {r q t} {v : Fin 1 → ℕ},
    Reach M R ν Satisfies (schedule p) (.pallasQuotient :: r) q t →
      M.clear .pallasQuotient q t = some v → ∀ i, v i < 2 ^ p.quotientBits
  /-- The three quotients of the fingerprints fit their width. -/
  fingerprint_quotients_fit : ∀ {r q t} {v : Fin 3 → ℕ},
    Reach M R ν Satisfies (schedule p) (.fingerprintQuotients :: r) q t →
      M.clear .fingerprintQuotients q t = some v → ∀ i, v i < 2 ^ p.quotientBits
  /-- The two quotients of the coordinates fit their width. -/
  coordinate_quotients_fit : ∀ {r q t} {v : Fin 2 → ℕ},
    Reach M R ν Satisfies (schedule p) (.coordinateQuotients :: r) q t →
      M.clear .coordinateQuotients q t = some v → ∀ i, v i < 2 ^ p.quotientBits

/-- `LocalFacts` for the Recovery replay give `Obligations`: `claim` by `replay_claim_capstone`
and `trace_zero` by `replay_trace_zero`. -/
theorem LocalFacts.obligations {header : Stmt → HC → Hd}
    (H : LocalFacts P C M (replay (Why := Why) P header) ν Satisfies) :
    Obligations M (replay (Why := Why) P header) ν Satisfies where
  defined := H.defined
  columns_fit := H.columns_fit
  folds_fit := H.folds_fit
  pallas_quotient_fits := H.pallas_quotient_fits
  fingerprint_quotients_fit := H.fingerprint_quotients_fit
  coordinate_quotients_fit := H.coordinate_quotients_fit
  trace_zero := replay_trace_zero H.basis H.trace_clear H.incoming_holds
  claim := replay_claim_capstone H.data H.trace_clear

end Claim

end PQZcash.Hinoki.ZK.Recovery
