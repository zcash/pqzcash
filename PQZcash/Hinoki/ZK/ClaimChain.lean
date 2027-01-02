module

public import PQZcash.Hinoki.ZK.Claim

@[expose] public section

/-!
# The clear run of the Recovery replay and the masks of each step

`Claim.lean` leaves one hypothesis that is not about a single step: `IncomingHolds`, the claim
before trace packing. This file is the first half of its proof, for every profile. It removes
the masks. The verifier of `Replay.lean` keeps its claims as affine forms in the mask words. On
the committed mask words these forms take the values of a run on the prover's clear messages.
`ClaimLocal.lean` is the second half: it shows that the clear run ends in a true claim about the
committed bits.

## Objects

* `Count`, `Ok`: where a step stands. `Count` counts the mask words drawn and the reductions
  closed. `Ok p σ l` says what the counts are before step `l`.
* `CState`, `cstep`, `clearFold`: the clear run. It is the computation of `Replay.vstep` on field
  elements, where each masked message of the log is replaced by the message plus the pad of its
  draw. It is a function of the log and the draws. No prover model enters it.
* `Compat p pads mask`: the mask words `mask` hold the words of the draws `pads` at the offsets
  of `maskWordsOf`. Words not yet drawn are free.
* `Inv p σ pads s c`: the invariant. On every `mask` with `Compat`, each form of the verifier's
  state `s` has the value of the clear state `c`, every recorded check of a sacrificed product
  vanishes, and the two targets of the opening sumcheck differ by the inherited mask claim.
* `StepOk`: what `Inv` asks of a record. The children of a layer and the terminals of the
  binary gates ask that the two clear values multiply to the clear claim. When the layers are
  checked at one point (`Profile.pointTrees`), the two evaluations ask that the point is no
  node and that each is `Interpolated.normal` of the factors drawn plus its pad.

## What is proved

1. `sched_schedule`: `Ok` holds at every position of `schedule p`, for every profile.
2. `inv_step`: every step keeps `Inv`, for every profile and every label, given `Ok` and
   `StepOk`. The rounds, the join, the scalar of the gates, the two finishing steps, the batch
   and the opening rounds need no hypothesis. The proof of each is the identity of `Checks.lean`
   for that step, at the word indices that `Replay.vstep` uses. So these indices agree with
   `maskWordsOf` at every profile.

## What is not proved here

* That the clear values of a prover satisfy `StepOk`. `ClaimLocal.lean` takes it as the
  hypotheses `GkrProducts` and `GateProduct`.
* That the clear claims are sums over the committed bits. See `ClaimLocal.lean`.
* That `maskWordsOf` is the layout of the Rust. It is the reading of `Claim.lean`.
-/

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Oracle PQZcash.Fields Schedule Checks

/-! ## Where a step stands in the schedule -/

/-- What has been done before a step: the round words and the triple words of the product trees
drawn so far, the words of the binary gates, the opening rounds, and whether the three steps that
close a reduction have run. -/
@[ext]
structure Count where
  /-- Round words of the product trees drawn so far. -/
  rw : ℕ
  /-- Triple words of the product trees drawn so far. -/
  tw : ℕ
  /-- Words of the binary gates drawn so far. -/
  gw : ℕ
  /-- Opening rounds done. -/
  ow : ℕ
  /-- Occurrences of `gkrFinish`. -/
  fa : ℕ
  /-- Occurrences of `gateFinish`. -/
  fb : ℕ
  /-- Occurrences of `batchBeta`. -/
  fβ : ℕ
  /-- Occurrences of `trace`. -/
  tr : ℕ
  /-- Pairs of factors drawn for the layers of the product trees checked at one point. -/
  kw : ℕ

/-- Nothing done. -/
def Count.zero : Count := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The count after one more step. -/
def Count.bump (σ : Count) : Label → Count
  | .gkrRound _ _ => { σ with rw := σ.rw + 2 }
  | .gkrChildren _ => { σ with tw := σ.tw + 6 }
  | .gkrFinish => { σ with fa := σ.fa + 1 }
  | .gateClaim => { σ with gw := σ.gw + 1 }
  | .gateRound _ => { σ with gw := σ.gw + 2 }
  | .gateChildren => { σ with gw := σ.gw + 6 }
  | .gateFinish => { σ with fb := σ.fb + 1 }
  | .batchBeta => { σ with fβ := σ.fβ + 1 }
  | .openingRound _ => { σ with ow := σ.ow + 1 }
  | .trace => { σ with tr := σ.tr + 1 }
  | .gkrKids _ => { σ with kw := σ.kw + 1 }
  | .gkrEvals => { σ with kw := σ.kw + 1 }
  | .gkrFinishPoint => { σ with fa := σ.fa + 1 }
  | _ => σ

/-- The count after the steps `ls`. -/
def countOf (ls : List Label) : Count :=
  ls.foldl Count.bump Count.zero

/-- The count after one more step. -/
theorem countOf_concat (ls : List Label) (l : Label) :
    countOf (ls ++ [l]) = (countOf ls).bump l := by
  simp [countOf]

namespace Profile

/-- The round words of the layers of the product trees before layer `e`
(`transcript_masks.rs:18-24`). -/
def roundBase (p : Profile) (e : ℕ) : ℕ :=
  2 * ((List.range e).map fun e' => p.columnsLog + 2 + e').sum

/-- The round words are those of all `rowsLog + 1` layers. -/
theorem gkrRoundWords_eq (p : Profile) : p.gkrRoundWords = p.roundBase (p.rowsLog + 1) :=
  rfl

/-- One more layer adds two words for each of its rounds. -/
theorem roundBase_succ (p : Profile) (e : ℕ) :
    p.roundBase (e + 1) = p.roundBase e + 2 * (p.columnsLog + 2 + e) := by
  simp [roundBase, List.range_succ, Nat.mul_add]

/-- The round words before a layer grow with the layer. -/
theorem roundBase_mono (p : Profile) {a b : ℕ} (h : a ≤ b) : p.roundBase a ≤ p.roundBase b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact ih.trans (by rw [roundBase_succ]; exact Nat.le_add_right _ _)

end Profile

/-- What a step needs from the steps before it, in terms of their `Count`. A round of a product
tree has room for its two words. The triples of layer `e` come after those of `e` layers. The
words of the binary gates start after none and its triples after the claim word and the round
words. The batch comes after both reductions and before the opening rounds, and trace packing
after every mask word. A step of rows 1 to 17 of `notes/schedule.md` comes before the end of the
product trees. When the layers are checked at one point (`Profile.pointTrees`), the masked
children of layer `e` come after those of `e` layers and the two evaluations after those of all
layers. The children with a sacrifice occur only without that flag. -/
def Ok (p : Profile) (σ : Count) : Label → Prop
  | .coordinateQuotients => σ.rw = 0 ∧ σ.gw = 0 ∧ σ.fa = 0
  | .gkrRound _ _ => σ.gw = 0 ∧ σ.rw + 2 ≤ p.gkrRoundWords ∧ σ.fa = 0
  | .gkrChildren e => σ.tw = 6 * e ∧ e ≤ p.rowsLog ∧ σ.fa = 0 ∧ p.pointTrees = false
  | .gkrKids e => σ.kw = e ∧ e ≤ p.rowsLog ∧ σ.fa = 0 ∧ p.pointTrees = true
  | .gkrEvals => σ.kw = p.rowsLog + 1 ∧ σ.fa = 0 ∧ p.pointTrees = true
  | .gkrFinishPoint => σ.fβ = 0
  | .gkrJoin _ => σ.fa = 0
  | .gkrFinish => σ.fβ = 0
  | .gateBatch => True
  | .gateClaim => σ.gw = 0 ∧ σ.ow = 0
  | .gateRound _ => 0 < σ.gw ∧ σ.gw + 2 ≤ 1 + 2 * p.productLog ∧ σ.ow = 0
  | .gateChildren => σ.gw = 1 + 2 * p.productLog ∧ σ.ow = 0
  | .gateEta => True
  | .gateFinish => True
  | .bindingSeed => True
  | .batchBeta => 0 < σ.fa ∧ 0 < σ.fb ∧ σ.ow = 0
  | .openingRound _ => 0 < σ.fβ ∧ σ.ow < p.logBits
  | .trace => σ.rw = p.gkrRoundWords ∧
      σ.tw = (if p.pointTrees then 0 else 6 * (p.rowsLog + 1)) ∧ σ.gw = p.gateWords ∧
      σ.ow = p.logBits ∧ 0 < σ.fa ∧ 0 < σ.fβ ∧ σ.tr = 0 ∧
      σ.kw = if p.pointTrees then p.rowsLog + 2 else 0
  | _ => σ.fa = 0

/-- Every step of the list `ls`, run from the count `σ`, has what `Ok` asks. -/
def Sched (p : Profile) : Count → List Label → Prop
  | _, [] => True
  | σ, l :: ls => Ok p σ l ∧ Sched p (σ.bump l) ls

/-- A list of steps is in order when its two parts are. -/
theorem sched_append (p : Profile) (σ : Count) (a b : List Label) :
    Sched p σ (a ++ b) ↔ Sched p σ a ∧ Sched p (a.foldl Count.bump σ) b := by
  induction a generalizing σ with
  | nil => simp [Sched]
  | cons l a ih => simp [Sched, ih, and_assoc]

/-- Two lists in order, the second from the count after the first, are in order together. -/
theorem Sched.append_of {p : Profile} {σ σ' : Count} {a b : List Label} (h1 : Sched p σ a)
    (h2 : a.foldl Count.bump σ = σ') (h3 : Sched p σ' b) : Sched p σ (a ++ b) :=
  (sched_append p σ a b).mpr ⟨h1, h2 ▸ h3⟩

/-- A step of a list in order has what `Ok` asks, at the count of the steps before it. -/
theorem Sched.ok {p : Profile} {σ : Count} {ls done r : List Label} {l : Label} (h : Sched p σ ls)
    (hls : done ++ l :: r = ls) : Ok p (done.foldl Count.bump σ) l := by
  subst hls
  exact ((sched_append p σ done (l :: r)).mp h).2.1

/-- The steps of rows 1 to 17 of `notes/schedule.md` that the replay does not read, and the
unused bits. -/
def Early : Label → Prop
  | .slack | .headerWork | .pallasLinear | .pallasRound _ | .terminalFactor _ _
  | .productOperands _ _ | .projection | .batchMix | .batchRound _ | .batchTerminal | .pallasFinal
  | .columns | .fp64Round _ | .context | .folds | .pallasQuotient | .fingerprintQuotients
  | .productPair _ _ | .pallasPoint | .pallasEvals => True
  | _ => False

/-- Early steps are in order before the end of the product trees, and leave the count. -/
theorem sched_early (p : Profile) (σ : Count) (hσ : σ.fa = 0) (ls : List Label)
    (h : ∀ l ∈ ls, Early l) : Sched p σ ls ∧ ls.foldl Count.bump σ = σ := by
  induction ls with
  | nil => exact ⟨trivial, rfl⟩
  | cons l ls ih =>
    have hl := h l (List.mem_cons_self ..)
    have ih' := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    have hb : σ.bump l = σ := by cases l <;> first | rfl | exact hl.elim
    have hok : Ok p σ l := by cases l <;> first | exact hσ | exact hl.elim
    refine ⟨⟨hok, ?_⟩, ?_⟩
    · rw [hb]
      exact ih'.1
    · rw [List.foldl_cons, hb]
      exact ih'.2

/-- The steps of the gate groups are early. -/
theorem early_terminalSteps (g : ℕ) (ds : List ℕ) : ∀ l ∈ terminalSteps g ds, Early l := by
  induction ds generalizing g with
  | nil => simp [terminalSteps]
  | cons d ds ih =>
    intro l hl
    simp only [terminalSteps, groupSteps, List.mem_append, List.mem_cons, List.mem_flatMap,
      List.mem_range, List.not_mem_nil, or_false] at hl
    rcases hl with (rfl | ⟨j, -, rfl | rfl⟩) | hl
    · trivial
    · trivial
    · trivial
    · exact ih _ l hl

/-- The steps of the masked Pallas reduction are early. -/
theorem early_pallasSteps (p : Profile) : ∀ l ∈ pallasSteps p, Early l := by
  intro l hl
  simp only [pallasSteps, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hl
  rcases hl with (((((rfl | rfl) | ⟨t, -, rfl⟩) | hl) | rfl) | hl) | rfl
  · trivial
  · trivial
  · trivial
  · exact early_terminalSteps _ _ l hl
  · trivial
  · split at hl
    · simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil,
        or_false] at hl
      rcases hl with (rfl | ⟨t, -, rfl⟩) | rfl <;> trivial
    · cases hl
  · trivial

/-- The steps of the bridge are early. -/
theorem early_bridgeSteps (p : Profile) : ∀ l ∈ bridgeSteps p, Early l := by
  intro l hl
  simp only [bridgeSteps, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hl
  rcases hl with (rfl | ⟨t, -, rfl⟩) | rfl <;> trivial

/-- The rounds of one layer of the product trees are in order when there is room for their
words, and add two round words each. -/
theorem sched_gkrRounds (p : Profile) (e m : ℕ) (σ : Count) (hg : σ.gw = 0) (hf : σ.fa = 0)
    (hr : σ.rw + 2 * m ≤ p.gkrRoundWords) :
    Sched p σ ((List.range m).map (Label.gkrRound e)) ∧
      ((List.range m).map (Label.gkrRound e)).foldl Count.bump σ =
        { σ with rw := σ.rw + 2 * m } := by
  induction m with
  | zero => exact ⟨trivial, rfl⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [List.range_succ, List.map_append, sched_append, List.foldl_append, h2]
    exact ⟨⟨h1, ⟨hg, by change σ.rw + 2 * m + 2 ≤ _; omega, hf⟩, trivial⟩, rfl⟩

/-- The rounds of the binary gates are in order after the claim word, and add two words each. -/
theorem sched_gateRounds (p : Profile) (m : ℕ) (σ : Count) (hg : 0 < σ.gw) (ho : σ.ow = 0)
    (hr : σ.gw + 2 * m ≤ 1 + 2 * p.productLog) :
    Sched p σ ((List.range m).map Label.gateRound) ∧
      ((List.range m).map Label.gateRound).foldl Count.bump σ = { σ with gw := σ.gw + 2 * m } := by
  induction m with
  | zero => exact ⟨trivial, rfl⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [List.range_succ, List.map_append, sched_append, List.foldl_append, h2]
    exact ⟨⟨h1, ⟨by change 0 < σ.gw + 2 * m; omega, by change σ.gw + 2 * m + 2 ≤ _; omega, ho⟩,
      trivial⟩, rfl⟩

/-- The opening rounds are in order after the batch, and count one each. -/
theorem sched_openingRounds (p : Profile) (m : ℕ) (σ : Count) (hβ : 0 < σ.fβ)
    (hr : σ.ow + m ≤ p.logBits) :
    Sched p σ ((List.range m).map Label.openingRound) ∧
      ((List.range m).map Label.openingRound).foldl Count.bump σ = { σ with ow := σ.ow + m } := by
  induction m with
  | zero => exact ⟨trivial, rfl⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [List.range_succ, List.map_append, sched_append, List.foldl_append, h2]
    exact ⟨⟨h1, ⟨hβ, by change σ.ow + m < _; omega⟩, trivial⟩, rfl⟩

/-- The count after `n` layers of the product trees: the round words, and six triple words for
each layer or, when the layers are checked at one point, one pair of factors for each. -/
def layerCount (p : Profile) (n : ℕ) : Count :=
  ⟨p.roundBase n, if p.pointTrees then 0 else 6 * n, 0, 0, 0, 0, 0, 0,
    if p.pointTrees then n else 0⟩

/-- The first `n` layers of the product trees are in order from the empty count, and draw the
round words of `n` layers and the words of their children. -/
theorem sched_layers (p : Profile) (n : ℕ) (hn : n ≤ p.rowsLog + 1) :
    Sched p Count.zero ((List.range n).flatMap (layerSteps p)) ∧
      ((List.range n).flatMap (layerSteps p)).foldl Count.bump Count.zero = layerCount p n := by
  induction n with
  | zero => exact ⟨trivial, by simp [layerCount, Count.zero, Profile.roundBase]⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hb : p.roundBase n + 2 * (p.columnsLog + 2 + n) ≤ p.gkrRoundWords := by
      rw [← p.roundBase_succ, p.gkrRoundWords_eq]
      exact p.roundBase_mono hn
    obtain ⟨h3, h4⟩ := sched_gkrRounds p n (p.columnsLog + 2 + n) (layerCount p n) rfl rfl hb
    rw [List.range_succ, List.flatMap_append, sched_append, List.foldl_append, h2,
      List.flatMap_singleton, layerSteps, sched_append, List.foldl_append, h4]
    refine ⟨⟨h1, h3, ?_⟩, ?_⟩
    · cases hpt : p.pointTrees
      · exact ⟨⟨by simp [layerCount, hpt], by omega, rfl, hpt⟩, rfl, trivial⟩
      · exact ⟨⟨by simp [layerCount, hpt], by omega, rfl, hpt⟩, rfl, trivial⟩
    · cases hpt : p.pointTrees <;>
        simp [layerCount, hpt, Count.bump, p.roundBase_succ, Nat.mul_add]

/-- The steps that close the product trees are in order after the layers. -/
theorem sched_treeClose (p : Profile) :
    Sched p (layerCount p (p.rowsLog + 1)) (treeClose p) ∧
      (treeClose p).foldl Count.bump (layerCount p (p.rowsLog + 1)) =
        (⟨p.gkrRoundWords, if p.pointTrees then 0 else 6 * (p.rowsLog + 1), 0, 0, 1, 0, 0, 0,
          if p.pointTrees then p.rowsLog + 2 else 0⟩ : Count) := by
  cases hpt : p.pointTrees <;>
    simp [treeClose, hpt, Sched, Ok, layerCount, Count.bump, p.gkrRoundWords_eq]

/-- The schedule from the root point of the product trees on. -/
theorem schedule_eq_tail (p : Profile) :
    schedule p = (Label.slack :: (pallasSteps p ++ bridgeSteps p ++
        [Label.folds, Label.pallasQuotient, Label.fingerprintQuotients])) ++
      (Label.coordinateQuotients :: ((List.range (p.rowsLog + 1)).flatMap (layerSteps p) ++
        (treeClose p ++ ((if 0 < p.gateLog then [Label.gateBatch] else []) ++
          (Label.gateClaim :: ((List.range p.productLog).map Label.gateRound ++
            (Label.gateChildren :: Label.gateEta :: Label.gateFinish :: Label.bindingSeed ::
              Label.batchBeta :: ((List.range p.logBits).map Label.openingRound ++
                [Label.trace])))))))) := by
  simp [schedule, reductionSteps, ringSwitchSteps]

/-- **Every step of the schedule has what `Ok` asks**, for every profile. This is the one place
where the order of the schedule is used. -/
theorem sched_schedule (p : Profile) : Sched p Count.zero (schedule p) := by
  have hearly : ∀ l ∈ Label.slack :: (pallasSteps p ++ bridgeSteps p ++
      [Label.folds, Label.pallasQuotient, Label.fingerprintQuotients]), Early l := by
    intro l hl
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | (hl | hl) | rfl | rfl | rfl
    · trivial
    · exact early_pallasSteps p l hl
    · exact early_bridgeSteps p l hl
    · trivial
    · trivial
    · trivial
  obtain ⟨e1, e2⟩ := sched_early p Count.zero rfl _ hearly
  obtain ⟨l1, l2⟩ := sched_layers p (p.rowsLog + 1) (Nat.le_refl _)
  obtain ⟨c1, c2⟩ := sched_treeClose p
  obtain ⟨g1, g2⟩ := sched_gateRounds p p.productLog
    (⟨p.gkrRoundWords, if p.pointTrees then 0 else 6 * (p.rowsLog + 1), 1, 0, 1, 0, 0, 0,
      if p.pointTrees then p.rowsLog + 2 else 0⟩ : Count) Nat.one_pos rfl
    (Nat.le_refl _)
  obtain ⟨o1, o2⟩ := sched_openingRounds p p.logBits
    (⟨p.gkrRoundWords, if p.pointTrees then 0 else 6 * (p.rowsLog + 1),
      1 + 2 * p.productLog + 6, 0, 1, 1, 1, 0,
      if p.pointTrees then p.rowsLog + 2 else 0⟩ : Count)
    Nat.one_pos (Nat.le_of_eq (Nat.zero_add _))
  have hbatch : ∀ σ : Count, Sched p σ (if 0 < p.gateLog then [Label.gateBatch] else []) ∧
      (if 0 < p.gateLog then [Label.gateBatch] else []).foldl Count.bump σ = σ := by
    intro σ
    split <;> exact ⟨by simp [Sched, Ok], rfl⟩
  rw [schedule_eq_tail]
  refine Sched.append_of e1 e2 ⟨⟨rfl, rfl, rfl⟩, ?_⟩
  refine Sched.append_of l1 l2 ?_
  refine Sched.append_of c1 c2 ?_
  refine Sched.append_of (hbatch _).1 (hbatch _).2 ⟨⟨rfl, rfl⟩, ?_⟩
  refine Sched.append_of g1 g2
    ⟨⟨rfl, rfl⟩, trivial, trivial, trivial, ⟨Nat.one_pos, Nat.one_pos, rfl⟩, ?_⟩
  exact Sched.append_of o1 o2
    ⟨⟨rfl, rfl, rfl, Nat.zero_add _, Nat.one_pos, Nat.one_pos, rfl, rfl⟩, trivial⟩

/-! ## Entries of a list that grows at its end -/

/-- An entry of the first part of a list. -/
theorem getD_append_lt {α : Type} (a b : List α) (d : α) {k : ℕ} (h : k < a.length) :
    (a ++ b).getD k d = a.getD k d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- An entry of the second part of a list. -/
theorem getD_append_add {α : Type} (a b : List α) (d : α) (j : ℕ) :
    (a ++ b).getD (a.length + j) d = b.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-- The words of a list of draws with one more draw. -/
theorem flatMap_concat {α β : Type} (f : α → List β) (l : List α) (a : α) :
    (l ++ [a]).flatMap f = l.flatMap f ++ f a := by
  rw [List.flatMap_append, List.flatMap_singleton]

/-! ## The clear run

The clear run is the run of the verifier of the protocol without masks on the prover's clear
messages. A clear message is a message of the log plus its pad, which in characteristic two is the
message minus the pad. The run keeps the claims as field elements where `VState` keeps affine
forms. -/

section Clear

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt Hd Pins : Type} {p : Profile}

/-- The state of the clear run: the claims of `VState` as field elements. `arith` and `binary`
are the two targets with the constants of the projections, before the batch. -/
structure CState where
  /-- The running claim of the current reduction. -/
  claim : F128
  /-- The first message of the binary gate reduction, to which the terminals are added. -/
  linear : F128
  /-- The two children of the current layer. -/
  kids : F128 × F128
  /-- The claim at the end of the product trees, with the constant of the leaves. -/
  arith : F128
  /-- The claim at the end of the binary gate reduction, without the constant of the gates. -/
  binary : F128
  /-- The claim of the opening sumcheck. -/
  target : F128

/-- The clear state before the first record. -/
def CState.init : CState :=
  ⟨0, 0, (0, 0), 0, 0, 0⟩

/-- The two pads of a round, of the masked children of a layer or of the two evaluations, from
its draw. Zero for a draw of another step. -/
def padPair : PadEv (sorts Fp Fq2) (kind p) → Fin 2 → F128
  | ⟨.gkrRound _ _, u⟩ => u
  | ⟨.gateRound _, u⟩ => u
  | ⟨.openingRound _, u⟩ => u
  | ⟨.gkrKids _, u⟩ => u
  | ⟨.gkrEvals, u⟩ => u
  | _ => 0

/-- The pad of the initial claim of the binary gates, from its draw. -/
def padOne : PadEv (sorts Fp Fq2) (kind p) → F128
  | ⟨.gateClaim, u⟩ => u 0
  | _ => 0

/-- The factors of a sacrificed product, from its draw. -/
def padTriple : PadEv (sorts Fp Fq2) (kind p) → Triple.Factors F128
  | ⟨.gkrChildren _, w⟩ => w
  | ⟨.gateChildren, w⟩ => w
  | _ => ((0, 0), (0, 0))

/-- **One step of the clear run.** `s` is the verifier's state before the record, which gives the
public point, `pe` the draw of the step and the last argument its record. Each case is the step of
`vstep` on clear values: a round updates the claim by `Mask.gkrUpdate` or `Mask.binaryUpdate`
(`pcs/gkr/mod.rs:1129-1149`, `binary_sumcheck.rs:88-95`, `ring_switch/mod.rs:412-424`), the
children are the messages without their pads, the join, the scalar `η` and the batch are those of
`joinStep`, `gateEtaStep` and `batchStep`. -/
def cstep (P : Compiled p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)
    (s : VState (Event p Fp Fq2)) (c : CState) (pe : PadEv (sorts Fp Fq2) (kind p)) :
    Event p Fp Fq2 → CState
  | ⟨.coordinateQuotients, rec⟩ => { c with claim := P.root ctx s.seen (List.ofFn rec.2) }
  | ⟨.gkrRound _ t, rec⟩ =>
      { c with
        claim := Mask.gkrUpdate (s.point.getD (s.point.length - 1 - t) 0) (rec.2 0) c.claim
          fun i => rec.1 i + padPair pe i }
  | ⟨.gkrChildren _, rec⟩ =>
      { c with
        kids := ((tripleParts rec).1.1 + (padTriple pe).1.1,
          (tripleParts rec).1.2 + (padTriple pe).1.2) }
  | ⟨.gkrJoin _, rec⟩ => { c with claim := (1 + rec 0) * c.kids.1 + rec 0 * c.kids.2 }
  | ⟨.gkrFinish, _⟩ => { c with arith := c.claim + P.leafConst ctx s.seen }
  | ⟨.gateClaim, rec⟩ => { c with linear := rec.1 0 + padOne pe, claim := rec.1 0 + padOne pe }
  | ⟨.gateRound _, rec⟩ =>
      { c with
        claim := Mask.binaryUpdate (rec.2 0) c.claim (rec.1 0 + padPair pe 0)
          (rec.1 1 + padPair pe 1) }
  | ⟨.gateChildren, rec⟩ =>
      { c with
        kids := ((tripleParts rec).1.1 + (padTriple pe).1.1,
          (tripleParts rec).1.2 + (padTriple pe).1.2) }
  | ⟨.gateEta, rec⟩ =>
      { c with linear := c.linear + rec 0 * c.kids.1 + rec 0 * rec 0 * c.kids.2 }
  | ⟨.gateFinish, _⟩ => { c with binary := c.linear }
  | ⟨.batchBeta, rec⟩ =>
      { c with target := c.arith + rec 0 * (c.binary + P.gateConst ctx s.seen) }
  | ⟨.openingRound _, rec⟩ =>
      { c with
        target := Mask.binaryUpdate (rec.2 0) c.target (rec.1 0 + padPair pe 0)
          (rec.1 1 + padPair pe 1) }
  | ⟨.gkrKids _, rec⟩ => { c with kids := (rec.1 0 + padPair pe 0, rec.1 1 + padPair pe 1) }
  | ⟨.gkrFinishPoint, _⟩ => { c with arith := c.claim + P.leafConst ctx s.seen }
  | _ => c

/-- One record and its draw: the verifier's state and the clear state after them. -/
def jstep (P : Compiled p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)
    (x : VState (Event p Fp Fq2) × CState)
    (z : Event p Fp Fq2 × PadEv (sorts Fp Fq2) (kind p)) : VState (Event p Fp Fq2) × CState :=
  (advance P ctx x.1 z.1, cstep P ctx x.1 x.2 z.2 z.1)

/-- The verifier's state and the clear state after the records `evs` with the draws `pads`,
paired by position. -/
def jfold (P : Compiled p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)
    (evs : List (Event p Fp Fq2)) (pads : List (PadEv (sorts Fp Fq2) (kind p))) :
    VState (Event p Fp Fq2) × CState :=
  (evs.zip pads).foldl (jstep P ctx) (VState.init _, CState.init)

/-- **The state of the clear run** after the records `evs` with the draws `pads`. It is a
function of the public log and of the committed mask words. -/
def clearFold (P : Compiled p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)
    (evs : List (Event p Fp Fq2)) (pads : List (PadEv (sorts Fp Fq2) (kind p))) : CState :=
  (jfold P ctx evs pads).2

/-- One more record and draw is one more step. -/
theorem jfold_concat (P : Compiled p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)
    {evs : List (Event p Fp Fq2)} {pads : List (PadEv (sorts Fp Fq2) (kind p))}
    (h : evs.length = pads.length) (ev : Event p Fp Fq2) (pe : PadEv (sorts Fp Fq2) (kind p)) :
    jfold P ctx (evs ++ [ev]) (pads ++ [pe]) = jstep P ctx (jfold P ctx evs pads) (ev, pe) := by
  simp [jfold, List.zip_append h]

/-- One more record is one more step of the verifier. -/
theorem vfold_concat (P : Compiled p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)
    (evs : List (Event p Fp Fq2)) (ev : Event p Fp Fq2) :
    vfold P ctx (evs ++ [ev]) = advance P ctx (vfold P ctx evs) ev := by
  simp [vfold]

/-- The first part of the paired run is the verifier's run, when each record has its draw. -/
theorem jfold_fst (P : Compiled p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)
    {evs : List (Event p Fp Fq2)} {pads : List (PadEv (sorts Fp Fq2) (kind p))}
    (h : evs.length = pads.length) : (jfold P ctx evs pads).1 = vfold P ctx evs := by
  have key : ∀ (evs : List (Event p Fp Fq2)) (pads : List (PadEv (sorts Fp Fq2) (kind p)))
      (x : VState (Event p Fp Fq2) × CState), evs.length = pads.length →
        ((evs.zip pads).foldl (jstep P ctx) x).1 = evs.foldl (advance P ctx) x.1 := by
    intro evs
    induction evs with
    | nil => intro pads x _; rfl
    | cons ev evs ih =>
      intro pads x hlen
      cases pads with
      | nil => cases hlen
      | cons pe pads => exact ih pads _ (Nat.succ.inj hlen)
  exact key evs pads _ h

/-- **One more record and draw is one more step of the clear run**, from the verifier's state and
the clear state before it. -/
theorem clearFold_concat (P : Compiled p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)
    {evs : List (Event p Fp Fq2)} {pads : List (PadEv (sorts Fp Fq2) (kind p))}
    (h : evs.length = pads.length) (ev : Event p Fp Fq2) (pe : PadEv (sorts Fp Fq2) (kind p)) :
    clearFold P ctx (evs ++ [ev]) (pads ++ [pe]) =
      cstep P ctx (vfold P ctx evs) (clearFold P ctx evs pads) pe ev := by
  rw [clearFold, jfold_concat P ctx h, jstep, ← jfold_fst P ctx h]
  rfl

/-- The verifier's state remembers the records it read. -/
theorem vfold_seen (P : Compiled p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)
    (evs : List (Event p Fp Fq2)) : (vfold P ctx evs).seen = evs := by
  induction evs using List.reverseRecOn with
  | nil => rfl
  | append_singleton evs ev ih => rw [vfold_concat, advance, ih]

/-! ## The mask words that a prefix of the draws fixes -/

/-- The mask words `mask` agree with the draws `pads`: each of the three regions of
`maskWordsOf` holds the words drawn so far, at the offset that the region has in the complete
layout (`transcript_masks.rs:18-61`, `pcs/mod.rs:198-232`). The round words of the product trees
start at `0`, their triples at `gkrRoundWords`, the words of the binary gates and of the opening
rounds at `gkrWords`. Words not yet drawn are free.

The last two parts are for layers checked at one point (`treeMaskWords`), where the words are
not in the order of the draws. Pair `k` of the factors drawn is at the words `aStart + k` and
`bStart + k`, and the word `cStart + k` is its product. Once all `rowsLog + 2` pairs are drawn,
every word of the product region is the value `kidProducts` at its node. Without that flag no
pair is drawn, and with it no triple. -/
def Compat (p : Profile) (pads : List (PadEv (sorts Fp Fq2) (kind p))) (mask : ℕ → F128) : Prop :=
  (∀ k, k < (pads.flatMap roundWords).length → mask k = (pads.flatMap roundWords).getD k 0) ∧
    (∀ k, k < (pads.flatMap gkrTripleWords).length →
      mask (p.gkrRoundWords + k) = (pads.flatMap gkrTripleWords).getD k 0) ∧
    (∀ k, k < (pads.flatMap tailWords).length →
      mask (p.gkrWords + k) = (pads.flatMap tailWords).getD k 0) ∧
    (∀ k, k < (pads.flatMap kidPairs).length →
      mask (p.aStart + k) = (kidWord pads k).1 ∧ mask (p.bStart + k) = (kidWord pads k).2 ∧
        mask (p.cStart + k) = (kidWord pads k).1 * (kidWord pads k).2) ∧
    (p.rowsLog + 2 ≤ (pads.flatMap kidPairs).length →
      ∀ j : Fin (2 * (p.rowsLog + 1) + 1), mask (p.cStart + (j : ℕ)) = kidProducts pads j)

variable {pads : List (PadEv (sorts Fp Fq2) (kind p))} {pe : PadEv (sorts Fp Fq2) (kind p)}
  {mask : ℕ → F128}

/-- A pair of factors of the earlier draws is a pair of the draws. -/
theorem kidWord_concat_lt {i : ℕ} (hi : i < (pads.flatMap kidPairs).length) :
    kidWord (pads ++ [pe]) i = kidWord pads i := by
  rw [kidWord, kidWord, flatMap_concat, getD_append_lt _ _ _ hi]

/-- The pairs of factors of the last draw follow those of the earlier draws. -/
theorem kidWord_concat_add (j : ℕ) :
    kidWord (pads ++ [pe]) ((pads.flatMap kidPairs).length + j) = (kidPairs pe).getD j (0, 0) := by
  rw [kidWord, flatMap_concat, getD_append_add]

/-- Words that agree with the draws agree with the earlier draws. -/
theorem Compat.of_concat (h : Compat p (pads ++ [pe]) mask) : Compat p pads mask := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [flatMap_concat, List.length_append] at h1 h2 h3 h4 h5
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun hk j => ?_⟩
  · rw [h1 k (by omega), getD_append_lt _ _ _ hk]
  · rw [h2 k (by omega), getD_append_lt _ _ _ hk]
  · rw [h3 k (by omega), getD_append_lt _ _ _ hk]
  · rw [← kidWord_concat_lt (pe := pe) hk]
    exact h4 k (by omega)
  · rw [h5 (by omega) j, kidProducts, kidProducts]
    have hw : ∀ i : Fin (p.rowsLog + 1 + 1), kidWord (pads ++ [pe]) i = kidWord pads i :=
      fun i => kidWord_concat_lt (by have := i.2; omega)
    simp only [hw]

/-- The round words of the last draw follow those of the earlier draws. -/
theorem Compat.round_new (h : Compat p (pads ++ [pe]) mask) (j : ℕ)
    (hj : j < (roundWords pe).length) :
    mask ((pads.flatMap roundWords).length + j) = (roundWords pe).getD j 0 := by
  have := h.1 ((pads.flatMap roundWords).length + j)
    (by rw [flatMap_concat, List.length_append]; omega)
  rw [this, flatMap_concat, getD_append_add]

/-- The triple words of the last draw follow those of the earlier draws. -/
theorem Compat.triple_new (h : Compat p (pads ++ [pe]) mask) (j : ℕ)
    (hj : j < (gkrTripleWords pe).length) :
    mask (p.gkrRoundWords + ((pads.flatMap gkrTripleWords).length + j)) =
      (gkrTripleWords pe).getD j 0 := by
  have := h.2.1 ((pads.flatMap gkrTripleWords).length + j)
    (by rw [flatMap_concat, List.length_append]; omega)
  rw [this, flatMap_concat, getD_append_add]

/-- The gate and opening words of the last draw follow those of the earlier draws. -/
theorem Compat.tail_new (h : Compat p (pads ++ [pe]) mask) (j : ℕ)
    (hj : j < (tailWords pe).length) :
    mask (p.gkrWords + ((pads.flatMap tailWords).length + j)) = (tailWords pe).getD j 0 := by
  have := h.2.2.1 ((pads.flatMap tailWords).length + j)
    (by rw [flatMap_concat, List.length_append]; omega)
  rw [this, flatMap_concat, getD_append_add]

/-- The words of a pair of factors of the last draw, and the word of their product. -/
theorem Compat.kid_new (h : Compat p (pads ++ [pe]) mask) (j : ℕ)
    (hj : j < (kidPairs pe).length) :
    mask (p.aStart + ((pads.flatMap kidPairs).length + j)) = ((kidPairs pe).getD j (0, 0)).1 ∧
      mask (p.bStart + ((pads.flatMap kidPairs).length + j)) =
        ((kidPairs pe).getD j (0, 0)).2 ∧
      mask (p.cStart + ((pads.flatMap kidPairs).length + j)) =
        ((kidPairs pe).getD j (0, 0)).1 * ((kidPairs pe).getD j (0, 0)).2 := by
  have := h.2.2.2.1 ((pads.flatMap kidPairs).length + j)
    (by rw [flatMap_concat, List.length_append]; omega)
  rwa [kidWord_concat_add] at this

end Clear

/-! ## The invariant

`Inv` relates the verifier's state and the clear state after a prefix of a run. Its main part is
`Evals`: on every vector of mask words that agrees with the draws so far, each affine form of the
verifier has the value of the clear run. The other parts say where the next words go (`Words`),
that the forms name words of the product trees and of the binary gates only (`Belows`), and how
the claim of the opening sumcheck is related to its clear claim (`Opening`). -/

section Invariant

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt Hd Pins : Type} {p : Profile}

/-- The words of the product trees are the round words and the words of the products of the
layers. -/
theorem Profile.gkrWords_eq (p : Profile) :
    p.gkrWords = p.gkrRoundWords + p.treeWords :=
  rfl

/-- The words before those of the opening rounds. -/
theorem Profile.affineWords_eq (p : Profile) :
    p.affineWords = p.gkrRoundWords + p.treeWords + (1 + 2 * p.productLog + 6) :=
  rfl

/-- Six words for the triple of each layer. -/
theorem Profile.treeWords_of_not {p : Profile} (h : p.pointTrees = false) :
    p.treeWords = 6 * (p.rowsLog + 1) := by
  simp [Profile.treeWords, h]

/-- The factors of `rowsLog + 2` nodes and the product at `2 * (rowsLog + 1) + 1` nodes, when the
layers are checked at one point. -/
theorem Profile.treeWords_of {p : Profile} (h : p.pointTrees = true) :
    p.treeWords = 4 * (p.rowsLog + 1) + 3 := by
  simp [Profile.treeWords, h]

/-- The pads of the opening rounds are two words for each round. -/
theorem openingPads_length (rs : List (OpenRound F128)) :
    (openingPads rs).length = 2 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [openingPads, List.flatMap_cons, List.length_append,
      List.length_cons, List.length_nil] at ih ⊢; omega

/-- **The forms have the clear values.** On the mask words `mask`, the claim, the first message
of the binary gates and the two children have the values of the clear state `c`, every recorded
check vanishes, and each of the two targets with its dense weights is the clear target. -/
structure Evals {E : Type} (N : ℕ) (mask : ℕ → F128) (s : VState E) (c : CState) : Prop where
  /-- The running claim. -/
  claim : s.claim.eval mask = c.claim
  /-- The first message of the binary gates. -/
  linear : s.linear.eval mask = c.linear
  /-- The left child. -/
  kid1 : s.kids.1.eval mask = c.kids.1
  /-- The right child. -/
  kid2 : s.kids.2.eval mask = c.kids.2
  /-- The recorded checks vanish. -/
  checks : ∀ k ∈ s.checks, k.eval mask = 0
  /-- The arithmetic target. -/
  arith : s.arith.1 + ∑ i : Fin N, s.arith.2.getD i 0 * mask i = c.arith
  /-- The binary target. -/
  binary : s.binary.1 + ∑ i : Fin N, s.binary.2.getD i 0 * mask i = c.binary

/-- Every form of the state names words below `N`. -/
structure Belows {E : Type} (N : ℕ) (s : VState E) : Prop where
  /-- The running claim. -/
  claim : s.claim.Below N
  /-- The first message of the binary gates. -/
  linear : s.linear.Below N
  /-- The left child. -/
  kid1 : s.kids.1.Below N
  /-- The right child. -/
  kid2 : s.kids.2.Below N
  /-- The recorded checks. -/
  checks : ∀ k ∈ s.checks, k.Below N

/-- The words drawn so far have the numbers of the count, and the verifier's counter points at
the next round word: in the product trees it is the number of round words drawn, in the rounds of
the binary gates the number of gate words after the words of the product trees. -/
structure Words (p : Profile) (σ : Count) (pads : List (PadEv (sorts Fp Fq2) (kind p)))
    (s : VState (Event p Fp Fq2)) : Prop where
  /-- The round words drawn. -/
  rw_len : (pads.flatMap roundWords).length = σ.rw
  /-- The triple words of the product trees drawn. -/
  tw_len : (pads.flatMap gkrTripleWords).length = σ.tw
  /-- The pairs of factors drawn for layers checked at one point. -/
  kw_len : (pads.flatMap kidPairs).length = σ.kw
  /-- The counter in the product trees. -/
  next_gkr : σ.gw = 0 → s.nextWord = σ.rw
  /-- The counter in the rounds of the binary gates. -/
  next_gate : 0 < σ.gw → σ.gw ≤ 1 + 2 * p.productLog → s.nextWord = p.gkrWords + σ.gw

/-- The dense weights have their full length once their step has run. -/
structure Lens (p : Profile) (σ : Count) (s : VState (Event p Fp Fq2)) : Prop where
  /-- The weights of the arithmetic claim. -/
  arith : 0 < σ.fa → s.arith.2.length = p.affineWords
  /-- The weights of the binary claim. -/
  binary : 0 < σ.fb → s.binary.2.length = p.affineWords
  /-- The inherited weights. -/
  weights : 0 < σ.fβ → s.weights.length = p.affineWords

/-- **The opening sumcheck so far.** The words of the binary gates and of the opening rounds are
the gate words `G` and then the pads of the rounds `rs`. The verifier's target is `runOpening` of
the masked rounds from `T₀`, the clear target is `runOpening` of the clear rounds from `c₀`, and
`T₀` exceeds `c₀` by the inherited mask claim. Before the batch `rs` is empty and both targets
are zero. -/
def Opening (p : Profile) (σ : Count) (pads : List (PadEv (sorts Fp Fq2) (kind p)))
    (s : VState (Event p Fp Fq2)) (c : CState) : Prop :=
  ∃ (G : List F128) (rs : List (OpenRound F128)) (T₀ c₀ : F128),
    pads.flatMap tailWords = G ++ openingPads rs ∧ G.length = σ.gw ∧ rs.length = σ.ow ∧
    s.openPoint = rs.map Prod.snd ∧ s.target = runOpening T₀ (rs.map OpenRound.sent) ∧
    c.target = runOpening c₀ (rs.map OpenRound.clear) ∧
    ∀ mask, Compat p pads mask →
      T₀ = c₀ + ∑ i : Fin p.affineWords, s.weights.getD i 0 * mask i

/-- **The invariant of a prefix of a run**, for the count `σ` of its steps, its draws `pads`, the
verifier's state `s` and the clear state `c`. -/
structure Inv (p : Profile) (σ : Count) (pads : List (PadEv (sorts Fp Fq2) (kind p)))
    (s : VState (Event p Fp Fq2)) (c : CState) : Prop where
  /-- The words drawn and the counter. -/
  words : Words p σ pads s
  /-- The forms name words before those of the opening rounds. -/
  below : Belows p.affineWords s
  /-- The lengths of the dense weights. -/
  lens : Lens p σ s
  /-- The forms have the clear values on every vector that agrees with the draws. -/
  evals : ∀ mask, Compat p pads mask → Evals p.affineWords mask s c
  /-- The opening sumcheck. -/
  opening : Opening p σ pads s c

variable {σ σ' : Count} {pads : List (PadEv (sorts Fp Fq2) (kind p))}
  {pe : PadEv (sorts Fp Fq2) (kind p)} {s s' : VState (Event p Fp Fq2)} {c c' : CState}

/-- The invariant holds before the first step. -/
theorem Inv.init : Inv p Count.zero ([] : List (PadEv (sorts Fp Fq2) (kind p))) (VState.init _)
    CState.init where
  words := ⟨rfl, rfl, rfl, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩
  below := ⟨Affine.below_const _ _, Affine.below_const _ _, Affine.below_const _ _,
    Affine.below_const _ _, fun _ h => (nomatch h)⟩
  lens := ⟨fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h (Nat.lt_irrefl 0),
    fun h => absurd h (Nat.lt_irrefl 0)⟩
  evals mask _ := ⟨Affine.eval_const mask 0, Affine.eval_const mask 0, Affine.eval_const mask 0,
    Affine.eval_const mask 0, fun _ h => (nomatch h), by simp [VState.init, CState.init],
    by simp [VState.init, CState.init]⟩
  opening := ⟨[], [], 0, 0, rfl, rfl, rfl, rfl, rfl, rfl, fun mask _ => by simp [VState.init]⟩

/-- The words and the counter after a step, from the words that the step draws. -/
theorem Words.step (h : Words p σ pads s) (h1 : σ'.rw = σ.rw + (roundWords pe).length)
    (h2 : σ'.tw = σ.tw + (gkrTripleWords pe).length)
    (h3 : σ'.kw = σ.kw + (kidPairs pe).length) (hn1 : σ'.gw = 0 → s'.nextWord = σ'.rw)
    (hn2 : 0 < σ'.gw → σ'.gw ≤ 1 + 2 * p.productLog → s'.nextWord = p.gkrWords + σ'.gw) :
    Words p σ' (pads ++ [pe]) s' :=
  ⟨by rw [flatMap_concat, List.length_append, h.rw_len, h1],
    by rw [flatMap_concat, List.length_append, h.tw_len, h2],
    by rw [flatMap_concat, List.length_append, h.kw_len, h3], hn1, hn2⟩

/-- The gate and opening words drawn so far. -/
theorem Opening.tail_len (h : Opening p σ pads s c) :
    (pads.flatMap tailWords).length = σ.gw + 2 * σ.ow := by
  obtain ⟨G, rs, T₀, c₀, a1, a2, a3, -⟩ := h
  rw [a1, List.length_append, openingPads_length, a2, a3]

/-- A step that draws no gate or opening word and leaves the opening sumcheck. -/
theorem Opening.frame (h : Opening p σ pads s c) (hg : tailWords pe = []) (h1 : σ'.gw = σ.gw)
    (h2 : σ'.ow = σ.ow) (h3 : s'.openPoint = s.openPoint) (h4 : s'.target = s.target)
    (h5 : s'.weights = s.weights) (h6 : c'.target = c.target) :
    Opening p σ' (pads ++ [pe]) s' c' := by
  obtain ⟨G, rs, T₀, c₀, a1, a2, a3, a4, a5, a6, a7⟩ := h
  exact ⟨G, rs, T₀, c₀, by rw [flatMap_concat, hg, List.append_nil, a1], by rw [h1, a2],
    by rw [h2, a3], by rw [h3, a4], by rw [h4, a5], by rw [h6, a6],
    fun mask hm => by rw [h5]; exact a7 mask hm.of_concat⟩

/-- A step of the binary gates draws gate words before any opening round. -/
theorem Opening.gate (h : Opening p σ pads s c) (ho : σ.ow = 0)
    (h1 : σ'.gw = σ.gw + (tailWords pe).length) (h2 : σ'.ow = σ.ow)
    (h3 : s'.openPoint = s.openPoint) (h4 : s'.target = s.target) (h5 : s'.weights = s.weights)
    (h6 : c'.target = c.target) : Opening p σ' (pads ++ [pe]) s' c' := by
  obtain ⟨G, rs, T₀, c₀, a1, a2, a3, a4, a5, a6, a7⟩ := h
  obtain rfl : rs = [] := List.length_eq_zero_iff.mp (a3.trans ho)
  exact ⟨G ++ tailWords pe, [], T₀, c₀,
    by rw [flatMap_concat, a1]; simp [openingPads], by rw [List.length_append, a2, h1],
    by rw [h2, ho]; rfl, by rw [h3, a4], by rw [h4, a5], by rw [h6, a6],
    fun mask hm => by rw [h5]; exact a7 mask hm.of_concat⟩

/-- **The children and the checks of a sacrificed product have the clear values.** Let the six
words from `start` be the committed triple `w`. Let the children be clear values `l`, `r` under
its first two words with `l * r` the value of the claim, and the differences `Triple.respond`.
Then the two forms of the children have the values `l` and `r`, and the four checks vanish. -/
theorem children_evals (mask : ℕ → F128) (start : ℕ) (claim : Affine F128) (cclaim : F128)
    (hclaim : claim.eval mask = cclaim) (m : F128 × F128) (τ : F128) (de : F128 × F128)
    (w : Triple.Factors F128)
    (hok : ∃ l r, m = (l + w.1.1, r + w.1.2) ∧ de = Triple.respond τ w ∧ l * r = cclaim)
    (hmask : ∀ j, j < 6 → mask (start + j) = (tripleWords w).getD j 0) :
    (Affine.read m.1 start).eval mask = m.1 + w.1.1 ∧
      (Affine.read m.2 (start + 1)).eval mask = m.2 + w.1.2 ∧
      ∀ k ∈ productChecks start (.read m.1 start) (.read m.2 (start + 1)) claim τ de.1 de.2,
        k.eval mask = 0 := by
  obtain ⟨l, r, rfl, rfl, hlr⟩ := hok
  have h0 : mask start = w.1.1 := hmask 0 (by omega)
  have h1 : mask (start + 1) = w.1.2 := hmask 1 (by omega)
  have h2 : mask (start + 2) = w.1.1 * w.1.2 := hmask 2 (by omega)
  have h3 : mask (start + 3) = w.2.1 := hmask 3 (by omega)
  have h4 : mask (start + 4) = w.2.2 := hmask 4 (by omega)
  have h5 : mask (start + 5) = w.2.1 * w.2.2 := hmask 5 (by omega)
  exact ⟨by rw [Affine.eval_read, h0], by rw [Affine.eval_read, h1],
    eval_productChecks mask start claim l r τ w h0 h1 h2 h3 h4 h5 (hclaim.trans hlr.symm)⟩

/-- **The batched claim with its dense weights has the value of the claim**, when the checks
vanish and all forms name words below `N`. -/
theorem finish_eval (mask : ℕ → F128) (N : ℕ) (claim : Affine F128) (checks : List (Affine F128))
    (batch : List F128) (hb : claim.Below N) (hcb : ∀ k ∈ checks, k.Below N)
    (hz : ∀ k ∈ checks, k.eval mask = 0) :
    (finishAffine claim checks batch).announced +
        ∑ i : Fin N, ((finishAffine claim checks batch).dense N).getD i 0 * mask i =
      claim.eval mask := by
  rw [← eval_finishAffine mask claim checks batch hz,
    Affine.eval_eq_dense mask _ N (below_finishAffine hb hcb batch)]
  simp only [Affine.dense_getD]

/-- An entry of the weights that the batch forms from two vectors of the same length. -/
theorem getD_batch (a b : List F128) (β : F128) (k : ℕ) (h : a.length = b.length) :
    (List.zipWith (fun x y => x + β * y) a b).getD k 0 = a.getD k 0 + β * b.getD k 0 := by
  induction a generalizing b k with
  | nil =>
    obtain rfl : b = [] := List.length_eq_zero_iff.mp h.symm
    simp
  | cons x a ih =>
    cases b with
    | nil => cases h
    | cons y b =>
      cases k with
      | zero => rfl
      | succ k => exact ih b k (Nat.succ.inj h)

end Invariant

/-! ## Each step keeps the invariant -/

section Steps

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt Hd Pins : Type} {p : Profile} (P : Compiled p Fp Fq2 Stmt Hd Pins)
  (ctx : Ctx Stmt Hd Pins) {σ : Count} {pads : List (PadEv (sorts Fp Fq2) (kind p))}
  {s : VState (Event p Fp Fq2)} {c : CState}

/-- The steps that neither the verifier's state nor the clear state reads, and that draw no mask
word: rows 1 to 16 of `notes/schedule.md`, the unused bits, the coordinates that batch the binary
gates, the seed of the cell bindings, trace packing, and the point at which the layers are
checked: the verifier reads that point from the log at the step of the two evaluations. -/
def Quiet : Label → Prop
  | .gateBatch | .bindingSeed | .trace | .gkrPoint => True
  | l => Early l

/-- **What the invariant asks of the record of a step.** For the children of a layer of the
product trees and for the terminals of the binary gates: the two messages are clear values `l`,
`r` under the first two factors of the drawn triple, the differences are `Triple.respond` of the
recorded challenge, and `l * r` is the claim of the clear run. For the masked children of a
layer checked at one point: the two messages are clear values `l`, `r` under the two pads, and
`l * r` is the claim of the clear run. For the two evaluations: the weight of the last node at
the recorded point is not zero, and each message is the clear value `Interpolated.normal` of the
factors drawn so far under its pad, so the message times the weight is the value at the point of
the polynomial through all factors (`Interpolated.weight_mul_normal_add`). `s` is the verifier's
state before the step and `pads` are the draws before it. Nothing for any other step. -/
def StepOk (s : VState (Event p Fp Fq2)) (pads : List (PadEv (sorts Fp Fq2) (kind p)))
    (c : CState) (pe : PadEv (sorts Fp Fq2) (kind p)) : Event p Fp Fq2 → Prop
  | ⟨.gkrChildren _, rec⟩ =>
      ∃ l r, (tripleParts rec).1 = (l + (padTriple pe).1.1, r + (padTriple pe).1.2) ∧
        (tripleParts rec).2.2 = Triple.respond (tripleParts rec).2.1 (padTriple pe) ∧
        l * r = c.claim
  | ⟨.gateChildren, rec⟩ =>
      ∃ l r, (tripleParts rec).1 = (l + (padTriple pe).1.1, r + (padTriple pe).1.2) ∧
        (tripleParts rec).2.2 = Triple.respond (tripleParts rec).2.1 (padTriple pe) ∧
        l * r = c.claim
  | ⟨.gkrKids _, rec⟩ =>
      ∃ l r, rec.1 0 = l + padPair pe 0 ∧ rec.1 1 = r + padPair pe 1 ∧ l * r = c.claim
  | ⟨.gkrEvals, rec⟩ =>
      Interpolated.weight (Interpolated.low p.treeNodes) (treePoint s.seen)
          (Fin.last (p.rowsLog + 1)) ≠ 0 ∧
        rec.1 0 = Interpolated.normal (Interpolated.low p.treeNodes) (treePoint s.seen)
          (fun j : Fin (p.rowsLog + 1) => (kidWord pads j).1) + padPair pe 0 ∧
        rec.1 1 = Interpolated.normal (Interpolated.low p.treeNodes) (treePoint s.seen)
          (fun j : Fin (p.rowsLog + 1) => (kidWord pads j).2) + padPair pe 1
  | _ => True

/-- A step that draws no mask word and changes no field that the invariant reads. -/
theorem Inv.frame {σ' : Count}
    {pe : PadEv (sorts Fp Fq2) (kind p)} {s' : VState (Event p Fp Fq2)} {c' : CState}
    (h : Inv p σ pads s c) (hσ : σ' = σ) (hr : roundWords pe = []) (ht : gkrTripleWords pe = [])
    (hk : kidPairs pe = []) (hg : tailWords pe = []) (h1 : s'.claim = s.claim)
    (h2 : s'.linear = s.linear) (h3 : s'.kids = s.kids) (h4 : s'.checks = s.checks)
    (h5 : s'.arith = s.arith) (h6 : s'.binary = s.binary) (h7 : s'.nextWord = s.nextWord)
    (h8 : s'.target = s.target) (h9 : s'.weights = s.weights) (h10 : s'.openPoint = s.openPoint)
    (k1 : c'.claim = c.claim) (k2 : c'.linear = c.linear) (k3 : c'.kids = c.kids)
    (k4 : c'.arith = c.arith) (k5 : c'.binary = c.binary) (k6 : c'.target = c.target) :
    Inv p σ' (pads ++ [pe]) s' c' := by
  subst hσ
  refine ⟨h.words.step (by rw [hr]; rfl) (by rw [ht]; rfl) (by rw [hk]; rfl)
      (fun a => by rw [h7]; exact h.words.next_gkr a)
      (fun a b => by rw [h7]; exact h.words.next_gate a b),
    ⟨by rw [h1]; exact h.below.claim, by rw [h2]; exact h.below.linear,
      by rw [h3]; exact h.below.kid1, by rw [h3]; exact h.below.kid2,
      by rw [h4]; exact h.below.checks⟩,
    ⟨fun a => by rw [h5]; exact h.lens.arith a, fun a => by rw [h6]; exact h.lens.binary a,
      fun a => by rw [h9]; exact h.lens.weights a⟩,
    fun mask hm => ?_, h.opening.frame hg rfl rfl h10 h8 h9 k6⟩
  have E := h.evals mask hm.of_concat
  exact ⟨by rw [h1, k1]; exact E.claim, by rw [h2, k2]; exact E.linear,
    by rw [h3, k3]; exact E.kid1, by rw [h3, k3]; exact E.kid2, by rw [h4]; exact E.checks,
    by rw [h5, k4]; exact E.arith, by rw [h6, k5]; exact E.binary⟩

/-- The invariant does not read the count of trace packing. -/
theorem Inv.bump_trace (h : Inv p σ pads s c) : Inv p (σ.bump .trace) pads s c :=
  ⟨⟨h.words.rw_len, h.words.tw_len, h.words.kw_len, h.words.next_gkr, h.words.next_gate⟩, h.below,
    ⟨h.lens.arith, h.lens.binary, h.lens.weights⟩, h.evals, h.opening⟩

/-- A quiet step keeps the invariant. -/
theorem inv_quiet (h : Inv p σ pads s c) {l : Label} (hl : Quiet l)
    (e : (kind p l).Record (sorts Fp Fq2)) (u : (kind p l).Pad (sorts Fp Fq2)) :
    Inv p (σ.bump l) (pads ++ [⟨l, u⟩]) (advance P ctx s ⟨l, e⟩)
      (cstep P ctx s c ⟨l, u⟩ ⟨l, e⟩) := by
  cases l <;> first
    | exact False.elim hl
    | exact h.frame rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl
    | exact h.bump_trace.frame rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl

/-- The root point: the claim is the public root. -/
theorem inv_root (h : Inv p σ pads s c)
    (e : (kind p .coordinateQuotients).Record (sorts Fp Fq2))
    (u : (kind p .coordinateQuotients).Pad (sorts Fp Fq2)) (hok : Ok p σ .coordinateQuotients) :
    Inv p (σ.bump .coordinateQuotients) (pads ++ [⟨.coordinateQuotients, u⟩])
      (advance P ctx s ⟨.coordinateQuotients, e⟩)
      (cstep P ctx s c ⟨.coordinateQuotients, u⟩ ⟨.coordinateQuotients, e⟩) := by
  obtain ⟨hrw, hgw, -⟩ := hok
  refine ⟨h.words.step rfl rfl rfl (fun _ => hrw.symm) (fun hg => absurd hgw (Nat.ne_of_gt hg)),
    ⟨Affine.below_const _ _, h.below.linear, h.below.kid1, h.below.kid2,
      fun _ hk => (nomatch hk)⟩,
    ⟨h.lens.arith, h.lens.binary, h.lens.weights⟩, fun mask hm => ?_,
    h.opening.frame rfl rfl rfl rfl rfl rfl rfl⟩
  have E := h.evals mask hm.of_concat
  exact ⟨Affine.eval_const mask _, E.linear, E.kid1, E.kid2, fun _ hk => (nomatch hk), E.arith,
    E.binary⟩

/-- **A round of a product tree keeps the invariant**: the form after the round has the value
`Mask.gkrUpdate` of the clear claim and the clear messages (`Checks.eval_gkrRoundAffine`). -/
theorem inv_gkrRound (h : Inv p σ pads s c) (e t : ℕ)
    (rec : (kind p (.gkrRound e t)).Record (sorts Fp Fq2))
    (u : (kind p (.gkrRound e t)).Pad (sorts Fp Fq2)) (hok : Ok p σ (.gkrRound e t)) :
    Inv p (σ.bump (.gkrRound e t)) (pads ++ [⟨.gkrRound e t, u⟩])
      (advance P ctx s ⟨.gkrRound e t, rec⟩)
      (cstep P ctx s c ⟨.gkrRound e t, u⟩ ⟨.gkrRound e t, rec⟩) := by
  obtain ⟨hgw, hroom, -⟩ := hok
  have hn : s.nextWord = σ.rw := h.words.next_gkr hgw
  have hN := p.affineWords_eq
  refine ⟨h.words.step rfl rfl rfl (fun _ => by change s.nextWord + 2 = σ.rw + 2; rw [hn])
      (fun hg => absurd hgw (Nat.ne_of_gt hg)),
    ⟨below_gkrRoundAffine h.below.claim (Affine.below_read (by omega) _)
      (Affine.below_read (by omega) _) _ _, h.below.linear, h.below.kid1, h.below.kid2,
      h.below.checks⟩,
    ⟨h.lens.arith, h.lens.binary, h.lens.weights⟩, fun mask hm => ?_,
    h.opening.frame rfl rfl rfl rfl rfl rfl rfl⟩
  have E := h.evals mask hm.of_concat
  have h0 : mask s.nextWord = u 0 := by
    rw [hn, ← h.words.rw_len]
    exact hm.round_new 0 Nat.zero_lt_two
  have h1 : mask (s.nextWord + 1) = u 1 := by
    rw [hn, ← h.words.rw_len]
    exact hm.round_new 1 Nat.one_lt_two
  refine ⟨?_, E.linear, E.kid1, E.kid2, E.checks, E.arith, E.binary⟩
  change (gkrRoundAffine _ _ s.claim (.read (rec.1 0) s.nextWord)
    (.read (rec.1 1) (s.nextWord + 1))).eval mask = Mask.gkrUpdate _ _ c.claim _
  rw [eval_gkrRoundAffine, E.claim, Affine.eval_read, Affine.eval_read, h0, h1]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **The children of a layer keep the invariant**, when the record is as `StepOk` says: the two
forms have the clear values and the four checks vanish (`children_evals`). -/
theorem inv_gkrChildren (h : Inv p σ pads s c) (e : ℕ)
    (rec : (kind p (.gkrChildren e)).Record (sorts Fp Fq2))
    (w : (kind p (.gkrChildren e)).Pad (sorts Fp Fq2)) (hok : Ok p σ (.gkrChildren e))
    (hstep : StepOk s pads c ⟨.gkrChildren e, w⟩ ⟨.gkrChildren e, rec⟩) :
    Inv p (σ.bump (.gkrChildren e)) (pads ++ [⟨.gkrChildren e, w⟩])
      (advance P ctx s ⟨.gkrChildren e, rec⟩)
      (cstep P ctx s c ⟨.gkrChildren e, w⟩ ⟨.gkrChildren e, rec⟩) := by
  obtain ⟨htw, he, -, hpt⟩ := hok
  have hN := p.affineWords_eq
  have hT := p.treeWords_of_not hpt
  refine ⟨h.words.step rfl rfl rfl h.words.next_gkr h.words.next_gate,
    ⟨h.below.claim, h.below.linear, Affine.below_read (by omega) _,
      Affine.below_read (by omega) _, ?_⟩,
    ⟨h.lens.arith, h.lens.binary, h.lens.weights⟩, fun mask hm => ?_,
    h.opening.frame rfl rfl rfl rfl rfl rfl rfl⟩
  · intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact h.below.checks k hk
    · exact below_productChecks (by omega) h.below.claim _ _ _ _ _ k hk
  · have E := h.evals mask hm.of_concat
    obtain ⟨k1, k2, kc⟩ := children_evals mask (p.gkrRoundWords + 6 * e) s.claim c.claim E.claim
      (tripleParts rec).1 (tripleParts rec).2.1 (tripleParts rec).2.2 w hstep (fun j hj => by
        have := hm.triple_new j hj
        rw [h.words.tw_len, htw, ← Nat.add_assoc] at this
        exact this)
    exact ⟨E.claim, E.linear, k1, k2,
      fun k hk => (List.mem_append.mp hk).elim (E.checks k) (kc k), E.arith, E.binary⟩

/-- The scalar that joins the children keeps the invariant (`Checks.eval_joinAffine`). -/
theorem inv_gkrJoin (h : Inv p σ pads s c) (e : ℕ)
    (rec : (kind p (.gkrJoin e)).Record (sorts Fp Fq2))
    (u : (kind p (.gkrJoin e)).Pad (sorts Fp Fq2)) :
    Inv p (σ.bump (.gkrJoin e)) (pads ++ [⟨.gkrJoin e, u⟩]) (advance P ctx s ⟨.gkrJoin e, rec⟩)
      (cstep P ctx s c ⟨.gkrJoin e, u⟩ ⟨.gkrJoin e, rec⟩) := by
  refine ⟨h.words.step rfl rfl rfl h.words.next_gkr h.words.next_gate,
    ⟨below_joinAffine h.below.kid1 h.below.kid2 _, h.below.linear, h.below.kid1, h.below.kid2,
      h.below.checks⟩,
    ⟨h.lens.arith, h.lens.binary, h.lens.weights⟩, fun mask hm => ?_,
    h.opening.frame rfl rfl rfl rfl rfl rfl rfl⟩
  have E := h.evals mask hm.of_concat
  refine ⟨?_, E.linear, E.kid1, E.kid2, E.checks, E.arith, E.binary⟩
  change (joinAffine (rec 0) s.kids.1 s.kids.2).eval mask = _
  rw [eval_joinAffine, E.kid1, E.kid2]
  rfl

/-- **The end of the product trees keeps the invariant**: the batched claim with its dense
weights has the value of the clear claim (`finish_eval`), and both sides add the constant of the
leaves. -/
theorem inv_gkrFinish (h : Inv p σ pads s c) (rec : (kind p .gkrFinish).Record (sorts Fp Fq2))
    (u : (kind p .gkrFinish).Pad (sorts Fp Fq2)) :
    Inv p (σ.bump .gkrFinish) (pads ++ [⟨.gkrFinish, u⟩]) (advance P ctx s ⟨.gkrFinish, rec⟩)
      (cstep P ctx s c ⟨.gkrFinish, u⟩ ⟨.gkrFinish, rec⟩) := by
  refine ⟨h.words.step rfl rfl rfl h.words.next_gkr h.words.next_gate,
    ⟨h.below.claim, h.below.linear, h.below.kid1, h.below.kid2, h.below.checks⟩,
    ⟨fun _ => ?_, h.lens.binary, h.lens.weights⟩, fun mask hm => ?_,
    h.opening.frame rfl rfl rfl rfl rfl rfl rfl⟩
  · change ((finishAffine s.claim s.checks _).dense p.affineWords).length = _
    simp [Affine.dense]
  · have E := h.evals mask hm.of_concat
    refine ⟨E.claim, E.linear, E.kid1, E.kid2, E.checks, ?_, E.binary⟩
    change (finishAffine s.claim s.checks (List.ofFn rec)).announced + P.leafConst ctx s.seen +
      ∑ i : Fin p.affineWords,
        ((finishAffine s.claim s.checks (List.ofFn rec)).dense p.affineWords).getD i 0 * mask i =
      c.claim + P.leafConst ctx s.seen
    rw [add_right_comm, finish_eval mask _ _ _ _ h.below.claim h.below.checks E.checks, E.claim]

/-- **The masked children of a layer checked at one point keep the invariant**, when the record
is as `StepOk` says: the two forms have the clear values and the check of the product vanishes
(`Interpolated.eval_productCheck`). -/
theorem inv_gkrKids (h : Inv p σ pads s c) (e : ℕ)
    (rec : (kind p (.gkrKids e)).Record (sorts Fp Fq2))
    (u : (kind p (.gkrKids e)).Pad (sorts Fp Fq2)) (hok : Ok p σ (.gkrKids e))
    (hstep : StepOk s pads c ⟨.gkrKids e, u⟩ ⟨.gkrKids e, rec⟩) :
    Inv p (σ.bump (.gkrKids e)) (pads ++ [⟨.gkrKids e, u⟩])
      (advance P ctx s ⟨.gkrKids e, rec⟩)
      (cstep P ctx s c ⟨.gkrKids e, u⟩ ⟨.gkrKids e, rec⟩) := by
  obtain ⟨hkw, he, -, hpt⟩ := hok
  obtain ⟨l, r, hl, hr, hlr⟩ := hstep
  have hN := p.affineWords_eq
  have hT := p.treeWords_of hpt
  have hA : p.aStart = p.gkrRoundWords := rfl
  have hB : p.bStart = p.gkrRoundWords + (p.rowsLog + 2) := rfl
  have hC : p.cStart = p.gkrRoundWords + 2 * (p.rowsLog + 2) := rfl
  refine ⟨h.words.step rfl rfl rfl h.words.next_gkr h.words.next_gate,
    ⟨h.below.claim, h.below.linear, Affine.below_read (by omega) _,
      Affine.below_read (by omega) _, ?_⟩,
    ⟨h.lens.arith, h.lens.binary, h.lens.weights⟩, fun mask hm => ?_,
    h.opening.frame rfl rfl rfl rfl rfl rfl rfl⟩
  · intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact h.below.checks k hk
    · obtain rfl := List.mem_singleton.mp hk
      exact Interpolated.below_productCheck (by omega) (by omega) (by omega) _ _ h.below.claim
  · have E := h.evals mask hm.of_concat
    obtain ⟨ka, kb, kc⟩ := hm.kid_new 0 Nat.zero_lt_one
    rw [h.words.kw_len, hkw, Nat.add_zero] at ka kb kc
    have k1 : (Affine.read (rec.1 0) (p.aStart + e)).eval mask = rec.1 0 + u 0 := by
      rw [Affine.eval_read, ka]
      rfl
    have k2 : (Affine.read (rec.1 1) (p.bStart + e)).eval mask = rec.1 1 + u 1 := by
      rw [Affine.eval_read, kb]
      rfl
    refine ⟨E.claim, E.linear, k1, k2, fun k hk => ?_, E.arith, E.binary⟩
    rcases List.mem_append.mp hk with hk | hk
    · exact E.checks k hk
    · obtain rfl := List.mem_singleton.mp hk
      change (Interpolated.productCheck (p.aStart + e) (p.bStart + e) (p.cStart + e)
        (.read (rec.1 0) (p.aStart + e)) (.read (rec.1 1) (p.bStart + e)) s.claim).eval mask = 0
      rw [hl, hr]
      exact Interpolated.eval_productCheck mask _ _ _ s.claim l r (u 0) (u 1) ka kb kc
        (E.claim.trans hlr.symm)

/-- **The three forms at the point vanish on the words of the draws.** Let all pairs of factors
but the last be drawn before the draw `pe`, which adds the pair `t`. Let the weight of the last
node at `ρ` be nonzero. Then the forms for the evaluations `weight * (normal + t)` vanish: these
are the values at `ρ` of the polynomials through all factors
(`Interpolated.weight_mul_normal_add`), the words of the factors are the pairs drawn and the
words of the product are `kidProducts` (`Interpolated.eval_evalChecks`). -/
theorem evals_vanish {pads : List (PadEv (sorts Fp Fq2) (kind p))}
    {pe : PadEv (sorts Fp Fq2) (kind p)} (mask : ℕ → F128) (hpt : p.pointTrees = true)
    (hm : Compat p (pads ++ [pe]) mask)
    (hK : (pads.flatMap kidPairs).length = p.rowsLog + 1) (t : F128 × F128)
    (hpe : kidPairs pe = [t]) {ρ : F128}
    (hw : Interpolated.weight (Interpolated.low p.treeNodes) ρ (Fin.last (p.rowsLog + 1)) ≠ 0) :
    ∀ k ∈ Interpolated.evalChecks p.aStart p.bStart p.cStart p.treeNodes ρ
        (Interpolated.weight (Interpolated.low p.treeNodes) ρ (Fin.last (p.rowsLog + 1)) *
          (Interpolated.normal (Interpolated.low p.treeNodes) ρ
            (fun j : Fin (p.rowsLog + 1) => (kidWord pads j).1) + t.1))
        (Interpolated.weight (Interpolated.low p.treeNodes) ρ (Fin.last (p.rowsLog + 1)) *
          (Interpolated.normal (Interpolated.low p.treeNodes) ρ
            (fun j : Fin (p.rowsLog + 1) => (kidWord pads j).2) + t.2)),
      k.eval mask = 0 := by
  have hlen : ((pads ++ [pe]).flatMap kidPairs).length = p.rowsLog + 2 := by
    rw [flatMap_concat, List.length_append, hK, hpe]
    rfl
  have hlast : kidWord (pads ++ [pe]) (p.rowsLog + 1) = t := by
    have := kidWord_concat_add (pads := pads) (pe := pe) 0
    rwa [Nat.add_zero, hK, hpe] at this
  have hlow : ∀ j, j < p.rowsLog + 1 → kidWord (pads ++ [pe]) j = kidWord pads j :=
    fun j hj => kidWord_concat_lt (by omega)
  have ha : ∀ j : Fin (p.rowsLog + 1 + 1), mask (p.aStart + (j : ℕ)) =
      (kidWord (pads ++ [pe]) (j : ℕ)).1 :=
    fun j => (hm.2.2.2.1 j (by have := j.2; omega)).1
  have hb : ∀ j : Fin (p.rowsLog + 1 + 1), mask (p.bStart + (j : ℕ)) =
      (kidWord (pads ++ [pe]) (j : ℕ)).2 :=
    fun j => (hm.2.2.2.1 j (by have := j.2; omega)).2.1
  have hc : ∀ j : Fin (2 * (p.rowsLog + 1) + 1), mask (p.cStart + (j : ℕ)) =
      Interpolated.products p.treeNodes
        (fun i : Fin (p.rowsLog + 1 + 1) => (kidWord (pads ++ [pe]) (i : ℕ)).1)
        (fun i : Fin (p.rowsLog + 1 + 1) => (kidWord (pads ++ [pe]) (i : ℕ)).2) j :=
    hm.2.2.2.2 (by omega)
  have hsa : (Fin.snoc (fun j : Fin (p.rowsLog + 1) => (kidWord pads (j : ℕ)).1) t.1 :
      Fin (p.rowsLog + 1 + 1) → F128) =
      fun i : Fin (p.rowsLog + 1 + 1) => (kidWord (pads ++ [pe]) (i : ℕ)).1 := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      exact (congrArg Prod.fst hlast).symm
    · rw [Fin.snoc_castSucc]
      exact (congrArg Prod.fst (hlow j j.2)).symm
  have hsb : (Fin.snoc (fun j : Fin (p.rowsLog + 1) => (kidWord pads (j : ℕ)).2) t.2 :
      Fin (p.rowsLog + 1 + 1) → F128) =
      fun i : Fin (p.rowsLog + 1 + 1) => (kidWord (pads ++ [pe]) (i : ℕ)).2 := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      exact (congrArg Prod.snd hlast).symm
    · rw [Fin.snoc_castSucc]
      exact (congrArg Prod.snd (hlow j j.2)).symm
  have hz := Interpolated.eval_evalChecks mask (p.treeNodes_injective hpt) _ _ ρ ha hb hc
  rw [← hsa, ← hsb, ← Interpolated.weight_mul_normal_add hw,
    ← Interpolated.weight_mul_normal_add hw] at hz
  exact hz

/-- **The two evaluations keep the invariant**, when the record is as `StepOk` says: the three
forms at the point vanish (`Interpolated.eval_evalChecks`). The words of the factors are the
pairs drawn, the last of them at this step, and the words of the product are the values
`kidProducts` at the nodes, which `Compat` gives once all pairs are drawn. -/
theorem inv_gkrEvals (h : Inv p σ pads s c) (rec : (kind p .gkrEvals).Record (sorts Fp Fq2))
    (u : (kind p .gkrEvals).Pad (sorts Fp Fq2)) (hok : Ok p σ .gkrEvals)
    (hstep : StepOk s pads c ⟨.gkrEvals, u⟩ ⟨.gkrEvals, rec⟩) :
    Inv p (σ.bump .gkrEvals) (pads ++ [⟨.gkrEvals, u⟩]) (advance P ctx s ⟨.gkrEvals, rec⟩)
      (cstep P ctx s c ⟨.gkrEvals, u⟩ ⟨.gkrEvals, rec⟩) := by
  obtain ⟨hkw, -, hpt⟩ := hok
  obtain ⟨hw, h0, h1⟩ := hstep
  have hN := p.affineWords_eq
  have hT := p.treeWords_of hpt
  have hA : p.aStart = p.gkrRoundWords := rfl
  have hB : p.bStart = p.gkrRoundWords + (p.rowsLog + 2) := rfl
  have hC : p.cStart = p.gkrRoundWords + 2 * (p.rowsLog + 2) := rfl
  have hK : (pads.flatMap kidPairs).length = p.rowsLog + 1 := h.words.kw_len.trans hkw
  refine ⟨h.words.step rfl rfl rfl h.words.next_gkr h.words.next_gate,
    ⟨h.below.claim, h.below.linear, h.below.kid1, h.below.kid2, ?_⟩,
    ⟨h.lens.arith, h.lens.binary, h.lens.weights⟩, fun mask hm => ?_,
    h.opening.frame rfl rfl rfl rfl rfl rfl rfl⟩
  · intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact h.below.checks k hk
    · exact Interpolated.below_evalChecks (by omega) (by omega) (by omega) _ _ _ _ k hk
  · have E := h.evals mask hm.of_concat
    refine ⟨E.claim, E.linear, E.kid1, E.kid2, fun k hk => ?_, E.arith, E.binary⟩
    rcases List.mem_append.mp hk with hk | hk
    · exact E.checks k hk
    · rw [h0, h1] at hk
      exact evals_vanish mask hpt hm hK (u 0, u 1) rfl hw k hk

/-- **The weights after the point keep the invariant**, as the end of the product trees does
without the point (`inv_gkrFinish`): the batched claim, which now holds the checks of all
layers and the three forms at the point, has the value of the clear claim. -/
theorem inv_gkrFinishPoint (h : Inv p σ pads s c)
    (rec : (kind p .gkrFinishPoint).Record (sorts Fp Fq2))
    (u : (kind p .gkrFinishPoint).Pad (sorts Fp Fq2)) :
    Inv p (σ.bump .gkrFinishPoint) (pads ++ [⟨.gkrFinishPoint, u⟩])
      (advance P ctx s ⟨.gkrFinishPoint, rec⟩)
      (cstep P ctx s c ⟨.gkrFinishPoint, u⟩ ⟨.gkrFinishPoint, rec⟩) := by
  refine ⟨h.words.step rfl rfl rfl h.words.next_gkr h.words.next_gate,
    ⟨h.below.claim, h.below.linear, h.below.kid1, h.below.kid2, h.below.checks⟩,
    ⟨fun _ => ?_, h.lens.binary, h.lens.weights⟩, fun mask hm => ?_,
    h.opening.frame rfl rfl rfl rfl rfl rfl rfl⟩
  · change ((finishAffine s.claim s.checks _).dense p.affineWords).length = _
    simp [Affine.dense]
  · have E := h.evals mask hm.of_concat
    refine ⟨E.claim, E.linear, E.kid1, E.kid2, E.checks, ?_, E.binary⟩
    change (finishAffine s.claim s.checks (List.ofFn rec)).announced + P.leafConst ctx s.seen +
      ∑ i : Fin p.affineWords,
        ((finishAffine s.claim s.checks (List.ofFn rec)).dense p.affineWords).getD i 0 * mask i =
      c.claim + P.leafConst ctx s.seen
    rw [add_right_comm, finish_eval mask _ _ _ _ h.below.claim h.below.checks E.checks, E.claim]

/-- The initial claim of the binary gates keeps the invariant: its pad is the first gate word. -/
theorem inv_gateClaim (h : Inv p σ pads s c) (rec : (kind p .gateClaim).Record (sorts Fp Fq2))
    (u : (kind p .gateClaim).Pad (sorts Fp Fq2)) (hok : Ok p σ .gateClaim) :
    Inv p (σ.bump .gateClaim) (pads ++ [⟨.gateClaim, u⟩]) (advance P ctx s ⟨.gateClaim, rec⟩)
      (cstep P ctx s c ⟨.gateClaim, u⟩ ⟨.gateClaim, rec⟩) := by
  obtain ⟨hgw, how⟩ := hok
  have htail : (pads.flatMap tailWords).length = 0 := by rw [h.opening.tail_len, hgw, how]
  have hN := p.affineWords_eq
  have hG := p.gkrWords_eq
  refine ⟨h.words.step rfl rfl rfl (fun hg => absurd hg (Nat.succ_ne_zero _))
      (fun _ _ => by change p.gkrWords + 1 = p.gkrWords + (σ.gw + 1); rw [hgw]),
    ⟨Affine.below_read (by omega) _, Affine.below_read (by omega) _, h.below.kid1,
      h.below.kid2, fun _ hk => (nomatch hk)⟩,
    ⟨h.lens.arith, h.lens.binary, h.lens.weights⟩, fun mask hm => ?_,
    h.opening.gate how rfl rfl rfl rfl rfl rfl⟩
  have E := h.evals mask hm.of_concat
  have h0 : mask p.gkrWords = u 0 := by
    have := hm.tail_new 0 Nat.zero_lt_one
    rw [htail] at this
    exact this
  have hread : (Affine.read (rec.1 0) p.gkrWords).eval mask = rec.1 0 + u 0 := by
    rw [Affine.eval_read, h0]
  exact ⟨hread, hread, E.kid1, E.kid2, fun _ hk => (nomatch hk), E.arith, E.binary⟩

/-- **A round of the binary gates keeps the invariant**: the form after the round has the value
`Mask.binaryUpdate` of the clear claim and the clear messages (`Checks.eval_gateRoundAffine`). -/
theorem inv_gateRound (h : Inv p σ pads s c) (t : ℕ)
    (rec : (kind p (.gateRound t)).Record (sorts Fp Fq2))
    (u : (kind p (.gateRound t)).Pad (sorts Fp Fq2)) (hok : Ok p σ (.gateRound t)) :
    Inv p (σ.bump (.gateRound t)) (pads ++ [⟨.gateRound t, u⟩])
      (advance P ctx s ⟨.gateRound t, rec⟩)
      (cstep P ctx s c ⟨.gateRound t, u⟩ ⟨.gateRound t, rec⟩) := by
  obtain ⟨hpos, hroom, how⟩ := hok
  have hn : s.nextWord = p.gkrWords + σ.gw := h.words.next_gate hpos (by omega)
  have htail : (pads.flatMap tailWords).length = σ.gw := by
    rw [h.opening.tail_len, how]
    rfl
  have hN := p.affineWords_eq
  have hG := p.gkrWords_eq
  refine ⟨h.words.step rfl rfl rfl (fun hg => absurd hg (Nat.succ_ne_zero _))
      (fun _ _ => by change s.nextWord + 2 = p.gkrWords + (σ.gw + 2); omega),
    ⟨below_gateRoundAffine h.below.claim (Affine.below_read (by omega) _)
      (Affine.below_read (by omega) _) _, h.below.linear, h.below.kid1, h.below.kid2,
      h.below.checks⟩,
    ⟨h.lens.arith, h.lens.binary, h.lens.weights⟩, fun mask hm => ?_,
    h.opening.gate how rfl rfl rfl rfl rfl rfl⟩
  have E := h.evals mask hm.of_concat
  have h0 : mask s.nextWord = u 0 := by
    rw [hn, ← htail]
    exact hm.tail_new 0 Nat.zero_lt_two
  have h1 : mask (s.nextWord + 1) = u 1 := by
    rw [hn, ← htail, Nat.add_assoc]
    exact hm.tail_new 1 Nat.one_lt_two
  refine ⟨?_, E.linear, E.kid1, E.kid2, E.checks, E.arith, E.binary⟩
  change (gateRoundAffine (rec.2 0) s.claim (.read (rec.1 0) s.nextWord)
    (.read (rec.1 1) (s.nextWord + 1))).eval mask =
      Mask.binaryUpdate (rec.2 0) c.claim (rec.1 0 + u 0) (rec.1 1 + u 1)
  rw [eval_gateRoundAffine, E.claim, Affine.eval_read, Affine.eval_read, h0, h1]

/-- **The terminals of the binary gates keep the invariant**, when the record is as `StepOk`
says. -/
theorem inv_gateChildren (h : Inv p σ pads s c)
    (rec : (kind p .gateChildren).Record (sorts Fp Fq2))
    (w : (kind p .gateChildren).Pad (sorts Fp Fq2)) (hok : Ok p σ .gateChildren)
    (hstep : StepOk s pads c ⟨.gateChildren, w⟩ ⟨.gateChildren, rec⟩) :
    Inv p (σ.bump .gateChildren) (pads ++ [⟨.gateChildren, w⟩])
      (advance P ctx s ⟨.gateChildren, rec⟩)
      (cstep P ctx s c ⟨.gateChildren, w⟩ ⟨.gateChildren, rec⟩) := by
  obtain ⟨hgw, how⟩ := hok
  have htail : (pads.flatMap tailWords).length = σ.gw := by
    rw [h.opening.tail_len, how]
    rfl
  have hN := p.affineWords_eq
  have hG := p.gkrWords_eq
  refine ⟨h.words.step rfl rfl rfl (fun hg => absurd hg (Nat.succ_ne_zero _))
      (fun _ hle => absurd hle (by change ¬ σ.gw + 6 ≤ _; omega)),
    ⟨h.below.claim, h.below.linear, Affine.below_read (by omega) _,
      Affine.below_read (by omega) _, ?_⟩,
    ⟨h.lens.arith, h.lens.binary, h.lens.weights⟩, fun mask hm => ?_,
    h.opening.gate how rfl rfl rfl rfl rfl rfl⟩
  · intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact h.below.checks k hk
    · exact below_productChecks (by omega) h.below.claim _ _ _ _ _ k hk
  · have E := h.evals mask hm.of_concat
    obtain ⟨k1, k2, kc⟩ := children_evals mask (p.gkrWords + 1 + 2 * p.productLog) s.claim
      c.claim E.claim (tripleParts rec).1 (tripleParts rec).2.1 (tripleParts rec).2.2 w hstep
      (fun j hj => by
        have := hm.tail_new j hj
        rw [htail, hgw, ← Nat.add_assoc, ← Nat.add_assoc] at this
        exact this)
    exact ⟨E.claim, E.linear, k1, k2,
      fun k hk => (List.mem_append.mp hk).elim (E.checks k) (kc k), E.arith, E.binary⟩

/-- The scalar `η` keeps the invariant: both sides add the terminals to the first message. -/
theorem inv_gateEta (h : Inv p σ pads s c) (rec : (kind p .gateEta).Record (sorts Fp Fq2))
    (u : (kind p .gateEta).Pad (sorts Fp Fq2)) :
    Inv p (σ.bump .gateEta) (pads ++ [⟨.gateEta, u⟩]) (advance P ctx s ⟨.gateEta, rec⟩)
      (cstep P ctx s c ⟨.gateEta, u⟩ ⟨.gateEta, rec⟩) := by
  refine ⟨h.words.step rfl rfl rfl h.words.next_gkr h.words.next_gate,
    ⟨h.below.claim, (h.below.linear.addScaled h.below.kid1 _).addScaled h.below.kid2 _,
      h.below.kid1, h.below.kid2, h.below.checks⟩,
    ⟨h.lens.arith, h.lens.binary, h.lens.weights⟩, fun mask hm => ?_,
    h.opening.frame rfl rfl rfl rfl rfl rfl rfl⟩
  have E := h.evals mask hm.of_concat
  refine ⟨E.claim, ?_, E.kid1, E.kid2, E.checks, E.arith, E.binary⟩
  change ((s.linear.addScaled s.kids.1 (rec 0)).addScaled s.kids.2 (rec 0 * rec 0)).eval mask =
    c.linear + rec 0 * c.kids.1 + rec 0 * rec 0 * c.kids.2
  rw [Affine.eval_addScaled, Affine.eval_addScaled, E.linear, E.kid1, E.kid2]

/-- **The end of the binary gate reduction keeps the invariant** (`finish_eval`). -/
theorem inv_gateFinish (h : Inv p σ pads s c)
    (rec : (kind p .gateFinish).Record (sorts Fp Fq2))
    (u : (kind p .gateFinish).Pad (sorts Fp Fq2)) :
    Inv p (σ.bump .gateFinish) (pads ++ [⟨.gateFinish, u⟩]) (advance P ctx s ⟨.gateFinish, rec⟩)
      (cstep P ctx s c ⟨.gateFinish, u⟩ ⟨.gateFinish, rec⟩) := by
  refine ⟨h.words.step rfl rfl rfl h.words.next_gkr h.words.next_gate,
    ⟨h.below.claim, h.below.linear, h.below.kid1, h.below.kid2, h.below.checks⟩,
    ⟨h.lens.arith, fun _ => ?_, h.lens.weights⟩, fun mask hm => ?_,
    h.opening.frame rfl rfl rfl rfl rfl rfl rfl⟩
  · change ((finishAffine s.linear s.checks _).dense p.affineWords).length = _
    simp [Affine.dense]
  · have E := h.evals mask hm.of_concat
    refine ⟨E.claim, E.linear, E.kid1, E.kid2, E.checks, E.arith, ?_⟩
    change (finishAffine s.linear s.checks (List.ofFn rec)).announced +
      ∑ i : Fin p.affineWords,
        ((finishAffine s.linear s.checks (List.ofFn rec)).dense p.affineWords).getD i 0 * mask i =
      c.linear
    rw [finish_eval mask _ _ _ _ h.below.linear h.below.checks E.checks, E.linear]

/-- **The batch keeps the invariant**: the joined target exceeds the joined clear target by the
mask words with the joined weights. This starts the opening sumcheck. -/
theorem inv_batchBeta (h : Inv p σ pads s c) (rec : (kind p .batchBeta).Record (sorts Fp Fq2))
    (u : (kind p .batchBeta).Pad (sorts Fp Fq2)) (hok : Ok p σ .batchBeta) :
    Inv p (σ.bump .batchBeta) (pads ++ [⟨.batchBeta, u⟩]) (advance P ctx s ⟨.batchBeta, rec⟩)
      (cstep P ctx s c ⟨.batchBeta, u⟩ ⟨.batchBeta, rec⟩) := by
  obtain ⟨hfa, hfb, how⟩ := hok
  have hlen : s.arith.2.length = s.binary.2.length :=
    (h.lens.arith hfa).trans (h.lens.binary hfb).symm
  refine ⟨h.words.step rfl rfl rfl h.words.next_gkr h.words.next_gate,
    ⟨h.below.claim, h.below.linear, h.below.kid1, h.below.kid2, h.below.checks⟩,
    ⟨h.lens.arith, h.lens.binary, fun _ => ?_⟩, fun mask hm => ?_, ?_⟩
  · change (List.zipWith _ s.arith.2 s.binary.2).length = _
    rw [List.length_zipWith, ← hlen, Nat.min_self, h.lens.arith hfa]
  · have E := h.evals mask hm.of_concat
    exact ⟨E.claim, E.linear, E.kid1, E.kid2, E.checks, E.arith, E.binary⟩
  · obtain ⟨G, rs, T₀, c₀, a1, a2, a3, a4, -⟩ := h.opening
    obtain rfl : rs = [] := List.length_eq_zero_iff.mp (a3.trans how)
    refine ⟨G, [], (advance P ctx s ⟨.batchBeta, rec⟩).target,
      (cstep P ctx s c ⟨.batchBeta, u⟩ ⟨.batchBeta, rec⟩).target,
      by rw [flatMap_concat, a1]; exact List.append_nil _, a2, a3, a4, rfl, rfl,
      fun mask hm => ?_⟩
    have E := h.evals mask hm.of_concat
    have hw : ∀ i : Fin p.affineWords, (advance P ctx s ⟨.batchBeta, rec⟩).weights.getD i 0 =
        s.arith.2.getD i 0 + rec 0 * s.binary.2.getD i 0 := fun i => getD_batch _ _ _ _ hlen
    simp only [hw, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have A := E.arith
    have B := E.binary
    change s.arith.1 + rec 0 * (s.binary.1 + P.gateConst ctx s.seen) =
      c.arith + rec 0 * (c.binary + P.gateConst ctx s.seen) + _
    linear_combination A + rec 0 * B -
      (∑ i : Fin p.affineWords, s.arith.2.getD i 0 * mask i +
        rec 0 * ∑ i : Fin p.affineWords, s.binary.2.getD i 0 * mask i) *
          CharTwo.two_eq_zero (R := F128)

/-- **A round of the opening sumcheck keeps the invariant**: the public and the clear target
both take one more round of `runOpening`, and the two pads follow the earlier ones. -/
theorem inv_openingRound (h : Inv p σ pads s c) (t : ℕ)
    (rec : (kind p (.openingRound t)).Record (sorts Fp Fq2))
    (u : (kind p (.openingRound t)).Pad (sorts Fp Fq2)) :
    Inv p (σ.bump (.openingRound t)) (pads ++ [⟨.openingRound t, u⟩])
      (advance P ctx s ⟨.openingRound t, rec⟩)
      (cstep P ctx s c ⟨.openingRound t, u⟩ ⟨.openingRound t, rec⟩) := by
  refine ⟨h.words.step rfl rfl rfl h.words.next_gkr h.words.next_gate,
    ⟨h.below.claim, h.below.linear, h.below.kid1, h.below.kid2, h.below.checks⟩,
    ⟨h.lens.arith, h.lens.binary, h.lens.weights⟩, fun mask hm => ?_, ?_⟩
  · have E := h.evals mask hm.of_concat
    exact ⟨E.claim, E.linear, E.kid1, E.kid2, E.checks, E.arith, E.binary⟩
  · obtain ⟨G, rs, T₀, c₀, a1, a2, a3, a4, a5, a6, a7⟩ := h.opening
    refine ⟨G, rs ++ [(((rec.1 0 + u 0, rec.1 1 + u 1), (u 0, u 1)), rec.2 0)], T₀, c₀, ?_, a2,
      ?_, ?_, ?_, ?_, fun mask hm => a7 mask hm.of_concat⟩
    · rw [flatMap_concat, a1, List.append_assoc]
      simp [openingPads, tailWords]
    · rw [List.length_append, a3]
      rfl
    · change s.openPoint ++ [rec.2 0] = _
      rw [a4, List.map_append]
      rfl
    · change Mask.binaryUpdate (rec.2 0) s.target (rec.1 0) (rec.1 1) = _
      rw [a5]
      simp [runOpening, OpenRound.sent, List.foldl_append, add_assoc,
        CharTwo.add_self_eq_zero]
    · change Mask.binaryUpdate (rec.2 0) c.target (rec.1 0 + u 0) (rec.1 1 + u 1) = _
      rw [a6]
      simp [runOpening, OpenRound.clear, List.foldl_append]

/-- **Every step keeps the invariant.** Let the invariant hold before step `l`, let the step
have what `Ok` asks of the steps before it, and let its record be as `StepOk` says. Then the
invariant holds after the step, for the verifier's state after `advance` and the clear state
after `cstep`. -/
theorem inv_step (h : Inv p σ pads s c) (l : Label) (e : (kind p l).Record (sorts Fp Fq2))
    (u : (kind p l).Pad (sorts Fp Fq2)) (hok : Ok p σ l)
    (hstep : StepOk s pads c ⟨l, u⟩ ⟨l, e⟩) :
    Inv p (σ.bump l) (pads ++ [⟨l, u⟩]) (advance P ctx s ⟨l, e⟩)
      (cstep P ctx s c ⟨l, u⟩ ⟨l, e⟩) := by
  cases l with
  | coordinateQuotients => exact inv_root P ctx h e u hok
  | gkrRound e' t => exact inv_gkrRound P ctx h e' t e u hok
  | gkrChildren e' => exact inv_gkrChildren P ctx h e' e u hok hstep
  | gkrJoin e' => exact inv_gkrJoin P ctx h e' e u
  | gkrFinish => exact inv_gkrFinish P ctx h e u
  | gateClaim => exact inv_gateClaim P ctx h e u hok
  | gateRound t => exact inv_gateRound P ctx h t e u hok
  | gateChildren => exact inv_gateChildren P ctx h e u hok hstep
  | gateEta => exact inv_gateEta P ctx h e u
  | gateFinish => exact inv_gateFinish P ctx h e u
  | batchBeta => exact inv_batchBeta P ctx h e u hok
  | openingRound t => exact inv_openingRound P ctx h t e u
  | gkrKids e' => exact inv_gkrKids P ctx h e' e u hok hstep
  | gkrEvals => exact inv_gkrEvals P ctx h e u hok hstep
  | gkrFinishPoint => exact inv_gkrFinishPoint P ctx h e u
  | _ => exact inv_quiet P ctx h (by exact True.intro) e u

end Steps

end PQZcash.Hinoki.ZK.Recovery
