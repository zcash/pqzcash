module

public import PQZcash.Hinoki.ZK.ClaimChain
public import PQZcash.Hinoki.ZK.OpeningSum

@[expose] public section

/-!
# The claim before trace packing, from hypotheses on single steps

`Claim.lean` proves the obligations of the replay from `LocalFacts`, whose field `incoming_holds` is
the claim before trace packing on every run. This file proves that field for every profile from
hypotheses that each concern one step of the honest prover (`incoming_holds_of_steps`, `StepFacts`).

## Setting

`ClaimChain.lean` gives the clear run `clearFold`: the verifier's computation on the prover's
clear messages. The committed bits are a table `bitTable`, with bit `k` of witness word `j` at
index `j * 2 ^ packingLog + k`. The public weights of the bits are `Tables`, and `wfold` folds
them along the log as the opening rounds bind index bits. `Checks.cubeSum` and
`Checks.roundCoeffs` of `OpeningSum.lean` are the sum and the round message of the product of two
tables.

## The hypotheses

Each is a statement about every reachable state before one kind of step.

* `GkrProducts`, before the children of a layer: the two clear children multiply to the claim
  of the clear run.
* `GateProduct`, before the terminals of the binary gates: the same.
* `LeafProjection`, before `gkrFinish`: the clear claim plus the constant of the leaves is the
  sum of the committed bits with the arithmetic weights.
* `GateProjection`, before `batchBeta`: the clear binary claim plus the constant of the gates is
  the sum of the committed bits with the binary weights.
* `OpeningRounds`, before an opening round: the two clear coefficients are `roundCoeffs` of the
  folded weight table and the folded table of the bits.
* `WeightAtFolds`, before trace packing: `weightAt` is the folded weight table at index zero.
  It reads the public log only.
* `MasksLayout`, `WordsFixed`: the mask words are the draws by position, and the witness words
  do not change from the end of the product trees on.

## What is proved

1. `reach_inv`: the invariant `Inv` of `ClaimChain.lean` on every reachable state.
2. `incoming_target_eq_clear`: before trace packing, the public target is the committed mask
   words with their weights plus the clear target. It uses `GkrProducts`, `GateProduct` and
   `MasksLayout` only.
3. `reach_sums`: the clear claims are sums over the committed bits (`Sums`). The batch is
   linearity, and an opening round is `Checks.binaryUpdate_cubeSum`.
4. `incoming_holds_of_steps`: `IncomingHolds`. After the last round the sum has one term, and
   `bitTable_sum` writes it by word and lane.
5. `StepFacts.localFacts`: the step facts give `LocalFacts`.

## What the hypotheses still contain

* `GkrProducts` and `GateProduct` are each one equation at one step, but the equation holds for
  Hinoki only because the rounds before it were honest. No table model of a layer of the product
  trees or of the binary gates is built here, so the rounds of these two sumchecks are not split
  into hypotheses on single rounds. `ClaimTables.lean` has such a model and derives both. The
  masks of these rounds are handled: `inv_step` needs no hypothesis for them.
* `LeafProjection` and `GateProjection` are the projections of
  `pcs/bitz/mod.rs` and `binary_sumcheck.rs` on the committed bits. They are not derived from a
  model of the leaves or of the gates.
* `OpeningRounds` is on single rounds, and the rounds compose here.
* This file shows no model of Hinoki's prover that satisfies `StepFacts`.
-/

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Oracle PQZcash.Fields Schedule Checks

/-! ## The weights of the opened claim -/

section Weights

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt Hd Pins : Type} {p : Profile}

/-- **The public weight of each committed bit** in the two claims that the opening sumcheck
receives. `arithWeight ctx evs i` is the weight of bit `i` in the claim of the product trees, from
the log `evs` before the step `gkrFinish` (`pcs/bitz/mod.rs:643-716`,
`pcs/bitz/integer_folds.rs:96-123`). `binaryWeight ctx evs i` is its weight in the claim of the
binary gates and the cell bindings, from the log before the step `batchBeta`
(`binary_sumcheck.rs:119-133`, `:812-866`). Bit `i` is bit `i % 2 ^ packingLog` of witness word
`i / 2 ^ packingLog`. The Rust keeps both as sums of products of a row table and a column table.
No property is assumed here. -/
structure Tables (p : Profile) (Fp Fq2 Stmt Hd Pins : Type) [Field Fp] [DecidableEq Fp]
    [Field Fq2] [DecidableEq Fq2] where
  /-- The weight of each bit in the arithmetic claim. -/
  arithWeight : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → ℕ → F128
  /-- The weight of each bit in the binary claim. -/
  binaryWeight : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → ℕ → F128

/-- The weight table of the opening sumcheck as the verifier could keep it: the arithmetic
weights, and the weights of the batched claim with the index bits bound so far. -/
structure WState where
  /-- The weights of the arithmetic claim. -/
  arith : ℕ → F128
  /-- The weights of the batched claim, folded by the challenges of the opening rounds. -/
  weight : ℕ → F128

/-- No weights before the first record. -/
def WState.init : WState :=
  ⟨fun _ => 0, fun _ => 0⟩

/-- One record of the log, read after the records `seen`. The end of the product trees fixes the
arithmetic weights. The scalar `β` adds the binary weights (`pcs/mod.rs:439-472`). An opening
round binds the lowest index bit to its challenge (`ring_switch/mod.rs:452-457`). -/
def wstep (T : Tables p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)
    (seen : List (Event p Fp Fq2)) (w : WState) : Event p Fp Fq2 → WState
  | ⟨.gkrFinish, _⟩ => { w with arith := T.arithWeight ctx seen }
  | ⟨.gkrFinishPoint, _⟩ => { w with arith := T.arithWeight ctx seen }
  | ⟨.batchBeta, rec⟩ =>
      { w with weight := fun i => w.arith i + rec 0 * T.binaryWeight ctx seen i }
  | ⟨.openingRound _, rec⟩ => { w with weight := foldLow (rec.2 0) w.weight }
  | _ => w

/-- One record: remember it and update the weights. -/
def wpair (T : Tables p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)
    (x : List (Event p Fp Fq2) × WState) (ev : Event p Fp Fq2) :
    List (Event p Fp Fq2) × WState :=
  (x.1 ++ [ev], wstep T ctx x.1 x.2 ev)

/-- **The weight table after the records `evs`.** It is a function of the public log. -/
def wfold (T : Tables p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)
    (evs : List (Event p Fp Fq2)) : WState :=
  (evs.foldl (wpair T ctx) ([], WState.init)).2

/-- One more record is one more step, which reads the records before it. -/
theorem wfold_concat (T : Tables p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)
    (evs : List (Event p Fp Fq2)) (ev : Event p Fp Fq2) :
    wfold T ctx (evs ++ [ev]) = wstep T ctx evs (wfold T ctx evs) ev := by
  have hfst : ∀ evs : List (Event p Fp Fq2),
      (evs.foldl (wpair T ctx) ([], WState.init)).1 = evs := by
    intro evs
    induction evs using List.reverseRecOn with
    | nil => rfl
    | append_singleton evs ev ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, wpair, ih]
  rw [wfold, List.foldl_append, List.foldl_cons, List.foldl_nil, wpair, hfst]
  rfl

/-- Bit `k` of witness word `j` as a field element, and zero outside the witness words and the
lanes. -/
def bitCell (P : Compiled p Fp Fq2 Stmt Hd Pins) (w : Fin P.witnessWords → F128) (j k : ℕ) :
    F128 :=
  if h : j < P.witnessWords ∧ k < p.lanes then P.coord (w ⟨j, h.1⟩) ⟨k, h.2⟩ else 0

/-- **The table of the committed bits**: entry `i` is bit `i % 2 ^ packingLog` of witness word
`i / 2 ^ packingLog`. This is the bit order of the opening sumcheck, whose point splits into the
lane coordinates and the word coordinates (`ring_switch/mod.rs:41`). -/
def bitTable (P : Compiled p Fp Fq2 Stmt Hd Pins) (w : Fin P.witnessWords → F128) (i : ℕ) :
    F128 :=
  bitCell P w (i / 2 ^ P.packingLog) (i % 2 ^ P.packingLog)

/-- The steps from the end of the product trees to the last opening round. -/
def Late : Label → Prop
  | .gkrFinish | .gateBatch | .gateClaim | .gateRound _ | .gateChildren | .gateEta | .gateFinish
  | .bindingSeed | .batchBeta | .openingRound _ | .gkrFinishPoint => True
  | _ => False

/-! ## The invariant of the clear sumcheck

`Sums` says that the clear run proves true claims about the committed bits `bits`: after the end
of the product trees the arithmetic claim is the bits with the arithmetic weights, and from the
batch on the claim of the opening sumcheck is the sum of the products of the two folded
tables. -/

/-- **The clear claims are sums over the committed bits.** `bits` is the table of the committed
bits, `σ` the count of the steps done, `s`, `c` and `w` the verifier's state, the clear state and
the weight table. -/
structure Sums (p : Profile) (bits : ℕ → F128) (σ : Count) (s : VState (Event p Fp Fq2))
    (c : CState) (w : WState) : Prop where
  /-- After the end of the product trees, the arithmetic claim. -/
  arith : 0 < σ.fa → σ.tr = 0 →
    c.arith = ∑ i ∈ Finset.range (2 ^ p.logBits), w.arith i * bits i
  /-- After the batch, the claim of the opening sumcheck. -/
  target : 0 < σ.fa → 0 < σ.fβ → σ.tr = 0 →
    c.target = cubeSum (p.logBits - σ.ow) w.weight (foldAll s.openPoint bits)

/-- **What `Sums` asks of a step.** At the end of the product trees, the clear claim with the
constant of the leaves is the bits with the arithmetic weights. At the batch, the clear binary
claim with the constant of the gates is the bits with the binary weights. In an opening round, the
two clear messages are the round coefficients of the two folded tables. Nothing for any other
step. -/
def SumOk (P : Compiled p Fp Fq2 Stmt Hd Pins) (T : Tables p Fp Fq2 Stmt Hd Pins)
    (ctx : Ctx Stmt Hd Pins) (bits : ℕ → F128) (s : VState (Event p Fp Fq2)) (c : CState)
    (w : WState) (pe : PadEv (sorts Fp Fq2) (kind p)) : Event p Fp Fq2 → Prop
  | ⟨.gkrFinish, _⟩ =>
      c.claim + P.leafConst ctx s.seen =
        ∑ i ∈ Finset.range (2 ^ p.logBits), T.arithWeight ctx s.seen i * bits i
  | ⟨.gkrFinishPoint, _⟩ =>
      c.claim + P.leafConst ctx s.seen =
        ∑ i ∈ Finset.range (2 ^ p.logBits), T.arithWeight ctx s.seen i * bits i
  | ⟨.batchBeta, _⟩ =>
      c.binary + P.gateConst ctx s.seen =
        ∑ i ∈ Finset.range (2 ^ p.logBits), T.binaryWeight ctx s.seen i * bits i
  | ⟨.openingRound _, rec⟩ =>
      (fun i => rec.1 i + padPair pe i) =
        roundCoeffs (p.logBits - s.openPoint.length - 1) w.weight (foldAll s.openPoint bits)
  | _ => True

variable {σ σ' : Count} {pads : List (PadEv (sorts Fp Fq2) (kind p))}
  {s s' : VState (Event p Fp Fq2)} {c c' : CState} {w w' : WState} {bits bits' : ℕ → F128}

/-- Before the end of the product trees `Sums` says nothing. -/
theorem Sums.of_fa (h : σ.fa = 0) : Sums p bits σ s c w :=
  ⟨fun h' => absurd h (Nat.ne_of_gt h'), fun h' => absurd h (Nat.ne_of_gt h')⟩

/-- After trace packing `Sums` says nothing. -/
theorem Sums.of_tr (h : σ.tr ≠ 0) : Sums p bits σ s c w :=
  ⟨fun _ h' => absurd h' h, fun _ _ h' => absurd h' h⟩

/-- A step that changes nothing that `Sums` reads. -/
theorem Sums.frame (h : Sums p bits σ s c w) (h1 : σ'.fa = σ.fa) (h2 : σ'.fβ = σ.fβ)
    (h3 : σ'.tr = σ.tr) (h4 : σ'.ow = σ.ow) (h5 : s'.openPoint = s.openPoint)
    (h6 : c'.arith = c.arith) (h7 : c'.target = c.target) (h8 : w' = w) :
    Sums p bits σ' s' c' w' := by
  subst h8
  exact ⟨fun a b => by rw [h6]; exact h.arith (h1 ▸ a) (h3 ▸ b),
    fun a b d => by rw [h7, h4, h5]; exact h.target (h1 ▸ a) (h2 ▸ b) (h3 ▸ d)⟩

/-- The point of the opening sumcheck has one coordinate for each round done. -/
theorem Opening.point_length (h : Opening p σ pads s c) : s.openPoint.length = σ.ow := by
  obtain ⟨G, rs, T₀, c₀, -, -, a3, a4, -⟩ := h
  rw [a4, List.length_map, a3]

/-- **Every step keeps `Sums`.** Let `Sums` and the invariant `Inv` hold before step `l`, let the
step have what `Ok` and `SumOk` ask, and let a step of `Late` leave the table of the bits. Then
`Sums` holds after the step. An opening round is `Checks.binaryUpdate_cubeSum`. -/
theorem sums_step (P : Compiled p Fp Fq2 Stmt Hd Pins) (T : Tables p Fp Fq2 Stmt Hd Pins)
    (ctx : Ctx Stmt Hd Pins) (h : Sums p bits σ s c w) (hinv : Inv p σ pads s c) (l : Label)
    (e : (kind p l).Record (sorts Fp Fq2)) (u : (kind p l).Pad (sorts Fp Fq2)) (hok : Ok p σ l)
    (hsum : SumOk P T ctx bits s c w ⟨l, u⟩ ⟨l, e⟩) (hbits : Late l → bits' = bits) :
    Sums p bits' (σ.bump l) (advance P ctx s ⟨l, e⟩) (cstep P ctx s c ⟨l, u⟩ ⟨l, e⟩)
      (wstep T ctx s.seen w ⟨l, e⟩) := by
  cases l with
  | gkrFinish =>
    rw [hbits trivial]
    refine ⟨fun _ _ => hsum, fun _ hβ _ => absurd hok (Nat.ne_of_gt hβ)⟩
  | gkrFinishPoint =>
    rw [hbits trivial]
    refine ⟨fun _ _ => hsum, fun _ hβ _ => absurd hok (Nat.ne_of_gt hβ)⟩
  | batchBeta =>
    rw [hbits trivial]
    obtain ⟨-, -, how⟩ := hok
    have hpt : s.openPoint = [] := List.length_eq_zero_iff.mp (hinv.opening.point_length.trans how)
    refine ⟨fun a b => h.arith a b, fun a _ b => ?_⟩
    change c.arith + e 0 * (c.binary + P.gateConst ctx s.seen) =
      cubeSum (p.logBits - σ.ow) (fun i => w.arith i + e 0 * T.binaryWeight ctx s.seen i)
        (foldAll s.openPoint bits)
    rw [h.arith a b, show c.binary + P.gateConst ctx s.seen = _ from hsum, how, hpt, Nat.sub_zero,
      cubeSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [foldAll, List.foldl_nil]; ring
  | openingRound t =>
    rw [hbits trivial]
    obtain ⟨-, hlt⟩ := hok
    have hlen := hinv.opening.point_length
    refine ⟨fun a b => h.arith a b, fun a b d => ?_⟩
    have hm : p.logBits - σ.ow = p.logBits - s.openPoint.length - 1 + 1 := by omega
    have hsum' : (fun i => e.1 i + u i) =
        roundCoeffs (p.logBits - s.openPoint.length - 1) w.weight (foldAll s.openPoint bits) :=
      hsum
    change Mask.binaryUpdate (e.2 0) c.target (e.1 0 + u 0) (e.1 1 + u 1) =
      cubeSum (p.logBits - (σ.ow + 1)) (foldLow (e.2 0) w.weight)
        (foldAll (s.openPoint ++ [e.2 0]) bits)
    rw [h.target a b d, hm, show e.1 0 + u 0 = _ from congrFun hsum' 0,
      show e.1 1 + u 1 = _ from congrFun hsum' 1, binaryUpdate_cubeSum, foldAll_concat]
    congr 1
    omega
  | trace => exact Sums.of_tr (Nat.succ_ne_zero _)
  | coordinateQuotients => exact Sums.of_fa hok.2.2
  | gkrRound e' t => exact Sums.of_fa hok.2.2
  | gkrChildren e' => exact Sums.of_fa hok.2.2.1
  | gkrKids e' => exact Sums.of_fa hok.2.2.1
  | gkrEvals => exact Sums.of_fa hok.2.1
  | gkrJoin e' => exact Sums.of_fa hok
  | gateBatch | gateClaim | gateRound t | gateChildren | gateEta | gateFinish | bindingSeed =>
    rw [hbits trivial]
    exact h.frame rfl rfl rfl rfl rfl rfl rfl rfl
  | _ => exact Sums.of_fa hok

end Weights

/-! ## The local hypotheses -/

section Local

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Pins Why : Type} {p : Profile}
  {P : Compiled p Fp Fq2 Stmt Hd Pins} {T : Tables p Fp Fq2 Stmt Hd Pins}
  {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords)}
  {R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why (Data p P.witnessWords)}
  {ν : Laws (sorts Fp Fq2) HC} {Satisfies : Stmt → Wit → Prop}
  {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}

/-- **The children of each layer of the product trees multiply to the clear claim**
(`pcs/gkr/mod.rs:1029-1037`, `transcript_masks.rs:155-166`). On every reachable state before the
children of layer `e`, the product of the prover's two clear children is the claim of the clear
run after the rounds of that layer.

`kids` and `evals` are for layers checked at one point (`Profile.pointTrees`). `kids` is the
same equation for the masked children, which have no sacrifice. `evals` is about the two
evaluations at the point `ρ` of the log: the weight of the last node at `ρ` is not zero, and
each clear value is `Interpolated.normal` of the factors drawn so far, so the message is the
evaluation divided by that weight (`Interpolated.weight_mul_normal_add`). -/
structure GkrProducts (P : Compiled p Fp Fq2 Stmt Hd Pins)
    (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords))
    (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why (Data p P.witnessWords))
    (ν : Laws (sorts Fp Fq2) HC) (Satisfies : Stmt → Wit → Prop) : Prop where
  /-- The children with a sacrifice. -/
  children : ∀ {e r q t} {v : F128 × F128},
    Reach M R ν Satisfies (schedule p) (.gkrChildren e :: r) q t →
      M.clear (.gkrChildren e) q t = some v →
        v.1 * v.2 = (clearFold P q.reg q.events t.pads).claim
  /-- The masked children of a layer checked at one point. -/
  kids : ∀ {e r q t} {v : Fin 2 → F128},
    Reach M R ν Satisfies (schedule p) (.gkrKids e :: r) q t →
      M.clear (.gkrKids e) q t = some v →
        v 0 * v 1 = (clearFold P q.reg q.events t.pads).claim
  /-- The two evaluations at the point. -/
  evals : ∀ {r q t} {v : Fin 2 → F128},
    Reach M R ν Satisfies (schedule p) (.gkrEvals :: r) q t →
      M.clear .gkrEvals q t = some v →
        Interpolated.weight (Interpolated.low p.treeNodes) (treePoint q.events)
            (Fin.last (p.rowsLog + 1)) ≠ 0 ∧
          v 0 = Interpolated.normal (Interpolated.low p.treeNodes) (treePoint q.events)
            (fun j : Fin (p.rowsLog + 1) => (kidWord t.pads j).1) ∧
          v 1 = Interpolated.normal (Interpolated.low p.treeNodes) (treePoint q.events)
            (fun j : Fin (p.rowsLog + 1) => (kidWord t.pads j).2)

/-- **The terminals of the binary gate sumcheck multiply to the clear claim**
(`binary_sumcheck.rs:103-115`). On every reachable state before the terminals, the product of the
prover's two clear terminals is the claim of the clear run after the rounds of the gates. -/
def GateProduct (P : Compiled p Fp Fq2 Stmt Hd Pins)
    (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords))
    (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why (Data p P.witnessWords))
    (ν : Laws (sorts Fp Fq2) HC) (Satisfies : Stmt → Wit → Prop) : Prop :=
  ∀ {r q t} {v : F128 × F128},
    Reach M R ν Satisfies (schedule p) (.gateChildren :: r) q t →
      M.clear .gateChildren q t = some v → v.1 * v.2 = (clearFold P q.reg q.events t.pads).claim

/-- **The claim after the last layer is the projection of the leaves on the committed bits**
(`pcs/bitz/mod.rs:643-716`). On every reachable state before the step `gkrFinish`, or before
`gkrFinishPoint` when the layers are checked at one point, the claim of the clear run plus the
constant of the leaves is the sum of the committed bits with the arithmetic weights. -/
def LeafProjection (P : Compiled p Fp Fq2 Stmt Hd Pins) (T : Tables p Fp Fq2 Stmt Hd Pins)
    (C : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords))
    (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why (Data p P.witnessWords))
    (ν : Laws (sorts Fp Fq2) HC) (Satisfies : Stmt → Wit → Prop) : Prop :=
  ∀ {l r q t}, l = .gkrFinish ∨ l = .gkrFinishPoint →
    Reach M R ν Satisfies (schedule p) (l :: r) q t →
    (clearFold P q.reg q.events t.pads).claim + P.leafConst q.reg q.events =
      ∑ i ∈ Finset.range (2 ^ p.logBits),
        T.arithWeight q.reg q.events i * bitTable P (C.words q.reg.stmt t.wit t.pads) i

/-- **The claim of the binary gates is their projection on the committed bits**
(`binary_sumcheck.rs:116-133`, `:812-866`). On every reachable state before the step `batchBeta`,
the binary claim of the clear run plus the constant of the gates and the cell bindings is the sum
of the committed bits with the binary weights. -/
def GateProjection (P : Compiled p Fp Fq2 Stmt Hd Pins) (T : Tables p Fp Fq2 Stmt Hd Pins)
    (C : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords))
    (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why (Data p P.witnessWords))
    (ν : Laws (sorts Fp Fq2) HC) (Satisfies : Stmt → Wit → Prop) : Prop :=
  ∀ {r q t}, Reach M R ν Satisfies (schedule p) (.batchBeta :: r) q t →
    (clearFold P q.reg q.events t.pads).binary + P.gateConst q.reg q.events =
      ∑ i ∈ Finset.range (2 ^ p.logBits),
        T.binaryWeight q.reg q.events i * bitTable P (C.words q.reg.stmt t.wit t.pads) i

/-- **Each clear opening round is a round of the clear sumcheck** (`ring_switch/mod.rs:412-446`).
On every reachable state before an opening round, the prover's two clear coefficients are
`Checks.roundCoeffs` of the weight table and the table of the committed bits, both folded by the
challenges so far. -/
def OpeningRounds (P : Compiled p Fp Fq2 Stmt Hd Pins) (T : Tables p Fp Fq2 Stmt Hd Pins)
    (C : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords))
    (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why (Data p P.witnessWords))
    (ν : Laws (sorts Fp Fq2) HC) (Satisfies : Stmt → Wit → Prop) : Prop :=
  ∀ {k r q t} {v : Fin 2 → F128},
    Reach M R ν Satisfies (schedule p) (.openingRound k :: r) q t →
      M.clear (.openingRound k) q t = some v →
        v = roundCoeffs (p.logBits - (vfold P q.reg q.events).openPoint.length - 1)
          (wfold T q.reg q.events).weight
          (foldAll (vfold P q.reg q.events).openPoint
            (bitTable P (C.words q.reg.stmt t.wit t.pads)))

/-- **The weight of the opened bit is the weight table at the point**
(`ring_switch/mod.rs:396-410`). On every reachable state before trace packing, `P.weightAt` is
entry zero of the weight table folded by all challenges of the opening rounds. Both sides read
the public log only. -/
def WeightAtFolds (P : Compiled p Fp Fq2 Stmt Hd Pins) (T : Tables p Fp Fq2 Stmt Hd Pins)
    (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords))
    (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why (Data p P.witnessWords))
    (ν : Laws (sorts Fp Fq2) HC) (Satisfies : Stmt → Wit → Prop) : Prop :=
  ∀ {r q t}, Reach M R ν Satisfies (schedule p) (.trace :: r) q t →
    P.weightAt q.reg q.events (vfold P q.reg q.events).openPoint =
      (wfold T q.reg q.events).weight 0

omit [Fintype Fp] [Fintype Fq2] in
/-- **The witness words are fixed from the end of the product trees on**
(`pcs/mod.rs:256-270`). A draw of a step of `Late` does not change the witness words: these
draws are mask words or empty. -/
def WordsFixed {words : ℕ} (C : Committed p words Fp Fq2 Stmt Wit) : Prop :=
  ∀ x w pads (l : Label) (u : (kind p l).Pad (sorts Fp Fq2)), Late l →
    C.words x w (pads ++ [⟨l, u⟩]) = C.words x w pads

/-! ## The induction along a run -/

/-- **The invariant holds on every reachable state**, for every profile, when the children of
each product multiply to the clear claim (`GkrProducts`, `GateProduct`). `done` are the steps
done. Each record has its draw, and `Inv` relates the verifier's state `vfold` to the clear state
`clearFold` on every vector of mask words that agrees with the draws so far. The proof is an
induction on `Reach` with `inv_step`. `sched_schedule` gives the position of each step. -/
theorem reach_inv {header : Stmt → HC → Hd}
    (hprod : GkrProducts P M (replay (Why := Why) P header) ν Satisfies)
    (hgate : GateProduct P M (replay (Why := Why) P header) ν Satisfies)
    {r : List Label} {q : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins}
    {t : Sec (sorts Fp Fq2) (kind p) Wit}
    (h : Reach M (replay (Why := Why) P header) ν Satisfies (schedule p) r q t) :
    ∃ done, done ++ r = schedule p ∧ q.events.length = t.pads.length ∧
      Inv p (countOf done) t.pads (vfold P q.reg q.events)
        (clearFold P q.reg q.events t.pads) := by
  induction h with
  | start _ _ _ => exact ⟨[], rfl, rfl, Inv.init⟩
  | @step l r q q' t t' c h _ hdone ih =>
    obtain ⟨done, hd, hlen, hinv⟩ := ih
    obtain ⟨v, e, hv, -, hsent, rfl, rfl⟩ := step_done hdone
    have hok : Ok p (countOf done) l := (sched_schedule p).ok hd
    have hstep : StepOk (vfold P q.reg q.events) t.pads (clearFold P q.reg q.events t.pads)
        ⟨l, c.1⟩ ⟨l, e⟩ := by
      cases l with
      | gkrChildren e' =>
        obtain ⟨-, rfl⟩ := hsent
        exact ⟨v.1, v.2, rfl, rfl, hprod.children h hv⟩
      | gkrKids e' =>
        obtain ⟨-, rfl⟩ := hsent
        exact ⟨v 0, v 1, rfl, rfl, hprod.kids h hv⟩
      | gkrEvals =>
        obtain ⟨-, rfl⟩ := hsent
        obtain ⟨hw, h0, h1⟩ := hprod.evals h hv
        have hseen := vfold_seen P q.reg q.events
        refine ⟨?_, ?_, ?_⟩
        · rw [hseen]
          exact hw
        · rw [hseen, ← h0]
          rfl
        · rw [hseen, ← h1]
          rfl
      | gateChildren =>
        obtain ⟨-, rfl⟩ := hsent
        exact ⟨v.1, v.2, rfl, rfl, hgate h hv⟩
      | _ => trivial
    refine ⟨done ++ [l], by rw [List.append_assoc]; exact hd, ?_, ?_⟩
    · simp [Log.push, Priv.push, hlen]
    · have := inv_step P q.reg hinv l e c.1 hok hstep
      rw [← countOf_concat, ← vfold_concat, ← clearFold_concat P q.reg hlen] at this
      exact this

/-- **`Sums` holds on every reachable state**, for every profile, under the local hypotheses:
the clear claims of the run are sums over the committed bits. The proof is an induction on `Reach`
with `sums_step`, and takes the invariant of each state from `reach_inv`. `done` is the list of
`reach_inv`. -/
theorem reach_sums {header : Stmt → HC → Hd}
    (hprod : GkrProducts P M (replay (Why := Why) P header) ν Satisfies)
    (hgate : GateProduct P M (replay (Why := Why) P header) ν Satisfies)
    (hleaf : LeafProjection P T C M (replay (Why := Why) P header) ν Satisfies)
    (hproj : GateProjection P T C M (replay (Why := Why) P header) ν Satisfies)
    (hopen : OpeningRounds P T C M (replay (Why := Why) P header) ν Satisfies)
    (hwords : WordsFixed C) {r : List Label} {q : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins}
    {t : Sec (sorts Fp Fq2) (kind p) Wit}
    (h : Reach M (replay (Why := Why) P header) ν Satisfies (schedule p) r q t) :
    ∀ done, done ++ r = schedule p →
      Sums p (bitTable P (C.words q.reg.stmt t.wit t.pads)) (countOf done)
        (vfold P q.reg q.events) (clearFold P q.reg q.events t.pads) (wfold T q.reg q.events) := by
  induction h with
  | start _ _ _ =>
    intro done hd
    obtain rfl : done = [] := List.append_left_eq_self.mp hd
    exact Sums.of_fa rfl
  | @step l r q q' t t' c h _ hdone ih =>
    intro done' hd'
    obtain ⟨done, hd, hlen, hinv⟩ := reach_inv hprod hgate h
    obtain rfl : done' = done ++ [l] :=
      List.append_cancel_right (hd'.trans (by rw [List.append_assoc]; exact hd.symm))
    have hsums := ih done hd
    obtain ⟨v, e, hv, -, hsent, rfl, rfl⟩ := step_done hdone
    have hok : Ok p (countOf done) l := (sched_schedule p).ok hd
    have hseen := vfold_seen P q.reg q.events
    have hsum : SumOk P T q.reg (bitTable P (C.words q.reg.stmt t.wit t.pads))
        (vfold P q.reg q.events) (clearFold P q.reg q.events t.pads) (wfold T q.reg q.events)
        ⟨l, c.1⟩ ⟨l, e⟩ := by
      cases l with
      | gkrFinish =>
        change _ + P.leafConst q.reg (vfold P q.reg q.events).seen = _
        rw [hseen]
        exact hleaf (Or.inl rfl) h
      | gkrFinishPoint =>
        change _ + P.leafConst q.reg (vfold P q.reg q.events).seen = _
        rw [hseen]
        exact hleaf (Or.inr rfl) h
      | batchBeta =>
        change _ + P.gateConst q.reg (vfold P q.reg q.events).seen = _
        rw [hseen]
        exact hproj h
      | openingRound k =>
        obtain ⟨-, rfl⟩ := hsent
        change (fun i : Fin 2 => (v : Fin 2 → F128) i + (c.1 : Fin 2 → F128) i +
          (c.1 : Fin 2 → F128) i) = _
        rw [← hopen h hv]
        funext i
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      | _ => trivial
    have := sums_step P T q.reg hsums hinv l e c.1 hok hsum
      (bits' := bitTable P (C.words q.reg.stmt t.wit (t.pads ++ [⟨l, c.1⟩])))
      (fun hl => by rw [hwords _ _ _ l c.1 hl])
    rw [hseen, ← countOf_concat, ← vfold_concat, ← clearFold_concat P q.reg hlen,
      ← wfold_concat] at this
    exact this

/-- In a reachable state each record has its draw. -/
theorem reach_length {r : List Label} {q : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins}
    {t : Sec (sorts Fp Fq2) (kind p) Wit} (h : Reach M R ν Satisfies (schedule p) r q t) :
    q.events.length = t.pads.length := by
  obtain ⟨hq, ht⟩ := reach_labels h
  have hlen := congrArg List.length (hq.trans ht.symm)
  simp only [List.length_append, List.length_map] at hlen
  omega

/-! ## The claim before trace packing -/

omit [Fintype Fp] [Fintype Fq2] in
/-- **The weights of the point on the table of the bits, by word and lane.** The sum of the
committed bits with the weights `eqAt pt` is the sum over the witness words and the lanes with the
equality tables of the word coordinates and of the lane coordinates, as `incomingOf` splits the
point (`ring_switch/mod.rs:41-45`). -/
theorem bitTable_sum (P : Compiled p Fp Fq2 Stmt Hd Pins) (w : Fin P.witnessWords → F128)
    (pt : List F128) (ha : P.packingLog ≤ pt.length) :
    ∑ i ∈ Finset.range (2 ^ pt.length), eqAt pt i * bitTable P w i =
      ∑ j : Fin P.witnessWords, ∑ k : Fin p.lanes,
        (eqTable (pt.drop P.packingLog)).getD j 0 * (eqTable (pt.take P.packingLog)).getD k 0 *
          P.coord (w j) k := by
  have hlo : (pt.take P.packingLog).length = P.packingLog := by
    rw [List.length_take]
    exact Nat.min_eq_left ha
  have hhi : (pt.drop P.packingLog).length = pt.length - P.packingLog := List.length_drop
  -- Both sides as sums of `bitCell` over ranges.
  have hR : ∑ j : Fin P.witnessWords, ∑ k : Fin p.lanes,
      (eqTable (pt.drop P.packingLog)).getD j 0 * (eqTable (pt.take P.packingLog)).getD k 0 *
        P.coord (w j) k =
      ∑ j ∈ Finset.range P.witnessWords, ∑ k ∈ Finset.range p.lanes,
        eqAt (pt.drop P.packingLog) j * eqAt (pt.take P.packingLog) k * bitCell P w j k := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eqTable_getD, eqTable_getD]
    unfold bitCell
    split_ifs with hjk
    · rfl
    · exact absurd ⟨j.2, k.2⟩ hjk
  have hL : ∑ i ∈ Finset.range (2 ^ pt.length), eqAt pt i * bitTable P w i =
      ∑ j ∈ Finset.range (2 ^ (pt.drop P.packingLog).length),
        ∑ k ∈ Finset.range (2 ^ P.packingLog),
          eqAt (pt.drop P.packingLog) j * eqAt (pt.take P.packingLog) k * bitCell P w j k := by
    have hpow : 2 ^ pt.length = 2 ^ (pt.drop P.packingLog).length * 2 ^ P.packingLog := by
      rw [← pow_add, hhi, Nat.sub_add_cancel ha]
    rw [hpow, sum_range_mul_add]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < 2 ^ P.packingLog := Finset.mem_range.mp hk
    have he := eqAt_append_add (pt.take P.packingLog) (pt.drop P.packingLog) j k
      (by rw [hlo]; exact hk')
    rw [List.take_append_drop, hlo] at he
    have hb : bitTable P w (j * 2 ^ P.packingLog + k) = bitCell P w j k := by
      rw [bitTable, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hk', Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk']
    rw [he, hb]
    ring
  rw [hL, hR]
  have hcell : ∀ j k, p.lanes ≤ k → bitCell P w j k = 0 := fun j k hk => by
    unfold bitCell
    split_ifs with hjk
    · exact absurd hjk.2 (Nat.not_lt.mpr hk)
    · rfl
  have hcell' : ∀ j k, P.witnessWords ≤ j → bitCell P w j k = 0 := fun j k hj => by
    unfold bitCell
    split_ifs with hjk
    · exact absurd hjk.1 (Nat.not_lt.mpr hj)
    · rfl
  have hinner : ∀ j, ∑ k ∈ Finset.range (2 ^ P.packingLog),
      eqAt (pt.drop P.packingLog) j * eqAt (pt.take P.packingLog) k * bitCell P w j k =
      ∑ k ∈ Finset.range p.lanes,
        eqAt (pt.drop P.packingLog) j * eqAt (pt.take P.packingLog) k * bitCell P w j k :=
    fun j => sum_range_eq_of_vanish
      (fun k hk => by
        rw [eqAt_of_le (pt.take P.packingLog) (by rw [hlo]; exact hk), mul_zero, zero_mul])
      (fun k hk => by rw [hcell j k hk, mul_zero])
  simp only [hinner]
  exact sum_range_eq_of_vanish
    (fun j hj => Finset.sum_eq_zero fun k _ => by
      rw [eqAt_of_le (pt.drop P.packingLog) hj, zero_mul, zero_mul])
    (fun j hj => Finset.sum_eq_zero fun k _ => by rw [hcell' j k hj, mul_zero])

omit [Fintype Fp] [Fintype Fq2] in
/-- An entry of a list that a function gives. -/
theorem getD_ofFn {n : ℕ} (f : Fin n → F128) (k : Fin n) : (List.ofFn f).getD k 0 = f k := by
  simp [List.getD_eq_getElem?_getD]

omit [Fintype Fp] [Fintype Fq2] in
/-- **The mask words of complete draws agree with the draws.** Let the draws hold all round
words of the product trees and either the triples of all layers or, when the layers are checked
at one point, all `rowsLog + 2` pairs of factors. Then the vector `maskWordsOf` is compatible
with the draws: the triples are at `gkrRoundWords` in the order of the draws, and the factors
are at `aStart` and `bStart` with the values of their product at the nodes at `cStart`. The
word of the product at the node of a pair is the product of the pair
(`Interpolated.products_low`), because the nodes are distinct. The second part is the place of
the words of the binary gates. -/
theorem compat_maskWordsOf (pads : List (PadEv (sorts Fp Fq2) (kind p)))
    (hA : (pads.flatMap roundWords).length = p.gkrRoundWords)
    (hB : (pads.flatMap gkrTripleWords).length =
      if p.pointTrees then 0 else 6 * (p.rowsLog + 1))
    (hK : (pads.flatMap kidPairs).length = if p.pointTrees then p.rowsLog + 2 else 0) :
    (Compat p pads fun k => (maskWordsOf pads).getD k 0) ∧
      p.gkrWords = (pads.flatMap roundWords ++ treeMaskWords pads).length := by
  cases hpt : p.pointTrees
  · -- A sacrifice for each layer: the triples in the order of the draws.
    simp only [hpt, Bool.false_eq_true, ↓reduceIte] at hB hK
    have hT : treeMaskWords pads = pads.flatMap gkrTripleWords := by simp [treeMaskWords, hpt]
    have hAB : p.gkrWords = (pads.flatMap roundWords ++ treeMaskWords pads).length := by
      rw [List.length_append, hA, hT, hB, p.gkrWords_eq, p.treeWords_of_not hpt]
    refine ⟨⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
      fun k hk => absurd hk (by rw [hK]; exact Nat.not_lt_zero k),
      fun hk => absurd hk (by rw [hK]; omega)⟩, hAB⟩
    · change List.getD (_ ++ _ ++ _) k 0 = _
      rw [List.append_assoc, getD_append_lt _ _ _ hk]
    · change List.getD (_ ++ _ ++ _) (p.gkrRoundWords + k) 0 = _
      rw [← hA, List.append_assoc, getD_append_add, hT, getD_append_lt _ _ _ hk]
    · change List.getD (_ ++ _ ++ _) (p.gkrWords + k) 0 = _
      rw [hAB, getD_append_add]
  · -- One point for all layers: the factors, then the values of the product.
    simp only [hpt, ↓reduceIte] at hB hK
    have hT : treeMaskWords pads = (pads.flatMap kidPairs).map Prod.fst ++
        ((pads.flatMap kidPairs).map Prod.snd ++ List.ofFn (kidProducts pads)) := by
      simp [treeMaskWords, hpt]
    have hL : ((pads.flatMap kidPairs).map Prod.fst).length = p.rowsLog + 2 := by
      rw [List.length_map, hK]
    have hR : ((pads.flatMap kidPairs).map Prod.snd).length = p.rowsLog + 2 := by
      rw [List.length_map, hK]
    have hAB : p.gkrWords = (pads.flatMap roundWords ++ treeMaskWords pads).length := by
      rw [List.length_append, hA, hT, List.length_append, List.length_append, hL, hR,
        List.length_ofFn, p.gkrWords_eq, p.treeWords_of hpt]
      omega
    -- A word of each of the three regions.
    have ha : ∀ k, k < p.rowsLog + 2 →
        (maskWordsOf pads).getD (p.aStart + k) 0 = (kidWord pads k).1 := by
      intro k hk
      change List.getD (_ ++ _ ++ _) (p.gkrRoundWords + k) 0 = _
      rw [← hA, List.append_assoc, getD_append_add, hT, List.append_assoc,
        getD_append_lt _ _ _ (by rw [hL]; exact hk)]
      exact List.getD_map _ ((0, 0) : F128 × F128) Prod.fst
    have hb : ∀ k, k < p.rowsLog + 2 →
        (maskWordsOf pads).getD (p.bStart + k) 0 = (kidWord pads k).2 := by
      intro k hk
      rw [show p.bStart + k = p.gkrRoundWords + (p.rowsLog + 2 + k) from Nat.add_assoc _ _ _]
      change List.getD (_ ++ _ ++ _) (p.gkrRoundWords + (p.rowsLog + 2 + k)) 0 = _
      rw [← hA, List.append_assoc, getD_append_add, hT, List.append_assoc, ← hL,
        getD_append_add, List.append_assoc, getD_append_lt _ _ _ (by rw [hR]; exact hk)]
      exact List.getD_map _ ((0, 0) : F128 × F128) Prod.snd
    have hc : ∀ j : Fin (2 * (p.rowsLog + 1) + 1),
        (maskWordsOf pads).getD (p.cStart + (j : ℕ)) 0 = kidProducts pads j := by
      intro j
      rw [show p.cStart + (j : ℕ) = p.gkrRoundWords + (2 * (p.rowsLog + 2) + (j : ℕ)) from
        Nat.add_assoc _ _ _]
      change List.getD (_ ++ _ ++ _) (p.gkrRoundWords + (2 * (p.rowsLog + 2) + (j : ℕ))) 0 = _
      rw [← hA, List.append_assoc, getD_append_add, hT, List.append_assoc,
        show 2 * (p.rowsLog + 2) + (j : ℕ) = ((pads.flatMap kidPairs).map Prod.fst).length +
          (((pads.flatMap kidPairs).map Prod.snd).length + (j : ℕ)) by rw [hL, hR]; omega,
        getD_append_add, List.append_assoc, getD_append_add,
        getD_append_lt _ _ _ (by rw [List.length_ofFn]; exact j.2)]
      exact getD_ofFn _ j
    refine ⟨⟨fun k hk => ?_, fun k hk => absurd hk (by rw [hB]; exact Nat.not_lt_zero k),
      fun k hk => ?_, fun k hk => ?_, fun _ j => hc j⟩, hAB⟩
    · change List.getD (_ ++ _ ++ _) k 0 = _
      rw [List.append_assoc, getD_append_lt _ _ _ hk]
    · change List.getD (_ ++ _ ++ _) (p.gkrWords + k) 0 = _
      rw [hAB, getD_append_add]
    · rw [hK] at hk
      refine ⟨ha k hk, hb k hk, ?_⟩
      exact (hc ⟨k, by omega⟩).trans
        (Interpolated.products_low (p.treeNodes_injective hpt) _ _ ⟨k, hk⟩)

/-- **The public target is the clear target plus the mask words**, for every profile. Let the
mask words be the draws by position (`MasksLayout`), and let the children of each product multiply
to the clear claim (`GkrProducts`, `GateProduct`). Then on every reachable state before trace
packing, the target of the incoming claim is the committed mask words with the weights of the
incoming claim, plus the target of the clear run. The proof takes `Inv` from `reach_inv` and
`Checks.runOpening_masked` for the opening rounds. -/
theorem incoming_target_eq_clear {header : Stmt → HC → Hd} (hmasks : MasksLayout C)
    (hprod : GkrProducts P M (replay (Why := Why) P header) ν Satisfies)
    (hgate : GateProduct P M (replay (Why := Why) P header) ν Satisfies)
    {r : List Label} {q : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins}
    {t : Sec (sorts Fp Fq2) (kind p) Wit}
    (h : Reach M (replay (Why := Why) P header) ν Satisfies (schedule p) (.trace :: r) q t) :
    (incoming P q.reg q.events).target =
      ∑ k, C.masks q.reg.stmt t.wit t.pads k * (incoming P q.reg q.events).maskWeight k +
        (clearFold P q.reg q.events t.pads).target := by
  obtain ⟨done, hd, hlen, hinv⟩ := reach_inv hprod hgate h
  obtain ⟨hrw, htw, hgw, how, -, hfβ, -, hkw⟩ : Ok p (countOf done) .trace :=
    (sched_schedule p).ok hd
  -- The committed mask words agree with the draws.
  obtain ⟨hcompat, -⟩ := compat_maskWordsOf t.pads (hinv.words.rw_len.trans hrw)
    (hinv.words.tw_len.trans htw) (hinv.words.kw_len.trans hkw)
  obtain ⟨G, rs, T₀, c₀, a1, a2, a3, a4, a5, a6, a7⟩ := hinv.opening
  have hΔ := a7 _ hcompat
  have hrun := runOpening_masked c₀
    (∑ i : Fin p.affineWords, (vfold P q.reg q.events).weights.getD i 0 *
      (maskWordsOf t.pads).getD i 0) rs
  rw [← hΔ, ← a5, ← a6, ← a4] at hrun
  -- The mask words with the weights of the incoming claim, in two parts.
  have hlenW : ((vfold P q.reg q.events).weights.map
      (· * (Mask.maskWeights (vfold P q.reg q.events).openPoint).2)).length = p.affineWords := by
    rw [List.length_map]
    exact hinv.lens.weights hfβ
  have hpadlen : (openingPads rs).length = 2 * p.logBits := by
    rw [openingPads_length, a3, how]
  have hsum : ∑ k : Fin p.maskWords,
      C.masks q.reg.stmt t.wit t.pads k * (incoming P q.reg q.events).maskWeight k =
      (Mask.maskWeights (vfold P q.reg q.events).openPoint).2 *
        (∑ i : Fin p.affineWords, (vfold P q.reg q.events).weights.getD i 0 *
          (maskWordsOf t.pads).getD i 0) +
      (List.zipWith (· * ·) (openingWeights (vfold P q.reg q.events).openPoint)
        (openingPads rs)).sum := by
    have h1 : ∑ k : Fin p.maskWords,
        C.masks q.reg.stmt t.wit t.pads k * (incoming P q.reg q.events).maskWeight k =
        ∑ k ∈ Finset.range (p.affineWords + 2 * p.logBits), (maskWordsOf t.pads).getD k 0 *
          ((vfold P q.reg q.events).weights.map
            (· * (Mask.maskWeights (vfold P q.reg q.events).openPoint).2) ++
              openingWeights (vfold P q.reg q.events).openPoint).getD k 0 := by
      rw [Finset.sum_range]
      exact Finset.sum_congr rfl fun k _ => by rw [hmasks]; rfl
    rw [h1, Finset.sum_range_add, sum_zipWith_mul _ _ (2 * p.logBits)
      (by rw [openingWeights_length, a4, List.length_map, a3, how]) hpadlen, Finset.mul_sum,
      Finset.sum_range, Finset.sum_range]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
      (Finset.sum_congr rfl fun j _ => ?_)
    · rw [getD_append_lt _ _ _ (by rw [hlenW]; exact i.2),
        getD_map_zero (· * (Mask.maskWeights (vfold P q.reg q.events).openPoint).2) (zero_mul _)]
      ring
    · have hpad : (maskWordsOf t.pads).getD (p.affineWords + (j : ℕ)) 0 =
          (openingPads rs).getD j 0 := by
        have h3 := hcompat.2.2.1 (p.gateWords + j) (by
          rw [a1, List.length_append, a2, hgw, hpadlen]
          exact Nat.add_lt_add_left j.2 _)
        rw [a1, ← hgw, ← a2, getD_append_add] at h3
        rw [← h3, a2, hgw]
        exact congrArg (fun n => (maskWordsOf t.pads).getD n 0) (Nat.add_assoc _ _ _)
      rw [hpad]
      conv_lhs => rw [← hlenW]
      rw [getD_append_add]
      ring
  rw [hsum]
  change (vfold P q.reg q.events).target = _
  rw [hrun]
  ring

/-- **The claim before trace packing holds, from local facts**, for every profile. Let the mask
words be the draws by position (`MasksLayout`), let the witness words be fixed from the end of the
product trees on (`WordsFixed`), and let the point have at least `packingLog` coordinates. Under
the six hypotheses on single steps (`GkrProducts`, `GateProduct`, `LeafProjection`,
`GateProjection`, `OpeningRounds`, `WeightAtFolds`), `IncomingHolds` holds for the Recovery
replay.

The proof has two parts. `incoming_target_eq_clear` removes the mask words. `reach_sums` shows
that the clear target after the opening rounds is the product of the two folded tables, and
`bitTable_sum` writes it by word and lane. -/
theorem incoming_holds_of_steps {header : Stmt → HC → Hd} (hmasks : MasksLayout C)
    (hwords : WordsFixed C) (hpack : P.packingLog ≤ p.logBits)
    (hweight : WeightAtFolds P T M (replay (Why := Why) P header) ν Satisfies)
    (hprod : GkrProducts P M (replay (Why := Why) P header) ν Satisfies)
    (hgate : GateProduct P M (replay (Why := Why) P header) ν Satisfies)
    (hleaf : LeafProjection P T C M (replay (Why := Why) P header) ν Satisfies)
    (hproj : GateProjection P T C M (replay (Why := Why) P header) ν Satisfies)
    (hopen : OpeningRounds P T C M (replay (Why := Why) P header) ν Satisfies) :
    IncomingHolds P C M (replay (Why := Why) P header) ν Satisfies := by
  intro r q t h
  obtain ⟨done, hd, hlen, hinv⟩ := reach_inv hprod hgate h
  have hsums := reach_sums hprod hgate hleaf hproj hopen hwords h done hd
  obtain ⟨-, -, -, how, hfa, hfβ, htr, -⟩ : Ok p (countOf done) .trace :=
    (sched_schedule p).ok hd
  have hpt : (vfold P q.reg q.events).openPoint.length = p.logBits :=
    hinv.opening.point_length.trans how
  have hc := hsums.target hfa hfβ htr
  rw [how, Nat.sub_self, cubeSum, pow_zero, Finset.sum_range_one, ← hweight h, foldAll_zero,
    bitTable_sum P _ _ (hpt ▸ hpack)] at hc
  rw [Incoming.Holds, incoming_target_eq_clear hmasks hprod hgate h, hc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ = (eqTable _).getD (j : ℕ) 0 * ((eqTable _).getD (k : ℕ) 0 *
    P.weightAt q.reg (vfold P q.reg q.events).seen (vfold P q.reg q.events).openPoint) * _
  rw [vfold_seen]
  ring

/-! ## The capstone from local facts -/

/-- **The facts about single steps that give `LocalFacts`.** Every field is about one step of the
honest prover, about the layout of the committed vector, or about the public data.

* `basis`, `data`, `trace_clear`: as in `LocalFacts`.
* `masks`, `words`: the mask words are the draws by position, and the witness words are fixed
  from the end of the product trees on.
* `packing`: the point of the opening sumcheck has at least `packingLog` coordinates.
* `weight_at`: the weight of the opened bit is the weight table at the point.
* `gkr_products`, `gate_product`, `leaf_projection`, `gate_projection`, `opening_rounds`: the
  five hypotheses on clear values. See the module docstring for what each contains.
* The remaining fields are those of `Obligations` about definedness and widths. -/
structure StepFacts
    (P : Compiled p Fp Fq2 Stmt Hd Pins) (T : Tables p Fp Fq2 Stmt Hd Pins)
    (C : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords))
    (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why (Data p P.witnessWords))
    (ν : Laws (sorts Fp Fq2) HC) (Satisfies : Stmt → Wit → Prop) : Prop where
  /-- The basis parameters are a trace-dual basis. -/
  basis : DualBasis 128 P.coord P.basis P.dual P.rho
  /-- The layout of the committed vector. -/
  data : DataLayout P C M
  /-- The clear words of trace packing. -/
  trace_clear : TraceClear P C M R ν Satisfies
  /-- The mask words are the draws by position. -/
  masks : MasksLayout C
  /-- The witness words are fixed from the end of the product trees on. -/
  words : WordsFixed C
  /-- The point has at least `packingLog` coordinates. -/
  packing : P.packingLog ≤ p.logBits
  /-- The weight of the opened bit is the weight table at the point. -/
  weight_at : WeightAtFolds P T M R ν Satisfies
  /-- The children of each layer multiply to the clear claim. -/
  gkr_products : GkrProducts P M R ν Satisfies
  /-- The terminals of the binary gates multiply to the clear claim. -/
  gate_product : GateProduct P M R ν Satisfies
  /-- The claim after the last layer is the projection of the leaves. -/
  leaf_projection : LeafProjection P T C M R ν Satisfies
  /-- The claim of the binary gates is their projection. -/
  gate_projection : GateProjection P T C M R ν Satisfies
  /-- Each clear opening round is a round of the clear sumcheck. -/
  opening_rounds : OpeningRounds P T C M R ν Satisfies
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

/-- `StepFacts` for the Recovery replay give `LocalFacts`: `incoming_holds` is
`incoming_holds_of_steps`, and the other fields are copied. -/
theorem StepFacts.localFacts {header : Stmt → HC → Hd}
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies) :
    LocalFacts P C M (replay (Why := Why) P header) ν Satisfies where
  basis := H.basis
  data := H.data
  trace_clear := H.trace_clear
  incoming_holds := incoming_holds_of_steps H.masks H.words H.packing H.weight_at H.gkr_products
    H.gate_product H.leaf_projection H.gate_projection H.opening_rounds
  defined := H.defined
  columns_fit := H.columns_fit
  folds_fit := H.folds_fit
  pallas_quotient_fits := H.pallas_quotient_fits
  fingerprint_quotients_fit := H.fingerprint_quotients_fit
  coordinate_quotients_fit := H.coordinate_quotients_fit

end Local

end PQZcash.Hinoki.ZK.Recovery
