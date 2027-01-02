module

public import PQZcash.Hinoki.ZK.ClaimLocal
public import PQZcash.Hinoki.ZK.GateTable

@[expose] public section

/-!
# The clear prover of the product trees and the binary gates, from tables

`ClaimLocal.lean` proves the capstone of the Recovery replay from `StepFacts`. Four of its fields
are equations about the clear values of the honest prover that hold only because the rounds
before them were honest: `GkrProducts`, `GateProduct`, `LeafProjection` and `GateProjection`. This
file builds a prover model whose clear values in rows 18 and later of `notes/schedule.md` are the
round messages of tables (`tableModel`), and proves the four fields for it. It also proves
`OpeningRounds` and `TraceClear`, which hold by the definition of the model.

## The public data

`Source` is what the tables are built from, beside the committed bits:

* `leaves`: the leaves of the product trees as `Checks.Factor`s, read from the log before the root
  point (`pcs/bitz/mod.rs:296-311`, `:519-530`, `pcs/bitz/integer_folds.rs:96-123`);
* `circuit`: the binary circuit, with its products numbered by their position in the sumcheck
  tables (`binary_sumcheck.rs:48-77`);
* `gateWeight`: the weight of each gate at the gate point (`GateWeights::factored`,
  `binary_sumcheck.rs:147-162`, `:882`);
* `bindWeight`: the weight of each cell binding, from the log that holds the binding seed
  (`BindingWeights`, `binary_sumcheck.rs:643-680`).

`tfold` reads from the log the leaves, the point of the product trees, the gate point, the
challenges of the gate rounds and the scalar `η`. `Source.leafForm` and `Source.gateForm` are the
two projected claims as affine forms in the committed bits. Their coefficients are the weights
`Source.tables`. `Agrees` says that `leafConst` and `gateConst` of the replay are their constants.
`Source.compiled` is the replay data with these constants and with `weightAt` from the folded
weight table, for which `Agrees` and `WeightAtFolds` hold by definition.

## The model

`tableModel P C S M₀` sends, for the bits `bitTable P (C.words …)`:

* in round `t` of a layer, `Checks.layerRound` of the two halves of the next level of the product
  tree over the leaf table (`treeRound`), and then their two values at the point (`treeKids`);
* for the binary gates, `Checks.cubeSum` of the two gate tables, `Checks.roundCoeffs` of the
  folded tables in each round, and entry zero of the fully folded tables;
* in an opening round, `Checks.roundCoeffs` of the folded weights and bits;
* at trace packing, `traceClear`.

Rows 1 to 17 and the committed vector are those of the base model `M₀`.

## What is proved

`Follows` and `linked_schedule` give the step before each step of the schedule. `After` says what
the clear run and the tables satisfy after each step, and `reach_after` proves it on every
reachable state by `after_step`: a round of a layer is `Checks.gkrUpdate_layerSum`, a join is
`Checks.join_level`, and a gate round is `Checks.binaryUpdate_cubeSum`. Then

* `tables_gkrProducts`, `tables_gateProduct`: the children multiply to the clear claim;
* `tables_leafProjection`: the claim after the last layer is `Checks.mle_leaves`;
* `tables_gateProjection`: the claim of the gates is `Checks.Circuit.projection`;
* `TableFacts.stepFacts`: the step facts of the model.

## What is still assumed

`TableFacts` lists it. About the prover and the relation:

* `RootHolds`: after the root point, the claim of the clear run, which is the public root, is the
  value at that point of the lane products of the leaf table. This is where rows 14 to 17 meet
  the product trees: the announced exponents are those of the committed bits.
  `rootHolds_of_rootTable` gives it from `RootTable`, which does not mention the clear run: the
  public root, as a function of the point, is the multilinear table of the lane products.
* `GatesHold`: before the batch, the committed bits satisfy the binary circuit and its bindings.
* Rows 1 to 17: the clear values of `M₀` are defined and fit their widths.

About the layout and the public data: the basis, `DataLayout`, `MasksLayout`, `WordsFixed`,
`TreeWordsFixed`, `packing`, `Agrees`, `WeightAtFolds`, the addresses of the leaves and the shape
of the circuit.

The model is one of the mathematics. That the Rust prover computes these messages from its
streamed and packed tables is not proved, and neither is that `Source` is what the Rust reads.
Coordinate `j` of the point belongs to bit `j` of the index of a leaf, and which leaf the Rust
keeps at which index is part of `Source.leaves`. `TablesMini.lean` has an instance.
-/

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Oracle PQZcash.Fields Schedule Checks

/-! ## The step before each step -/

section Order

/-- The last of the steps `ls`, or `a` if there is none. -/
def lastOr : Label → List Label → Label
  | a, [] => a
  | _, x :: xs => lastOr x xs

/-- The last step of two lists. -/
theorem lastOr_append (a : Label) (xs ys : List Label) :
    lastOr a (xs ++ ys) = lastOr (lastOr a xs) ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih x

/-- The last step of a list that ends with `x`. -/
theorem lastOr_concat (a : Label) (xs : List Label) (x : Label) : lastOr a (xs ++ [x]) = x := by
  rw [lastOr_append]
  rfl

/-- A list whose last step is not the default ends with that step. -/
theorem eq_concat_of_lastOr {a b : Label} {xs : List Label} (h : lastOr a xs = b) (hab : a ≠ b) :
    ∃ pre, xs = pre ++ [b] := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨pre, x, rfl⟩
  · exact absurd h hab
  · rw [List.concat_eq_append, lastOr_concat] at h
    exact ⟨pre, by rw [List.concat_eq_append, h]⟩

/-- What the schedule fixes about the step `a` before a step. Round `t` of layer `e` of the
product trees is one of the `columnsLog + 2 + e` rounds of a layer `e ≤ rowsLog`, and follows the
root point, the join of the layer before, or round `t - 1`. The children follow the last round and
the join follows the children. The end of the product trees follows the last join. A round of the
binary gates is one of `productLog` rounds and follows the claim or the round before. The
terminals follow the last round, and the four steps after them follow each other. When the
layers are checked at one point (`Profile.pointTrees`), the masked children take the place of
the children, the point follows the last join, the two evaluations follow the point and the
weights follow the evaluations. Nothing is said about the other steps. -/
def Follows (p : Profile) (a : Label) : Label → Prop
  | .gkrRound e t => t < p.columnsLog + 2 + e ∧ e ≤ p.rowsLog ∧
      ((t = 0 ∧ e = 0 ∧ a = .coordinateQuotients) ∨ (t = 0 ∧ ∃ e', e = e' + 1 ∧ a = .gkrJoin e') ∨
        ∃ t', t = t' + 1 ∧ a = .gkrRound e t')
  | .gkrChildren e => a = .gkrRound e (p.columnsLog + 1 + e)
  | .gkrJoin e => a = if p.pointTrees then .gkrKids e else .gkrChildren e
  | .gkrFinish => a = .gkrJoin p.rowsLog
  | .gkrKids e => a = .gkrRound e (p.columnsLog + 1 + e)
  | .gkrPoint => a = .gkrJoin p.rowsLog
  | .gkrEvals => a = .gkrPoint
  | .gkrFinishPoint => a = .gkrEvals
  | .gateRound t => t < p.productLog ∧
      ((t = 0 ∧ a = .gateClaim) ∨ ∃ t', t = t' + 1 ∧ a = .gateRound t')
  | .gateChildren =>
      (p.productLog = 0 ∧ a = .gateClaim) ∨ ∃ t', p.productLog = t' + 1 ∧ a = .gateRound t'
  | .gateEta => a = .gateChildren
  | .gateFinish => a = .gateEta
  | .bindingSeed => a = .gateFinish
  | .batchBeta => a = .bindingSeed
  | _ => True

/-- Every step of the list `ls`, run after the step `a`, has what `Follows` asks. -/
def Linked (p : Profile) : Label → List Label → Prop
  | _, [] => True
  | a, l :: ls => Follows p a l ∧ Linked p l ls

/-- A list is linked when its two parts are. -/
theorem linked_append (p : Profile) (a : Label) (xs ys : List Label) :
    Linked p a (xs ++ ys) ↔ Linked p a xs ∧ Linked p (lastOr a xs) ys := by
  induction xs generalizing a with
  | nil => simp [Linked, lastOr]
  | cons x xs ih => simp [Linked, lastOr, ih, and_assoc]

/-- A step of a linked list has what `Follows` asks, for the last step before it. -/
theorem Linked.follows {p : Profile} {a : Label} {ls done r : List Label} {l : Label}
    (h : Linked p a ls) (hls : done ++ l :: r = ls) : Follows p (lastOr a done) l := by
  subst hls
  exact ((linked_append p a done (l :: r)).mp h).2.1

/-- A list of steps of which `Follows` asks nothing is linked. -/
theorem linked_of_forall (p : Profile) {ls : List Label} (h : ∀ l ∈ ls, ∀ a, Follows p a l)
    (a : Label) : Linked p a ls := by
  induction ls generalizing a with
  | nil => trivial
  | cons l ls ih =>
    exact ⟨h l List.mem_cons_self _, ih (fun l' hl' => h l' (List.mem_cons_of_mem _ hl')) l⟩

/-- `Follows` asks nothing of a step of rows 1 to 16. -/
theorem follows_of_early (p : Profile) {l : Label} (hl : Early l) (a : Label) : Follows p a l := by
  cases l <;> trivial

/-- Steps `f (k + 1), …, f (k + m)` after the step `f k`, when each follows the one before. -/
theorem linked_steps (p : Profile) (f : ℕ → Label) (m k : ℕ)
    (hf : ∀ j, k ≤ j → j < k + m → Follows p (f j) (f (j + 1))) :
    Linked p (f k) ((List.range' (k + 1) m).map f) ∧
      lastOr (f k) ((List.range' (k + 1) m).map f) = f (k + m) := by
  induction m generalizing k with
  | zero => exact ⟨trivial, rfl⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (k + 1) fun j hj hj' => hf j (by omega) (by omega)
    rw [List.range'_succ, List.map_cons]
    refine ⟨⟨hf k (Nat.le_refl _) (by omega), h1⟩, ?_⟩
    change lastOr (f (k + 1)) _ = _
    rw [h2]
    congr 1
    omega

/-- Steps `f 0, …, f n` after the step `a`. -/
theorem linked_from (p : Profile) (f : ℕ → Label) (n : ℕ) (a : Label) (h0 : Follows p a (f 0))
    (hf : ∀ j, j < n → Follows p (f j) (f (j + 1))) :
    Linked p a ((List.range (n + 1)).map f) ∧ lastOr a ((List.range (n + 1)).map f) = f n := by
  obtain ⟨h1, h2⟩ := linked_steps p f n 0 fun j _ hj => hf j (by omega)
  rw [List.range_eq_range', List.range'_succ, List.map_cons]
  refine ⟨⟨h0, h1⟩, ?_⟩
  change lastOr (f 0) _ = _
  rw [h2, Nat.zero_add]

/-- The steps of one layer of the product trees are linked, and end with the join. -/
theorem linked_layer (p : Profile) (e : ℕ) (he : e ≤ p.rowsLog) (a : Label)
    (ha : Follows p a (.gkrRound e 0)) :
    Linked p a (layerSteps p e) ∧ lastOr a (layerSteps p e) = .gkrJoin e := by
  have hn : p.columnsLog + 2 + e = p.columnsLog + 1 + e + 1 := by omega
  obtain ⟨h1, h2⟩ := linked_from p (Label.gkrRound e) (p.columnsLog + 1 + e) a ha
    fun j hj => ⟨by omega, he, Or.inr (Or.inr ⟨j, rfl, rfl⟩)⟩
  rw [layerSteps, hn, linked_append, lastOr_append, h2]
  cases hpt : p.pointTrees
  · exact ⟨⟨h1, rfl, by simp [Follows, hpt], trivial⟩, rfl⟩
  · exact ⟨⟨h1, rfl, by simp [Follows, hpt], trivial⟩, rfl⟩

/-- The steps of the layers `0, …, n` after the root point are linked, and end with the join of
layer `n`. -/
theorem linked_layers (p : Profile) (n : ℕ) (hn : n ≤ p.rowsLog) :
    Linked p .coordinateQuotients ((List.range (n + 1)).flatMap (layerSteps p)) ∧
      lastOr .coordinateQuotients ((List.range (n + 1)).flatMap (layerSteps p)) = .gkrJoin n := by
  induction n with
  | zero =>
    have h := linked_layer p 0 hn .coordinateQuotients ⟨by omega, hn, Or.inl ⟨rfl, rfl, rfl⟩⟩
    rw [show List.range (0 + 1) = [0] from rfl, List.flatMap_singleton]
    exact h
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := linked_layer p (n + 1) hn (.gkrJoin n)
      ⟨by omega, hn, Or.inr (Or.inl ⟨rfl, n, rfl, rfl⟩)⟩
    rw [List.range_succ, flatMap_concat, linked_append, lastOr_append, h2]
    exact ⟨⟨h1, h3⟩, h4⟩

/-- The rounds of the binary gates after the claim are linked, and the terminals follow them. -/
theorem linked_gateRounds (p : Profile) :
    Linked p .gateClaim ((List.range p.productLog).map Label.gateRound) ∧
      Follows p (lastOr .gateClaim ((List.range p.productLog).map Label.gateRound))
        .gateChildren := by
  generalize hA : p.productLog = A
  cases A with
  | zero => exact ⟨trivial, Or.inl ⟨hA, rfl⟩⟩
  | succ A =>
    obtain ⟨h1, h2⟩ := linked_from p Label.gateRound A .gateClaim
      ⟨by omega, Or.inl ⟨rfl, rfl⟩⟩ fun j hj => ⟨by omega, Or.inr ⟨j, rfl, rfl⟩⟩
    exact ⟨h1, h2 ▸ Or.inr ⟨A, hA, rfl⟩⟩

/-- The steps that close the product trees follow the last join and each other. -/
theorem linked_treeClose (p : Profile) : Linked p (.gkrJoin p.rowsLog) (treeClose p) := by
  unfold treeClose
  split
  · exact ⟨rfl, rfl, rfl, trivial⟩
  · exact ⟨rfl, trivial⟩

/-- **Every step of the schedule has what `Follows` asks**, for every profile. -/
theorem linked_schedule (p : Profile) : Linked p .slack (schedule p) := by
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
  have hbatch : ∀ (a : Label) (ls : List Label), Linked p .gateClaim ls →
      Linked p a ((if 0 < p.gateLog then [Label.gateBatch] else []) ++ Label.gateClaim :: ls) := by
    intro a ls h
    split
    · exact ⟨trivial, trivial, h⟩
    · exact ⟨trivial, h⟩
  have hopen : Linked p .batchBeta
      ((List.range p.logBits).map Label.openingRound ++ [Label.trace]) := by
    refine linked_of_forall p (fun l hl a => ?_) _
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hl
    rcases hl with ⟨t, -, rfl⟩ | rfl <;> trivial
  obtain ⟨l1, l2⟩ := linked_layers p p.rowsLog (Nat.le_refl _)
  obtain ⟨g1, g2⟩ := linked_gateRounds p
  rw [schedule_eq_tail, linked_append]
  refine ⟨linked_of_forall p (fun l hl a => follows_of_early p (hearly l hl) a) _, trivial, ?_⟩
  rw [linked_append]
  refine ⟨l1, ?_⟩
  rw [l2, linked_append]
  refine ⟨linked_treeClose p, hbatch _ _ ?_⟩
  rw [linked_append]
  exact ⟨g1, g2, rfl, rfl, rfl, rfl, hopen⟩

end Order

/-! ## The public data and the tables -/

section Tables

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt Hd Pins : Type} {p : Profile}

/-- The number of coordinates of the point of the product trees after the last layer: the leaf
table has `2 ^ treeLog` entries. -/
def Profile.treeLog (p : Profile) : ℕ :=
  p.columnsLog + 3 + p.rowsLog

/-- The public data of the tables. See the module docstring for the Rust location of each
field. A field with a log among its arguments reads the records before the step that uses it. No
property is assumed here. -/
structure Source (p : Profile) (Fp Fq2 Stmt Hd Pins : Type) [Field Fp] [DecidableEq Fp]
    [Field Fq2] [DecidableEq Fq2] where
  /-- The leaves of the product trees, from the log before the root point. -/
  leaves : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → ℕ → Factor F128
  /-- The binary circuit and its cell bindings. -/
  circuit : Ctx Stmt Hd Pins → Circuit F128
  /-- The weight of each gate, from the gate point. -/
  gateWeight : Ctx Stmt Hd Pins → List F128 → ℕ → F128
  /-- The weight of each cell binding, from the log before the scalar `β`. -/
  bindWeight : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → ℕ → F128

/-- What the tables read from the log. -/
structure TState where
  /-- The leaves of the product trees. -/
  leaf : ℕ → Factor F128
  /-- The point of the product trees, as `VState.point`. -/
  tree : List F128
  /-- The gate point. -/
  gate : List F128
  /-- The challenges of the rounds of the binary gates. -/
  rounds : List F128
  /-- The scalar `η`. -/
  eta : F128

/-- Before the first record. -/
def TState.init : TState :=
  ⟨fun _ => .const 1, [], [], [], 0⟩

/-- One record of the log, read after the records `seen`. The root point fixes the leaves and
starts the point, a round of a layer replaces a coordinate and a join adds one, as in `vstep`. The
gate point, the challenges of the gate rounds and `η` are kept. The leaves read the log with the
record of row 17, which holds the masked coordinate quotients and the root point: the two
coordinate trees are built from these quotients (`pcs/bitz/mod.rs:293-312`, `545`, `587`). -/
def tstep (S : Source p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)
    (seen : List (Event p Fp Fq2)) (st : TState) : Event p Fp Fq2 → TState
  | ⟨.coordinateQuotients, rec⟩ =>
      { st with
        leaf := S.leaves ctx (seen ++ [⟨.coordinateQuotients, rec⟩]), tree := List.ofFn rec.2 }
  | ⟨.gkrRound _ t, rec⟩ => { st with tree := st.tree.set (st.tree.length - 1 - t) (rec.2 0) }
  | ⟨.gkrJoin _, rec⟩ => { st with tree := st.tree ++ [rec 0] }
  | ⟨.gateBatch, rec⟩ => { st with gate := List.ofFn rec }
  | ⟨.gateClaim, _⟩ => { st with rounds := [] }
  | ⟨.gateRound _, rec⟩ => { st with rounds := st.rounds ++ [rec.2 0] }
  | ⟨.gateEta, rec⟩ => { st with eta := rec 0 }
  | _ => st

/-- One record: remember it and update the state. -/
def tpair (S : Source p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)
    (x : List (Event p Fp Fq2) × TState) (ev : Event p Fp Fq2) : List (Event p Fp Fq2) × TState :=
  (x.1 ++ [ev], tstep S ctx x.1 x.2 ev)

/-- What the tables read from the records `evs`. It is a function of the public log. -/
def tfold (S : Source p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)
    (evs : List (Event p Fp Fq2)) : TState :=
  (evs.foldl (tpair S ctx) ([], TState.init)).2

/-- One more record is one more step, which reads the records before it. -/
theorem tfold_concat (S : Source p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)
    (evs : List (Event p Fp Fq2)) (ev : Event p Fp Fq2) :
    tfold S ctx (evs ++ [ev]) = tstep S ctx evs (tfold S ctx evs) ev := by
  have hfst : ∀ evs : List (Event p Fp Fq2),
      (evs.foldl (tpair S ctx) ([], TState.init)).1 = evs := by
    intro evs
    induction evs using List.reverseRecOn with
    | nil => rfl
    | append_singleton evs ev ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, tpair, ih]
  rw [tfold, List.foldl_append, List.foldl_cons, List.foldl_nil, tpair, hfst]
  rfl

/-- The point that the tables read is the verifier's point, for every replay data `P`. -/
theorem vfold_point (P : Compiled p Fp Fq2 Stmt Hd Pins) (S : Source p Fp Fq2 Stmt Hd Pins)
    (ctx : Ctx Stmt Hd Pins) (evs : List (Event p Fp Fq2)) :
    (vfold P ctx evs).point = (tfold S ctx evs).tree := by
  induction evs using List.reverseRecOn with
  | nil => rfl
  | append_singleton evs ev ih =>
    rw [vfold_concat, tfold_concat]
    obtain ⟨l, rec⟩ := ev
    cases l with
    | coordinateQuotients => rfl
    | gkrRound e t =>
      change (vfold P ctx evs).point.set ((vfold P ctx evs).point.length - 1 - t) (rec.2 0) =
        (tfold S ctx evs).tree.set ((tfold S ctx evs).tree.length - 1 - t) (rec.2 0)
      rw [ih]
    | gkrJoin e =>
      change (vfold P ctx evs).point ++ [rec 0] = (tfold S ctx evs).tree ++ [rec 0]
      rw [ih]
    | _ => exact ih

/-- The leaves that the tables read have their addresses below `B`, when all leaves of the source
have. -/
theorem tfold_leaf_below (S : Source p Fp Fq2 Stmt Hd Pins) {B : ℕ}
    (h : ∀ ctx evs i, (S.leaves ctx evs i).Below B) (ctx : Ctx Stmt Hd Pins)
    (evs : List (Event p Fp Fq2)) (i : ℕ) : ((tfold S ctx evs).leaf i).Below B := by
  induction evs using List.reverseRecOn with
  | nil => trivial
  | append_singleton evs ev ih =>
    rw [tfold_concat]
    obtain ⟨l, rec⟩ := ev
    cases l with
    | coordinateQuotients => exact h ctx _ i
    | _ => exact ih

/-- The left children of the layer whose point has `n` coordinates: the level below, over the
leaf values `lv`. -/
def kidL (p : Profile) (lv : ℕ → F128) (n : ℕ) : ℕ → F128 :=
  level p.treeLog lv (n + 1)

/-- The right children of that layer: the upper half of the level below. -/
def kidR (p : Profile) (lv : ℕ → F128) (n : ℕ) : ℕ → F128 :=
  upper n (level p.treeLog lv (n + 1))

/-- The honest message of round `t` of a layer for the committed bits `bits`
(`pcs/gkr/mod.rs:1126-1149`): `Checks.layerRound` at the coordinate that the round binds. -/
def treeRound (p : Profile) (st : TState) (bits : ℕ → F128) (t : ℕ) : Fin 2 → F128 :=
  layerRound st.tree (st.tree.length - 1 - t) (kidL p (leafTable st.leaf bits) st.tree.length)
    (kidR p (leafTable st.leaf bits) st.tree.length)

/-- The honest children of a layer (`pcs/gkr/mod.rs:1116-1124`, `:1029-1036`): the values of
the two child tables at the point. -/
def treeKids (p : Profile) (st : TState) (bits : ℕ → F128) : F128 × F128 :=
  (mle st.tree (kidL p (leafTable st.leaf bits) st.tree.length),
    mle st.tree (kidR p (leafTable st.leaf bits) st.tree.length))

namespace Source

variable (S : Source p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)

/-- The left table of the binary gates over the committed bits. -/
def gateL (bits : ℕ → F128) : ℕ → F128 :=
  (S.circuit ctx).leftTable (2 ^ p.logBits) bits

/-- The right table of the binary gates, for the gate point `gate`. -/
def gateR (gate : List F128) (bits : ℕ → F128) : ℕ → F128 :=
  (S.circuit ctx).rightTable (S.gateWeight ctx gate) (2 ^ p.logBits) bits

/-- The honest initial claim of the binary gates (`binary_sumcheck.rs:81-82`). -/
def gateClaim (st : TState) (bits : ℕ → F128) : F128 :=
  cubeSum p.productLog (S.gateL ctx bits) (S.gateR ctx st.gate bits)

/-- The honest message of a round of the binary gates (`binary_sumcheck.rs:88-101`). -/
def gateRound (st : TState) (bits : ℕ → F128) : Fin 2 → F128 :=
  roundCoeffs (p.productLog - st.rounds.length - 1) (foldAll st.rounds (S.gateL ctx bits))
    (foldAll st.rounds (S.gateR ctx st.gate bits))

/-- The honest terminals of the binary gates (`binary_sumcheck.rs:103-115`). -/
def gateKids (st : TState) (bits : ℕ → F128) : F128 × F128 :=
  (foldAll st.rounds (S.gateL ctx bits) 0, foldAll st.rounds (S.gateR ctx st.gate bits) 0)

/-- The claim of the binary gates after the scalar `η` (`binary_sumcheck.rs:116-118`). -/
def gateSum (st : TState) (bits : ℕ → F128) : F128 :=
  S.gateClaim ctx st bits + st.eta * (S.gateKids ctx st bits).1 +
    st.eta * st.eta * (S.gateKids ctx st bits).2

/-- The claim about the leaves as an affine form in the committed bits, from the log before
the step `gkrFinish`. -/
def leafForm (evs : List (Event p Fp Fq2)) : Form F128 :=
  Checks.leafForm (tfold S ctx evs).tree (tfold S ctx evs).leaf

/-- The claim of the binary gates and the cell bindings as an affine form in the committed
bits, from the log before the step `batchBeta`. -/
def gateForm (evs : List (Event p Fp Fq2)) : Form F128 :=
  (S.circuit ctx).form (S.gateWeight ctx (tfold S ctx evs).gate) (tfold S ctx evs).rounds
    (tfold S ctx evs).eta (S.bindWeight ctx evs)

/-- The weights of the committed bits in the two claims: the coefficients of the two forms. -/
def tables : Tables p Fp Fq2 Stmt Hd Pins where
  arithWeight ctx evs := (S.leafForm ctx evs).coef
  binaryWeight ctx evs := (S.gateForm ctx evs).coef

end Source

/-- The constants of the replay are the constants of the two forms. `leafConst` is the
constant of the projection of the leaves (`pcs/bitz/mod.rs:660-679`, `:803-815`,
`pcs/bitz/integer_folds.rs:122`), and `gateConst` that of the binary gates and the cell bindings
(`binary_sumcheck.rs:848-865`). Both sides read public data. -/
structure Agrees (P : Compiled p Fp Fq2 Stmt Hd Pins) (S : Source p Fp Fq2 Stmt Hd Pins) :
    Prop where
  /-- The constant of the leaves. -/
  leaf_const : ∀ ctx evs, P.leafConst ctx evs = (S.leafForm ctx evs).const
  /-- The constant of the binary gates. -/
  gate_const : ∀ ctx evs, P.gateConst ctx evs = (S.gateForm ctx evs).const

/-- The constant of the leaves, from the tables. -/
def Source.leafConst (S : Source p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)
    (evs : List (Event p Fp Fq2)) : F128 :=
  (S.leafForm ctx evs).const

/-- The constant of the binary gates and the cell bindings, from the tables. -/
def Source.gateConst (S : Source p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)
    (evs : List (Event p Fp Fq2)) : F128 :=
  (S.gateForm ctx evs).const

/-- The weight of the opened bit, from the tables: entry zero of the folded weight table. -/
def Source.weightAt (S : Source p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)
    (evs : List (Event p Fp Fq2)) (_ : List F128) : F128 :=
  (wfold S.tables ctx evs).weight 0

/-- The replay data whose two constants and opened weight are those of the tables. The word
count, the packing, the basis and the root are arguments. For these data `Agrees` and
`WeightAtFolds` hold by definition (`Source.agrees_compiled`, `weightAtFolds_compiled`). -/
@[reducible] def Source.compiled (S : Source p Fp Fq2 Stmt Hd Pins) (words packing : ℕ)
    (coord : F128 → Fin p.lanes → F128) (basis dual : Fin p.lanes → F128) (rho : F128)
    (root : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → List F128 → F128) :
    Compiled p Fp Fq2 Stmt Hd Pins where
  witnessWords := words
  packingLog := packing
  coord := coord
  basis := basis
  dual := dual
  rho := rho
  root := root
  leafConst := S.leafConst
  gateConst := S.gateConst
  weightAt := S.weightAt

/-- The replay data built from the tables agree with them. -/
theorem Source.agrees_compiled (S : Source p Fp Fq2 Stmt Hd Pins) (words packing : ℕ)
    (coord : F128 → Fin p.lanes → F128) (basis dual : Fin p.lanes → F128) (rho : F128)
    (root : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → List F128 → F128) :
    Agrees (S.compiled words packing coord basis dual rho root) S :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## What the clear run satisfies after each step -/

/-- The steps of the layers of the product trees, with the point and the two evaluations of
layers checked at one point. -/
def TreeStep : Label → Prop
  | .gkrRound _ _ | .gkrChildren _ | .gkrJoin _ | .gkrKids _ | .gkrPoint | .gkrEvals => True
  | _ => False

/-- What the tables ask of the record of a step: the clear message, which is the record plus
its pad, is the message of the tables. Nothing for a step that sends no message of the product
trees or of the binary gates. -/
def Clr (S : Source p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins) (bits : ℕ → F128)
    (st : TState) (pe : PadEv (sorts Fp Fq2) (kind p)) : Event p Fp Fq2 → Prop
  | ⟨.gkrRound _ t, rec⟩ => (fun i => rec.1 i + padPair pe i) = treeRound p st bits t
  | ⟨.gkrChildren _, rec⟩ =>
      ((tripleParts rec).1.1 + (padTriple pe).1.1, (tripleParts rec).1.2 + (padTriple pe).1.2) =
        treeKids p st bits
  | ⟨.gkrKids _, rec⟩ =>
      (rec.1 0 + padPair pe 0, rec.1 1 + padPair pe 1) = treeKids p st bits
  | ⟨.gateClaim, rec⟩ => rec.1 0 + padOne pe = S.gateClaim ctx st bits
  | ⟨.gateRound _, rec⟩ => (fun i => rec.1 i + padPair pe i) = S.gateRound ctx st bits
  | ⟨.gateChildren, rec⟩ =>
      ((tripleParts rec).1.1 + (padTriple pe).1.1, (tripleParts rec).1.2 + (padTriple pe).1.2) =
        S.gateKids ctx st bits
  | _ => True

/-- The clear run after the step `a`, for the committed bits `bits`, the state `st` of the
tables and the clear state `cs`.

* After round `t` of a layer, the claim is `Checks.layerSum` with the coordinates from
  `length - (t + 1)` up bound.
* After the children, the two kept values are those of the child tables at the point.
* After a join, the claim is the value of the next level at the longer point.
* In the binary gates, the claim is `Checks.cubeSum` of the folded tables, the kept first message
  is the initial claim, and after `η` the binary claim is `Source.gateSum`.
* After the masked children of a layer checked at one point, as after the children. After the
  point and after the two evaluations, as after the last join: these steps leave the claim. -/
def After (p : Profile) (S : Source p Fp Fq2 Stmt Hd Pins) (ctx : Ctx Stmt Hd Pins)
    (bits : ℕ → F128) (st : TState) (cs : CState) : Label → Prop
  | .coordinateQuotients => st.tree.length = p.columnsLog + 2
  | .gkrRound e t => st.tree.length = p.columnsLog + 2 + e ∧ t < st.tree.length ∧
      cs.claim = layerSum st.tree (st.tree.length - (t + 1))
        (kidL p (leafTable st.leaf bits) st.tree.length)
        (kidR p (leafTable st.leaf bits) st.tree.length)
  | .gkrChildren e => st.tree.length = p.columnsLog + 2 + e ∧ cs.kids = treeKids p st bits
  | .gkrJoin e => st.tree.length = p.columnsLog + 3 + e ∧
      cs.claim = mle st.tree (level p.treeLog (leafTable st.leaf bits) st.tree.length)
  | .gateClaim => st.rounds = [] ∧ cs.claim = S.gateClaim ctx st bits ∧
      cs.linear = S.gateClaim ctx st bits
  | .gateRound t => st.rounds.length = t + 1 ∧
      cs.claim = cubeSum (p.productLog - (t + 1)) (foldAll st.rounds (S.gateL ctx bits))
        (foldAll st.rounds (S.gateR ctx st.gate bits)) ∧
      cs.linear = S.gateClaim ctx st bits
  | .gateChildren => st.rounds.length = p.productLog ∧ cs.kids = S.gateKids ctx st bits ∧
      cs.linear = S.gateClaim ctx st bits
  | .gateEta => st.rounds.length = p.productLog ∧ cs.linear = S.gateSum ctx st bits
  | .gateFinish => st.rounds.length = p.productLog ∧ cs.binary = S.gateSum ctx st bits
  | .bindingSeed => st.rounds.length = p.productLog ∧ cs.binary = S.gateSum ctx st bits
  | .gkrKids e => st.tree.length = p.columnsLog + 2 + e ∧ cs.kids = treeKids p st bits
  | .gkrPoint => st.tree.length = p.columnsLog + 3 + p.rowsLog ∧
      cs.claim = mle st.tree (level p.treeLog (leafTable st.leaf bits) st.tree.length)
  | .gkrEvals => st.tree.length = p.columnsLog + 3 + p.rowsLog ∧
      cs.claim = mle st.tree (level p.treeLog (leafTable st.leaf bits) st.tree.length)
  | _ => True

/-- **Every step keeps `After`.** Let `After` hold after the step `a`, let the step `l` follow `a`
in the schedule, let its record have the message of the tables (`Clr`), and let a step of the
layers or of `Late` leave the committed bits. Let the claim after the root point be the value of
the lane products (`hroot`). Then `After` holds after `l`. A round of a layer is
`Checks.gkrUpdate_layerSum`, a join is `Checks.join_level`, and a round of the binary gates is
`Checks.binaryUpdate_cubeSum`. -/
theorem after_step (P : Compiled p Fp Fq2 Stmt Hd Pins) (S : Source p Fp Fq2 Stmt Hd Pins)
    (ctx : Ctx Stmt Hd Pins) {a l : Label} (hfol : Follows p a l) {bits bits' : ℕ → F128}
    {st : TState} {s : VState (Event p Fp Fq2)} {cs : CState} (hpt : s.point = st.tree)
    (h : After p S ctx bits st cs a)
    (hroot : l = .gkrRound 0 0 →
      cs.claim = mle st.tree (level p.treeLog (leafTable st.leaf bits) st.tree.length))
    (e : (kind p l).Record (sorts Fp Fq2)) (u : (kind p l).Pad (sorts Fp Fq2))
    (hclr : Clr S ctx bits st ⟨l, u⟩ ⟨l, e⟩) (hbits : TreeStep l ∨ Late l → bits' = bits) :
    After p S ctx bits' (tstep S ctx s.seen st ⟨l, e⟩) (cstep P ctx s cs ⟨l, u⟩ ⟨l, e⟩) l := by
  cases l with
  | coordinateQuotients =>
    change (List.ofFn e.2).length = p.columnsLog + 2
    exact List.length_ofFn
  | gkrRound e' t =>
    obtain rfl := hbits (Or.inl trivial)
    obtain ⟨ht, he, hfrom⟩ := hfol
    have hpre : st.tree.length = p.columnsLog + 2 + e' ∧
        cs.claim = layerSum st.tree (st.tree.length - t)
          (kidL p (leafTable st.leaf bits') st.tree.length)
          (kidR p (leafTable st.leaf bits') st.tree.length) := by
      rcases hfrom with ⟨rfl, rfl, rfl⟩ | ⟨rfl, e'', rfl, rfl⟩ | ⟨t', rfl, rfl⟩
      · have hlen : st.tree.length = p.columnsLog + 2 := h
        refine ⟨hlen, ?_⟩
        rw [hroot rfl, Nat.sub_zero]
        exact mle_level st.tree (by rw [hlen]; unfold Profile.treeLog; omega) _
      · obtain ⟨hlen, hc⟩ := h
        refine ⟨by omega, ?_⟩
        rw [hc, Nat.sub_zero]
        exact mle_level st.tree (by rw [hlen]; unfold Profile.treeLog; omega) _
      · exact ⟨h.1, h.2.2⟩
    obtain ⟨hlen, hc⟩ := hpre
    have hm : st.tree.length - 1 - t < st.tree.length := by omega
    have hm' : st.tree.length - t = st.tree.length - 1 - t + 1 := by omega
    have hm'' : st.tree.length - (t + 1) = st.tree.length - 1 - t := by omega
    have hclr' : (fun i => e.1 i + u i) = treeRound p st bits' t := hclr
    change (st.tree.set (st.tree.length - 1 - t) (e.2 0)).length = p.columnsLog + 2 + e' ∧
      t < (st.tree.set (st.tree.length - 1 - t) (e.2 0)).length ∧
      Mask.gkrUpdate (s.point.getD (s.point.length - 1 - t) 0) (e.2 0) cs.claim
          (fun i => e.1 i + u i) =
        layerSum (st.tree.set (st.tree.length - 1 - t) (e.2 0))
          ((st.tree.set (st.tree.length - 1 - t) (e.2 0)).length - (t + 1))
          (kidL p (leafTable st.leaf bits')
            (st.tree.set (st.tree.length - 1 - t) (e.2 0)).length)
          (kidR p (leafTable st.leaf bits')
            (st.tree.set (st.tree.length - 1 - t) (e.2 0)).length)
    rw [List.length_set, hpt, hc, hm', hclr', hm'']
    exact ⟨hlen, by omega, gkrUpdate_layerSum st.tree hm (e.2 0) _ _⟩
  | gkrChildren e' =>
    obtain rfl := hbits (Or.inl trivial)
    obtain rfl : a = .gkrRound e' (p.columnsLog + 1 + e') := hfol
    exact ⟨h.1, hclr⟩
  | gkrKids e' =>
    obtain rfl := hbits (Or.inl trivial)
    obtain rfl : a = .gkrRound e' (p.columnsLog + 1 + e') := hfol
    exact ⟨h.1, hclr⟩
  | gkrPoint =>
    obtain rfl := hbits (Or.inl trivial)
    obtain rfl : a = .gkrJoin p.rowsLog := hfol
    exact h
  | gkrEvals =>
    obtain rfl := hbits (Or.inl trivial)
    obtain rfl : a = .gkrPoint := hfol
    exact h
  | gkrJoin e' =>
    obtain rfl := hbits (Or.inl trivial)
    obtain ⟨hlen, hk⟩ : st.tree.length = p.columnsLog + 2 + e' ∧
        cs.kids = treeKids p st bits' := by
      rw [show a = if p.pointTrees then .gkrKids e' else .gkrChildren e' from hfol] at h
      split at h <;> exact h
    change (st.tree ++ [e 0]).length = p.columnsLog + 3 + e' ∧
      (1 + e 0) * cs.kids.1 + e 0 * cs.kids.2 =
        mle (st.tree ++ [e 0])
          (level p.treeLog (leafTable st.leaf bits') (st.tree ++ [e 0]).length)
    rw [hk, List.length_append, List.length_singleton]
    exact ⟨by omega, join_level _ _ _ _⟩
  | gateClaim =>
    obtain rfl := hbits (Or.inr trivial)
    exact ⟨rfl, hclr, hclr⟩
  | gateRound t =>
    obtain rfl := hbits (Or.inr trivial)
    obtain ⟨ht, hfrom⟩ := hfol
    have hpre : st.rounds.length = t ∧
        cs.claim = cubeSum (p.productLog - t) (foldAll st.rounds (S.gateL ctx bits'))
          (foldAll st.rounds (S.gateR ctx st.gate bits')) ∧
        cs.linear = S.gateClaim ctx st bits' := by
      rcases hfrom with ⟨rfl, rfl⟩ | ⟨t', rfl, rfl⟩
      · obtain ⟨hr, hc, hl⟩ := h
        refine ⟨by rw [hr]; rfl, ?_, hl⟩
        rw [hr, hc]
        rfl
      · exact h
    obtain ⟨hlen, hc, hl⟩ := hpre
    have hclr' : (fun i => e.1 i + u i) =
        roundCoeffs (p.productLog - st.rounds.length - 1)
          (foldAll st.rounds (S.gateL ctx bits'))
          (foldAll st.rounds (S.gateR ctx st.gate bits')) := hclr
    rw [hlen, show p.productLog - t - 1 = p.productLog - (t + 1) from by omega] at hclr'
    change (st.rounds ++ [e.2 0]).length = t + 1 ∧
      Mask.binaryUpdate (e.2 0) cs.claim (e.1 0 + u 0) (e.1 1 + u 1) =
        cubeSum (p.productLog - (t + 1)) (foldAll (st.rounds ++ [e.2 0]) (S.gateL ctx bits'))
          (foldAll (st.rounds ++ [e.2 0]) (S.gateR ctx st.gate bits')) ∧
      cs.linear = S.gateClaim ctx st bits'
    refine ⟨by rw [List.length_append, List.length_singleton, hlen], ?_, hl⟩
    rw [hc, show p.productLog - t = p.productLog - (t + 1) + 1 from by omega,
      show e.1 0 + u 0 = _ from congrFun hclr' 0, show e.1 1 + u 1 = _ from congrFun hclr' 1,
      binaryUpdate_cubeSum, foldAll_concat, foldAll_concat]
  | gateChildren =>
    obtain rfl := hbits (Or.inr trivial)
    have hpre : st.rounds.length = p.productLog ∧ cs.linear = S.gateClaim ctx st bits' := by
      rcases hfol with ⟨hA, rfl⟩ | ⟨t', hA, rfl⟩
      · obtain ⟨hr, -, hl⟩ := h
        exact ⟨by rw [hr, hA]; rfl, hl⟩
      · exact ⟨h.1.trans hA.symm, h.2.2⟩
    exact ⟨hpre.1, hclr, hpre.2⟩
  | gateEta =>
    obtain rfl := hbits (Or.inr trivial)
    obtain rfl : a = .gateChildren := hfol
    obtain ⟨hlen, hk, hl⟩ := h
    change st.rounds.length = p.productLog ∧
      cs.linear + e 0 * cs.kids.1 + e 0 * e 0 * cs.kids.2 =
        S.gateClaim ctx st bits' + e 0 * (S.gateKids ctx st bits').1 +
          e 0 * e 0 * (S.gateKids ctx st bits').2
    rw [hk, hl]
    exact ⟨hlen, rfl⟩
  | gateFinish =>
    obtain rfl := hbits (Or.inr trivial)
    obtain rfl : a = .gateEta := hfol
    exact h
  | bindingSeed =>
    obtain rfl := hbits (Or.inr trivial)
    obtain rfl : a = .gateFinish := hfol
    exact h
  | _ => trivial

end Tables

/-! ## The model -/

section Model

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Pins Why : Type} {p : Profile}

omit [Fintype Fp] [Fintype Fq2] in
/-- The clear values of the table model. From the root point on they are the messages of the
tables over the committed bits `bitTable P (C.words …)`: see the module docstring. For layers
checked at one point, the masked children are the children of the tables, and each of the two
evaluations is `Interpolated.normal` of the factors drawn so far at the point of the log: the
evaluation of the factor polynomial without its last factor, divided by the weight of the last
node. A step that only draws coins has no clear value. The steps before the product trees are
those of `M₀`. -/
def tableClear (P : Compiled p Fp Fq2 Stmt Hd Pins)
    (C : Committed p P.witnessWords Fp Fq2 Stmt Wit) (S : Source p Fp Fq2 Stmt Hd Pins)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords)) :
    (l : Label) → Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins → Sec (sorts Fp Fq2) (kind p) Wit →
      Option ((kind p l).Clear (sorts Fp Fq2))
  | .gkrRound _ t, q, s =>
      some (treeRound p (tfold S q.reg q.events) (bitTable P (C.words q.reg.stmt s.wit s.pads)) t)
  | .gkrChildren _, q, s =>
      some (treeKids p (tfold S q.reg q.events) (bitTable P (C.words q.reg.stmt s.wit s.pads)))
  | .gkrJoin _, _, _ => some ()
  | .gkrFinish, _, _ => some ()
  | .gkrKids _, q, s =>
      some ![(treeKids p (tfold S q.reg q.events)
          (bitTable P (C.words q.reg.stmt s.wit s.pads))).1,
        (treeKids p (tfold S q.reg q.events) (bitTable P (C.words q.reg.stmt s.wit s.pads))).2]
  | .gkrPoint, _, _ => some ()
  | .gkrEvals, q, s =>
      some ![Interpolated.normal (Interpolated.low p.treeNodes) (treePoint q.events)
          (fun j : Fin (p.rowsLog + 1) => (kidWord s.pads j).1),
        Interpolated.normal (Interpolated.low p.treeNodes) (treePoint q.events)
          (fun j : Fin (p.rowsLog + 1) => (kidWord s.pads j).2)]
  | .gkrFinishPoint, _, _ => some ()
  | .gateBatch, _, _ => some ()
  | .gateClaim, q, s =>
      some fun _ => S.gateClaim q.reg (tfold S q.reg q.events)
        (bitTable P (C.words q.reg.stmt s.wit s.pads))
  | .gateRound _, q, s =>
      some (S.gateRound q.reg (tfold S q.reg q.events)
        (bitTable P (C.words q.reg.stmt s.wit s.pads)))
  | .gateChildren, q, s =>
      some (S.gateKids q.reg (tfold S q.reg q.events)
        (bitTable P (C.words q.reg.stmt s.wit s.pads)))
  | .gateEta, _, _ => some ()
  | .gateFinish, _, _ => some ()
  | .bindingSeed, _, _ => some ()
  | .batchBeta, _, _ => some ()
  | .openingRound _, q, s =>
      some (roundCoeffs (p.logBits - (vfold P q.reg q.events).openPoint.length - 1)
        (wfold S.tables q.reg q.events).weight
        (foldAll (vfold P q.reg q.events).openPoint
          (bitTable P (C.words q.reg.stmt s.wit s.pads))))
  | .trace, q, s =>
      some (traceClear P (incoming P q.reg q.events) (C.words q.reg.stmt s.wit s.pads)
        (C.masks q.reg.stmt s.wit s.pads))
  | l, q, s => M₀.clear l q s

omit [Fintype Fp] [Fintype Fq2] in
/-- The table model of the clear prover: `tableClear`, and the committed vector of `M₀`. -/
def tableModel (P : Compiled p Fp Fq2 Stmt Hd Pins)
    (C : Committed p P.witnessWords Fp Fq2 Stmt Wit) (S : Source p Fp Fq2 Stmt Hd Pins)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords)) :
    ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords) where
  clear := tableClear P C S M₀
  data := M₀.data

/-- The steps that the table model leaves to the base model: rows 1 to 17 of
`notes/schedule.md`. -/
def Abstract : Label → Prop
  | .coordinateQuotients => True
  | l => Early l

omit [Fintype Fp] [Fintype Fq2] in
/-- The witness words are fixed in the layers of the product trees. A draw of a round, of
the children or of a join does not change the witness words: these draws are mask words or
empty. `WordsFixed` says the same of the later steps. -/
def TreeWordsFixed {words : ℕ} (C : Committed p words Fp Fq2 Stmt Wit) : Prop :=
  ∀ x w pads (l : Label) (u : (kind p l).Pad (sorts Fp Fq2)), TreeStep l →
    C.words x w (pads ++ [⟨l, u⟩]) = C.words x w pads

variable {P : Compiled p Fp Fq2 Stmt Hd Pins} {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
  {S : Source p Fp Fq2 Stmt Hd Pins}
  {M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords)}
  {ν : Laws (sorts Fp Fq2) HC} {Satisfies : Stmt → Wit → Prop}

/-- The public root is the value of the lane products at the root point. On every reachable
state before the first round of the first layer, the claim of the clear run, which is
`P.root` of the log and the root point (`pcs/bitz/mod.rs:587-596`), is the value at that point of
the level of the product tree with one entry for each lane, over the leaf table of the committed
bits. For Hinoki this is the relation of rows 14 to 17: the announced values are the products of
the committed lanes. -/
def RootHolds (P : Compiled p Fp Fq2 Stmt Hd Pins)
    (C : Committed p P.witnessWords Fp Fq2 Stmt Wit) (S : Source p Fp Fq2 Stmt Hd Pins)
    (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords))
    (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why (Data p P.witnessWords))
    (ν : Laws (sorts Fp Fq2) HC) (Satisfies : Stmt → Wit → Prop) : Prop :=
  ∀ {r q t}, Reach M R ν Satisfies (schedule p) (.gkrRound 0 0 :: r) q t →
    (clearFold P q.reg q.events t.pads).claim =
      mle (tfold S q.reg q.events).tree
        (level p.treeLog
          (leafTable (tfold S q.reg q.events).leaf
            (bitTable P (C.words q.reg.stmt t.wit t.pads)))
          (tfold S q.reg q.events).tree.length)

/-- The committed bits satisfy the binary circuit. On every reachable state before the scalar
`β`, the table of the committed bits satisfies every gate and every cell binding of the
circuit. -/
def GatesHold (P : Compiled p Fp Fq2 Stmt Hd Pins)
    (C : Committed p P.witnessWords Fp Fq2 Stmt Wit) (S : Source p Fp Fq2 Stmt Hd Pins)
    (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords))
    (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why (Data p P.witnessWords))
    (ν : Laws (sorts Fp Fq2) HC) (Satisfies : Stmt → Wit → Prop) : Prop :=
  ∀ {r q t}, Reach M R ν Satisfies (schedule p) (.batchBeta :: r) q t →
    (S.circuit q.reg).Holds (2 ^ p.logBits) (bitTable P (C.words q.reg.stmt t.wit t.pads))

/-- A reachable state has a satisfying witness. -/
theorem reach_satisfies
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords)}
    {R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why (Data p P.witnessWords)}
    {r : List Label} {q : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins}
    {t : Sec (sorts Fp Fq2) (kind p) Wit} (h : Reach M R ν Satisfies (schedule p) r q t) :
    Satisfies q.reg.stmt t.wit := by
  induction h with
  | start hw _ _ => exact hw
  | step _ _ hdone ih =>
    obtain ⟨v, e, -, -, -, rfl, rfl⟩ := step_done hdone
    exact ih

/-- The step before the first round of the product trees is the root point, with what it sent.
A reachable state before round `0` of layer `0` is a reachable state before the step
`coordinateQuotients` on which the clear quotients `v` are defined, with one more draw `c.1` and
one more record: the quotients under the draw, and the root point `c.2`. The position is that of
`linked_schedule`. -/
theorem reach_root_sent
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords)}
    {R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why (Data p P.witnessWords)}
    {r : List Label} {q : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins}
    {t : Sec (sorts Fp Fq2) (kind p) Wit}
    (h : Reach M R ν Satisfies (schedule p) (.gkrRound 0 0 :: r) q t) :
    ∃ (q₀ : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins) (t₀ : Sec (sorts Fp Fq2) (kind p) Wit)
      (v : Fin 2 → ℕ)
      (c : (kind p .coordinateQuotients).Pad (sorts Fp Fq2) ×
        (kind p .coordinateQuotients).VCoin (sorts Fp Fq2))
      (e : (kind p .coordinateQuotients).Record (sorts Fp Fq2)),
      Reach M R ν Satisfies (schedule p) (.coordinateQuotients :: .gkrRound 0 0 :: r) q₀ t₀ ∧
        M.clear .coordinateQuotients q₀ t₀ = some v ∧
        e = (Xor.maskAll (Xor.encode _ v) c.1, c.2) ∧
        q = q₀.push [⟨.coordinateQuotients, e⟩] ∧ t = t₀.push ⟨.coordinateQuotients, c.1⟩ := by
  obtain ⟨hq, -⟩ := reach_labels h
  obtain ⟨-, -, hfrom⟩ := (linked_schedule p).follows hq
  have hlast : lastOr .slack (q.events.map Sigma.fst) = .coordinateQuotients := by
    rcases hfrom with ⟨-, -, ha⟩ | ⟨-, e', he, -⟩ | ⟨t', ht, -⟩
    · exact ha
    · omega
    · omega
  obtain ⟨pre, hpre⟩ := eq_concat_of_lastOr hlast (fun hne => by cases hne)
  have hsch : schedule p = pre ++ .coordinateQuotients :: .gkrRound 0 0 :: r := by
    rw [← hq, hpre, List.append_assoc]
    rfl
  obtain ⟨q₀, t₀, v, c, e, h₀, hv, hsent, rfl, rfl⟩ := reach_prev hsch h
  exact ⟨q₀, t₀, v, c, e, h₀, hv, hsent.2, rfl, rfl⟩

/-- The public root is the multilinear table of the lane products. On every reachable state
before the root point on which the clear quotients `v` of the step are defined, for every draw
`u` of that step and every root point, `P.root` of the log and the point is the value at the
point of the lane products of the leaf table. The leaves read the log with the record that the
step sends: the quotients under the draw, and the point. It is `RootHolds` without the clear run:
an identity between a public function and a table of the witness. -/
def RootTable (P : Compiled p Fp Fq2 Stmt Hd Pins)
    (C : Committed p P.witnessWords Fp Fq2 Stmt Wit) (S : Source p Fp Fq2 Stmt Hd Pins)
    (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords))
    (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why (Data p P.witnessWords))
    (ν : Laws (sorts Fp Fq2) HC) (Satisfies : Stmt → Wit → Prop) : Prop :=
  ∀ {r q t}, Reach M R ν Satisfies (schedule p) (.coordinateQuotients :: r) q t →
    ∀ (v : Fin 2 → ℕ), M.clear .coordinateQuotients q t = some v →
    ∀ (u : (kind p .coordinateQuotients).Pad (sorts Fp Fq2)) (pt : Fin (p.columnsLog + 2) → F128),
      P.root q.reg q.events (List.ofFn pt) =
        mle (List.ofFn pt)
          (level p.treeLog
            (leafTable
              (S.leaves q.reg (q.events ++
                [⟨.coordinateQuotients, (Xor.maskAll (Xor.encode _ v) u, pt)⟩]))
              (bitTable P (C.words q.reg.stmt t.wit (t.pads ++ [⟨.coordinateQuotients, u⟩]))))
            (p.columnsLog + 2))

/-- `RootHolds` from `RootTable`: the clear run starts from `P.root` at the root point, and the
tables read the leaves and the point from the same record. -/
theorem rootHolds_of_rootTable
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords)}
    {R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why (Data p P.witnessWords)}
    (hroot : RootTable P C S M R ν Satisfies) : RootHolds P C S M R ν Satisfies := by
  intro r q t h
  obtain ⟨q₀, t₀, v, c, e, h₀, hv, he, rfl, rfl⟩ := reach_root_sent h
  have hlen := reach_length h₀
  simp only [Log.push, Priv.push]
  rw [clearFold_concat P q₀.reg hlen, tfold_concat]
  change P.root q₀.reg (vfold P q₀.reg q₀.events).seen (List.ofFn e.2) =
    mle (List.ofFn e.2) (level p.treeLog (leafTable (S.leaves q₀.reg (q₀.events ++
      [(⟨.coordinateQuotients, e⟩ : Event p Fp Fq2)])) _) (List.ofFn e.2).length)
  rw [vfold_seen, List.length_ofFn]
  subst he
  exact hroot h₀ v hv c.1 c.2

/-- For the replay data built from the tables, the weight of the opened bit is the folded weight
table by definition. -/
theorem weightAtFolds_compiled (S : Source p Fp Fq2 Stmt Hd Pins) (words packing : ℕ)
    (coord : F128 → Fin p.lanes → F128) (basis dual : Fin p.lanes → F128) (rho : F128)
    (root : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → List F128 → F128)
    (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p words))
    (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why (Data p words)) :
    WeightAtFolds (S.compiled words packing coord basis dual rho root) S.tables M R ν Satisfies :=
  fun _ => rfl

/-! ## The induction along a run -/

/-- **`After` holds on every reachable state of the table model**, for every profile. `done` are
the steps done, and `After` is stated for the last of them. Conditional on `RootHolds` and on the
two hypotheses that the witness words are fixed. The proof is an induction on `Reach` with
`after_step`, and `linked_schedule` gives the step before each step. -/
theorem reach_after {header : Stmt → HC → Hd}
    (hroot : RootHolds P C S (tableModel P C S M₀) (replay (Why := Why) P header) ν Satisfies)
    (hwords : WordsFixed C) (htree : TreeWordsFixed C) {r : List Label}
    {q : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins} {t : Sec (sorts Fp Fq2) (kind p) Wit}
    (h : Reach (tableModel P C S M₀) (replay (Why := Why) P header) ν Satisfies (schedule p)
      r q t) :
    ∀ done, done ++ r = schedule p →
      After p S q.reg (bitTable P (C.words q.reg.stmt t.wit t.pads)) (tfold S q.reg q.events)
        (clearFold P q.reg q.events t.pads) (lastOr .slack done) := by
  induction h with
  | start _ _ _ =>
    intro done hd
    obtain rfl : done = [] := List.append_left_eq_self.mp hd
    trivial
  | @step l r q q' t t' c h _ hdone ih =>
    intro done' hd'
    obtain ⟨hq, -⟩ := reach_labels h
    obtain rfl : done' = q.events.map Sigma.fst ++ [l] :=
      List.append_cancel_right (hd'.trans (by rw [List.append_assoc]; exact hq.symm))
    have haft := ih _ hq
    have hfol := (linked_schedule p).follows hq
    have hlen := reach_length h
    obtain ⟨v, e, hv, -, hsent, rfl, rfl⟩ := step_done hdone
    have hclr : Clr S q.reg (bitTable P (C.words q.reg.stmt t.wit t.pads))
        (tfold S q.reg q.events) ⟨l, c.1⟩ ⟨l, e⟩ := by
      cases l with
      | gkrRound e' k =>
        obtain ⟨-, rfl⟩ := hsent
        have hv' : treeRound p (tfold S q.reg q.events)
            (bitTable P (C.words q.reg.stmt t.wit t.pads)) k = v := Option.some.inj hv
        change (fun i : Fin 2 => (v : Fin 2 → F128) i + (c.1 : Fin 2 → F128) i +
          (c.1 : Fin 2 → F128) i) = _
        rw [hv']
        funext i
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      | gkrChildren e' =>
        obtain ⟨-, rfl⟩ := hsent
        have hv' : treeKids p (tfold S q.reg q.events)
            (bitTable P (C.words q.reg.stmt t.wit t.pads)) = v := Option.some.inj hv
        obtain ⟨v₁, v₂⟩ := v
        obtain ⟨⟨⟨a, b⟩, d⟩, x⟩ := c
        change (v₁ + a + a, v₂ + b + b) = _
        rw [hv']
        simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      | gkrKids e' =>
        obtain ⟨-, rfl⟩ := hsent
        obtain rfl : (![(treeKids p (tfold S q.reg q.events)
              (bitTable P (C.words q.reg.stmt t.wit t.pads))).1,
            (treeKids p (tfold S q.reg q.events)
              (bitTable P (C.words q.reg.stmt t.wit t.pads))).2] : Fin 2 → F128) = v :=
          Option.some.inj hv
        change ((treeKids p (tfold S q.reg q.events)
              (bitTable P (C.words q.reg.stmt t.wit t.pads))).1 + (c.1 : Fin 2 → F128) 0 +
            (c.1 : Fin 2 → F128) 0,
          (treeKids p (tfold S q.reg q.events)
              (bitTable P (C.words q.reg.stmt t.wit t.pads))).2 + (c.1 : Fin 2 → F128) 1 +
            (c.1 : Fin 2 → F128) 1) = _
        simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      | gateClaim =>
        obtain ⟨-, rfl⟩ := hsent
        have hv' : (fun _ => S.gateClaim q.reg (tfold S q.reg q.events)
            (bitTable P (C.words q.reg.stmt t.wit t.pads))) = v := Option.some.inj hv
        change (v : Fin 1 → F128) 0 + (c.1 : Fin 1 → F128) 0 + (c.1 : Fin 1 → F128) 0 = _
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, ← hv']
      | gateRound k =>
        obtain ⟨-, rfl⟩ := hsent
        have hv' : S.gateRound q.reg (tfold S q.reg q.events)
            (bitTable P (C.words q.reg.stmt t.wit t.pads)) = v := Option.some.inj hv
        change (fun i : Fin 2 => (v : Fin 2 → F128) i + (c.1 : Fin 2 → F128) i +
          (c.1 : Fin 2 → F128) i) = _
        rw [hv']
        funext i
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      | gateChildren =>
        obtain ⟨-, rfl⟩ := hsent
        have hv' : S.gateKids q.reg (tfold S q.reg q.events)
            (bitTable P (C.words q.reg.stmt t.wit t.pads)) = v := Option.some.inj hv
        obtain ⟨v₁, v₂⟩ := v
        obtain ⟨⟨⟨a, b⟩, d⟩, x⟩ := c
        change (v₁ + a + a, v₂ + b + b) = _
        rw [hv']
        simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      | _ => trivial
    have := after_step P S q.reg hfol (vfold_point P S q.reg q.events) haft
      (fun hl => by subst hl; exact hroot h) e c.1 hclr
      (bits' := bitTable P (C.words q.reg.stmt t.wit (t.pads ++ [⟨l, c.1⟩])))
      (fun hl => by
        rcases hl with hl | hl
        · rw [htree _ _ _ l c.1 hl]
        · rw [hwords _ _ _ l c.1 hl])
    rw [vfold_seen, ← tfold_concat, ← clearFold_concat P q.reg hlen] at this
    rw [lastOr_concat]
    exact this

/-- Before each step of a run of the table model, `After` holds for a step `a` that the step
follows in the schedule. Conditional as `reach_after`. -/
theorem reach_before {header : Stmt → HC → Hd}
    (hroot : RootHolds P C S (tableModel P C S M₀) (replay (Why := Why) P header) ν Satisfies)
    (hwords : WordsFixed C) (htree : TreeWordsFixed C) {l : Label} {r : List Label}
    {q : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins} {t : Sec (sorts Fp Fq2) (kind p) Wit}
    (h : Reach (tableModel P C S M₀) (replay (Why := Why) P header) ν Satisfies (schedule p)
      (l :: r) q t) :
    ∃ a, Follows p a l ∧
      After p S q.reg (bitTable P (C.words q.reg.stmt t.wit t.pads)) (tfold S q.reg q.events)
        (clearFold P q.reg q.events t.pads) a := by
  obtain ⟨hq, -⟩ := reach_labels h
  exact ⟨_, (linked_schedule p).follows hq, reach_after hroot hwords htree h _ hq⟩

/-- **Before the two evaluations the point of the log is no node**, for any prover model: the
step before is the point (`linked_schedule`), and a run goes on past it only when its rule
`Interpolated.pointRule` did not stop. The layers are then checked at one point, so the nodes
are distinct. -/
theorem reach_point {header : Stmt → HC → Hd}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords)}
    {r : List Label} {q : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins}
    {t : Sec (sorts Fp Fq2) (kind p) Wit}
    (h : Reach M (replay (Why := Why) P header) ν Satisfies (schedule p) (.gkrEvals :: r) q t) :
    p.pointTrees = true ∧ ∀ j, treePoint q.events ≠ p.treeNodes j := by
  obtain ⟨hq, -⟩ := reach_labels h
  have hok : Ok p (countOf (q.events.map Sigma.fst)) .gkrEvals := (sched_schedule p).ok hq
  have hlast : lastOr .slack (q.events.map Sigma.fst) = .gkrPoint :=
    (linked_schedule p).follows hq
  obtain ⟨pre, hpre⟩ := eq_concat_of_lastOr hlast (fun hne => by cases hne)
  have hsch : schedule p = pre ++ .gkrPoint :: .gkrEvals :: r := by
    rw [← hq, hpre, List.append_assoc]
    rfl
  obtain ⟨q₀, t₀, v, c, e, h₀, hv, hsent, rfl, rfl⟩ := reach_prev hsch h
  obtain ⟨hnone, rfl⟩ := hsent
  have hnone' : Interpolated.pointRule (Why := Why) p.treeNodes (c.2 0) = none := by
    have h' : (if p.pointTrees then Interpolated.pointRule (Why := Why) p.treeNodes (c.2 0)
        else none) = none := hnone
    simp only [hok.2.2, ↓reduceIte] at h'
    exact h'
  have hρ : treePoint (q₀.push [⟨.gkrPoint, c.2⟩]).events = c.2 0 := by
    simp [treePoint, pointOf, Log.push, List.filterMap_append]
  refine ⟨hok.2.2, fun j => ?_⟩
  rw [hρ]
  exact (Interpolated.pointRule_eq_none_iff (Why := Why) _ _).mp hnone' j

/-! ## The four hypotheses on clear values -/

/-- **The children of each layer multiply to the clear claim, for the table model**
(`GkrProducts`). Conditional on `RootHolds` and on fixed witness words. After the last round of a
layer every coordinate is bound, and `Checks.layerSum_zero` gives the product. For layers
checked at one point the masked children are the same two values, the two evaluations are
`Interpolated.normal` by the definition of the model, and the weight of the last node is not
zero because the point passed its rule (`reach_point`). -/
theorem tables_gkrProducts {header : Stmt → HC → Hd}
    (hroot : RootHolds P C S (tableModel P C S M₀) (replay (Why := Why) P header) ν Satisfies)
    (hwords : WordsFixed C) (htree : TreeWordsFixed C) :
    GkrProducts P (tableModel P C S M₀) (replay (Why := Why) P header) ν Satisfies := by
  refine ⟨fun {e r q t v} h hv => ?_, fun {e r q t v} h hv => ?_, fun {r q t v} h hv => ?_⟩
  · obtain ⟨a, hfol, haft⟩ := reach_before hroot hwords htree h
    obtain rfl : a = .gkrRound e (p.columnsLog + 1 + e) := hfol
    obtain ⟨hlen, -, hc⟩ := haft
    obtain rfl : treeKids p (tfold S q.reg q.events)
        (bitTable P (C.words q.reg.stmt t.wit t.pads)) = v := Option.some.inj hv
    rw [hc,
      show (tfold S q.reg q.events).tree.length - (p.columnsLog + 1 + e + 1) = 0 from by omega,
      layerSum_zero]
    rfl
  · obtain ⟨a, hfol, haft⟩ := reach_before hroot hwords htree h
    obtain rfl : a = .gkrRound e (p.columnsLog + 1 + e) := hfol
    obtain ⟨hlen, -, hc⟩ := haft
    obtain rfl : (![(treeKids p (tfold S q.reg q.events)
          (bitTable P (C.words q.reg.stmt t.wit t.pads))).1,
        (treeKids p (tfold S q.reg q.events)
          (bitTable P (C.words q.reg.stmt t.wit t.pads))).2] : Fin 2 → F128) = v :=
      Option.some.inj hv
    rw [hc,
      show (tfold S q.reg q.events).tree.length - (p.columnsLog + 1 + e + 1) = 0 from by omega,
      layerSum_zero]
    rfl
  · obtain ⟨hpt, hρ⟩ := reach_point h
    obtain rfl : (![Interpolated.normal (Interpolated.low p.treeNodes) (treePoint q.events)
          (fun j : Fin (p.rowsLog + 1) => (kidWord t.pads j).1),
        Interpolated.normal (Interpolated.low p.treeNodes) (treePoint q.events)
          (fun j : Fin (p.rowsLog + 1) => (kidWord t.pads j).2)] : Fin 2 → F128) = v :=
      Option.some.inj hv
    exact ⟨Interpolated.weight_last_ne_zero
      (Interpolated.low_injective (p.treeNodes_injective hpt)) fun j => hρ _, rfl, rfl⟩

/-- **The terminals of the binary gates multiply to the clear claim, for the table model**
(`GateProduct`). Conditional as `tables_gkrProducts`. After the last round the tables have one
entry. -/
theorem tables_gateProduct {header : Stmt → HC → Hd}
    (hroot : RootHolds P C S (tableModel P C S M₀) (replay (Why := Why) P header) ν Satisfies)
    (hwords : WordsFixed C) (htree : TreeWordsFixed C) :
    GateProduct P (tableModel P C S M₀) (replay (Why := Why) P header) ν Satisfies := by
  intro r q t v h hv
  obtain ⟨a, hfol, haft⟩ := reach_before hroot hwords htree h
  obtain rfl : S.gateKids q.reg (tfold S q.reg q.events)
      (bitTable P (C.words q.reg.stmt t.wit t.pads)) = v := Option.some.inj hv
  rcases hfol with ⟨hA, rfl⟩ | ⟨t', hA, rfl⟩
  · obtain ⟨hr, hc, -⟩ := haft
    rw [hc]
    simp only [Source.gateKids, Source.gateClaim, hr, hA, cubeSum, pow_zero,
      Finset.sum_range_one]
    rfl
  · obtain ⟨hr, hc, -⟩ := haft
    rw [hc, hA, Nat.sub_self]
    simp only [Source.gateKids, cubeSum, pow_zero, Finset.sum_range_one]

/-- **The claim after the last layer is the projection of the leaves, for the table model**
(`LeafProjection` with the weights `S.tables`). Conditional on `RootHolds`, on fixed witness
words, on `Agrees`, and on the addresses of the leaves being bits of the table. After the last
join the claim is the value of the leaf table at the point, and `Checks.mle_leaves` writes it as
the form `S.leafForm`. -/
theorem tables_leafProjection {header : Stmt → HC → Hd}
    (hroot : RootHolds P C S (tableModel P C S M₀) (replay (Why := Why) P header) ν Satisfies)
    (hwords : WordsFixed C) (htree : TreeWordsFixed C) (hagree : Agrees P S)
    (hbelow : ∀ ctx evs i, (S.leaves ctx evs i).Below (2 ^ p.logBits)) :
    LeafProjection P S.tables C (tableModel P C S M₀) (replay (Why := Why) P header) ν
      Satisfies := by
  intro l r q t hl h
  obtain ⟨a, hfol, haft⟩ := reach_before hroot hwords htree h
  obtain ⟨hlen, hc⟩ : (tfold S q.reg q.events).tree.length = p.columnsLog + 3 + p.rowsLog ∧
      (clearFold P q.reg q.events t.pads).claim = mle (tfold S q.reg q.events).tree
        (level p.treeLog (leafTable (tfold S q.reg q.events).leaf
          (bitTable P (C.words q.reg.stmt t.wit t.pads)))
        (tfold S q.reg q.events).tree.length) := by
    rcases hl with rfl | rfl
    · obtain rfl : a = .gkrJoin p.rowsLog := hfol
      exact haft
    · obtain rfl : a = .gkrEvals := hfol
      exact haft
  have hN : (tfold S q.reg q.events).tree.length = p.treeLog := hlen
  rw [hc, hN, level_self,
    mle_leaves _ _ (fun i _ => tfold_leaf_below S hbelow q.reg q.events i), hagree.leaf_const]
  exact Form.eval_add_const _ _ _

/-- **The claim of the binary gates is their projection, for the table model** (`GateProjection`
with the weights `S.tables`). Conditional on `RootHolds`, on fixed witness words, on `Agrees`, on
the shape of the circuit and on `GatesHold`. The proof is `Checks.Circuit.projection`. The
constant `gateConst` is the constant of the form `S.gateForm` for the binding weights of the log
before `batchBeta`, which is where `batchStep` adds it. -/
theorem tables_gateProjection {header : Stmt → HC → Hd}
    (hroot : RootHolds P C S (tableModel P C S M₀) (replay (Why := Why) P header) ν Satisfies)
    (hwords : WordsFixed C) (htree : TreeWordsFixed C) (hagree : Agrees P S)
    (hshape : ∀ ctx, (S.circuit ctx).WellFormed p.productLog)
    (hgates : GatesHold P C S (tableModel P C S M₀) (replay (Why := Why) P header) ν Satisfies) :
    GateProjection P S.tables C (tableModel P C S M₀) (replay (Why := Why) P header) ν
      Satisfies := by
  intro r q t h
  obtain ⟨a, hfol, haft⟩ := reach_before hroot hwords htree h
  obtain rfl : a = .bindingSeed := hfol
  obtain ⟨hlen, hc⟩ := haft
  have hproj := Circuit.projection (r := (tfold S q.reg q.events).rounds)
    (by rw [hlen]; exact hshape q.reg) (hgates h)
    (S.gateWeight q.reg (tfold S q.reg q.events).gate) (tfold S q.reg q.events).eta
    (S.bindWeight q.reg q.events)
  rw [hlen] at hproj
  rw [hc, hagree.gate_const]
  exact (congrArg (· + (S.gateForm q.reg q.events).const) hproj).trans
    (Form.eval_add_const (S.gateForm q.reg q.events) _ _)

/-- Each clear opening round of the table model is a round of the clear sumcheck
(`OpeningRounds` with the weights `S.tables`), by the definition of the model. -/
theorem tables_openingRounds (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why
    (Data p P.witnessWords)) :
    OpeningRounds P S.tables C (tableModel P C S M₀) R ν Satisfies :=
  fun _ hv => (Option.some.inj hv).symm

/-! ## The capstone for the table model -/

/-- What the capstone for the table model assumes. `M` is the table model
`tableModel P C S M₀`.

* `basis`, `data`, `masks`, `words`, `tree_words`, `packing`: the basis and the layout of the
  committed vector.
* `agrees`, `weight_at`, `leaves_below`, `circuit_shape`: public data. The constants of the replay
  are those of the two forms, the weight of the opened bit is the folded weight table, the
  addresses of the leaves are bits of the table, and the products of the circuit fit the rounds.
* `root`, `gates`: the relation. See `RootHolds` and `GatesHold`.
* `defined` and the five fields after it: the clear values of rows 1 to 17, which are those of
  `M₀`, are defined and fit their widths. -/
structure TableFacts (P : Compiled p Fp Fq2 Stmt Hd Pins)
    (C : Committed p P.witnessWords Fp Fq2 Stmt Wit) (S : Source p Fp Fq2 Stmt Hd Pins)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords))
    (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why (Data p P.witnessWords))
    (ν : Laws (sorts Fp Fq2) HC) (Satisfies : Stmt → Wit → Prop) : Prop where
  /-- The basis parameters are a trace-dual basis. -/
  basis : DualBasis 128 P.coord P.basis P.dual P.rho
  /-- The layout of the committed vector of `M₀`. -/
  data : DataLayout P C M₀
  /-- The mask words are the draws by position. -/
  masks : MasksLayout C
  /-- The witness words are fixed from the end of the product trees on. -/
  words : WordsFixed C
  /-- The witness words are fixed in the layers of the product trees. -/
  tree_words : TreeWordsFixed C
  /-- The point has at least `packingLog` coordinates. -/
  packing : P.packingLog ≤ p.logBits
  /-- The constants of the replay are those of the two forms. -/
  agrees : Agrees P S
  /-- The weight of the opened bit is the weight table at the point. -/
  weight_at : WeightAtFolds P S.tables (tableModel P C S M₀) R ν Satisfies
  /-- The addresses of the leaves are bits of the table. -/
  leaves_below : ∀ ctx evs i, (S.leaves ctx evs i).Below (2 ^ p.logBits)
  /-- The products of the circuit fit the rounds, and each has a gate. -/
  circuit_shape : ∀ ctx, (S.circuit ctx).WellFormed p.productLog
  /-- The public root is the value of the lane products at the root point. -/
  root : RootHolds P C S (tableModel P C S M₀) R ν Satisfies
  /-- The committed bits satisfy the binary circuit. -/
  gates : GatesHold P C S (tableModel P C S M₀) R ν Satisfies
  /-- The clear values of rows 1 to 17 are defined. -/
  defined : ∀ {l r q t}, Reach (tableModel P C S M₀) R ν Satisfies (schedule p) (l :: r) q t →
    Abstract l → (M₀.clear l q t).isSome
  /-- Each clear column sum fits its width. -/
  columns_fit : ∀ {r q t} {v : Fin p.columns → ℕ},
    Reach (tableModel P C S M₀) R ν Satisfies (schedule p) (.columns :: r) q t →
      M₀.clear .columns q t = some v → ∀ i, v i < 2 ^ p.columnBits
  /-- Each clear column fold fits its width. -/
  folds_fit : ∀ {r q t} {v : Fin p.folds → ℕ},
    Reach (tableModel P C S M₀) R ν Satisfies (schedule p) (.folds :: r) q t →
      M₀.clear .folds q t = some v → ∀ i, v i < 2 ^ p.foldBits
  /-- The quotient of the lifted Pallas equation fits its width. -/
  pallas_quotient_fits : ∀ {r q t} {v : Fin 1 → ℕ},
    Reach (tableModel P C S M₀) R ν Satisfies (schedule p) (.pallasQuotient :: r) q t →
      M₀.clear .pallasQuotient q t = some v → ∀ i, v i < 2 ^ p.quotientBits
  /-- The three quotients of the fingerprints fit their width. -/
  fingerprint_quotients_fit : ∀ {r q t} {v : Fin 3 → ℕ},
    Reach (tableModel P C S M₀) R ν Satisfies (schedule p) (.fingerprintQuotients :: r) q t →
      M₀.clear .fingerprintQuotients q t = some v → ∀ i, v i < 2 ^ p.quotientBits
  /-- The two quotients of the coordinates fit their width. -/
  coordinate_quotients_fit : ∀ {r q t} {v : Fin 2 → ℕ},
    Reach (tableModel P C S M₀) R ν Satisfies (schedule p) (.coordinateQuotients :: r) q t →
      M₀.clear .coordinateQuotients q t = some v → ∀ i, v i < 2 ^ p.quotientBits

/-- **The table model satisfies `StepFacts`**, with the weights `S.tables`, conditional on
`TableFacts`. The four fields on the clear values of the product trees and the binary gates are
`tables_gkrProducts`, `tables_gateProduct`, `tables_leafProjection` and `tables_gateProjection`.
`opening_rounds` and `trace_clear` hold by the definition of the model. -/
theorem TableFacts.stepFacts {header : Stmt → HC → Hd}
    (H : TableFacts P C S M₀ (replay (Why := Why) P header) ν Satisfies) :
    StepFacts P S.tables C (tableModel P C S M₀) (replay (Why := Why) P header) ν Satisfies where
  basis := H.basis
  data := H.data
  trace_clear := fun _ => rfl
  masks := H.masks
  words := H.words
  packing := H.packing
  weight_at := H.weight_at
  gkr_products := tables_gkrProducts H.root H.words H.tree_words
  gate_product := tables_gateProduct H.root H.words H.tree_words
  leaf_projection := tables_leafProjection H.root H.words H.tree_words H.agrees H.leaves_below
  gate_projection :=
    tables_gateProjection H.root H.words H.tree_words H.agrees H.circuit_shape H.gates
  opening_rounds := tables_openingRounds _
  defined := fun {l _ _ _} h => by
    cases l <;> first | rfl | exact H.defined h trivial
  columns_fit := H.columns_fit
  folds_fit := H.folds_fit
  pallas_quotient_fits := H.pallas_quotient_fits
  fingerprint_quotients_fit := H.fingerprint_quotients_fit
  coordinate_quotients_fit := H.coordinate_quotients_fit

end Model

end PQZcash.Hinoki.ZK.Recovery
