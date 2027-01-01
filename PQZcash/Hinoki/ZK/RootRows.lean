module

public import PQZcash.Hinoki.ZK.RecoveryBase

@[expose] public section

/-!
# The root identity of rows 14 to 17, and the endpoints for the honest integers

`RecoverySource` leaves `RootTable` as a hypothesis for a prover whose public root reads the log:
on every reachable state before the root point, the public root is the table of the lane products
of the leaf table over the committed bits. This file proves it for the leaf table that
`pcs/bitz/mod.rs` builds from the masked integers of rows 14 to 16 of `notes/schedule.md`, for the
prover `Rows.model` of `RecoveryBase`. The source is `zakura-core/common` at `aebabca8`.

## Objects

* `Forest p` places the trees: the element `g`, the lane of each column fold and of each
  congruence, and the address of the first pad bit of each masked integer.
* `Forest.lanes F H ctx evs m` are the lanes at the root point, from the log `evs` before row 17.
  A fold lane reads the masked fold of row 14. A fingerprint lane reads the masked quotient of
  row 16. With `m = some words`, a coordinate lane reads the masked quotient `words i` of row 17.
  With `m = none` the coordinate lanes are the lane without leaves.
* `Forest.leaves` and `Forest.root` are the leaf table and the public root of these lanes: the
  root is the table of `g ^ masked fold` on the fold lanes and one elsewhere
  (`pcs/bitz/mod.rs:587-596`).
* `Forest.Sized` holds the public bounds on the trees, and `Forest.Layout` says where the
  witness words keep the pad bits and that later draws leave the bits of earlier terms.

## Results

* `Forest.reach_lanes`: on a reachable state before row 17, each lane satisfies its integer
  equation for the committed bits after the draw of row 17.
* `Forest.root_after`: the root identity with the coordinate lanes, for the masked quotients
  that row 17 sends, on a reachable state on which the coordinate congruences hold.
* `Forest.rootTable`: `RootTable` for the source with the leaves `Forest.sourceLeaves`. The
  hypotheses are public bounds and `Forest.Layout`. None is about a reachable state: that the
  congruences of row 16 held is read from the fact that row 16 was completed, and that those of
  row 17 hold from its clear quotients being defined.
* `Forest.tableFacts`: `TableFacts` for the prover `tableModel P H.committed Src (H.model P)`.

## The coordinate lanes in the endpoints

The leaves of the two coordinate trees read the masked quotients of row 17
(`pcs/bitz/mod.rs:293-312`, called at `:545`), which are in the same record as the root point
(`:587`). `ClaimTables.tstep` gives `Source.leaves` the log with that record, and
`Forest.sourceLeaves` reads the quotients from it. So in the endpoints the two lanes have their
leaves, and `Forest.rootTable` is `Forest.root_after`.

## What is assumed

* `Rows.Incoming`: the congruences of rows 15 to 17 hold on reachable states, and the rows that
  are not modelled do not fail. The endpoints need it for `TableFacts.defined` only.
* `Forest.Layout` and the two equations `hleaves` and `hroot` say that the Rust prover and
  verifier are this model. They are the reading of the cited lines, and no theorem compares the
  model with the Rust.
-/

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Oracle PQZcash.Fields Schedule Checks

/-! ## The position of the root point -/

section Position

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Pins Why Data : Type} [AddCommGroup Data] [Module F128 Data]
  {p : Profile}
  {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins Data}
  {R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why Data}
  {ν : Laws (sorts Fp Fq2) HC} {Satisfies : Stmt → Wit → Prop}

/-- The three steps before the root point are rows 14 to 16. A reachable state before the step
`coordinateQuotients` has the schedule as the steps done, of which the last three are the folds
and the two rows of quotients, and the steps that remain. The step occurs once in the schedule,
so its position is fixed. -/
theorem schedule_before_root {r : List Label} {q : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins}
    {t : Sec (sorts Fp Fq2) (kind p) Wit}
    (h : Reach M R ν Satisfies (schedule p) (.coordinateQuotients :: r) q t) :
    ∃ pre, schedule p = pre ++ .folds :: .pallasQuotient :: .fingerprintQuotients ::
      .coordinateQuotients :: r := by
  obtain ⟨hq, -⟩ := reach_labels h
  have htail := schedule_eq_tail p
  have hX : Label.coordinateQuotients ∉ Label.slack :: (pallasSteps p ++ bridgeSteps p ++
      [Label.folds, Label.pallasQuotient, Label.fingerprintQuotients]) := by
    intro hmem
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, reduceCtorEq,
      false_or] at hmem
    rcases hmem with hl | hl
    · exact early_pallasSteps p _ hl
    · exact early_bridgeSteps p _ hl
  have hZ : Label.coordinateQuotients ∉ ((List.range (p.rowsLog + 1)).flatMap (layerSteps p) ++
      (treeClose p ++ ((if 0 < p.gateLog then [Label.gateBatch] else []) ++
        (Label.gateClaim :: ((List.range p.productLog).map Label.gateRound ++
          (Label.gateChildren :: Label.gateEta :: Label.gateFinish :: Label.bindingSeed ::
            Label.batchBeta :: ((List.range p.logBits).map Label.openingRound ++
              [Label.trace]))))))) := by
    intro hmem
    cases hpt : p.pointTrees <;>
      simp only [layerSteps, treeClose, hpt, List.mem_append, List.mem_flatMap, List.mem_cons,
        List.mem_map, List.mem_range, List.not_mem_nil, reduceCtorEq, and_false, exists_false,
        or_false, false_or, Bool.false_eq_true, ↓reduceIte] at hmem <;>
      split at hmem <;> simp at hmem
  obtain ⟨-, -, hr⟩ := (List.append_cons_inj_of_notMem hX hZ).mp (htail.symm.trans hq.symm)
  refine ⟨Label.slack :: (pallasSteps p ++ bridgeSteps p), ?_⟩
  rw [htail, hr]
  simp

end Position

/-! ## The trees of the masked integers -/

section Forest

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt Wit HC Hd Pins Why : Type} {p : Profile}

/-- The masked folds of the last record of a log, when it is that of row 14, and zero
otherwise. -/
def foldWords (evs : List (Event p Fp Fq2)) : Xor.Words fun _ : Fin p.folds => p.foldBits :=
  match evs.getLast? with
  | some ⟨.folds, rec⟩ => rec.1
  | _ => fun _ => 0

/-- The masked fingerprint quotients of the last record of a log, when it is that of row 16, and
zero otherwise. -/
def fingerprintWords (evs : List (Event p Fp Fq2)) :
    Xor.Words fun _ : Fin 3 => p.quotientBits :=
  match evs.getLast? with
  | some ⟨.fingerprintQuotients, rec⟩ => rec.1
  | _ => fun _ => 0

/-- The masked folds of a log that ends with the record of row 14. -/
theorem foldWords_concat (evs : List (Event p Fp Fq2))
    (rec : (kind p .folds).Record (sorts Fp Fq2)) :
    foldWords (evs ++ [⟨.folds, rec⟩]) = rec.1 := by
  rw [foldWords, List.getLast?_concat]

/-- The masked fingerprint quotients of a log that ends with the record of row 16. -/
theorem fingerprintWords_concat (evs : List (Event p Fp Fq2))
    (rec : (kind p .fingerprintQuotients).Record (sorts Fp Fq2)) :
    fingerprintWords (evs ++ [⟨.fingerprintQuotients, rec⟩]) = rec.1 := by
  rw [fingerprintWords, List.getLast?_concat]

/-- Where the trees of the masked integers are. `foldAt ℓ`, `fingerprintAt ℓ` and
`coordinateAt ℓ` name the tree at lane `ℓ`, if there is one, and the three addresses are those of
the first pad bit of each masked integer. `g` is the element whose powers are the leaves, a
generator in the Rust (`pcs/bitz/integer_folds.rs:203-240`). -/
structure Forest (p : Profile) where
  /-- The element whose powers are the leaves. -/
  g : F128ˣ
  /-- The fold at a lane. -/
  foldAt : ℕ → Option (Fin p.folds)
  /-- The address of the first pad bit of a fold. -/
  foldPad : Fin p.folds → ℕ
  /-- The fingerprint congruence at a lane. -/
  fingerprintAt : ℕ → Option (Fin 3)
  /-- The address of the first pad bit of a fingerprint quotient. -/
  fingerprintPad : Fin 3 → ℕ
  /-- The coordinate congruence at a lane. -/
  coordinateAt : ℕ → Option (Fin 2)
  /-- The address of the first pad bit of a coordinate quotient. -/
  coordinatePad : Fin 2 → ℕ

namespace Forest

variable {words : ℕ}

/-- The lane of a coordinate congruence for the masked quotients `m`, or the lane without leaves
when there are none. -/
def coordinateLane (F : Forest p) (H : Rows p words Fp Fq2 Stmt Wit Hd Pins)
    (ctx : Ctx Stmt Hd Pins) (evs : List (Event p Fp Fq2)) (ℓ : ℕ) :
    Option (Xor.Words fun _ : Fin 2 => p.quotientBits) → Lane
  | none => Lane.unit
  | some m =>
    match F.coordinateAt ℓ with
    | some i => (H.coordinate ctx evs i).lane (2 ^ p.rowsLog) (F.coordinatePad i) (m i)
    | none => Lane.unit

/-- The lanes at the root point, from the log `evs` before row 17. The terms of a fold are those
of the log before row 14 and its masked value is in the record of row 14. A fingerprint
congruence is that of the log before row 16 and its masked quotient is in the record of row 16.
A coordinate congruence is that of `evs`, and its masked quotient is `m`. -/
def lanes (F : Forest p) (H : Rows p words Fp Fq2 Stmt Wit Hd Pins) (ctx : Ctx Stmt Hd Pins)
    (evs : List (Event p Fp Fq2)) (m : Option (Xor.Words fun _ : Fin 2 => p.quotientBits))
    (ℓ : ℕ) : Lane :=
  match F.foldAt ℓ with
  | some i =>
    foldLane (H.foldTerms ctx evs.dropLast.dropLast.dropLast i) (F.foldPad i)
      (foldWords evs.dropLast.dropLast i)
  | none =>
    match F.fingerprintAt ℓ with
    | some i =>
      (H.fingerprint ctx evs.dropLast i).lane (2 ^ p.rowsLog) (F.fingerprintPad i)
        (fingerprintWords evs i)
    | none => F.coordinateLane H ctx evs ℓ m

/-- The leaf table of the lanes. -/
def leaves (F : Forest p) (H : Rows p words Fp Fq2 Stmt Wit Hd Pins) (ctx : Ctx Stmt Hd Pins)
    (evs : List (Event p Fp Fq2)) (m : Option (Xor.Words fun _ : Fin 2 => p.quotientBits)) :
    ℕ → Factor F128 :=
  laneFactors F.g (p.columnsLog + 2) (F.lanes H ctx evs m)

/-- The public root of the lanes at a point: the multilinear table of `g` to the exponent of
each root. It is `g ^ masked fold` on a fold lane and one on the others
(`pcs/bitz/mod.rs:587-596`). -/
def root (F : Forest p) (H : Rows p words Fp Fq2 Stmt Wit Hd Pins) (ctx : Ctx Stmt Hd Pins)
    (evs : List (Event p Fp Fq2)) (m : Option (Xor.Words fun _ : Fin 2 => p.quotientBits))
    (pt : List F128) : F128 :=
  mle pt fun ℓ => ((F.g ^ (F.lanes H ctx evs m ℓ).root : F128ˣ) : F128)

/-- The exponent of the root of a lane does not read the masked coordinate quotients: the root
of a coordinate lane is one. -/
theorem lanes_root (F : Forest p) (H : Rows p words Fp Fq2 Stmt Wit Hd Pins)
    (ctx : Ctx Stmt Hd Pins) (evs : List (Event p Fp Fq2))
    (m : Option (Xor.Words fun _ : Fin 2 => p.quotientBits)) (ℓ : ℕ) :
    (F.lanes H ctx evs m ℓ).root = (F.lanes H ctx evs none ℓ).root := by
  unfold lanes
  cases F.foldAt ℓ with
  | some i => rfl
  | none =>
    cases F.fingerprintAt ℓ with
    | some i => rfl
    | none =>
      cases m with
      | none => rfl
      | some m =>
        simp only [coordinateLane]
        cases F.coordinateAt ℓ <;> rfl

/-- **The public root does not read the record of row 17.** With the masked coordinate quotients
or without them, the root of the lanes is the same. -/
theorem root_some (F : Forest p) (H : Rows p words Fp Fq2 Stmt Wit Hd Pins)
    (ctx : Ctx Stmt Hd Pins) (evs : List (Event p Fp Fq2))
    (m : Xor.Words fun _ : Fin 2 => p.quotientBits) (pt : List F128) :
    F.root H ctx evs (some m) pt = F.root H ctx evs none pt := by
  simp only [root, F.lanes_root H ctx evs (some m)]

/-- The leaves that a `Source` has for the lanes: for a log that ends with the record of row 17,
the leaves of the log before it with the masked coordinate quotients of the record, as
`ClaimTables.tstep` reads them. For another log the coordinate lanes are without leaves. -/
def sourceLeaves (F : Forest p) (H : Rows p words Fp Fq2 Stmt Wit Hd Pins)
    (ctx : Ctx Stmt Hd Pins) (evs : List (Event p Fp Fq2)) : ℕ → Factor F128 :=
  match evs.getLast? with
  | some ⟨.coordinateQuotients, rec⟩ => F.leaves H ctx evs.dropLast (some rec.1)
  | _ => F.leaves H ctx evs none

/-- The leaves of a log that ends with the record of row 17. -/
theorem sourceLeaves_concat (F : Forest p) (H : Rows p words Fp Fq2 Stmt Wit Hd Pins)
    (ctx : Ctx Stmt Hd Pins) (evs : List (Event p Fp Fq2))
    (rec : (kind p .coordinateQuotients).Record (sorts Fp Fq2)) :
    F.sourceLeaves H ctx (evs ++ [⟨.coordinateQuotients, rec⟩]) =
      F.leaves H ctx evs (some rec.1) := by
  rw [sourceLeaves, List.getLast?_concat, List.dropLast_concat]

/-- The public bounds on the trees. Each block of a lane has at most `2 ^ rowsLog` leaves: the
Rust fixes this in `Layout::new` (`pcs/bitz/mod.rs:78-88`) and stops a prover whose tree is
larger (`:545-547`). Each address is a bit of the table. -/
structure Sized (F : Forest p) (H : Rows p words Fp Fq2 Stmt Wit Hd Pins) : Prop where
  /-- A fold has at most one term for each row. -/
  fold_count : ∀ ctx evs i, (H.foldTerms ctx evs i).length ≤ 2 ^ p.rowsLog
  /-- The pad bits of a fold fit one block. -/
  fold_pads : p.foldBits ≤ 2 ^ p.rowsLog
  /-- The tree of a fingerprint congruence fits two blocks. -/
  fingerprint_leaves : ∀ ctx evs i,
    1 + (H.fingerprint ctx evs i).terms.length + p.quotientBits ≤ 2 * 2 ^ p.rowsLog
  /-- The tree of a coordinate congruence fits two blocks. -/
  coordinate_leaves : ∀ ctx evs i,
    1 + (H.coordinate ctx evs i).terms.length + p.quotientBits ≤ 2 * 2 ^ p.rowsLog
  /-- The addresses of the terms of a fold are bits of the table. -/
  fold_address : ∀ ctx evs i, ∀ t ∈ H.foldTerms ctx evs i, t.1 < 2 ^ p.logBits
  /-- The pad bits of a fold are bits of the table. -/
  fold_pad_address : ∀ i, F.foldPad i + p.foldBits ≤ 2 ^ p.logBits
  /-- The addresses of the terms of a fingerprint congruence are bits of the table. -/
  fingerprint_address : ∀ ctx evs i, ∀ t ∈ (H.fingerprint ctx evs i).terms, t.1 < 2 ^ p.logBits
  /-- The pad bits of a fingerprint quotient are bits of the table. -/
  fingerprint_pad_address : ∀ i, F.fingerprintPad i + p.quotientBits ≤ 2 ^ p.logBits
  /-- The addresses of the terms of a coordinate congruence are bits of the table. -/
  coordinate_address : ∀ ctx evs i, ∀ t ∈ (H.coordinate ctx evs i).terms, t.1 < 2 ^ p.logBits
  /-- The pad bits of a coordinate quotient are bits of the table. -/
  coordinate_pad_address : ∀ i, F.coordinatePad i + p.quotientBits ≤ 2 ^ p.logBits

variable {F : Forest p} {H : Rows p words Fp Fq2 Stmt Wit Hd Pins}

/-- Each block of each lane has at most `2 ^ rowsLog` leaves. -/
theorem lanes_length (Z : F.Sized H) (ctx : Ctx Stmt Hd Pins) (evs : List (Event p Fp Fq2))
    (m : Option (Xor.Words fun _ : Fin 2 => p.quotientBits)) (ℓ : ℕ) :
    (F.lanes H ctx evs m ℓ).head.length ≤ 2 ^ p.rowsLog ∧
      (F.lanes H ctx evs m ℓ).tail.length ≤ 2 ^ p.rowsLog := by
  have hunit : Lane.unit.head.length ≤ 2 ^ p.rowsLog ∧ Lane.unit.tail.length ≤ 2 ^ p.rowsLog :=
    ⟨Nat.zero_le _, Nat.zero_le _⟩
  unfold lanes
  split
  · exact foldLane_length _ _ (Z.fold_count _ _ _) Z.fold_pads
  · split
    · exact Cong.lane_length _ _ _ _ (Z.fingerprint_leaves _ _ _)
    · unfold coordinateLane
      split
      · exact hunit
      · split
        · exact Cong.lane_length _ _ _ _ (Z.coordinate_leaves _ _ _)
        · exact hunit

/-- **The addresses of the leaves are bits of the table**, from `Sized`. This is
`PublicFacts.leaves_below` for a source with these leaves. -/
theorem leaves_below (Z : F.Sized H) (ctx : Ctx Stmt Hd Pins) (evs : List (Event p Fp Fq2))
    (m : Option (Xor.Words fun _ : Fin 2 => p.quotientBits)) (i : ℕ) :
    (F.leaves H ctx evs m i).Below (2 ^ p.logBits) := by
  refine laneFactors_below F.g _ _ (fun ℓ => ?_) i
  have hunit : (∀ l ∈ Lane.unit.head, l.Below (2 ^ p.logBits)) ∧
      ∀ l ∈ Lane.unit.tail, l.Below (2 ^ p.logBits) :=
    ⟨fun _ hl => absurd hl List.not_mem_nil, fun _ hl => absurd hl List.not_mem_nil⟩
  unfold lanes
  split
  · exact foldLane_below _ _ (Z.fold_address _ _ _) (Z.fold_pad_address _)
  · split
    · exact Cong.lane_below _ _ _ _ (Z.fingerprint_address _ _ _) (Z.fingerprint_pad_address _)
    · unfold coordinateLane
      split
      · exact hunit
      · split
        · exact Cong.lane_below _ _ _ _ (Z.coordinate_address _ _ _)
            (Z.coordinate_pad_address _)
        · exact hunit

/-- The leaves of `sourceLeaves` are those of the forest for some log and some quotients. -/
theorem sourceLeaves_eq (F : Forest p) (H : Rows p words Fp Fq2 Stmt Wit Hd Pins)
    (ctx : Ctx Stmt Hd Pins) (evs : List (Event p Fp Fq2)) :
    ∃ evs' m, F.sourceLeaves H ctx evs = F.leaves H ctx evs' m := by
  unfold sourceLeaves
  cases evs.getLast? with
  | none => exact ⟨_, _, rfl⟩
  | some ev =>
    obtain ⟨l, rec⟩ := ev
    cases l <;> exact ⟨_, _, rfl⟩

/-- The addresses of the leaves of `sourceLeaves` are bits of the table, from `Sized`. -/
theorem sourceLeaves_below (Z : F.Sized H) (ctx : Ctx Stmt Hd Pins)
    (evs : List (Event p Fp Fq2)) (i : ℕ) :
    (F.sourceLeaves H ctx evs i).Below (2 ^ p.logBits) := by
  obtain ⟨evs', m, h⟩ := F.sourceLeaves_eq H ctx evs
  rw [h]
  exact F.leaves_below Z ctx evs' m i

/-- Where the witness words keep the pad bits of rows 14, 16 and 17, and that the draws of rows
14 to 17 leave the bits that earlier terms read. `H.bits P x w pads` are the committed bits
after the draws `pads`. This is a statement about the prover's packing of its witness
(`pcs/bitz/mod.rs:508-534`, `293-312`), and holds no equation of the relation. -/
structure Layout (F : Forest p) (P : Compiled p Fp Fq2 Stmt Hd Pins)
    (H : Rows p P.witnessWords Fp Fq2 Stmt Wit Hd Pins) : Prop where
  /-- The pad bits of fold `i` are at `foldPad i + j`. -/
  fold_pad : ∀ x w pads (u₁₄ : (kind p .folds).Pad (sorts Fp Fq2))
    (u₁₅ : (kind p .pallasQuotient).Pad (sorts Fp Fq2))
    (u₁₆ : (kind p .fingerprintQuotients).Pad (sorts Fp Fq2))
    (u₁₇ : (kind p .coordinateQuotients).Pad (sorts Fp Fq2)) (i : Fin p.folds)
    (j : Fin p.foldBits),
    H.bits P x w (pads ++ [⟨.folds, u₁₄⟩] ++ [⟨.pallasQuotient, u₁₅⟩] ++
      [⟨.fingerprintQuotients, u₁₆⟩] ++ [⟨.coordinateQuotients, u₁₇⟩]) (F.foldPad i + j) =
        (u₁₄ i).getLsbD j
  /-- The draws of rows 14 to 17 leave the bits of the terms of a fold. -/
  fold_terms : ∀ ctx evs x w pads (u₁₄ : (kind p .folds).Pad (sorts Fp Fq2))
    (u₁₅ : (kind p .pallasQuotient).Pad (sorts Fp Fq2))
    (u₁₆ : (kind p .fingerprintQuotients).Pad (sorts Fp Fq2))
    (u₁₇ : (kind p .coordinateQuotients).Pad (sorts Fp Fq2)) (i : Fin p.folds),
    ∀ t ∈ H.foldTerms ctx evs i,
      H.bits P x w (pads ++ [⟨.folds, u₁₄⟩] ++ [⟨.pallasQuotient, u₁₅⟩] ++
        [⟨.fingerprintQuotients, u₁₆⟩] ++ [⟨.coordinateQuotients, u₁₇⟩]) t.1 =
          H.bits P x w pads t.1
  /-- The pad bits of fingerprint quotient `i` are at `fingerprintPad i + j`. -/
  fingerprint_pad : ∀ x w pads (u₁₆ : (kind p .fingerprintQuotients).Pad (sorts Fp Fq2))
    (u₁₇ : (kind p .coordinateQuotients).Pad (sorts Fp Fq2)) (i : Fin 3)
    (j : Fin p.quotientBits),
    H.bits P x w (pads ++ [⟨.fingerprintQuotients, u₁₆⟩] ++ [⟨.coordinateQuotients, u₁₇⟩])
      (F.fingerprintPad i + j) = (u₁₆ i).getLsbD j
  /-- The draws of rows 16 and 17 leave the bits of the terms of a fingerprint congruence. -/
  fingerprint_terms : ∀ ctx evs x w pads
    (u₁₆ : (kind p .fingerprintQuotients).Pad (sorts Fp Fq2))
    (u₁₇ : (kind p .coordinateQuotients).Pad (sorts Fp Fq2)) (i : Fin 3),
    ∀ t ∈ (H.fingerprint ctx evs i).terms,
      H.bits P x w (pads ++ [⟨.fingerprintQuotients, u₁₆⟩] ++ [⟨.coordinateQuotients, u₁₇⟩]) t.1 =
        H.bits P x w pads t.1
  /-- The pad bits of coordinate quotient `i` are at `coordinatePad i + j`. -/
  coordinate_pad : ∀ x w pads (u₁₇ : (kind p .coordinateQuotients).Pad (sorts Fp Fq2))
    (i : Fin 2) (j : Fin p.quotientBits),
    H.bits P x w (pads ++ [⟨.coordinateQuotients, u₁₇⟩]) (F.coordinatePad i + j) =
      (u₁₇ i).getLsbD j
  /-- The draw of row 17 leaves the bits of the terms of a coordinate congruence. -/
  coordinate_terms : ∀ ctx evs x w pads (u₁₇ : (kind p .coordinateQuotients).Pad (sorts Fp Fq2))
    (i : Fin 2), ∀ t ∈ (H.coordinate ctx evs i).terms,
      H.bits P x w (pads ++ [⟨.coordinateQuotients, u₁₇⟩]) t.1 = H.bits P x w pads t.1

end Forest

end Forest

/-! ## The root identity on reachable states -/

section Root

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Pins Why : Type} {p : Profile}
  {P : Compiled p Fp Fq2 Stmt Hd Pins} {Src : Source p Fp Fq2 Stmt Hd Pins}
  {H : Rows p P.witnessWords Fp Fq2 Stmt Wit Hd Pins} {F : Forest p}
  {ν : Laws (sorts Fp Fq2) HC} {Satisfies : Stmt → Wit → Prop} {header : Stmt → HC → Hd}

/-- **Each lane satisfies its integer equation before the root point.** On a reachable state
before row 17, for every draw `u` of that row, the exponents of each lane sum to the exponent of
its root, for the committed bits after the draw. Conditional on `S : H.Shape`, `L : F.Layout P H`
and, for a coordinate lane, on its equation (`hcoord`), which is empty for `m = none`.

The proof goes back three steps. Row 14 sent each fold under its pad, so `foldLane_sum_of_fits`
applies. Row 16 was completed, so its congruences held and it sent their quotients, and
`Cong.lane_sum_of_fits` applies. -/
theorem Forest.reach_lanes (S : H.Shape) (L : F.Layout P H) {r : List Label}
    {q : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins} {t : Sec (sorts Fp Fq2) (kind p) Wit}
    (h : Reach (tableModel P H.committed Src (H.model P)) (replay (Why := Why) P header) ν
      Satisfies (schedule p) (.coordinateQuotients :: r) q t)
    (u : (kind p .coordinateQuotients).Pad (sorts Fp Fq2))
    (m : Option (Xor.Words fun _ : Fin 2 => p.quotientBits))
    (hcoord : ∀ m' i, m = some m' →
      exponentSum (H.bits P q.reg.stmt t.wit (t.pads ++ [⟨.coordinateQuotients, u⟩]))
          ((H.coordinate q.reg q.events i).lane (2 ^ p.rowsLog) (F.coordinatePad i) (m' i)).head +
        exponentSum (H.bits P q.reg.stmt t.wit (t.pads ++ [⟨.coordinateQuotients, u⟩]))
          ((H.coordinate q.reg q.events i).lane (2 ^ p.rowsLog) (F.coordinatePad i) (m' i)).tail =
        ((H.coordinate q.reg q.events i).lane (2 ^ p.rowsLog) (F.coordinatePad i) (m' i)).root)
    (ℓ : ℕ) :
    exponentSum (H.bits P q.reg.stmt t.wit (t.pads ++ [⟨.coordinateQuotients, u⟩]))
        (F.lanes H q.reg q.events m ℓ).head +
      exponentSum (H.bits P q.reg.stmt t.wit (t.pads ++ [⟨.coordinateQuotients, u⟩]))
        (F.lanes H q.reg q.events m ℓ).tail = (F.lanes H q.reg q.events m ℓ).root := by
  obtain ⟨pre, hsch⟩ := schedule_before_root h
  -- Row 16, row 15 and row 14, from the last.
  obtain ⟨q₁, t₁, v₁, c₁, e₁, h₁, hv₁, hs₁, rfl, rfl⟩ :=
    reach_prev (pre := pre ++ [.folds, .pallasQuotient]) (l := .fingerprintQuotients)
      (by rw [hsch]; simp) h
  obtain ⟨q₂, t₂, v₂, c₂, e₂, h₂, -, -, rfl, rfl⟩ :=
    reach_prev (pre := pre ++ [.folds]) (l := .pallasQuotient) (by rw [hsch]; simp) h₁
  obtain ⟨q₃, t₃, v₃, c₃, e₃, h₃, hv₃, hs₃, rfl, rfl⟩ := reach_prev (pre := pre) (l := .folds) hsch h₂
  -- The clear values of rows 14 and 16, and what was sent.
  obtain rfl := Option.some.inj (hv₃ : some _ = some v₃)
  obtain ⟨hc₁, hq₁⟩ := quotients_eq_some
    (hv₁ : quotients (H.fingerprint _ _) (H.bits P _ _ _) = some v₁)
  obtain rfl : v₁ = fun i => (H.fingerprint _ _ i).quotient (H.bits P _ _ _) := funext hq₁
  obtain ⟨-, he₁⟩ := hs₁
  obtain ⟨-, he₃⟩ := hs₃
  -- One form for the log and the draws in the hypotheses and in the goal.
  simp only [Log.push, Priv.push] at hc₁ he₁ ⊢
  cases hfa : F.foldAt ℓ with
  | some i =>
    simp only [Forest.lanes, hfa, List.dropLast_concat, foldWords_concat]
    subst he₃
    exact foldLane_sum_of_fits _ (H.bits P q₃.reg.stmt t₃.wit t₃.pads) _ _ (c₃.1 i)
      (S.folds_lt _ _ _ i) (L.fold_terms _ _ _ _ _ c₃.1 c₂.1 c₁.1 u i)
      (L.fold_pad _ _ _ c₃.1 c₂.1 c₁.1 u i)
  | none =>
    cases hfp : F.fingerprintAt ℓ with
    | some i =>
      simp only [Forest.lanes, hfa, hfp, List.dropLast_concat, fingerprintWords_concat]
      have key := Cong.lane_sum_of_fits
        (H.fingerprint q₃.reg (q₃.events ++ [⟨.folds, e₃⟩] ++ [⟨.pallasQuotient, e₂⟩]) i)
        (H.bits P q₃.reg.stmt t₃.wit (t₃.pads ++ [⟨.folds, c₃.1⟩] ++ [⟨.pallasQuotient, c₂.1⟩] ++
          [⟨.fingerprintQuotients, c₁.1⟩] ++ [⟨.coordinateQuotients, u⟩]))
        -- The bits of row 16 come from `hc₁`: spelled out here, they cost a timeout.
        _ (2 ^ p.rowsLog) (F.fingerprintPad i) (c₁.1 i) (hc₁ i) (S.fingerprint_lt _ _ _ i)
        (L.fingerprint_terms _ _ _ _ _ c₁.1 u i) (L.fingerprint_pad _ _ _ c₁.1 u i)
      rw [he₁]
      exact key
    | none =>
      cases m with
      | none => simp [Forest.lanes, hfa, hfp, Forest.coordinateLane, Lane.unit, exponentSum]
      | some m' =>
        cases hco : F.coordinateAt ℓ with
        | some i =>
          simp only [Forest.lanes, hfa, hfp, Forest.coordinateLane, hco]
          exact hcoord m' i rfl
        | none => simp [Forest.lanes, hfa, hfp, Forest.coordinateLane, hco, Lane.unit, exponentSum]

/-- **The root identity of rows 14 to 17, with the coordinate lanes.** On a reachable state
before row 17 on which the two coordinate congruences hold (`hc`), for every draw `u` of that
row: with the masked quotients that the row sends, the public root is the table of the lane
products of the leaf table over the committed bits after the draw.

This is the identity of the Rust (`pcs/bitz/mod.rs:537-596`). Conditional on a trace-dual basis
(`hbasis`), on the public bounds `S` and `Z`, and on the layout of the witness words `L`. -/
theorem Forest.root_after (hbasis : DualBasis 128 P.coord P.basis P.dual P.rho)
    (S : H.Shape) (Z : F.Sized H) (L : F.Layout P H) {r : List Label}
    {q : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins} {t : Sec (sorts Fp Fq2) (kind p) Wit}
    (h : Reach (tableModel P H.committed Src (H.model P)) (replay (Why := Why) P header) ν
      Satisfies (schedule p) (.coordinateQuotients :: r) q t)
    (hc : ∀ i, (H.coordinate q.reg q.events i).Holds (H.bits P q.reg.stmt t.wit t.pads))
    (u : (kind p .coordinateQuotients).Pad (sorts Fp Fq2)) (pt : Fin (p.columnsLog + 2) → F128) :
    F.root H q.reg q.events
        (some (Xor.maskAll (Xor.encode _ fun i =>
          (H.coordinate q.reg q.events i).quotient (H.bits P q.reg.stmt t.wit t.pads)) u))
        (List.ofFn pt) =
      mle (List.ofFn pt)
        (level p.treeLog
          (leafTable
            (F.leaves H q.reg q.events
              (some (Xor.maskAll (Xor.encode _ fun i =>
                (H.coordinate q.reg q.events i).quotient (H.bits P q.reg.stmt t.wit t.pads)) u)))
            (bitTable P (H.committed.words q.reg.stmt t.wit
              (t.pads ++ [⟨.coordinateQuotients, u⟩]))))
          (p.columnsLog + 2)) := by
  have hbits : bitTable P (H.committed.words q.reg.stmt t.wit
      (t.pads ++ [⟨.coordinateQuotients, u⟩])) =
      bitsOf (H.bits P q.reg.stmt t.wit (t.pads ++ [⟨.coordinateQuotients, u⟩])) :=
    bitTable_eq_bitsOf hbasis _
  rw [hbits]
  refine (mle_level_lanes F.g (p.columnsLog + 2) p.rowsLog _ _ (List.ofFn pt)
    (List.length_ofFn ..) (fun ℓ _ => F.lanes_length Z _ _ _ ℓ)
    (fun ℓ _ => F.reach_lanes S L h u _ (fun m' i hm => ?_) ℓ)).symm
  obtain rfl := Option.some.inj hm
  exact Cong.lane_sum_of_fits _ _ (H.bits P q.reg.stmt t.wit t.pads) _ _ (u i) (hc i)
    (S.coordinate_lt _ _ _ i) (L.coordinate_terms _ _ _ _ _ u i) (L.coordinate_pad _ _ _ u i)

/-- **The root identity of rows 14 to 17** (`RootTable`). For the prover `Rows.model`, a source
with the leaves `F.sourceLeaves H` (`hleaves`) and the public root `F.root H … none` (`hroot`):
on every reachable state before the root point, the public root is the table of the lane
products of the leaf table over the committed bits, with the leaves of the two coordinate lanes
for the masked quotients that row 17 sends.

Conditional on a trace-dual basis (`hbasis`), on the public bounds `S` and `Z`, and on the layout
of the witness words `L`. No hypothesis is about a reachable state: that the coordinate
congruences hold is read from the clear quotients of row 17 being defined, which `RootTable`
supplies. It is `Forest.root_after` and `Forest.root_some`. -/
theorem Forest.rootTable (hbasis : DualBasis 128 P.coord P.basis P.dual P.rho)
    (hleaves : ∀ ctx evs, Src.leaves ctx evs = F.sourceLeaves H ctx evs)
    (hroot : ∀ ctx evs pt, P.root ctx evs pt = F.root H ctx evs none pt)
    (S : H.Shape) (Z : F.Sized H) (L : F.Layout P H) :
    RootTable P H.committed Src (tableModel P H.committed Src (H.model P))
      (replay (Why := Why) P header) ν Satisfies := by
  intro r q t h v hv u pt
  obtain ⟨hc, hq⟩ := quotients_eq_some
    (hv : quotients (H.coordinate q.reg q.events) (H.bits P q.reg.stmt t.wit t.pads) = some v)
  obtain rfl : v = fun i =>
      (H.coordinate q.reg q.events i).quotient (H.bits P q.reg.stmt t.wit t.pads) := funext hq
  have hsl := F.sourceLeaves_concat H q.reg q.events
    (Xor.maskAll (Xor.encode _ fun i =>
      (H.coordinate q.reg q.events i).quotient (H.bits P q.reg.stmt t.wit t.pads)) u, pt)
  rw [hroot, hleaves]
  refine Eq.trans ?_ (congrArg (fun lf => mle (List.ofFn pt)
    (level p.treeLog (leafTable lf _) (p.columnsLog + 2))) hsl.symm)
  exact (F.root_some H _ _ _ _).symm.trans (F.root_after hbasis S Z L h hc u pt)

/-! ## The prover is ready, and `TableFacts` -/

/-- **`TableFacts` for the honest integers.** For the prover `Rows.model` and a source with the
leaves and the root of the forest `F`.

Conditional on `K : PublicFacts P Src`, on `hleaves` and `hroot`, on the public bounds `S` and
`Z`, on the layout `L`, on `hgates`: every satisfying pair has `Source.GateRel`, and on
`hin : Rows.Incoming`. The field `root` is `Forest.rootTable`. The five ranges are those of
`Rows.Shape`. `defined` is `Rows.defined`, the one use of `hin`. -/
theorem Forest.tableFacts (K : PublicFacts P Src)
    (hleaves : ∀ ctx evs, Src.leaves ctx evs = F.sourceLeaves H ctx evs)
    (hroot : ∀ ctx evs pt, P.root ctx evs pt = F.root H ctx evs none pt)
    (S : H.Shape) (Z : F.Sized H) (L : F.Layout P H)
    (hgates : ∀ x w, Satisfies x w → Src.GateRel P H.base x w)
    (hin : H.Incoming P (tableModel P H.committed Src (H.model P)) (replay (Why := Why) P header)
      ν Satisfies) :
    TableFacts P H.committed Src (H.model P) (replay (Why := Why) P header) ν Satisfies where
  basis := K.basis
  data := Base.dataLayout P H.base
  masks := H.base.masksLayout
  words := H.base.wordsFixed
  tree_words := H.base.treeWordsFixed
  packing := K.packing
  agrees := K.agrees
  weight_at := fun _ => K.weight_at _ _ _
  leaves_below := K.leaves_below
  circuit_shape := K.circuit_shape
  root := rootHolds_of_rootTable (F.rootTable K.basis hleaves hroot S Z L)
  gates := gatesHold_of_gateRel hgates
  defined := fun h hl => Rows.defined hin h hl
  columns_fit _ hv := by
    obtain rfl := Option.some.inj hv
    exact fun i => S.columns_lt _ _ _ i
  folds_fit _ hv := by
    obtain rfl := Option.some.inj hv
    exact fun i => S.folds_lt _ _ _ i
  pallas_quotient_fits _ hv i := by
    obtain ⟨-, hq⟩ := quotients_eq_some hv
    rw [hq i]
    exact S.pallas_lt _ _ _
  fingerprint_quotients_fit _ hv i := by
    obtain ⟨-, hq⟩ := quotients_eq_some hv
    rw [hq i]
    exact S.fingerprint_lt _ _ _ i
  coordinate_quotients_fit _ hv i := by
    obtain ⟨-, hq⟩ := quotients_eq_some hv
    rw [hq i]
    exact S.coordinate_lt _ _ _ i

end Root

end PQZcash.Hinoki.ZK.Recovery
