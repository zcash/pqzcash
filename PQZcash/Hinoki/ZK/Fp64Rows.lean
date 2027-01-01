module

public import PQZcash.Hinoki.ZK.Fp64Sum

@[expose] public section

/-!
# Rows 11 to 14 and 17 from the committed bits: the 64-bit sumcheck and its equation

`RecoveryBase` leaves the two coordinate congruences of row 17 of `notes/schedule.md`, the terms
of the column folds of row 14 and the clear rounds of row 12 as free fields of `Rows`, and
`Rows.Incoming` assumes that the coordinate congruences hold before row 17. This file defines the
three from the log as the Rust prover computes them, and proves the congruences on reachable
states. The source is `zakura-core/common` at `aebabca8`.

## Objects

* `Bridge p words q …` is the witness side of a prover: the packed witness words, the terms of
  the column sums of row 11, the Pallas congruence of row 15, the clear values of rows 2 to 5, 8
  and 9, the coordinates `X : Quadratic Fq2 q` of the field of the sumcheck, the number `active`
  of data columns, and the addresses of the pad bits.
* `bfold terms evs` reads the log: the column terms at row 11, the masked column sums and the
  weights `mix` that batch them, the rounds since row 11 with their challenges, and the masked
  folds of row 14 with the point at that row. `pfold pads` reads the draws: the pads of the
  columns, of the rounds and of the folds.
* `weightTable st` is the table of the public weights: the address `a` has the weight
  `∑ k, mix k * (the weight of a in column k)` (`fp64_bit_sumcheck.rs:181-185`, `265-272`).
  `dataTable active R b` is the table of the bits of the first `active` columns, which the
  sumcheck reads from the witness before its pads (`proof/prover.rs:79-97`).
* `Bridge.roundClear` are the clear coefficients of a round: `dotRound` of the two tables bound to
  the challenges so far (`sumcheck.rs:231-254`).
* `Bridge.foldTerms` are the terms of a column fold: the rows of one data column with one coordinate
  of the row weights (`pcs/bitz/integer_folds.rs:127-182`, `proof/mod.rs:262-282`).
* `Bridge.equationTerms`, `Bridge.equationTarget` are the equation of row 17 in the field: the
  pad bits of the folds, of the rounds and of the columns (`fp64_equation`,
  `pcs/bitz/mod.rs:431-468`). `Bridge.coordinate` are its two congruences.
* `Bridge.rows P B` is the `Rows` with these fields and the fingerprints of `FingerprintRows`.
* `Bridge.Public` holds the public facts and `Bridge.Layout` the layout of the witness words.
* `Bridge.Incoming` is what stays assumed of the reachable states, and `PallasMessage` the rows
  whose clear values stay a parameter.

## Results

* `Bridge.reach_inv`: on every reachable state the invariant `Bridge.Inv` holds: the masked
  column sums and the masked folds in the log are the clear integers under the pads drawn, and
  the public claim of the sumcheck is the sum of the bound tables plus `defect` of the pads.
* `Bridge.Inv.equation`: the equation of row 17 holds in the field, from that invariant.
* `Bridge.coordinate_before`: on a reachable state before row 17 both coordinate congruences
  hold. Conditional on `Bridge.Public` and `Bridge.Layout`. No hypothesis is about a reachable
  state. This is the field `coordinate` of `Rows.Incoming`.
* `Bridge.shape`: `Rows.Shape` for the rows of a bridge, from bounds on the column terms and the
  Pallas congruence and from numbers of the key.
* `Bridge.incoming`: `Rows.Incoming` for the rows of a bridge, conditional on `Bridge.Incoming`:
  the Pallas congruence before row 15, and that the masked messages of rows 2 to 5, 8 and 9 are
  defined.

## What is assumed and what is not modelled

* The data columns hold no pad bit: `Bridge.Layout.data` says that the draws leave the bits of
  the first `active` columns. In the Rust this holds when the relation has binary-only bits,
  because the arithmetic bits then end at a multiple of the rows
  (`circuit/relation/separated_binary.rs:290-296`) and the pads start after all witness bits
  (`pcs/bitz/mod.rs:68`). A relation whose pads lie in the data columns is outside this model.
* The equation reads the weights of the first `logBits` rounds of the log. A log of the schedule
  has exactly `logBits` rounds, and the cut keeps the number of terms bounded on every log.
* `Bridge.columnTerms` is a parameter, not the digit table of the Rust
  (`fp64_bit_sumcheck.rs:138-148`). The Pallas congruence and rows 2 to 5, 8 and 9 stay
  parameters.
* That the packed kernels of `bit_sumcheck.rs` send `dotRound` of the bound tables, and that the
  Rust builds this equation, is the reading of the cited lines. No theorem compares the model
  with the Rust.
-/

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Oracle PQZcash.Fields Schedule Checks Finset

/-! ## What the log and the draws hold -/

section States

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2] {p : Profile}

/-- What rows 11 to 14 leave in the log. -/
structure BState (p : Profile) (Fq2 : Type) where
  /-- The terms of the column sums, as they were at row 11. -/
  terms : Fin p.columns → List (ℕ × ℕ)
  /-- The masked column sums of row 11. -/
  masked : Xor.Words fun _ : Fin p.columns => p.columnBits
  /-- The weights that batch the columns. -/
  mix : Fin p.columns → Fq2
  /-- The rounds since row 11: the masked coefficients and the challenge of each. -/
  rounds : List ((Fin 2 → Fq2) × Fq2)
  /-- The masked folds of row 14, and the challenges before that row. -/
  folds : Option ((Xor.Words fun _ : Fin p.folds => p.foldBits) × List Fq2)

/-- The state of an empty log. -/
def BState.init : BState p Fq2 :=
  ⟨fun _ => [], fun _ => 0, fun _ => 0, [], none⟩

namespace BState

/-- The challenges of the rounds, in order. -/
def point (st : BState p Fq2) : List Fq2 :=
  st.rounds.map Prod.snd

/-- The public claim before the rounds: the masked column sums with the weights `mix`
(`combine_columns`, `fp64_bit_sumcheck.rs:292-299`). -/
def start (st : BState p Fq2) : Fq2 :=
  ∑ k, st.mix k * ((st.masked k).toNat : Fq2)

/-- One round of the public claim. -/
def valueStep (v : Fq2) (r : (Fin 2 → Fq2) × Fq2) : Fq2 :=
  evalRound v r.1 r.2

/-- The public claim after the rounds (`fp64_bit_sumcheck.rs:192-195`, `206-208`). -/
def value (st : BState p Fq2) : Fq2 :=
  st.rounds.foldl valueStep st.start

/-- The masked folds of row 14, and zero before that row. -/
def maskedFolds (st : BState p Fq2) : Xor.Words fun _ : Fin p.folds => p.foldBits :=
  match st.folds with
  | some f => f.1
  | none => fun _ => 0

end BState

/-- One record of the log. Row 11 fixes the terms, the masked sums and the weights, and starts the
rounds anew. A round of row 12 adds its coefficients and its challenge. Row 14 fixes the masked
folds. `seen` is the log before the record. -/
def bnext (terms : List (Event p Fp Fq2) → Fin p.columns → List (ℕ × ℕ))
    (seen : List (Event p Fp Fq2)) (st : BState p Fq2) : Event p Fp Fq2 → BState p Fq2
  | ⟨.columns, rec⟩ => { st with terms := terms seen, masked := rec.1, mix := rec.2, rounds := [] }
  | ⟨.fp64Round _, rec⟩ => { st with rounds := st.rounds ++ [(rec.1, rec.2 0)] }
  | ⟨.folds, rec⟩ => { st with folds := some (rec.1, st.point) }
  | _ => st

/-- The records `evs` after the log `seen` with the state `st`. -/
def bfoldFrom (terms : List (Event p Fp Fq2) → Fin p.columns → List (ℕ × ℕ)) :
    List (Event p Fp Fq2) → BState p Fq2 → List (Event p Fp Fq2) → BState p Fq2
  | _, st, [] => st
  | seen, st, ev :: evs => bfoldFrom terms (seen ++ [ev]) (bnext terms seen st ev) evs

/-- What rows 11 to 14 left in the log `evs`. -/
def bfold (terms : List (Event p Fp Fq2) → Fin p.columns → List (ℕ × ℕ))
    (evs : List (Event p Fp Fq2)) : BState p Fq2 :=
  bfoldFrom terms [] BState.init evs

/-- One more record after some records. -/
theorem bfoldFrom_concat (terms : List (Event p Fp Fq2) → Fin p.columns → List (ℕ × ℕ))
    (seen : List (Event p Fp Fq2)) (st : BState p Fq2) (evs : List (Event p Fp Fq2))
    (ev : Event p Fp Fq2) :
    bfoldFrom terms seen st (evs ++ [ev]) =
      bnext terms (seen ++ evs) (bfoldFrom terms seen st evs) ev := by
  induction evs generalizing seen st with
  | nil => simp [bfoldFrom]
  | cons e evs ih =>
    rw [List.cons_append, bfoldFrom, ih, bfoldFrom, List.append_assoc, List.singleton_append]

/-- The state of a log with one more record. -/
theorem bfold_concat (terms : List (Event p Fp Fq2) → Fin p.columns → List (ℕ × ℕ))
    (evs : List (Event p Fp Fq2)) (ev : Event p Fp Fq2) :
    bfold terms (evs ++ [ev]) = bnext terms evs (bfold terms evs) ev := by
  rw [bfold, bfoldFrom_concat, List.nil_append]
  rfl

/-- What rows 11 to 14 draw. -/
structure PState (p : Profile) (Fq2 : Type) where
  /-- The pads of the column sums of row 11. -/
  colPad : Xor.Words fun _ : Fin p.columns => p.columnBits
  /-- The pads of the rounds since row 11. -/
  roundPads : List (Fin 2 → Fq2)
  /-- The pads of the folds of row 14. -/
  foldPad : Xor.Words fun _ : Fin p.folds => p.foldBits

/-- The state of no draws. -/
def PState.init : PState p Fq2 :=
  ⟨fun _ => 0, [], fun _ => 0⟩

/-- One draw. Row 11 fixes the pads of the columns and starts the rounds anew, a round adds its
pads, and row 14 fixes the pads of the folds. -/
def pnext (ps : PState p Fq2) : PadEv (sorts Fp Fq2) (kind p) → PState p Fq2
  | ⟨.columns, u⟩ => { ps with colPad := u, roundPads := [] }
  | ⟨.fp64Round _, u⟩ => { ps with roundPads := ps.roundPads ++ ([u] : List (Fin 2 → Fq2)) }
  | ⟨.folds, u⟩ => { ps with foldPad := u }
  | _ => ps

/-- What rows 11 to 14 drew in `pads`. -/
def pfold (pads : List (PadEv (sorts Fp Fq2) (kind p))) : PState p Fq2 :=
  pads.foldl pnext PState.init

/-- The state of the draws with one more draw. -/
theorem pfold_concat (pads : List (PadEv (sorts Fp Fq2) (kind p)))
    (e : PadEv (sorts Fp Fq2) (kind p)) : pfold (pads ++ [e]) = pnext (pfold pads) e := by
  simp [pfold]

/-- The rounds since row 11 in a list of labels, from `n` rounds before the list. -/
def roundCount (n : ℕ) (ls : List Label) : ℕ :=
  ls.foldl (fun n l => match l with
    | .columns => 0
    | .fp64Round _ => n + 1
    | _ => n) n

/-- The count over two lists of labels. -/
theorem roundCount_append (n : ℕ) (a b : List Label) :
    roundCount n (a ++ b) = roundCount (roundCount n a) b :=
  List.foldl_append ..

/-- The number of rounds in the state of a log is that of its labels. -/
theorem bfold_rounds_length (terms : List (Event p Fp Fq2) → Fin p.columns → List (ℕ × ℕ))
    (evs : List (Event p Fp Fq2)) :
    (bfold terms evs).rounds.length = roundCount 0 (evs.map Sigma.fst) := by
  induction evs using List.reverseRecOn with
  | nil => rfl
  | append_singleton evs ev ih =>
    rw [bfold_concat, List.map_append, roundCount_append, ← ih]
    obtain ⟨l, e⟩ := ev
    cases l <;> simp [bnext, roundCount]

/-- The rounds of row 12 count one each. -/
theorem roundCount_rounds (n N : ℕ) :
    roundCount n ((List.range N).map Label.fp64Round) = n + N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [List.range_succ, List.map_append, roundCount_append, ih]
    rfl

/-- **A log of the steps before row 17 has `logBits` rounds.** The labels are any steps, then the
bridge, then rows 14 to 16. -/
theorem roundCount_before_root (p : Profile) (pre : List Label) :
    roundCount 0 (pre ++ bridgeSteps p ++
      [Label.folds, Label.pallasQuotient, Label.fingerprintQuotients]) = p.logBits := by
  have h := roundCount_rounds 0 p.logBits
  simp only [roundCount, bridgeSteps, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Nat.zero_add] at h ⊢
  exact h

end States

/-! ## The witness side -/

section Bridge

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt Wit HC Hd Pins Why : Type} {p : Profile} {q : ℕ}

/-- The table of the public weights of the sumcheck: the address `a` has the weights of `a` in
the columns, with the weights `mix` (`fp64_bit_sumcheck.rs:181-185`, `265-272`). -/
def weightTable (st : BState p Fq2) (a : ℕ) : Fq2 :=
  ∑ k, st.mix k * (addrWeight (st.terms k) a : Fq2)

/-- The bits `b` of the first `active` columns of `R` rows, and no bit elsewhere. -/
def dataBits (active R : ℕ) (b : ℕ → Bool) (a : ℕ) : Bool :=
  decide (a < active * R) && b a

/-- The table of the bits `b` of the first `active` columns of `R` rows, and zero elsewhere. -/
def dataTable (active R : ℕ) (b : ℕ → Bool) (a : ℕ) : Fq2 :=
  if dataBits active R b a then 1 else 0

/-- The terms of one coordinate of the fold of column `c`: row `r` has the address `c * R + r`
and coordinate `k` of its weight at the row point (`proof/mod.rs:262-282`,
`pcs/bitz/integer_folds.rs:127-182`). -/
def rowTerms (X : Quadratic Fq2 q) (R : ℕ) (row : List Fq2) (c : ℕ) (k : Fin 2) :
    List (ℕ × ℕ) :=
  (List.range R).map fun r => (c * R + r, X.coord (eqW row r) k)

/-- The terms of the two words of one pad of a round at the address `a`, for the weight `w`: the
64 bits of the first coordinate with `w`, and those of the second with `w * u`
(`pcs/bitz/mod.rs:449-453`). -/
def wordTerms (X : Quadratic Fq2 q) (a : ℕ) (w : Fq2) : List (ℕ × Fq2) :=
  signedBits a w (0 : BitVec 64) ++ signedBits (a + 64) (w * X.u) (0 : BitVec 64)

/-- The terms of the pads of the rounds from round `t` on, for the weights `ws`. Pad `k` of round
`t` is at `roundPad (2 * t + k)`. -/
def roundTerms (X : Quadratic Fq2 q) (roundPad : ℕ → ℕ) : ℕ → List (Fq2 × Fq2) → List (ℕ × Fq2)
  | _, [] => []
  | t, w :: ws =>
    wordTerms X (roundPad (2 * t)) w.1 ++ wordTerms X (roundPad (2 * t + 1)) w.2 ++
      roundTerms X roundPad (t + 1) ws

/-- The witness side of a prover whose rows 11, 12, 14, 16 and 17 are computed from the committed
bits and the log. Nothing is assumed of the fields here. -/
structure Bridge (p : Profile) (words q : ℕ) (Fp Fq2 Stmt Wit Hd Pins : Type) [Field Fp]
    [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2] where
  /-- The packed witness words, from the statement, the witness and the draws of rows 1 to
  17. -/
  words : Stmt → Wit → List (PadEv (sorts Fp Fq2) (kind p)) → Fin words → F128
  /-- The terms of each column sum of row 11. -/
  columnTerms : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → Fin p.columns → List (ℕ × ℕ)
  /-- The lifted Pallas congruence of row 15. -/
  pallas : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → Cong
  /-- The clear values of the messages of the Pallas reduction: rows 2 to 5, 8 and 9. -/
  other : (l : Label) → Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins →
    Sec (sorts Fp Fq2) (kind p) Wit → Option ((kind p l).Clear (sorts Fp Fq2))
  /-- The two coordinates of the field of the sumcheck. -/
  X : Quadratic Fq2 q
  /-- The number of data columns. There are two folds for each. -/
  active : ℕ
  /-- The address of the first pad bit of a fold. -/
  foldPad : Fin p.folds → ℕ
  /-- The address of the first pad bit of a column sum. -/
  columnPad : Fin p.columns → ℕ
  /-- The address of the first bit of pad `k` of round `t`, at `2 * t + k`. -/
  roundPad : ℕ → ℕ
  /-- The address of the first pad bit of the Pallas quotient. -/
  quotientPad : ℕ

namespace Bridge

variable {words : ℕ} (B : Bridge p words q Fp Fq2 Stmt Wit Hd Pins)

/-- The weight of fold `i` in the equation of row 17: the value of the weight table at the point,
the weight of its column at the column point, and `u` for the second coordinate
(`proof/mod.rs:271-274`, `pcs/bitz/mod.rs:438-440`). -/
def foldWeight (st : BState p Fq2) (i : ℕ) : Fq2 :=
  tableAt st.point (weightTable st) * eqW (st.point.drop p.rowsLog) (i % B.active) *
    (if i < B.active then 1 else B.X.u)

/-- The coordinate of the row weights that fold `i` reads: the first for the first `active`
folds. -/
def foldCoord (i : ℕ) : Fin 2 :=
  if i < B.active then 0 else 1

/-- The terms of fold `i` at the row point `row`. -/
def foldTermsAt (row : List Fq2) (i : ℕ) : List (ℕ × ℕ) :=
  rowTerms B.X (2 ^ p.rowsLog) (row.take p.rowsLog) (i % B.active) (B.foldCoord i)

/-- The terms of each column fold of row 14, from the challenges of the rounds in the log. -/
def foldTerms (ctx : Ctx Stmt Hd Pins) (evs : List (Event p Fp Fq2)) (i : Fin p.folds) :
    List (ℕ × ℕ) :=
  B.foldTermsAt (bfold (B.columnTerms ctx) evs).point i

/-- The terms of the pad bits of fold `i` in the equation (`pcs/bitz/mod.rs:438-448`). -/
def foldBitTerms (st : BState p Fq2) (i : Fin p.folds) : List (ℕ × Fq2) :=
  signedBits (B.foldPad i) (B.foldWeight st i) (st.maskedFolds i)

/-- The terms of the pad bits of column `k` in the equation: the weight is minus the product of
all challenges times the weight of the column (`fp64_bit_sumcheck.rs:282`,
`pcs/bitz/mod.rs:454-466`). -/
def columnBitTerms (st : BState p Fq2) (k : Fin p.columns) : List (ℕ × Fq2) :=
  signedBits (B.columnPad k) (-((terminalWeights st.point).2 * st.mix k)) (st.masked k)

/-- The terms of the equation of row 17: the pad bits of the folds, of the first `logBits`
rounds, and of the columns (`fp64_equation`, `pcs/bitz/mod.rs:431-468`). -/
def equationTerms (st : BState p Fq2) : List (ℕ × Fq2) :=
  (List.finRange p.folds).flatMap (B.foldBitTerms st) ++
    roundTerms B.X B.roundPad 0 ((terminalWeights st.point).1.take p.logBits) ++
    (List.finRange p.columns).flatMap (B.columnBitTerms st)

/-- The target of the equation of row 17: the public claim after the rounds, minus the masked
folds with their weights (`pcs/bitz/mod.rs:434-442`). -/
def equationTarget (st : BState p Fq2) : Fq2 :=
  st.value - ∑ i : Fin p.folds, B.foldWeight st i * ((st.maskedFolds i).toNat : Fq2)

/-- The two congruences of the coordinates of row 17, from the log. -/
def coordinate (ctx : Ctx Stmt Hd Pins) (evs : List (Event p Fp Fq2)) (k : Fin 2) : Cong :=
  B.X.cong k (B.equationTerms (bfold (B.columnTerms ctx) evs))
    (B.equationTarget (bfold (B.columnTerms ctx) evs))

/-- The three congruences of the prime fingerprints of row 16, from the Pallas congruence. -/
def fingerprint (ctx : Ctx Stmt Hd Pins) (evs : List (Event p Fp Fq2)) (i : Fin 3) : Cong :=
  fingerprintOf (B.pallas ctx evs.dropLast) B.quotientPad evs i

end Bridge

variable (P : Compiled p Fp Fq2 Stmt Hd Pins)
  (B : Bridge p P.witnessWords q Fp Fq2 Stmt Wit Hd Pins)

/-- The bits of the witness words before any draw. The sumcheck reads them
(`proof/prover.rs:79-97`). -/
def Bridge.unpadded (x : Stmt) (w : Wit) : ℕ → Bool :=
  committedBit P (B.words x w [])

/-- The clear coefficients of a round of row 12: `dotRound` of the table of the weights and the
table of the data bits, each bound to the challenges so far (`sumcheck.rs:231-254`). -/
def Bridge.roundClear (qs : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins)
    (s : Sec (sorts Fp Fq2) (kind p) Wit) : Fin 2 → Fq2 :=
  dotRound (p.logBits - (bfold (B.columnTerms qs.reg) qs.events).rounds.length - 1)
    (bindAll (bfold (B.columnTerms qs.reg) qs.events).point
      (weightTable (bfold (B.columnTerms qs.reg) qs.events)))
    (bindAll (bfold (B.columnTerms qs.reg) qs.events).point
      (dataTable B.active (2 ^ p.rowsLog) (B.unpadded P qs.reg.stmt s.wit)))

/-- The clear values of rows 1 to 10, 12 and 13. A round of row 12 is `Bridge.roundClear`. A row
that only draws has no clear value. The messages of the Pallas reduction are `Bridge.other`. -/
def Bridge.otherClear : (l : Label) → Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins →
    Sec (sorts Fp Fq2) (kind p) Wit → Option ((kind p l).Clear (sorts Fp Fq2))
  | .fp64Round _, qs, s => some (B.roundClear P qs s)
  | .slack, _, _ => some ()
  | .headerWork, _, _ => some ()
  | .projection, _, _ => some ()
  | .batchMix, _, _ => some ()
  | .pallasFinal, _, _ => some ()
  | .context, _, _ => some ()
  | l, qs, s => B.other l qs s

/-- The rows of the bridge: the column terms and the Pallas congruence of `B`, and the folds, the
fingerprints, the coordinate congruences and the rounds derived from them. -/
def Bridge.rows : Rows p P.witnessWords Fp Fq2 Stmt Wit Hd Pins where
  words := B.words
  columnTerms := B.columnTerms
  foldTerms := B.foldTerms
  pallas := B.pallas
  fingerprint := B.fingerprint
  coordinate := B.coordinate
  other := B.otherClear P

end Bridge

/-! ## The equation of row 17 from the invariant -/

section Equation

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt Wit Hd Pins : Type} {p : Profile} {q words : ℕ}

/-- The sum of a list over a range is the sum over the range. -/
theorem sum_map_range {K : Type} [AddCommMonoid K] (f : ℕ → K) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]
    simp

omit [DecidableEq Fq2] in
/-- The two words of a pad of a round sum to the weight times the pad, when the bits at the
address are the 64 bits of each coordinate of the pad. -/
theorem fieldSum_wordTerms (X : Quadratic Fq2 q) (hq : q ≤ 2 ^ 64) (b : ℕ → Bool) (a : ℕ)
    (w u : Fq2)
    (hb : ∀ (c : Fin 2) (j : Fin 64),
      b (a + 64 * c + j) = (BitVec.ofNat 64 (X.coord u c)).getLsbD j) :
    fieldSum b (wordTerms X a w) = w * u := by
  have h0 : ∀ j : Fin 64, b (a + j) = (BitVec.ofNat 64 (X.coord u 0)).getLsbD j := fun j => by
    simpa using hb 0 j
  have h1 : ∀ j : Fin 64, b (a + 64 + j) = (BitVec.ofNat 64 (X.coord u 1)).getLsbD j :=
    fun j => by simpa using hb 1 j
  have hlt : ∀ c, X.coord u c % 2 ^ 64 = X.coord u c := fun c =>
    Nat.mod_eq_of_lt ((X.coord_lt u c).trans_le hq)
  rw [wordTerms, fieldSum_append, fieldSum_signedBits_zero b a w _ h0,
    fieldSum_signedBits_zero b (a + 64) (w * X.u) _ h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    hlt, hlt]
  conv_rhs => rw [X.eq_coord u]
  ring

omit [DecidableEq Fq2] in
/-- The terms of the pads of the rounds sum to the pads with their weights, when the bits at the
address of pad `k` of round `t + i` are the bits of the coordinates of `us[i] k`. -/
theorem fieldSum_roundTerms (X : Quadratic Fq2 q) (hq : q ≤ 2 ^ 64) (b : ℕ → Bool)
    (roundPad : ℕ → ℕ) (t : ℕ) (ws : List (Fq2 × Fq2)) (us : List (Fin 2 → Fq2))
    (hlen : ws.length ≤ us.length)
    (hb : ∀ i, i < us.length → ∀ (k c : Fin 2) (j : Fin 64),
      b (roundPad (2 * (t + i) + k) + 64 * c + j) =
        (BitVec.ofNat 64 (X.coord (us.getD i 0 k) c)).getLsbD j) :
    fieldSum b (roundTerms X roundPad t ws) = padSum ws us := by
  induction ws generalizing t us with
  | nil => simp [roundTerms, fieldSum, padSum]
  | cons w ws ih =>
    cases us with
    | nil => simp at hlen
    | cons u us =>
      have h0 := hb 0 (by simp)
      rw [roundTerms, fieldSum_append, fieldSum_append,
        fieldSum_wordTerms X hq b _ w.1 (u 0) (fun c j => by simpa using h0 0 c j),
        fieldSum_wordTerms X hq b _ w.2 (u 1) (fun c j => by simpa using h0 1 c j),
        ih (t + 1) us (by simpa using hlen) fun i hi k c j => by
          have h := hb (i + 1) (by simpa using hi) k c j
          rw [show t + (i + 1) = t + 1 + i by omega] at h
          simpa using h]
      simp [padSum]

omit [DecidableEq Fq2] in
/-- The two coordinates of the fold of a column are the bits of the column with the weights of
the rows. -/
theorem sum_rowTerms (X : Quadratic Fq2 q) (b : ℕ → Bool) (R : ℕ) (row : List Fq2) (c : ℕ) :
    ((termSum b (rowTerms X R row c 0) : ℕ) : Fq2) +
        X.u * ((termSum b (rowTerms X R row c 1) : ℕ) : Fq2) =
      ∑ r ∈ range R, eqW row r * (if b (c * R + r) then 1 else 0) := by
  rw [cast_termSum, cast_termSum, rowTerms, rowTerms, List.map_map, List.map_map, sum_map_range,
    sum_map_range, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  simp only [Function.comp]
  by_cases h : b (c * R + r) = true
  · simp only [h, ↓reduceIte, mul_one]
    exact (X.eq_coord _).symm
  · simp [h]

omit [DecidableEq Fq2] in
/-- The terms of the pads of `n` rounds are `256 * n`. -/
theorem length_roundTerms (X : Quadratic Fq2 q) (roundPad : ℕ → ℕ) (t : ℕ)
    (ws : List (Fq2 × Fq2)) : (roundTerms X roundPad t ws).length = 256 * ws.length := by
  induction ws generalizing t with
  | nil => rfl
  | cons w ws ih =>
    simp only [roundTerms, wordTerms, List.length_append, length_signedBits, ih, List.length_cons]
    omega

/-- A family of `n` lists of length `c` has `n * c` entries. -/
theorem length_flatMap_finRange {α : Type} {n : ℕ} (f : Fin n → List α) (c : ℕ)
    (h : ∀ i, (f i).length = c) : ((List.finRange n).flatMap f).length = n * c := by
  simp [List.length_flatMap, h]

namespace Bridge

variable (B : Bridge p words q Fp Fq2 Stmt Wit Hd Pins)

/-- The public facts about a bridge. No field mentions a witness or a prover.

* `modulus_le`: a coordinate fits 64 bits.
* `folds_eq`: there are two folds for each data column (`pcs/bitz/mod.rs:86`).
* `active_le`, `log_eq`: the data columns are among the `2 ^ columnsLog` columns of `2 ^ rowsLog`
  rows.
* `column_address`: the column sums read the data columns only. -/
structure Public : Prop where
  /-- The modulus of the coordinates is at most `2 ^ 64`. -/
  modulus_le : q ≤ 2 ^ 64
  /-- There are two folds for each data column. -/
  folds_eq : p.folds = 2 * B.active
  /-- The data columns are among the columns of the table. -/
  active_le : B.active ≤ 2 ^ p.columnsLog
  /-- The table has `2 ^ rowsLog` rows and `2 ^ columnsLog` columns. -/
  log_eq : p.logBits = p.rowsLog + p.columnsLog
  /-- The terms of a column sum have their addresses in the data columns. -/
  column_address : ∀ ctx evs k, ∀ t ∈ B.columnTerms ctx evs k, t.1 < B.active * 2 ^ p.rowsLog

/-- The value of the data table at a point: the data columns with the weights of the column
point, and each with the weights of the row point. -/
theorem tableAt_dataTable (hact : B.active ≤ 2 ^ p.columnsLog)
    (hlog : p.logBits = p.rowsLog + p.columnsLog) (pt : List Fq2) (hlen : pt.length = p.logBits)
    (b : ℕ → Bool) :
    tableAt pt (dataTable B.active (2 ^ p.rowsLog) b) =
      ∑ c ∈ range B.active, eqW (pt.drop p.rowsLog) c *
        ∑ r ∈ range (2 ^ p.rowsLog), eqW (pt.take p.rowsLog) r *
          (if b (c * 2 ^ p.rowsLog + r) then 1 else 0) := by
  have h := tableAt_append (pt.take p.rowsLog) (pt.drop p.rowsLog)
    (dataTable B.active (2 ^ p.rowsLog) b)
  have hrow : (pt.take p.rowsLog).length = p.rowsLog := by
    rw [List.length_take, hlen, hlog]
    omega
  have hcol : (pt.drop p.rowsLog).length = p.columnsLog := by
    rw [List.length_drop, hlen, hlog]
    omega
  rw [List.take_append_drop, hrow, hcol] at h
  rw [h, ← sum_subset (range_subset_range.mpr hact)]
  · refine sum_congr rfl fun c hc => ?_
    congr 1
    refine sum_congr rfl fun r hr => ?_
    have hc' := mem_range.mp hc
    have hr' := mem_range.mp hr
    have hlt : c * 2 ^ p.rowsLog + r < B.active * 2 ^ p.rowsLog := by
      have := Nat.mul_le_mul_right (2 ^ p.rowsLog) (Nat.succ_le_of_lt hc')
      rw [Nat.succ_mul] at this
      omega
    simp [dataTable, dataBits, hlt]
  · intro c _ hc
    have hc' : B.active ≤ c := by simpa using hc
    refine mul_eq_zero_of_right _ (sum_eq_zero fun r _ => ?_)
    have hge := Nat.mul_le_mul_right (2 ^ p.rowsLog) hc'
    have hlt : ¬c * 2 ^ p.rowsLog + r < B.active * 2 ^ p.rowsLog := by omega
    simp [dataTable, dataBits, hlt]

/-- **The folds with their weights are the product of the two terminal values.** The sum over
the folds of the weight of a fold times its clear integer is the value of the weight table at the
point times the value of the data table at the point. -/
theorem sum_foldWeight (hfolds : p.folds = 2 * B.active) (hact : B.active ≤ 2 ^ p.columnsLog)
    (hlog : p.logBits = p.rowsLog + p.columnsLog) (st : BState p Fq2)
    (hlen : st.point.length = p.logBits) (b : ℕ → Bool) :
    ∑ i : Fin p.folds, B.foldWeight st i * ((termSum b (B.foldTermsAt st.point i) : ℕ) : Fq2) =
      tableAt st.point (weightTable st) *
        tableAt st.point (dataTable B.active (2 ^ p.rowsLog) b) := by
  rw [B.tableAt_dataTable hact hlog _ hlen,
    Fin.sum_univ_eq_sum_range
      (fun i => B.foldWeight st i * ((termSum b (B.foldTermsAt st.point i) : ℕ) : Fq2)) p.folds,
    hfolds, two_mul, sum_range_add, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  have hc' := mem_range.mp hc
  have h1 : (B.active + c) % B.active = c := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hc']
  have h2 : ¬B.active + c < B.active := by omega
  rw [← sum_rowTerms B.X b]
  simp only [foldWeight, foldTermsAt, foldCoord, hc', h1, h2, ↓reduceIte, Nat.mod_eq_of_lt hc']
  ring

/-- The addresses of the terms of a fold are in the data columns. -/
theorem foldTermsAt_address (K : B.Public) (pt : List Fq2) (i : Fin p.folds) :
    ∀ t ∈ B.foldTermsAt pt i, t.1 < B.active * 2 ^ p.rowsLog := by
  intro t ht
  simp only [foldTermsAt, rowTerms, List.mem_map, List.mem_range] at ht
  obtain ⟨r, hr, rfl⟩ := ht
  have hact : 0 < B.active := by
    have := i.isLt
    have := K.folds_eq
    omega
  have hc := Nat.mod_lt (i : ℕ) hact
  have := Nat.mul_le_mul_right (2 ^ p.rowsLog) (Nat.succ_le_of_lt hc)
  rw [Nat.succ_mul] at this
  change (i : ℕ) % B.active * 2 ^ p.rowsLog + r < _
  omega

/-- What the log and the draws keep along a run, for the bits `b₀` of the witness before its
pads.

* `pads_length`: there is a pad for each round.
* `terms_lt`, `column_lt`, `column`: the terms of the columns read the data columns, each column
  sum fits its width, and the masked sum in the log is the sum under the pad drawn.
* `value`: while there are at most `logBits` rounds, the public claim is the sum of the bound
  tables plus `defect` of the pads.
* `fold`: the masked folds in the log are the folds at their point under the pads drawn. -/
structure Inv (b₀ : ℕ → Bool) (st : BState p Fq2) (ps : PState p Fq2) : Prop where
  /-- There is a pad for each round. -/
  pads_length : ps.roundPads.length = st.rounds.length
  /-- The terms of the columns have their addresses in the data columns. -/
  terms_lt : ∀ k, ∀ t ∈ st.terms k, t.1 < B.active * 2 ^ p.rowsLog
  /-- A column sum fits its width. -/
  column_lt : ∀ k, termSum b₀ (st.terms k) < 2 ^ p.columnBits
  /-- The masked column sum is the sum under its pad. -/
  column : ∀ k, st.masked k =
    BitVec.ofNat p.columnBits (termSum b₀ (st.terms k)) ^^^ ps.colPad k
  /-- The public claim is the sum of the bound tables plus the defect of the pads. -/
  value : st.rounds.length ≤ p.logBits → st.value =
    cubeSum (p.logBits - st.rounds.length) (bindAll st.point (weightTable st))
        (bindAll st.point (dataTable B.active (2 ^ p.rowsLog) b₀)) +
      defect (st.start - cubeSum p.logBits (weightTable st)
        (dataTable B.active (2 ^ p.rowsLog) b₀)) (List.zip st.point ps.roundPads)
  /-- The masked folds are the folds at their point under their pads. -/
  fold : ∀ f pt, st.folds = some (f, pt) → ∀ i : Fin p.folds,
    termSum b₀ (B.foldTermsAt pt i) < 2 ^ p.foldBits ∧
      f i = BitVec.ofNat p.foldBits (termSum b₀ (B.foldTermsAt pt i)) ^^^ ps.foldPad i

/-- Before the first round the public claim is the masked column sums with their weights. -/
theorem value_of_rounds_nil (b₀ : ℕ → Bool) (st : BState p Fq2) (ps : PState p Fq2)
    (h : st.rounds = []) :
    st.value = cubeSum (p.logBits - st.rounds.length) (bindAll st.point (weightTable st))
        (bindAll st.point (dataTable B.active (2 ^ p.rowsLog) b₀)) +
      defect (st.start - cubeSum p.logBits (weightTable st)
        (dataTable B.active (2 ^ p.rowsLog) b₀)) (List.zip st.point ps.roundPads) := by
  simp only [BState.value, BState.point, h, List.foldl_nil, List.map_nil, List.length_nil,
    Nat.sub_zero, bindAll, List.zip_nil_left, defect]
  ring

/-- The invariant holds before the first step. -/
theorem inv_init (b₀ : ℕ → Bool) : B.Inv b₀ BState.init PState.init where
  pads_length := rfl
  terms_lt := fun _ t ht => by simp [BState.init] at ht
  column_lt := fun _ => by simp [BState.init, termSum]
  column := fun _ => by simp [BState.init, PState.init, termSum]
  value := fun _ => B.value_of_rounds_nil b₀ _ _ rfl
  fold := fun f pt h => by simp [BState.init] at h

variable {B} {b₀ : ℕ → Bool} {st : BState p Fq2} {ps : PState p Fq2}

/-- Row 11 keeps the invariant: the masked sums are the sums under the pads drawn. -/
theorem Inv.columns (I : B.Inv b₀ st ps) (terms : Fin p.columns → List (ℕ × ℕ))
    (hterms : ∀ k, ∀ t ∈ terms k, t.1 < B.active * 2 ^ p.rowsLog) (v : Fin p.columns → ℕ)
    (hv : ∀ k, v k = termSum b₀ (terms k)) (hfit : ∀ k, v k < 2 ^ p.columnBits)
    (u : Xor.Words fun _ : Fin p.columns => p.columnBits) (mix : Fin p.columns → Fq2) :
    B.Inv b₀
      { st with
        terms := terms, masked := Xor.maskAll (Xor.encode _ v) u, mix := mix, rounds := [] }
      { ps with colPad := u, roundPads := [] } where
  pads_length := rfl
  terms_lt := hterms
  column_lt := fun k => hv k ▸ hfit k
  column := fun k => by
    rw [← hv k]
    rfl
  value := fun _ => B.value_of_rounds_nil b₀ _ _ rfl
  fold := I.fold

omit [DecidableEq Fq2] in
/-- The public claim after one more round. -/
theorem _root_.PQZcash.Hinoki.ZK.Recovery.BState.value_snoc (st : BState p Fq2)
    (m : Fin 2 → Fq2) (x : Fq2) :
    ({ st with rounds := st.rounds ++ [(m, x)] } : BState p Fq2).value =
      evalRound st.value m x := by
  change List.foldl BState.valueStep st.start (st.rounds ++ [(m, x)]) = _
  rw [List.foldl_append]
  rfl

omit [Field Fq2] [DecidableEq Fq2] in
/-- The challenges after one more round. -/
theorem _root_.PQZcash.Hinoki.ZK.Recovery.BState.point_snoc (st : BState p Fq2)
    (m : Fin 2 → Fq2) (x : Fq2) :
    ({ st with rounds := st.rounds ++ [(m, x)] } : BState p Fq2).point = st.point ++ [x] := by
  change List.map Prod.snd (st.rounds ++ [(m, x)]) = _
  rw [List.map_append]
  rfl

/-- **A round of row 12 keeps the invariant.** The clear coefficients are `dotRound` of the bound
tables, so the clear claim stays the sum of the bound tables (`evalRound_cubeSum`), and the pad of
the round enters the defect (`evalRound_add`). -/
theorem Inv.round (I : B.Inv b₀ st ps) (x : Fq2) (u : Fin 2 → Fq2) :
    B.Inv b₀
      { st with
        rounds := st.rounds ++ [(dotRound (p.logBits - st.rounds.length - 1)
          (bindAll st.point (weightTable st))
          (bindAll st.point (dataTable B.active (2 ^ p.rowsLog) b₀)) + u, x)] }
      { ps with roundPads := ps.roundPads ++ [u] } where
  pads_length := by simp [I.pads_length]
  terms_lt := I.terms_lt
  column_lt := I.column_lt
  column := I.column
  fold := I.fold
  value := fun hle => by
    have hk : st.rounds.length + 1 ≤ p.logBits := by simpa using hle
    have hpt : st.point.length = ps.roundPads.length := by
      rw [BState.point, List.length_map, I.pads_length]
    have hround := evalRound_cubeSum (p.logBits - st.rounds.length - 1) x
      (bindAll st.point (weightTable st))
      (bindAll st.point (dataTable B.active (2 ^ p.rowsLog) b₀))
    rw [show p.logBits - st.rounds.length - 1 + 1 = p.logBits - st.rounds.length by omega]
      at hround
    rw [BState.value_snoc, BState.point_snoc]
    change evalRound st.value _ x =
      cubeSum (p.logBits - (st.rounds ++ [_]).length) (bindAll (st.point ++ [x]) (weightTable st))
          (bindAll (st.point ++ [x]) (dataTable B.active (2 ^ p.rowsLog) b₀)) +
        defect (st.start - cubeSum p.logBits (weightTable st)
          (dataTable B.active (2 ^ p.rowsLog) b₀))
          (List.zip (st.point ++ [x]) (ps.roundPads ++ [u]))
    rw [I.value (by omega), evalRound_add, hround, bindAll_concat, bindAll_concat,
      List.zip_append hpt, List.length_append, List.zip_cons_cons, List.zip_nil_left,
      defect_concat, List.length_singleton, Nat.sub_add_eq]
    rfl

/-- Row 14 keeps the invariant: the masked folds are the folds under the pads drawn. -/
theorem Inv.folds (I : B.Inv b₀ st ps) (v : Fin p.folds → ℕ)
    (hv : ∀ i, v i = termSum b₀ (B.foldTermsAt st.point i)) (hfit : ∀ i, v i < 2 ^ p.foldBits)
    (u : Xor.Words fun _ : Fin p.folds => p.foldBits) :
    B.Inv b₀ { st with folds := some (Xor.maskAll (Xor.encode _ v) u, st.point) }
      { ps with foldPad := u } where
  pads_length := I.pads_length
  terms_lt := I.terms_lt
  column_lt := I.column_lt
  column := I.column
  value := I.value
  fold := fun f pt h i => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨hv i ▸ hfit i, by rw [← hv i]; rfl⟩

/-- **The equation of row 17 holds in the field.** Let the invariant hold for a log with
`logBits` rounds whose folds were sent at the point of the rounds, and let the bits `bits` hold
the pads of the columns, of the rounds and of the folds at their addresses. Then the terms of the
equation sum to its target.

The pads of the folds give the clear folds, which with their weights are the product of the two
terminal values (`sum_foldWeight`). The pads of the rounds and of the columns give the defect of
the public claim (`defect_eq`). -/
theorem Inv.equation (K : B.Public) {bits : ℕ → Bool} (I : B.Inv b₀ st ps)
    (hlen : st.rounds.length = p.logBits)
    {f : Xor.Words fun _ : Fin p.folds => p.foldBits} (hf : st.folds = some (f, st.point))
    (hcol : ∀ (k : Fin p.columns) (j : Fin p.columnBits),
      bits (B.columnPad k + j) = (ps.colPad k).getLsbD j)
    (hround : ∀ t, t < ps.roundPads.length → ∀ (k c : Fin 2) (j : Fin 64),
      bits (B.roundPad (2 * t + k) + 64 * c + j) =
        (BitVec.ofNat 64 (B.X.coord (ps.roundPads.getD t 0 k) c)).getLsbD j)
    (hfold : ∀ (i : Fin p.folds) (j : Fin p.foldBits),
      bits (B.foldPad i + j) = (ps.foldPad i).getLsbD j) :
    fieldSum bits (B.equationTerms st) = B.equationTarget st := by
  have hpt : st.point.length = p.logBits := by rw [BState.point, List.length_map, hlen]
  have hpads : ps.roundPads.length = p.logBits := I.pads_length.trans hlen
  have h1 : ∑ i : Fin p.folds, fieldSum bits (B.foldBitTerms st i) =
      tableAt st.point (weightTable st) *
          tableAt st.point (dataTable B.active (2 ^ p.rowsLog) b₀) -
        ∑ i : Fin p.folds, B.foldWeight st i * ((st.maskedFolds i).toNat : Fq2) := by
    rw [← B.sum_foldWeight K.folds_eq K.active_le K.log_eq st hpt b₀, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨hlt, hm⟩ := I.fold f st.point hf i
    have hm' : st.maskedFolds i =
        BitVec.ofNat p.foldBits (termSum b₀ (B.foldTermsAt st.point i)) ^^^ ps.foldPad i := by
      simp only [BState.maskedFolds, hf]
      exact hm
    rw [foldBitTerms, hm', fieldSum_signedBits_masked bits _ _ hlt _ (hfold i), mul_sub]
  have hcube : cubeSum p.logBits (weightTable st) (dataTable B.active (2 ^ p.rowsLog) b₀) =
      ∑ k, st.mix k * ((termSum b₀ (st.terms k) : ℕ) : Fq2) := by
    have hN : B.active * 2 ^ p.rowsLog ≤ 2 ^ p.logBits := by
      rw [K.log_eq, pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ K.active_le
    simp only [cubeSum, weightTable, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    simp only [mul_assoc]
    rw [← mul_sum]
    congr 1
    refine (sum_addrWeight_bits (st.terms k)
      (fun t ht => (I.terms_lt k t ht).trans_le hN)
      (dataBits B.active (2 ^ p.rowsLog) b₀)).trans ?_
    congr 1
    exact termSum_congr fun t ht => by simp [dataBits, I.terms_lt k t ht]
  have h3 : ∑ k : Fin p.columns, fieldSum bits (B.columnBitTerms st k) =
      (terminalWeights st.point).2 * (st.start - cubeSum p.logBits (weightTable st)
        (dataTable B.active (2 ^ p.rowsLog) b₀)) := by
    rw [hcube, BState.start, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [columnBitTerms, I.column k,
      fieldSum_signedBits_masked bits _ _ (I.column_lt k) _ (hcol k)]
    ring
  have h2 : fieldSum bits (roundTerms B.X B.roundPad 0
      ((terminalWeights st.point).1.take p.logBits)) =
      padSum (terminalWeights st.point).1 ps.roundPads := by
    have hw := terminalWeights_length st.point
    rw [List.take_of_length_le (by omega)]
    exact fieldSum_roundTerms B.X K.modulus_le bits B.roundPad 0 _ _ (by omega)
      fun i hi k c j => by simpa using hround i hi k c j
  have hv := I.value hlen.le
  rw [hlen, Nat.sub_self, defect_eq, List.map_fst_zip (by omega),
    List.map_snd_zip (by omega)] at hv
  simp only [cubeSum, pow_zero, range_one, sum_singleton, bindAll_zero] at hv
  rw [equationTerms, fieldSum_append, fieldSum_append, fieldSum_finRange, fieldSum_finRange, h1,
    h2, h3, equationTarget, hv]
  simp only [cubeSum]
  ring

end Bridge

end Equation

/-! ## The invariant on reachable states, and the congruences before row 17 -/

section Labels

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2] {p : Profile}

/-- The steps before row 17 are fixed: the step `coordinateQuotients` occurs once in the
schedule, after the unused bits, the Pallas reduction, the bridge and rows 14 to 16. -/
theorem labels_before_root {X r : List Label}
    (h : X ++ Label.coordinateQuotients :: r = schedule p) :
    X = Label.slack :: (pallasSteps p ++ bridgeSteps p ++
      [Label.folds, Label.pallasQuotient, Label.fingerprintQuotients]) := by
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
  exact ((List.append_cons_inj_of_notMem hX hZ).mp (htail.symm.trans h.symm)).1.symm

/-- A log whose last three records are those of rows 14 to 16 has the masked folds of row 14,
sent at the point of its rounds. -/
theorem bfold_after_folds (terms : List (Event p Fp Fq2) → Fin p.columns → List (ℕ × ℕ))
    (evs : List (Event p Fp Fq2)) (pre : List Label)
    (h : evs.map Sigma.fst =
      pre ++ [Label.folds, Label.pallasQuotient, Label.fingerprintQuotients]) :
    ∃ f, (bfold terms evs).folds = some (f, (bfold terms evs).point) := by
  obtain ⟨evs₀, tail, rfl, -, htail⟩ := List.map_eq_append_iff.mp h
  obtain ⟨⟨l₁, r₁⟩, tail, rfl, h₁, htail⟩ := List.map_eq_cons_iff.mp htail
  obtain ⟨⟨l₂, r₂⟩, tail, rfl, h₂, htail⟩ := List.map_eq_cons_iff.mp htail
  obtain ⟨⟨l₃, r₃⟩, tail, rfl, h₃, htail⟩ := List.map_eq_cons_iff.mp htail
  obtain rfl := List.map_eq_nil_iff.mp htail
  simp only at h₁ h₂ h₃
  subst h₁ h₂ h₃
  rw [show evs₀ ++ [⟨Label.folds, r₁⟩, ⟨Label.pallasQuotient, r₂⟩,
      ⟨Label.fingerprintQuotients, r₃⟩] = ((evs₀ ++ [⟨Label.folds, r₁⟩]) ++
        [⟨Label.pallasQuotient, r₂⟩]) ++ [⟨Label.fingerprintQuotients, r₃⟩] by simp,
    bfold_concat, bfold_concat, bfold_concat]
  exact ⟨r₁.1, rfl⟩

end Labels

section Reachable

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Pins Why : Type} {p : Profile} {q : ℕ}
  {P : Compiled p Fp Fq2 Stmt Hd Pins} {Src : Source p Fp Fq2 Stmt Hd Pins}
  (B : Bridge p P.witnessWords q Fp Fq2 Stmt Wit Hd Pins)
  {ν : Laws (sorts Fp Fq2) HC} {Satisfies : Stmt → Wit → Prop} {header : Stmt → HC → Hd}

/-- Where the witness words keep the bits that rows 11 to 14 and 17 read. This is a statement
about the prover's packing of its witness (`pcs/bitz/mod.rs:53-89`, `256-266`), and holds no
equation of the relation. The last three fields are asked of draws whose labels begin the
schedule.

* `data`: the draws leave the bits of the data columns, which are those of the witness before
  its pads.
* `column`, `fold`: the pad bits of a column sum and of a fold are at their addresses.
* `round`: each pad of a round is two words of 64 bits at its address, the two coordinates of
  the pad. -/
structure Bridge.Layout (P : Compiled p Fp Fq2 Stmt Hd Pins)
    (B : Bridge p P.witnessWords q Fp Fq2 Stmt Wit Hd Pins) : Prop where
  /-- The draws leave the bits of the data columns. -/
  data : ∀ x w pads a, a < B.active * 2 ^ p.rowsLog →
    (B.rows P).bits P x w pads a = B.unpadded P x w a
  /-- The pad bits of column sum `k` are at `columnPad k + j`. -/
  column : ∀ x w pads, pads.map Sigma.fst <+: schedule p →
    ∀ (k : Fin p.columns) (j : Fin p.columnBits),
      (B.rows P).bits P x w pads (B.columnPad k + j) = ((pfold pads).colPad k).getLsbD j
  /-- Coordinate `c` of pad `k` of round `t` is the word at `roundPad (2 * t + k) + 64 * c`. -/
  round : ∀ x w pads, pads.map Sigma.fst <+: schedule p →
    ∀ t, t < (pfold pads).roundPads.length → ∀ (k c : Fin 2) (j : Fin 64),
      (B.rows P).bits P x w pads (B.roundPad (2 * t + k) + 64 * c + j) =
        (BitVec.ofNat 64 (B.X.coord ((pfold pads).roundPads.getD t 0 k) c)).getLsbD j
  /-- The pad bits of fold `i` are at `foldPad i + j`. -/
  fold : ∀ x w pads, pads.map Sigma.fst <+: schedule p →
    ∀ (i : Fin p.folds) (j : Fin p.foldBits),
      (B.rows P).bits P x w pads (B.foldPad i + j) = ((pfold pads).foldPad i).getLsbD j

variable {B}

/-- **The invariant holds on every reachable state.** For the prover `Rows.model` of the rows of
the bridge: the masked column sums and the masked folds in the log are the clear integers of the
witness before its pads, under the pads drawn, and the public claim of the sumcheck is the sum of
the bound tables plus `defect` of the pads.

Conditional on the public facts `K` and on `L.data`. Row 11 is `Inv.columns`, a round of row 12
is `Inv.round`, row 14 is `Inv.folds`, and no other step changes what the invariant reads. -/
theorem Bridge.reach_inv (K : B.Public) (L : B.Layout P) {r : List Label}
    {qs : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins} {t : Sec (sorts Fp Fq2) (kind p) Wit}
    (h : Reach (tableModel P (B.rows P).committed Src ((B.rows P).model P))
      (replay (Why := Why) P header) ν Satisfies (schedule p) r qs t) :
    B.Inv (B.unpadded P qs.reg.stmt t.wit) (bfold (B.columnTerms qs.reg) qs.events)
      (pfold t.pads) := by
  induction h with
  | start hw hhc pins => exact B.inv_init _
  | @step l r qs qs' t t' c h₀ hc hdone ih =>
    obtain ⟨v, e, hv, hadm, hsent, rfl, rfl⟩ := step_done hdone
    change B.Inv (B.unpadded P qs.reg.stmt t.wit)
      (bfold (B.columnTerms qs.reg) (qs.events ++ [⟨l, e⟩])) (pfold (t.pads ++ [⟨l, c.1⟩]))
    rw [bfold_concat, pfold_concat]
    cases l with
    | columns =>
      have hv' : some (fun i => termSum ((B.rows P).bits P qs.reg.stmt t.wit t.pads)
          (B.columnTerms qs.reg qs.events i)) = some v := hv
      obtain rfl := Option.some.inj hv'
      obtain ⟨-, rfl⟩ := hsent
      exact ih.columns _ (K.column_address _ _) _
        (fun k => termSum_congr fun a ha => L.data _ _ _ _ (K.column_address _ _ k a ha))
        hadm c.1 c.2
    | fp64Round n =>
      have hv' : some (B.roundClear P qs t) = some v := hv
      obtain rfl := Option.some.inj hv'
      obtain ⟨-, rfl⟩ := hsent
      exact ih.round (c.2 0) c.1
    | folds =>
      have hv' : some (fun i => termSum ((B.rows P).bits P qs.reg.stmt t.wit t.pads)
          (B.foldTerms qs.reg qs.events i)) = some v := hv
      obtain rfl := Option.some.inj hv'
      obtain ⟨-, rfl⟩ := hsent
      exact ih.folds _
        (fun i => termSum_congr fun a ha => L.data _ _ _ _ (B.foldTermsAt_address K _ i a ha))
        hadm c.1
    | _ => exact ih

/-- **The two coordinate congruences hold before row 17.** For the prover `Rows.model` of the
rows of the bridge: on every reachable state before row 17, each congruence of the coordinates
holds for the committed bits.

Conditional on the public facts `K` and on the layout `L` of the witness words. No hypothesis is
about a reachable state. The log has `logBits` rounds and the folds of row 14 at their point, so
`Inv.equation` gives the equation in the field, and `Quadratic.cong_holds` its two coordinates.
This is the field `coordinate` of `Rows.Incoming`. -/
theorem Bridge.coordinate_before (K : B.Public) (L : B.Layout P) {r : List Label}
    {qs : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins} {t : Sec (sorts Fp Fq2) (kind p) Wit}
    (h : Reach (tableModel P (B.rows P).committed Src ((B.rows P).model P))
      (replay (Why := Why) P header) ν Satisfies (schedule p) (.coordinateQuotients :: r) qs t)
    (k : Fin 2) :
    ((B.rows P).coordinate qs.reg qs.events k).Holds
      ((B.rows P).bits P qs.reg.stmt t.wit t.pads) := by
  obtain ⟨hq, ht⟩ := reach_labels h
  have hlab := labels_before_root hq
  have hlen : (bfold (B.columnTerms qs.reg) qs.events).rounds.length = p.logBits := by
    rw [bfold_rounds_length, hlab]
    exact roundCount_before_root p (Label.slack :: pallasSteps p)
  obtain ⟨f, hf⟩ := bfold_after_folds (B.columnTerms qs.reg) qs.events
    (Label.slack :: (pallasSteps p ++ bridgeSteps p)) hlab
  have hpre : t.pads.map Sigma.fst <+: schedule p := ⟨_, ht⟩
  exact B.X.cong_holds ((B.reach_inv K L h).equation K hlen hf (L.column _ _ _ hpre)
    (L.round _ _ _ hpre) (L.fold _ _ _ hpre)) k

end Reachable

/-! ## What remains assumed of the rows of a bridge -/

/-- The rows whose clear values stay the parameter `Bridge.other`: the masked messages of the
Pallas reduction, rows 2 to 5, 8 and 9 of `notes/schedule.md`. -/
def PallasMessage : Label → Prop
  | .pallasLinear | .pallasRound _ | .terminalFactor _ _ | .productOperands _ _ | .batchRound _
  | .batchTerminal
  | .productPair _ _ | .pallasPoint | .pallasEvals => True
  | _ => False

section Assumed

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Pins Why : Type} {p : Profile} {q : ℕ}
  {P : Compiled p Fp Fq2 Stmt Hd Pins} {Src : Source p Fp Fq2 Stmt Hd Pins}
  {B : Bridge p P.witnessWords q Fp Fq2 Stmt Wit Hd Pins}
  {ν : Laws (sorts Fp Fq2) HC} {Satisfies : Stmt → Wit → Prop} {header : Stmt → HC → Hd}

omit [Fintype Fp] [Fintype Fq2] in
/-- The equation of row 17 has at most the pad bits of the folds, of `logBits` rounds and of the
columns as terms. -/
theorem Bridge.length_equationTerms_le (st : BState p Fq2) :
    (B.equationTerms st).length ≤
      p.folds * p.foldBits + 256 * p.logBits + p.columns * p.columnBits := by
  rw [Bridge.equationTerms, List.length_append, List.length_append,
    length_flatMap_finRange (B.foldBitTerms st) p.foldBits (fun i => length_signedBits _ _ _),
    length_flatMap_finRange (B.columnBitTerms st) p.columnBits
      (fun k => length_signedBits _ _ _), length_roundTerms]
  have := List.length_take_le p.logBits (terminalWeights st.point).1
  omega

omit [Fintype Fp] [Fintype Fq2] in
/-- **The public bounds of the rows of a bridge.** `Rows.Shape` holds for `Bridge.rows`, from
bounds on what stays a parameter and from numbers of the key.

Conditional on `hcol`: the weights of a column sum fit `columnBits`. On `hpw` and `hpc`: the
weights of the Pallas congruence are at most its modulus, and its terms with the `quotientBits`
pad bits of a fingerprint are fewer than `2 ^ quotientBits`. On `hfold`: a fold of `2 ^ rowsLog`
weights below `2 ^ 64` fits its width. On `hcount`: the terms of the equation of row 17 are fewer
than `2 ^ quotientBits`. The bounds of the folds, of the fingerprints and of the coordinate
congruences are proved from these. -/
theorem Bridge.shape (K : B.Public)
    (hcol : ∀ ctx evs i, totalWeight (B.columnTerms ctx evs i) < 2 ^ p.columnBits)
    (hpw : ∀ ctx evs, ∀ t ∈ (B.pallas ctx evs).terms, t.2 ≤ (B.pallas ctx evs).modulus)
    (hpc : ∀ ctx evs, (B.pallas ctx evs).terms.length + p.quotientBits < 2 ^ p.quotientBits)
    (hfold : 64 + p.rowsLog ≤ p.foldBits)
    (hcount : p.folds * p.foldBits + 256 * p.logBits + p.columns * p.columnBits <
      2 ^ p.quotientBits) : (B.rows P).Shape where
  column_total := hcol
  fold_total := fun ctx evs i => by
    refine Rows.fold_total_of_weights ?_ (fun t ht => ?_) hfold
    · simp [Bridge.rows, Bridge.foldTerms, Bridge.foldTermsAt, rowTerms]
    · simp only [Bridge.rows, Bridge.foldTerms, Bridge.foldTermsAt, rowTerms, List.mem_map,
        List.mem_range] at ht
      obtain ⟨r, -, rfl⟩ := ht
      exact (B.X.coord_lt _ _).trans_le K.modulus_le
  pallas_weight := hpw
  pallas_count := fun ctx evs => (Nat.le_add_right _ _).trans_lt (hpc ctx evs)
  fingerprint_weight := fun ctx evs i =>
    (Rows.fingerprint_shape (H := B.rows P) (s := B.quotientPad) (fun _ _ _ => rfl) hpc
      ctx evs i).1
  fingerprint_count := fun ctx evs i =>
    (Rows.fingerprint_shape (H := B.rows P) (s := B.quotientPad) (fun _ _ _ => rfl) hpc
      ctx evs i).2
  coordinate_weight := fun ctx evs k t ht => (B.X.cong_weight k _ _ t ht).le
  coordinate_count := fun ctx evs k =>
    ((B.X.cong_length k _ _).trans (B.length_equationTerms_le _)).trans_lt hcount

/-- What is still assumed of the reachable states of a prover model `M` for the rows of a
bridge. Neither field is derived in this development.

* `pallas`: before row 15 the lifted Pallas congruence holds for the committed bits. It is the
  claim that rows 1 to 10 leave.
* `other`: the clear values of the masked messages of the Pallas reduction are defined. -/
structure Bridge.Incoming (P : Compiled p Fp Fq2 Stmt Hd Pins)
    (B : Bridge p P.witnessWords q Fp Fq2 Stmt Wit Hd Pins)
    (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords))
    (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why (Data p P.witnessWords))
    (ν : Laws (sorts Fp Fq2) HC) (Satisfies : Stmt → Wit → Prop) : Prop where
  /-- Before row 15 the lifted Pallas congruence holds for the committed bits. -/
  pallas : ∀ {r qs t}, Reach M R ν Satisfies (schedule p) (.pallasQuotient :: r) qs t →
    (B.pallas qs.reg qs.events).Holds ((B.rows P).bits P qs.reg.stmt t.wit t.pads)
  /-- The clear values of rows 2 to 5, 8 and 9 are defined. -/
  other : ∀ {l r qs t}, Reach M R ν Satisfies (schedule p) (l :: r) qs t → PallasMessage l →
    (B.other l qs t).isSome

/-- **`Rows.Incoming` for the rows of a bridge**, from the Pallas congruence alone. The
fingerprint congruences are `Rows.fingerprint_before`, the coordinate congruences are
`Bridge.coordinate_before`, and the rounds of row 12 and the rows that only draw are defined by
`Bridge.otherClear`.

Conditional on the public facts `K` and bounds `S`, on the layouts `L` and `Q` of the witness
words, and on `hin : Bridge.Incoming`: the Pallas congruence before row 15, and that the masked
messages of rows 2 to 5, 8 and 9 are defined. -/
theorem Bridge.incoming (K : B.Public) (S : (B.rows P).Shape) (L : B.Layout P)
    (Q : QuotientLayout P (B.rows P) B.quotientPad)
    (hin : B.Incoming P (tableModel P (B.rows P).committed Src ((B.rows P).model P))
      (replay (Why := Why) P header) ν Satisfies) :
    (B.rows P).Incoming P (tableModel P (B.rows P).committed Src ((B.rows P).model P))
      (replay (Why := Why) P header) ν Satisfies where
  pallas := hin.pallas
  fingerprint := fun h i => Rows.fingerprint_before (fun _ _ _ => rfl) S Q h i
  coordinate := fun h i => B.coordinate_before K L h i
  other := fun {l} _ _ _ h hl => by
    cases l <;> first
      | exact hl.elim
      | rfl
      | exact hin.other h trivial

end Assumed

end PQZcash.Hinoki.ZK.Recovery
