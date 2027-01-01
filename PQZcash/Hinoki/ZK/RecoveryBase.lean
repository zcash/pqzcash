module

public import PQZcash.Hinoki.ZK.MaskedLanes
public import PQZcash.Hinoki.ZK.RecoverySource

@[expose] public section

/-!
# The honest integers of rows 11 and 14 to 17, and their widths

In `RecoverySource` the clear values of rows 1 to 17 of `notes/schedule.md` are total functions
into integers below their widths, so that a prover is never stuck by typing. This file replaces
that for the five rows that send integers under XOR pads. The clear integers are functions of the
committed bits and of public terms, they may be undefined, and that they are defined and fit
their widths is proved from stated hypotheses. The source is `zakura-core/common` at `aebabca8`.

## Objects

* `committedBit P wds a` is bit `a` of the witness words `wds` as a Boolean.
* `Rows p words …` describes the witness side: the packed witness words, the public terms of each
  integer of rows 11 and 14 to 17, and the clear values of the other rows as a parameter.
  * Row 11, `columnTerms`: a column sum is a sum of products of a witness limb and a public
    digit (`fp64_bit_sumcheck.rs:138-148`).
  * Row 14, `foldTerms`: a column fold is the sum of the public weights of the rows whose bit
    is set in one column (`integer_folds.rs:127-182`).
  * Rows 15 to 17, `pallas`, `fingerprint`, `coordinate`: each quotient is that of an integer
    congruence `Checks.Cong` in the committed bits (`pcs/bitz/mod.rs:271-314`, `316-375`,
    `408-468`).
* `Rows.clear` gives the clear values. A column sum and a fold are always defined. The quotients
  of a row are defined when each congruence of the row holds, as the Rust prover stops otherwise
  (`pcs/bitz/mod.rs:280-284`). `Rows.model` is the prover model for rows 1 to 17.
* `Rows.Shape` holds the bounds on public data: the total weight of a column and of a fold, and
  for each congruence that the weights are at most the
  modulus and that the terms are fewer than `2 ^ quotientBits`.
* `Rows.Incoming` holds what is assumed of reachable states: the congruences of rows 15 to 17
  hold, and the clear values of the rows that are not modelled are defined.

## Results

* `Rows.Shape.columns_lt`, `folds_lt`, `pallas_lt`, `fingerprint_lt`, `coordinate_lt`: each clear
  integer is below its width, from `Shape`.
* `Rows.defined`: on reachable states the clear values of rows 1 to 17 are defined, conditional
  on `Incoming`.

## What is assumed and what is not modelled

* The width check of the Rust is on the masked integer (`pcs/mod.rs:515-523`). When it fails the
  prover stops, and no value is reduced modulo the width. `Schedule.step` has the same check on the
  clear integer, which is equivalent.
* The congruences of `Incoming` are the claims that the masked Pallas reduction, the bridge and
  the 64-bit sumcheck leave for the committed bits. They are not derived here, and neither are
  the clear values of rows 1 to 10, 12 and 13, which stay the parameter `Rows.other`.
* That the terms of `Shape` have these counts and weights for the Recovery key is the reading of
  `Layout::new` (`pcs/bitz/mod.rs:78-88`). No theorem compares the model with the Rust.
-/

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Oracle PQZcash.Fields Schedule Checks

section Rows

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt Wit HC Hd Pins Why : Type} {p : Profile}

/-- Bit `a` of the witness words `wds`, as a Boolean: the entry of `bitTable` is one. -/
def committedBit (P : Compiled p Fp Fq2 Stmt Hd Pins) (wds : Fin P.witnessWords → F128)
    (a : ℕ) : Bool :=
  decide (bitTable P wds a = 1)

/-- The table of the committed bits is the table of the Booleans `committedBit`, for a trace-dual
basis. -/
theorem bitTable_eq_bitsOf {P : Compiled p Fp Fq2 Stmt Hd Pins}
    (hbasis : DualBasis 128 P.coord P.basis P.dual P.rho) (wds : Fin P.witnessWords → F128) :
    bitTable P wds = bitsOf (committedBit P wds) := by
  funext a
  have h01 : bitTable P wds a = 0 ∨ bitTable P wds a = 1 := by
    unfold bitTable bitCell
    split
    · exact hbasis.coord_bit F128.card _ _
    · exact Or.inl rfl
  rcases h01 with h | h <;> simp [bitsOf, committedBit, h]

/-- The quotients of a family of congruences for the bits `b`, or `none` when one of them does
not hold. -/
def quotients {n : ℕ} (c : Fin n → Cong) (b : ℕ → Bool) : Option (Fin n → ℕ) :=
  if ∀ i, (c i).Holds b then some fun i => (c i).quotient b else none

/-- Defined quotients are those of congruences that hold. -/
theorem quotients_eq_some {n : ℕ} {c : Fin n → Cong} {b : ℕ → Bool} {v : Fin n → ℕ}
    (h : quotients c b = some v) : (∀ i, (c i).Holds b) ∧ ∀ i, v i = (c i).quotient b := by
  unfold quotients at h
  split at h
  · next hc =>
    obtain rfl := Option.some.inj h
    exact ⟨hc, fun _ => rfl⟩
  · cases h

/-- The quotients are defined when every congruence holds. -/
theorem quotients_isSome {n : ℕ} {c : Fin n → Cong} {b : ℕ → Bool} (h : ∀ i, (c i).Holds b) :
    (quotients c b).isSome := by
  simp [quotients, h]

/-- The witness side of a prover whose integers of rows 11 and 14 to 17 are computed from the
committed bits. A field with a log among its arguments reads the records before its row. Nothing
is assumed of the fields here. -/
structure Rows (p : Profile) (words : ℕ) (Fp Fq2 Stmt Wit Hd Pins : Type) [Field Fp]
    [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2] where
  /-- The packed witness words, from the statement, the witness and the draws of rows 1 to
  17. -/
  words : Stmt → Wit → List (PadEv (sorts Fp Fq2) (kind p)) → Fin words → F128
  /-- The terms of each column sum of row 11. -/
  columnTerms : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → Fin p.columns → List (ℕ × ℕ)
  /-- The terms of each column fold of row 14. -/
  foldTerms : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → Fin p.folds → List (ℕ × ℕ)
  /-- The lifted Pallas congruence of row 15. -/
  pallas : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → Cong
  /-- The three congruences of the prime fingerprints of row 16. -/
  fingerprint : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → Fin 3 → Cong
  /-- The two congruences of the coordinates of row 17. -/
  coordinate : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → Fin 2 → Cong
  /-- The clear values of the rows that are not modelled: rows 1 to 10, 12 and 13. -/
  other : (l : Label) → Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins →
    Sec (sorts Fp Fq2) (kind p) Wit → Option ((kind p l).Clear (sorts Fp Fq2))

/-- The rows whose clear values are the parameter `Rows.other`: the unused bits and rows 1 to 10,
12 and 13 of `notes/schedule.md`. -/
def Unmodelled : Label → Prop
  | .slack | .headerWork | .pallasLinear | .pallasRound _ | .terminalFactor _ _
  | .productOperands _ _ | .projection | .batchMix | .batchRound _ | .batchTerminal | .pallasFinal
  | .fp64Round _ | .context
  | .productPair _ _ | .pallasPoint | .pallasEvals
  | .gkrKids _ | .gkrPoint | .gkrEvals | .gkrFinishPoint => True
  | _ => False

namespace Rows

variable {P : Compiled p Fp Fq2 Stmt Hd Pins}

/-- The witness words as a `Base`, for its committed vector and its layout. Its clear values are
not used. -/
def base {words : ℕ} (H : Rows p words Fp Fq2 Stmt Wit Hd Pins) :
    Base p words Fp Fq2 Stmt Wit Hd Pins where
  words := H.words
  clear l _ _ := Kind.Bounded.zero (kind p l)

/-- The committed words: the witness words on the draws of rows 1 to 17, and the mask words by
position. -/
def committed {words : ℕ} (H : Rows p words Fp Fq2 Stmt Wit Hd Pins) :
    Committed p words Fp Fq2 Stmt Wit :=
  H.base.committed

/-- The committed bits after the draws `pads`. -/
def bits (P : Compiled p Fp Fq2 Stmt Hd Pins) (H : Rows p P.witnessWords Fp Fq2 Stmt Wit Hd Pins)
    (x : Stmt) (w : Wit) (pads : List (PadEv (sorts Fp Fq2) (kind p))) : ℕ → Bool :=
  committedBit P (H.words x w (earlyPads pads))

/-- The clear values of rows 1 to 17. A column sum and a column fold are weighted sums of the
committed bits. The quotients of a row are defined when its congruences hold. The other rows are
`Rows.other`. -/
def clear (P : Compiled p Fp Fq2 Stmt Hd Pins)
    (H : Rows p P.witnessWords Fp Fq2 Stmt Wit Hd Pins) :
    (l : Label) → Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins → Sec (sorts Fp Fq2) (kind p) Wit →
      Option ((kind p l).Clear (sorts Fp Fq2))
  | .columns, q, t =>
      some fun i => termSum (H.bits P q.reg.stmt t.wit t.pads) (H.columnTerms q.reg q.events i)
  | .folds, q, t =>
      some fun i => termSum (H.bits P q.reg.stmt t.wit t.pads) (H.foldTerms q.reg q.events i)
  | .pallasQuotient, q, t =>
      quotients (fun _ => H.pallas q.reg q.events) (H.bits P q.reg.stmt t.wit t.pads)
  | .fingerprintQuotients, q, t =>
      quotients (H.fingerprint q.reg q.events) (H.bits P q.reg.stmt t.wit t.pads)
  | .coordinateQuotients, q, t =>
      quotients (H.coordinate q.reg q.events) (H.bits P q.reg.stmt t.wit t.pads)
  | l, q, t => H.other l q t

/-- The prover model for rows 1 to 17: the clear values `Rows.clear`, and the committed vector of
`Base.model`. -/
def model (P : Compiled p Fp Fq2 Stmt Hd Pins)
    (H : Rows p P.witnessWords Fp Fq2 Stmt Wit Hd Pins) :
    ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords) where
  clear := H.clear P
  data := H.base.model.data

/-- The bounds on the public terms. No field mentions a witness or a prover.

* `column_total`, `fold_total`: the weights of a column sum to less than `2 ^ columnBits`, and
  those of a fold to less than `2 ^ foldBits`. `fold_total_of_weights` gives the second from the
  count and the size of the weights.
* For each congruence, the weights are at most the modulus and the terms are fewer than
  `2 ^ quotientBits`. -/
structure Shape {words : ℕ} (H : Rows p words Fp Fq2 Stmt Wit Hd Pins) : Prop where
  /-- The weights of a column sum to less than `2 ^ columnBits`. -/
  column_total : ∀ ctx evs i, totalWeight (H.columnTerms ctx evs i) < 2 ^ p.columnBits
  /-- The weights of a fold sum to less than `2 ^ foldBits`. -/
  fold_total : ∀ ctx evs i, totalWeight (H.foldTerms ctx evs i) < 2 ^ p.foldBits
  /-- The weights of the Pallas congruence are at most its modulus. -/
  pallas_weight : ∀ ctx evs, ∀ t ∈ (H.pallas ctx evs).terms, t.2 ≤ (H.pallas ctx evs).modulus
  /-- The Pallas congruence has fewer than `2 ^ quotientBits` terms. -/
  pallas_count : ∀ ctx evs, (H.pallas ctx evs).terms.length < 2 ^ p.quotientBits
  /-- The weights of a fingerprint congruence are at most its modulus. -/
  fingerprint_weight : ∀ ctx evs i, ∀ t ∈ (H.fingerprint ctx evs i).terms,
    t.2 ≤ (H.fingerprint ctx evs i).modulus
  /-- A fingerprint congruence has fewer than `2 ^ quotientBits` terms. -/
  fingerprint_count : ∀ ctx evs i, (H.fingerprint ctx evs i).terms.length < 2 ^ p.quotientBits
  /-- The weights of a coordinate congruence are at most its modulus. -/
  coordinate_weight : ∀ ctx evs i, ∀ t ∈ (H.coordinate ctx evs i).terms,
    t.2 ≤ (H.coordinate ctx evs i).modulus
  /-- A coordinate congruence has fewer than `2 ^ quotientBits` terms. -/
  coordinate_count : ∀ ctx evs i, (H.coordinate ctx evs i).terms.length < 2 ^ p.quotientBits

namespace Shape

variable {words : ℕ} {H : Rows p words Fp Fq2 Stmt Wit Hd Pins}

/-- **A column sum fits its width**: it is at most the total weight of its terms. -/
theorem columns_lt (S : H.Shape) (b : ℕ → Bool) (ctx : Ctx Stmt Hd Pins)
    (evs : List (Event p Fp Fq2)) (i : Fin p.columns) :
    termSum b (H.columnTerms ctx evs i) < 2 ^ p.columnBits :=
  (termSum_le_total b _).trans_lt (S.column_total ctx evs i)

/-- **A column fold fits its width**: it is at most the total weight of its terms. -/
theorem folds_lt (S : H.Shape) (b : ℕ → Bool) (ctx : Ctx Stmt Hd Pins)
    (evs : List (Event p Fp Fq2)) (i : Fin p.folds) :
    termSum b (H.foldTerms ctx evs i) < 2 ^ p.foldBits :=
  (termSum_le_total b _).trans_lt (S.fold_total ctx evs i)

/-- **The Pallas quotient fits its width**: it is at most the number of terms. -/
theorem pallas_lt (S : H.Shape) (b : ℕ → Bool) (ctx : Ctx Stmt Hd Pins)
    (evs : List (Event p Fp Fq2)) : (H.pallas ctx evs).quotient b < 2 ^ p.quotientBits :=
  (Cong.quotient_le _ b (S.pallas_weight ctx evs)).trans_lt (S.pallas_count ctx evs)

/-- **A fingerprint quotient fits its width**: it is at most the number of terms. -/
theorem fingerprint_lt (S : H.Shape) (b : ℕ → Bool) (ctx : Ctx Stmt Hd Pins)
    (evs : List (Event p Fp Fq2)) (i : Fin 3) :
    (H.fingerprint ctx evs i).quotient b < 2 ^ p.quotientBits :=
  (Cong.quotient_le _ b (S.fingerprint_weight ctx evs i)).trans_lt (S.fingerprint_count ctx evs i)

/-- **A coordinate quotient fits its width**: it is at most the number of terms. -/
theorem coordinate_lt (S : H.Shape) (b : ℕ → Bool) (ctx : Ctx Stmt Hd Pins)
    (evs : List (Event p Fp Fq2)) (i : Fin 2) :
    (H.coordinate ctx evs i).quotient b < 2 ^ p.quotientBits :=
  (Cong.quotient_le _ b (S.coordinate_weight ctx evs i)).trans_lt (S.coordinate_count ctx evs i)

end Shape

/-- **The total weight of a fold from the key**: at most `2 ^ rowsLog` weights below `2 ^ 64`
sum to less than `2 ^ foldBits` when `64 + rowsLog ≤ foldBits`. This is `Shape.fold_total` as the
Rust has it: one weight below `2 ^ 64` for each row (`integer_folds.rs:127-182`), and the width
`64 + log_rows` (`pcs/bitz/mod.rs:112-114`). -/
theorem fold_total_of_weights {terms : List (ℕ × ℕ)} (hcount : terms.length ≤ 2 ^ p.rowsLog)
    (hweight : ∀ t ∈ terms, t.2 < 2 ^ 64) (hbits : 64 + p.rowsLog ≤ p.foldBits) :
    totalWeight terms < 2 ^ p.foldBits :=
  (totalWeight_lt_of_weights hcount hweight).trans_le (Nat.pow_le_pow_right (by norm_num) hbits)

end Rows

end Rows

section Reachable

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Pins Why : Type} {p : Profile}
  {P : Compiled p Fp Fq2 Stmt Hd Pins}

/-- What is assumed of the reachable states of a prover model `M` for the rows `H`. The three
congruences are the claims that rows 1 to 13 leave for the committed bits, and `other` says that
the rows that are not modelled do not fail. None of them is derived in this development. -/
structure Rows.Incoming (P : Compiled p Fp Fq2 Stmt Hd Pins)
    (H : Rows p P.witnessWords Fp Fq2 Stmt Wit Hd Pins)
    (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords))
    (R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why (Data p P.witnessWords))
    (ν : Laws (sorts Fp Fq2) HC) (Satisfies : Stmt → Wit → Prop) : Prop where
  /-- Before row 15 the lifted Pallas congruence holds for the committed bits. -/
  pallas : ∀ {r q t}, Reach M R ν Satisfies (schedule p) (.pallasQuotient :: r) q t →
    (H.pallas q.reg q.events).Holds (H.bits P q.reg.stmt t.wit t.pads)
  /-- Before row 16 the three fingerprint congruences hold. -/
  fingerprint : ∀ {r q t}, Reach M R ν Satisfies (schedule p) (.fingerprintQuotients :: r) q t →
    ∀ i, (H.fingerprint q.reg q.events i).Holds (H.bits P q.reg.stmt t.wit t.pads)
  /-- Before row 17 the two coordinate congruences hold. -/
  coordinate : ∀ {r q t}, Reach M R ν Satisfies (schedule p) (.coordinateQuotients :: r) q t →
    ∀ i, (H.coordinate q.reg q.events i).Holds (H.bits P q.reg.stmt t.wit t.pads)
  /-- The clear values of the rows that are not modelled are defined. -/
  other : ∀ {l r q t}, Reach M R ν Satisfies (schedule p) (l :: r) q t → Unmodelled l →
    (H.other l q t).isSome

/-- **The clear values of rows 1 to 17 are defined on reachable states**, conditional on
`Rows.Incoming`. A column sum and a fold are always defined, and the quotients of a row are
defined because its congruences hold. -/
theorem Rows.defined {H : Rows p P.witnessWords Fp Fq2 Stmt Wit Hd Pins}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd Pins (Data p P.witnessWords)}
    {R : Replay (sorts Fp Fq2) (kind p) Stmt HC Hd Pins Why (Data p P.witnessWords)}
    {ν : Laws (sorts Fp Fq2) HC} {Satisfies : Stmt → Wit → Prop}
    (hin : H.Incoming P M R ν Satisfies) {l : Label} {r : List Label}
    {q : Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins} {t : Sec (sorts Fp Fq2) (kind p) Wit}
    (h : Reach M R ν Satisfies (schedule p) (l :: r) q t) (hl : Abstract l) :
    ((H.model P).clear l q t).isSome := by
  cases l <;> first
    | exact hl.elim
    | rfl
    | exact quotients_isSome fun _ => hin.pallas h
    | exact quotients_isSome (hin.fingerprint h)
    | exact quotients_isSome (hin.coordinate h)
    | exact hin.other h trivial

end Reachable

end PQZcash.Hinoki.ZK.Recovery
