module

public import PQZcash.Hinoki.ZK.Fp64Rows
public import PQZcash.Hinoki.ZK.RecoveryBridge
public import PQZcash.Hinoki.ZK.RootRowsMini

@[expose] public section

/-!
# The layout hypotheses of the bridge endpoints, from the addresses of `Layout::new`

A prover with the bridge keeps its pad bits at four kinds of places: `Bridge.Layout`,
`QuotientLayout`, `Forest.Layout` and the bounds `Forest.Sized`. This file proves all four for every
bridge whose committed bits follow `RecoveryBridge.PadAddresses`, the addresses that `Layout::new`
computes (`pcs/bitz/mod.rs:53-140`). The source is `zakura-core/common` at `aebabca8`.

## Objects

* `packWords basis packingLog words β` are the witness words that hold the bits `β`, and
  `committedBit_packWords` reads them back for a trace-dual basis of 128 words.
* `QState` and `qfold` read the pads of the six quotients from the draws of rows 15 to 17, as
  `PState` and `pfold` do for rows 11 to 14.
* `runBits A X data gap ps qs` are the committed bits at the addresses `A`: the bits `data` before
  the first pad, then the pads of the folds, of the column sums, of the rounds, the bits `gap`,
  and the pads of the quotients. An unused bit of a pad slot is a bit of `gap`.
* `PadAddresses.Fits A p active` holds the numbers that the regions need: the three counts of
  `A` are those of the profile, a fold pad fits 128 bits and a column pad and a quotient pad 64,
  the data columns end before the first pad, and the last pad is a bit of the table.
* `Bridge.Packed P B A data gap` says that the committed bits of `B` are `runBits` and that its
  four addresses are those of `A`.
* `PadAddresses.forest` places the trees as `bitz::reduce` does (`pcs/bitz/mod.rs:95-99`,
  `:530-533`, `:562`), and `PadAddresses.bridge` is the bridge whose words pack `runBits`.

## Results

* `Bridge.Packed.bridgeLayout`, `Bridge.Packed.quotientLayout`, `Bridge.Packed.forestLayout`:
  the three layouts, from `Packed` and `Fits`.
* `Bridge.Packed.sized`: `Forest.Sized`, from `Fits` and the counts of the terms.
* `PadAddresses.bridge_packed`: `Packed` for `PadAddresses.bridge`. So for every replay data with
  a trace-dual basis the three layouts hold for some prover.
* `Forest.source`, `Forest.compiled`: public data whose leaves and root are those of the trees of a
  bridge, with `Forest.compiled_publicFacts`. So the root identity holds by definition for these
  data.

## What is assumed and what is not modelled

* `Fits.data_le` is the scope of `Bridge.Layout.data`: the pads start after the data columns.
  The Rust puts the first pad at the witness bits rounded up to a word (`pcs/bitz/mod.rs:68`).
  The data columns are those of the arithmetic bits (`:64-65`), which end at a multiple of the
  rows when there are binary-only bits (`circuit/relation/separated_binary.rs:290-296`).
* The terms of the Pallas congruence are asked to lie before the pads of the quotients, and
  `gap` not to read the draws of rows 15 to 17. In the Rust the terms are pad bits of the column
  sums and of the Pallas pads (`pcs/bitz/mod.rs:316-349`).
* A pad bit holds the draw of its row, and zero before that row. The Rust draws every pad with
  the commitment (`pcs/bitz/mod.rs:147-204`). No theorem compares `runBits` with the Rust.
-/

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Oracle PQZcash.Fields Schedule Checks

/-! ## Witness words that hold given bits -/

section Pack

variable {n : ℕ} {coord : F128 → Fin n → F128} {basis dual : Fin n → F128} {rho : F128}

/-- The word with the bits `c` on the basis words. -/
def packWord (basis : Fin n → F128) (c : Fin n → Bool) : F128 :=
  ∑ k, if c k then basis k else 0

/-- Every word is the word of its coordinates. -/
theorem packWord_coord (D : DualBasis 128 coord basis dual rho) (x : F128) :
    packWord basis (fun k => decide (coord x k = 1)) = x := by
  conv_rhs => rw [← D.expand x]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases D.coord_bit F128.card x k with h | h <;> simp [h]

/-- **A coordinate of a packed word is its bit**, for a trace-dual basis of 128 words. Every
word is a packed word (`packWord_coord`), and there are as many families of 128 bits as words, so
two families with the same word are equal. -/
theorem coord_packWord (D : DualBasis 128 coord basis dual rho) (hn : n = 128)
    (c : Fin n → Bool) (k : Fin n) : coord (packWord basis c) k = if c k then 1 else 0 := by
  have hsurj : Function.Surjective (packWord basis) := fun x => ⟨_, packWord_coord D x⟩
  have hcard : Fintype.card (Fin n → Bool) = Fintype.card F128 := by
    rw [F128.card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hn]
  have hinj := ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard⟩).1
  have hc : (fun k => decide (coord (packWord basis c) k = 1)) = c :=
    hinj (packWord_coord D _)
  have hk := congrFun hc k
  rcases D.coord_bit F128.card (packWord basis c) k with h | h
  · have hck : c k = false := by rw [← hk, h]; simp
    simp [h, hck]
  · have hck : c k = true := by rw [← hk, h]; simp
    simp [h, hck]

/-- The witness words that hold the bits `β`: bit `k` of word `i` is `β (i * 2 ^ packingLog + k)`,
the bit order of `bitTable`. -/
def packWords (basis : Fin n → F128) (packingLog words : ℕ) (β : ℕ → Bool) (i : Fin words) :
    F128 :=
  packWord basis fun k => β (i * 2 ^ packingLog + k)

end Pack

section Committed

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt Hd Pins : Type} {p : Profile}

/-- **The committed bits of packed words are the bits packed**, for a trace-dual basis of 128
lanes, a packing of at most the lanes, and bits that are zero after the last witness word. -/
theorem committedBit_packWords (P : Compiled p Fp Fq2 Stmt Hd Pins)
    (D : DualBasis 128 P.coord P.basis P.dual P.rho) (hl : p.lanes = 128)
    (hpk : 2 ^ P.packingLog ≤ p.lanes) (β : ℕ → Bool)
    (hβ : ∀ a, P.witnessWords * 2 ^ P.packingLog ≤ a → β a = false) (a : ℕ) :
    committedBit P (packWords P.basis P.packingLog P.witnessWords β) a = β a := by
  unfold committedBit bitTable bitCell
  have hk : a % 2 ^ P.packingLog < p.lanes := (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le hpk
  by_cases hj : a / 2 ^ P.packingLog < P.witnessWords
  · rw [dite_eq_left ⟨hj, hk⟩, packWords, coord_packWord D hl]
    simp only [Nat.div_add_mod']
    cases β a <;> simp
  · rw [dite_eq_right fun h => hj h.1,
      hβ a ((Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp (Nat.le_of_not_lt hj))]
    simp

end Committed

/-! ## The draws of rows 11 to 17 among the draws -/

section Draws

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2] {p : Profile}

/-- What rows 15 to 17 draw: the pads of the six quotients. -/
structure QState (p : Profile) where
  /-- The pad of the Pallas quotient of row 15. -/
  pallas : BitVec p.quotientBits
  /-- The pads of the fingerprint quotients of row 16. -/
  fingerprint : Xor.Words fun _ : Fin 3 => p.quotientBits
  /-- The pads of the coordinate quotients of row 17. -/
  coordinate : Xor.Words fun _ : Fin 2 => p.quotientBits

/-- The state of no draws. -/
def QState.init : QState p :=
  ⟨0, fun _ => 0, fun _ => 0⟩

/-- One draw. Each of rows 15 to 17 fixes its pads. -/
def qnext (qs : QState p) : PadEv (sorts Fp Fq2) (kind p) → QState p
  | ⟨.pallasQuotient, u⟩ => { qs with pallas := u (0 : Fin 1) }
  | ⟨.fingerprintQuotients, u⟩ => { qs with fingerprint := u }
  | ⟨.coordinateQuotients, u⟩ => { qs with coordinate := u }
  | _ => qs

/-- What rows 15 to 17 drew in `pads`. -/
def qfold (pads : List (PadEv (sorts Fp Fq2) (kind p))) : QState p :=
  pads.foldl qnext QState.init

/-- The state of the draws with one more draw. -/
theorem qfold_concat (pads : List (PadEv (sorts Fp Fq2) (kind p)))
    (e : PadEv (sorts Fp Fq2) (kind p)) : qfold (pads ++ [e]) = qnext (qfold pads) e := by
  simp [qfold]

/-- A draw after row 17 is not one of rows 11 to 14. -/
theorem pnext_late (ps : PState p Fq2) (e : PadEv (sorts Fp Fq2) (kind p))
    (h : beforeTrees e.1 = false) : pnext ps e = ps := by
  obtain ⟨l, u⟩ := e
  cases l <;> first | rfl | cases h

/-- A draw after row 17 is not one of rows 15 to 17. -/
theorem qnext_late (qs : QState p) (e : PadEv (sorts Fp Fq2) (kind p))
    (h : beforeTrees e.1 = false) : qnext qs e = qs := by
  obtain ⟨l, u⟩ := e
  cases l <;> first | rfl | cases h

/-- The draws of rows 1 to 17 hold every draw of rows 11 to 14. -/
theorem pfold_earlyPads (pads : List (PadEv (sorts Fp Fq2) (kind p))) :
    pfold (earlyPads pads) = pfold pads := by
  induction pads using List.reverseRecOn with
  | nil => rfl
  | append_singleton pads e ih =>
    obtain ⟨l, u⟩ := e
    cases hb : beforeTrees l with
    | true => rw [RowsMini.earlyPads_concat_early pads u hb, pfold_concat, pfold_concat, ih]
    | false => rw [earlyPads_concat pads u hb, pfold_concat, pnext_late _ _ hb, ih]

/-- The draws of rows 1 to 17 hold every draw of rows 15 to 17. -/
theorem qfold_earlyPads (pads : List (PadEv (sorts Fp Fq2) (kind p))) :
    qfold (earlyPads pads) = qfold pads := by
  induction pads using List.reverseRecOn with
  | nil => rfl
  | append_singleton pads e ih =>
    obtain ⟨l, u⟩ := e
    cases hb : beforeTrees l with
    | true => rw [RowsMini.earlyPads_concat_early pads u hb, qfold_concat, qfold_concat, ih]
    | false => rw [earlyPads_concat pads u hb, qfold_concat, qnext_late _ _ hb, ih]

/-- A round of the 64-bit sumcheck, as a Boolean. -/
def isRound : Label → Bool
  | .fp64Round _ => true
  | _ => false

/-- The rounds since row 11 are at most the rounds of the list. -/
theorem roundCount_le (n : ℕ) (ls : List Label) :
    roundCount n ls ≤ n + ls.countP isRound := by
  induction ls generalizing n with
  | nil => simp [roundCount]
  | cons l ls ih =>
    have hstep : roundCount n (l :: ls) = roundCount (roundCount n [l]) ls :=
      roundCount_append n [l] ls
    rw [hstep, List.countP_cons]
    refine (ih _).trans ?_
    cases l <;> simp [roundCount, isRound]
    omega

/-- The schedule has `logBits` rounds of the 64-bit sumcheck. -/
theorem countP_isRound_schedule (p : Profile) : (schedule p).countP isRound = p.logBits := by
  have h1 : (pallasSteps p).countP isRound = 0 := List.countP_eq_zero.mpr fun l hl hr => by
    have h := pallasRow_pallasSteps p l hl
    cases l <;> first | exact h.elim | cases hr
  have h2 : (bridgeSteps p).countP isRound = p.logBits := by
    have hcomp : (isRound ∘ Label.fp64Round) = fun _ => true := rfl
    simp [bridgeSteps, List.countP_append, List.countP_map, hcomp, isRound]
  have h3 : (afterFingerprints p).countP isRound = 0 := List.countP_eq_zero.mpr fun l hl hr =>
    not_early_afterFingerprints p l hl (by cases l <;> trivial)
  have htail : schedule p = (Label.slack :: (pallasSteps p ++ bridgeSteps p ++
      [Label.folds, Label.pallasQuotient, Label.fingerprintQuotients])) ++ afterFingerprints p :=
    schedule_eq_tail p
  rw [htail, List.countP_append, List.countP_cons, List.countP_append, List.countP_append, h1,
    h2, h3]
  simp [isRound]

/-- The pads of the rounds are as many as the rounds since row 11 in the labels. -/
theorem pfold_roundPads_length (pads : List (PadEv (sorts Fp Fq2) (kind p))) :
    (pfold pads).roundPads.length = roundCount 0 (pads.map Sigma.fst) := by
  induction pads using List.reverseRecOn with
  | nil => rfl
  | append_singleton pads e ih =>
    rw [pfold_concat, List.map_append, roundCount_append, ← ih]
    obtain ⟨l, u⟩ := e
    cases l <;> simp [pnext, roundCount]
    rfl

/-- **Draws that begin the schedule hold at most `logBits` pads of rounds.** -/
theorem pfold_roundPads_le (pads : List (PadEv (sorts Fp Fq2) (kind p)))
    (h : pads.map Sigma.fst <+: schedule p) : (pfold pads).roundPads.length ≤ p.logBits := by
  rw [pfold_roundPads_length]
  refine (roundCount_le 0 _).trans ?_
  rw [Nat.zero_add, ← countP_isRound_schedule p]
  exact h.sublist.countP_le

end Draws

/-! ## The committed bits at the addresses -/

namespace PadAddresses

/-- The first bit after the pads of the six quotients (`end_word`, `pcs/bitz/mod.rs:138-140`). -/
def endBit (A : PadAddresses) : ℕ := A.quotientStart + 6 * 64

/-- The regions are in the order of their names. -/
theorem regions_le (A : PadAddresses) : A.firstBit ≤ A.columnStart ∧
    A.columnStart ≤ A.roundStart ∧ A.roundStart ≤ A.pallasStart ∧
    A.pallasStart ≤ A.quotientStart ∧ A.quotientStart ≤ A.endBit := by
  simp only [endBit, quotientStart, pallasStart, roundStart, columnStart]
  omega

/-- The numbers that the regions of `A` need for the profile `p` with `active` data columns. -/
structure Fits (A : PadAddresses) (p : Profile) (active : ℕ) : Prop where
  /-- The folds of `A` are those of the profile. -/
  folds_eq : A.folds = p.folds
  /-- The column sums of `A` are those of the profile. -/
  columns_eq : A.columns = p.columns
  /-- The rounds of `A` are those of the profile. -/
  logBits_eq : A.logBits = p.logBits
  /-- A fold pad fits its slot of 128 bits. -/
  foldBits_le : p.foldBits ≤ 128
  /-- The pad of a column sum fits its slot of 64 bits. -/
  columnBits_le : p.columnBits ≤ 64
  /-- The pad of a quotient fits its slot of 64 bits. -/
  quotientBits_le : p.quotientBits ≤ 64
  /-- The data columns end before the first pad. -/
  data_le : active * 2 ^ p.rowsLog ≤ A.firstBit
  /-- The last pad is a bit of the table. -/
  end_le : A.endBit ≤ 2 ^ p.logBits

end PadAddresses

section Bits

variable {Fq2 : Type} [Field Fq2] {p : Profile} {q : ℕ}

/-- Bit `j` of word `i` of a family of words of `w` bits, and `d` outside the family. -/
def slotBit {n w : ℕ} (u : Xor.Words fun _ : Fin n => w) (d : Bool) (i j : ℕ) : Bool :=
  if h : i < n ∧ j < w then (u ⟨i, h.1⟩).getLsbD j else d

/-- A bit of a word of the family. -/
theorem slotBit_fin {n w : ℕ} (u : Xor.Words fun _ : Fin n => w) (d : Bool) (i : Fin n)
    (j : Fin w) : slotBit u d i j = (u i).getLsbD j := by
  rw [slotBit, dite_eq_left ⟨i.isLt, j.isLt⟩]

/-- The parity of a number, as an index of a pair. -/
def half (n : ℕ) : Fin 2 :=
  ⟨n % 2, Nat.mod_lt _ (by decide)⟩

/-- The parity of `2 * t + k` is `k`. -/
theorem half_add (t : ℕ) (k : Fin 2) : half (2 * t + k) = k := by
  have := k.isLt
  exact Fin.ext (by change (2 * t + (k : ℕ)) % 2 = k; omega)

/-- The word of `64 * c + j` is `c`. -/
theorem half_div (c : Fin 2) (j : Fin 64) : half ((64 * (c : ℕ) + j) / 64) = c := by
  have := c.isLt
  have := j.isLt
  exact Fin.ext (by change (64 * (c : ℕ) + j) / 64 % 2 = c; omega)

/-- Bit `r` of slot `n` of the pads of the rounds: slot `2 * t + k` holds pad `k` of round `t`,
as two words of 64 bits, the two coordinates of the pad (`pcs/bitz/mod.rs:163-178`). -/
def roundBit (X : Quadratic Fq2 q) (us : List (Fin 2 → Fq2)) (n r : ℕ) : Bool :=
  (BitVec.ofNat 64 (X.coord (us.getD (n / 2) 0 (half n)) (half (r / 64)))).getLsbD (r % 64)

/-- Bit `j` of quotient `i`, and `d` outside the six quotients: the Pallas quotient is `0`, the
fingerprints are `1` to `3` and the coordinates `4` and `5`. -/
def QState.bit (qs : QState p) (d : Bool) (i j : ℕ) : Bool :=
  if j < p.quotientBits then
    if i = 0 then qs.pallas.getLsbD j
    else if i < 4 then slotBit qs.fingerprint d (i - 1) j
    else slotBit qs.coordinate d (i - 4) j
  else d

/-- The committed bits at the addresses `A`, from the bits `data` before the first pad, the bits
`gap` that no row of the bridge reads, and the draws of rows 11 to 17. Each pad is at the address
that `Layout::new` gives it. After the last quotient the bits are zero. -/
def runBits (A : PadAddresses) (X : Quadratic Fq2 q) (data gap : ℕ → Bool) (ps : PState p Fq2)
    (qs : QState p) (a : ℕ) : Bool :=
  if a < A.firstBit then data a
  else if a < A.columnStart then
    slotBit ps.foldPad (gap a) ((a - A.firstBit) / 128) ((a - A.firstBit) % 128)
  else if a < A.roundStart then
    slotBit ps.colPad (gap a) ((a - A.columnStart) / 64) ((a - A.columnStart) % 64)
  else if a < A.pallasStart then
    roundBit X ps.roundPads ((a - A.roundStart) / 128) ((a - A.roundStart) % 128)
  else if a < A.quotientStart then gap a
  else if a < A.endBit then
    qs.bit (gap a) ((a - A.quotientStart) / 64) ((a - A.quotientStart) % 64)
  else false

variable {A : PadAddresses} {active : ℕ} (X : Quadratic Fq2 q) (data gap : ℕ → Bool)
  (ps : PState p Fq2) (qs : QState p)

/-- Before the first pad the bits are `data`. -/
theorem runBits_data {a : ℕ} (ha : a < A.firstBit) : runBits A X data gap ps qs a = data a := by
  rw [runBits, ite_eq_left ha]

/-- After the last quotient the bits are zero. -/
theorem runBits_end {a : ℕ} (ha : A.endBit ≤ a) : runBits A X data gap ps qs a = false := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := A.regions_le
  rw [runBits, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Before the pads of the quotients the bits do not read the draws of rows 15 to 17. -/
theorem runBits_early {a : ℕ} (ha : a < A.quotientStart) (qs' : QState p) :
    runBits A X data gap ps qs a = runBits A X data gap ps qs' a := by
  simp only [runBits, ha, ↓reduceIte]

/-- The pad bits of fold `i` are at `foldPad i + j`. -/
theorem runBits_fold (Ft : A.Fits p active) (i : Fin p.folds) (j : Fin p.foldBits) :
    runBits A X data gap ps qs (A.foldPad i + j) = (ps.foldPad i).getLsbD j := by
  have hi := i.isLt
  have hj := j.isLt
  have hf := Ft.folds_eq
  have hb := Ft.foldBits_le
  have h1 : ¬A.foldPad i + j < A.firstBit := by
    simp only [PadAddresses.foldPad]
    omega
  have h2 : A.foldPad i + j < A.columnStart := by
    simp only [PadAddresses.foldPad, PadAddresses.columnStart]
    omega
  have e1 : (A.foldPad i + j - A.firstBit) / 128 = i := by
    simp only [PadAddresses.foldPad]
    omega
  have e2 : (A.foldPad i + j - A.firstBit) % 128 = j := by
    simp only [PadAddresses.foldPad]
    omega
  rw [runBits, ite_eq_right h1, ite_eq_left h2, e1, e2]
  exact slotBit_fin _ _ i j

/-- The pad bits of column sum `k` are at `columnPad k + j`. -/
theorem runBits_column (Ft : A.Fits p active) (k : Fin p.columns) (j : Fin p.columnBits) :
    runBits A X data gap ps qs (A.columnPad k + j) = (ps.colPad k).getLsbD j := by
  have hk := k.isLt
  have hj := j.isLt
  have hc := Ft.columns_eq
  have hb := Ft.columnBits_le
  have h1 : ¬A.columnPad k + j < A.firstBit := by
    simp only [PadAddresses.columnPad, PadAddresses.columnStart]
    omega
  have h2 : ¬A.columnPad k + j < A.columnStart := by
    simp only [PadAddresses.columnPad]
    omega
  have h3 : A.columnPad k + j < A.roundStart := by
    simp only [PadAddresses.columnPad, PadAddresses.roundStart]
    omega
  have e1 : (A.columnPad k + j - A.columnStart) / 64 = k := by
    simp only [PadAddresses.columnPad]
    omega
  have e2 : (A.columnPad k + j - A.columnStart) % 64 = j := by
    simp only [PadAddresses.columnPad]
    omega
  rw [runBits, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, e1, e2]
  exact slotBit_fin _ _ k j

/-- Coordinate `c` of pad `k` of round `t` is the word at `roundPad (2 * t + k) + 64 * c`. -/
theorem runBits_round (Ft : A.Fits p active) {t : ℕ} (ht : t < p.logBits) (k c : Fin 2)
    (j : Fin 64) :
    runBits A X data gap ps qs (A.roundPad (2 * t + k) + 64 * c + j) =
      (BitVec.ofNat 64 (X.coord (ps.roundPads.getD t 0 k) c)).getLsbD j := by
  have hk := k.isLt
  have hc := c.isLt
  have hj := j.isLt
  have hl := Ft.logBits_eq
  have h1 : ¬A.roundPad (2 * t + k) + 64 * c + j < A.firstBit := by
    simp only [PadAddresses.roundPad, PadAddresses.roundStart, PadAddresses.columnStart]
    omega
  have h2 : ¬A.roundPad (2 * t + k) + 64 * c + j < A.columnStart := by
    simp only [PadAddresses.roundPad, PadAddresses.roundStart]
    omega
  have h3 : ¬A.roundPad (2 * t + k) + 64 * c + j < A.roundStart := by
    simp only [PadAddresses.roundPad]
    omega
  have h4 : A.roundPad (2 * t + k) + 64 * c + j < A.pallasStart := by
    simp only [PadAddresses.roundPad, PadAddresses.pallasStart]
    omega
  have e1 : (A.roundPad (2 * t + k) + 64 * c + j - A.roundStart) / 128 = 2 * t + k := by
    simp only [PadAddresses.roundPad]
    omega
  have e2 : (A.roundPad (2 * t + k) + 64 * c + j - A.roundStart) % 128 = 64 * c + j := by
    simp only [PadAddresses.roundPad]
    omega
  have e3 : (2 * t + (k : ℕ)) / 2 = t := by omega
  have e4 : (64 * (c : ℕ) + j) % 64 = j := by omega
  rw [runBits, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4, e1, e2,
    roundBit, e3, e4, half_add, half_div]

/-- Bit `j` of the pad of quotient `i` is at `quotientPad i + j`. -/
theorem runBits_quotient (Ft : A.Fits p active) {i : ℕ} (hi : i < 6) (j : Fin p.quotientBits) :
    runBits A X data gap ps qs (A.quotientPad i + j) = qs.bit (gap (A.quotientPad i + j)) i j := by
  have hj := j.isLt
  have hb := Ft.quotientBits_le
  have h5 : ¬A.quotientPad i + j < A.quotientStart := by
    simp only [PadAddresses.quotientPad]
    omega
  have h6 : A.quotientPad i + j < A.endBit := by
    simp only [PadAddresses.quotientPad, PadAddresses.endBit]
    omega
  have e1 : (A.quotientPad i + j - A.quotientStart) / 64 = i := by
    simp only [PadAddresses.quotientPad]
    omega
  have e2 : (A.quotientPad i + j - A.quotientStart) % 64 = j := by
    simp only [PadAddresses.quotientPad]
    omega
  obtain ⟨h1, h2, h3, h4, -⟩ := A.regions_le
  rw [runBits, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right h5, ite_eq_left h6, e1, e2]

/-- The pad bits of the Pallas quotient are at `quotientPad 0 + j`. -/
theorem runBits_pallas (Ft : A.Fits p active) (j : Fin p.quotientBits) :
    runBits A X data gap ps qs (A.quotientPad 0 + j) = qs.pallas.getLsbD j := by
  rw [runBits_quotient X data gap ps qs Ft (by decide) j, QState.bit, ite_eq_left j.isLt,
    ite_eq_left rfl]

/-- The pad bits of fingerprint quotient `i` are at `quotientPad (1 + i) + j`. -/
theorem runBits_fingerprint (Ft : A.Fits p active) (i : Fin 3) (j : Fin p.quotientBits) :
    runBits A X data gap ps qs (A.quotientPad (1 + i) + j) = (qs.fingerprint i).getLsbD j := by
  have hi := i.isLt
  rw [runBits_quotient X data gap ps qs Ft (by omega) j, QState.bit, ite_eq_left j.isLt,
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  exact slotBit_fin _ _ i j

/-- The pad bits of coordinate quotient `i` are at `quotientPad (4 + i) + j`. -/
theorem runBits_coordinate (Ft : A.Fits p active) (i : Fin 2) (j : Fin p.quotientBits) :
    runBits A X data gap ps qs (A.quotientPad (4 + i) + j) = (qs.coordinate i).getLsbD j := by
  have hi := i.isLt
  rw [runBits_quotient X data gap ps qs Ft (by omega) j, QState.bit, ite_eq_left j.isLt,
    ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
  exact slotBit_fin _ _ i j

end Bits

/-! ## The terms of the equation of row 17 are pad bits before the Pallas pads -/

section Terms

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt Wit Hd Pins : Type} {p : Profile} {q words : ℕ}

omit [DecidableEq Fq2] in
/-- The addresses of the pads of the rounds from round `t` on are below `N`, when each of their
slots of 128 bits is. -/
theorem roundTerms_lt (X : Quadratic Fq2 q) (roundPad : ℕ → ℕ) {N : ℕ} (t : ℕ)
    (ws : List (Fq2 × Fq2)) (h : ∀ n, n < 2 * (t + ws.length) → roundPad n + 128 ≤ N) :
    ∀ x ∈ roundTerms X roundPad t ws, x.1 < N := by
  induction ws generalizing t with
  | nil =>
    intro x hx
    simp [roundTerms] at hx
  | cons w ws ih =>
    intro x hx
    have h0 := h (2 * t) (by simp only [List.length_cons]; omega)
    have h1 := h (2 * t + 1) (by simp only [List.length_cons]; omega)
    simp only [roundTerms, wordTerms, List.mem_append] at hx
    rcases hx with ((hx | hx) | (hx | hx)) | hx
    · exact signedBits_address _ _ _ (by omega) x hx
    · exact signedBits_address _ _ _ (by omega) x hx
    · exact signedBits_address _ _ _ (by omega) x hx
    · exact signedBits_address _ _ _ (by omega) x hx
    · exact ih (t + 1) (fun n hn => h n (by simp only [List.length_cons]; omega)) x hx

end Terms

/-! ## A bridge whose committed bits follow the addresses -/

/-- Rows 15 to 17: the rows that draw the pads of the quotients. -/
def QuotientRow : Label → Prop
  | .pallasQuotient | .fingerprintQuotients | .coordinateQuotients => True
  | _ => False

section Packed

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt Wit Hd Pins : Type} {p : Profile} {q : ℕ}

/-- The committed bits of the bridge `B` follow the addresses `A`: they are `runBits` of the bits
`data` of the witness, the bits `gap` and the draws, and the four addresses of `B` are those of
`A`. This is a statement about the prover's packing of its witness, and holds no equation of the
relation. -/
structure Bridge.Packed (P : Compiled p Fp Fq2 Stmt Hd Pins)
    (B : Bridge p P.witnessWords q Fp Fq2 Stmt Wit Hd Pins) (A : PadAddresses)
    (data : Stmt → Wit → ℕ → Bool)
    (gap : Stmt → Wit → List (PadEv (sorts Fp Fq2) (kind p)) → ℕ → Bool) : Prop where
  /-- The committed bits are `runBits`. -/
  bits : ∀ x w pads a, committedBit P (B.words x w pads) a =
    runBits A B.X (data x w) (gap x w pads) (pfold pads) (qfold pads) a
  /-- The pad of fold `i` is at `A.foldPad i`. -/
  foldPad : ∀ i, B.foldPad i = A.foldPad i
  /-- The pad of column sum `k` is at `A.columnPad k`. -/
  columnPad : ∀ k, B.columnPad k = A.columnPad k
  /-- Pad `n` of the rounds is at `A.roundPad n`. -/
  roundPad : ∀ n, B.roundPad n = A.roundPad n
  /-- The pad of the Pallas quotient is at `A.quotientPad 0`. -/
  quotientPad : B.quotientPad = A.quotientPad 0

/-- The trees at the addresses `A` for `active` data columns, as `bitz::reduce` places them. Fold
`i` is at the lane of coordinate `i / active` and column `i % active` (`Layout::lane`,
`pcs/bitz/mod.rs:95-99`, `:530-533`). The three fingerprint congruences and the two coordinate
congruences are at the five lanes after the lanes of the two coordinates (`:562`). The pad of
congruence `i` is that of quotient `1 + i` (`:401`, `:544`). A lane here has two blocks, which
the Rust numbers as the lanes `lane` and `width + lane` (`:531`, `:566`). -/
def PadAddresses.forest (A : PadAddresses) (p : Profile) (active : ℕ) (g : F128ˣ) : Forest p where
  g := g
  foldAt := fun ℓ =>
    if h : ℓ / 2 ^ p.columnsLog < 2 ∧ ℓ % 2 ^ p.columnsLog < active ∧
        ℓ / 2 ^ p.columnsLog * active + ℓ % 2 ^ p.columnsLog < p.folds then
      some ⟨ℓ / 2 ^ p.columnsLog * active + ℓ % 2 ^ p.columnsLog, h.2.2⟩
    else none
  foldPad := fun i => A.foldPad i
  fingerprintAt := fun ℓ =>
    if h : 2 * 2 ^ p.columnsLog ≤ ℓ ∧ ℓ < 2 * 2 ^ p.columnsLog + 3 then
      some ⟨ℓ - 2 * 2 ^ p.columnsLog, by omega⟩
    else none
  fingerprintPad := fun i => A.quotientPad (1 + i)
  coordinateAt := fun ℓ =>
    if h : 2 * 2 ^ p.columnsLog + 3 ≤ ℓ ∧ ℓ < 2 * 2 ^ p.columnsLog + 5 then
      some ⟨ℓ - (2 * 2 ^ p.columnsLog + 3), by omega⟩
    else none
  coordinatePad := fun i => A.quotientPad (4 + i)

variable {P : Compiled p Fp Fq2 Stmt Hd Pins}
  {B : Bridge p P.witnessWords q Fp Fq2 Stmt Wit Hd Pins} {A : PadAddresses}
  {data : Stmt → Wit → ℕ → Bool}
  {gap : Stmt → Wit → List (PadEv (sorts Fp Fq2) (kind p)) → ℕ → Bool}

namespace Bridge.Packed

/-- The committed bits after the draws `pads`. -/
theorem rows_bits (Pk : B.Packed P A data gap) (x : Stmt) (w : Wit)
    (pads : List (PadEv (sorts Fp Fq2) (kind p))) (a : ℕ) :
    (B.rows P).bits P x w pads a =
      runBits A B.X (data x w) (gap x w (earlyPads pads)) (pfold pads) (qfold pads) a := by
  rw [← pfold_earlyPads pads, ← qfold_earlyPads pads]
  exact Pk.bits x w (earlyPads pads) a

/-- A draw of rows 15 to 17 leaves the bits before the pads of the quotients, when `gap` does
not read these draws. -/
theorem bits_concat (Pk : B.Packed P A data gap)
    (hgap : ∀ x w pads (l : Label) (u : (kind p l).Pad (sorts Fp Fq2)), QuotientRow l →
      gap x w (pads ++ [⟨l, u⟩]) = gap x w pads)
    {l : Label} (hl : QuotientRow l) (u : (kind p l).Pad (sorts Fp Fq2)) {a : ℕ}
    (ha : a < A.quotientStart) (x : Stmt) (w : Wit)
    (pads : List (PadEv (sorts Fp Fq2) (kind p))) :
    (B.rows P).bits P x w (pads ++ [⟨l, u⟩]) a = (B.rows P).bits P x w pads a := by
  have hb : beforeTrees l = true := by cases l <;> first | rfl | exact hl.elim
  have hp : pfold (pads ++ [(⟨l, u⟩ : PadEv (sorts Fp Fq2) (kind p))]) = pfold pads := by
    rw [pfold_concat]
    cases l <;> first | rfl | exact hl.elim
  rw [Pk.rows_bits, Pk.rows_bits, RowsMini.earlyPads_concat_early pads u hb,
    hgap _ _ _ l u hl, hp]
  exact runBits_early _ _ _ _ _ ha _

/-- The addresses of the terms of the equation of row 17 are before the Pallas pads. -/
theorem equationTerms_lt (Pk : B.Packed P A data gap) (Ft : A.Fits p B.active)
    (st : BState p Fq2) : ∀ t ∈ B.equationTerms st, t.1 < A.pallasStart := by
  intro t ht
  have hf := Ft.folds_eq
  have hc := Ft.columns_eq
  have hl := Ft.logBits_eq
  have hfb := Ft.foldBits_le
  have hcb := Ft.columnBits_le
  simp only [Bridge.equationTerms, List.mem_append, List.mem_flatMap, List.mem_finRange,
    true_and] at ht
  rcases ht with (⟨i, ht⟩ | ht) | ⟨k, ht⟩
  · refine signedBits_address _ _ _ ?_ t ht
    have hi := i.isLt
    rw [Pk.foldPad]
    simp only [PadAddresses.foldPad, PadAddresses.pallasStart, PadAddresses.roundStart,
      PadAddresses.columnStart]
    omega
  · refine roundTerms_lt B.X B.roundPad 0 _ (fun n hn => ?_) t ht
    have hlen := List.length_take_le p.logBits (terminalWeights st.point).1
    rw [Pk.roundPad]
    simp only [PadAddresses.roundPad, PadAddresses.pallasStart]
    omega
  · refine signedBits_address _ _ _ ?_ t ht
    have hk := k.isLt
    rw [Pk.columnPad]
    simp only [PadAddresses.columnPad, PadAddresses.pallasStart, PadAddresses.roundStart]
    omega

/-- **`Bridge.Layout` from the addresses.** The draws leave the bits of the data columns, and
the pads of the column sums, of the rounds and of the folds are at their addresses. -/
theorem bridgeLayout (Pk : B.Packed P A data gap) (Ft : A.Fits p B.active) : B.Layout P where
  data := fun x w pads a ha => by
    have ha' : a < A.firstBit := ha.trans_le Ft.data_le
    rw [Pk.rows_bits, runBits_data _ _ _ _ _ ha', Bridge.unpadded, Pk.bits,
      runBits_data _ _ _ _ _ ha']
  column := fun x w pads _ k j => by
    rw [Pk.rows_bits, Pk.columnPad]
    exact runBits_column _ _ _ _ _ Ft k j
  round := fun x w pads hpre t ht k c j => by
    rw [Pk.rows_bits, Pk.roundPad]
    exact runBits_round _ _ _ _ _ Ft (ht.trans_le (pfold_roundPads_le pads hpre)) k c j
  fold := fun x w pads _ i j => by
    rw [Pk.rows_bits, Pk.foldPad]
    exact runBits_fold _ _ _ _ _ Ft i j

/-- **`QuotientLayout` from the addresses.** The pad of the Pallas quotient is at its address.
The draw of row 15 leaves the bits of the Pallas terms, when these are before the pads of the
quotients (`hpa`) and `gap` does not read the draws of rows 15 to 17 (`hgap`). -/
theorem quotientLayout (Pk : B.Packed P A data gap) (Ft : A.Fits p B.active)
    (hpa : ∀ ctx evs, ∀ t ∈ (B.pallas ctx evs).terms, t.1 < A.quotientStart)
    (hgap : ∀ x w pads (l : Label) (u : (kind p l).Pad (sorts Fp Fq2)), QuotientRow l →
      gap x w (pads ++ [⟨l, u⟩]) = gap x w pads) :
    QuotientLayout P (B.rows P) B.quotientPad where
  pad := fun x w pads u₁₅ j => by
    rw [Pk.rows_bits, Pk.quotientPad, runBits_pallas _ _ _ _ _ Ft j, qfold_concat]
    rfl
  terms := fun ctx evs x w pads u₁₅ t ht =>
    Pk.bits_concat hgap (l := .pallasQuotient) trivial u₁₅ (hpa ctx evs t ht) x w pads

/-- **`Forest.Layout` from the addresses**, for the trees `A.forest`. Each pad of rows 14, 16
and 17 is at its address. A later draw leaves the bits of earlier terms: the terms of a fold are
data bits, those of a fingerprint are Pallas terms and pad bits of the Pallas quotient, and those
of a coordinate congruence are pad bits of rows 11 to 14. Conditional on `K`, `hpa` and `hgap` as
in `quotientLayout`. -/
theorem forestLayout (Pk : B.Packed P A data gap) (Ft : A.Fits p B.active) (K : B.Public)
    (g : F128ˣ) (hpa : ∀ ctx evs, ∀ t ∈ (B.pallas ctx evs).terms, t.1 < A.quotientStart)
    (hgap : ∀ x w pads (l : Label) (u : (kind p l).Pad (sorts Fp Fq2)), QuotientRow l →
      gap x w (pads ++ [⟨l, u⟩]) = gap x w pads) :
    (A.forest p B.active g).Layout P (B.rows P) where
  fold_pad := fun x w pads u₁₄ u₁₅ u₁₆ u₁₇ i j => by
    rw [Pk.rows_bits]
    refine (runBits_fold _ _ _ _ _ Ft i j).trans ?_
    rw [pfold_concat, pfold_concat, pfold_concat, pfold_concat]
    rfl
  fold_terms := fun ctx evs x w pads u₁₄ u₁₅ u₁₆ u₁₇ i t ht => by
    have ha : t.1 < A.firstBit := (B.foldTermsAt_address K _ i t ht).trans_le Ft.data_le
    rw [Pk.rows_bits, Pk.rows_bits, runBits_data _ _ _ _ _ ha, runBits_data _ _ _ _ _ ha]
  fingerprint_pad := fun x w pads u₁₆ u₁₇ i j => by
    rw [Pk.rows_bits]
    refine (runBits_fingerprint _ _ _ _ _ Ft i j).trans ?_
    rw [qfold_concat, qfold_concat]
    rfl
  fingerprint_terms := fun ctx evs x w pads u₁₆ u₁₇ i t ht => by
    change t ∈ (fingerprintOf (B.pallas ctx evs.dropLast) B.quotientPad evs i).terms at ht
    simp only [fingerprintOf, Cong.fingerprint, Cong.quotientTerms, List.mem_append, List.mem_map,
      List.mem_ofFn] at ht
    rcases ht with ⟨t', ht', rfl⟩ | ⟨j, rfl⟩
    · have ha := hpa ctx evs.dropLast t' ht'
      rw [Pk.bits_concat hgap (l := .coordinateQuotients) trivial u₁₇ ha,
        Pk.bits_concat hgap (l := .fingerprintQuotients) trivial u₁₆ ha]
    · change (B.rows P).bits P x w _ (B.quotientPad + j) =
        (B.rows P).bits P x w _ (B.quotientPad + j)
      rw [Pk.rows_bits, Pk.rows_bits, Pk.quotientPad, runBits_pallas _ _ _ _ _ Ft j,
        runBits_pallas _ _ _ _ _ Ft j, qfold_concat, qfold_concat]
      rfl
  coordinate_pad := fun x w pads u₁₇ i j => by
    rw [Pk.rows_bits]
    refine (runBits_coordinate _ _ _ _ _ Ft i j).trans ?_
    rw [qfold_concat]
    rfl
  coordinate_terms := fun ctx evs x w pads u₁₇ i t ht => by
    have ha : t.1 < A.quotientStart := by
      have h := B.X.cong_address i _ (Pk.equationTerms_lt Ft _) t ht
      simp only [PadAddresses.quotientStart]
      omega
    exact Pk.bits_concat hgap (l := .coordinateQuotients) trivial u₁₇ ha x w pads

/-- **`Forest.Sized` from the addresses and the counts.** For the trees `A.forest`: each tree
fits its blocks and each address is a bit of the table.

Conditional on `K`, on `hpa`, and on the counts. `hpn`: the Pallas congruence has at most `N`
terms. `hfold`: a fold pad fits one block. `hfp`, `hco`: a fingerprint tree of `N +
quotientBits` terms and a coordinate tree of the pad bits of rows 11, 12 and 14 fit two blocks
with their constant and their pad leaves. These are the test of `Layout::new`
(`pcs/bitz/mod.rs:78-88`). -/
theorem sized (Pk : B.Packed P A data gap) (Ft : A.Fits p B.active) (K : B.Public) (g : F128ˣ)
    {N : ℕ} (hpa : ∀ ctx evs, ∀ t ∈ (B.pallas ctx evs).terms, t.1 < A.quotientStart)
    (hpn : ∀ ctx evs, (B.pallas ctx evs).terms.length ≤ N)
    (hfold : p.foldBits ≤ 2 ^ p.rowsLog)
    (hfp : 1 + (N + p.quotientBits) + p.quotientBits ≤ 2 * 2 ^ p.rowsLog)
    (hco : 1 + (p.folds * p.foldBits + 256 * p.logBits + p.columns * p.columnBits) +
      p.quotientBits ≤ 2 * 2 ^ p.rowsLog) :
    (A.forest p B.active g).Sized (B.rows P) := by
  have hf := Ft.folds_eq
  have hfb := Ft.foldBits_le
  have hqb := Ft.quotientBits_le
  have hend := Ft.end_le
  have hqs : A.quotientStart + 6 * 64 ≤ 2 ^ p.logBits := hend
  have hps : A.pallasStart ≤ A.quotientStart := by
    simp only [PadAddresses.quotientStart]
    omega
  have hfirst : A.firstBit ≤ A.quotientStart := by
    simp only [PadAddresses.quotientStart, PadAddresses.pallasStart, PadAddresses.roundStart,
      PadAddresses.columnStart]
    omega
  refine
    { fold_count := fun ctx evs i => ?_
      fold_pads := hfold
      fingerprint_leaves := fun ctx evs i => ?_
      coordinate_leaves := fun ctx evs i => ?_
      fold_address := fun ctx evs i t ht => ?_
      fold_pad_address := fun i => ?_
      fingerprint_address := fun ctx evs i => ?_
      fingerprint_pad_address := fun i => ?_
      coordinate_address := fun ctx evs i => ?_
      coordinate_pad_address := fun i => ?_ }
  · simp [Bridge.rows, Bridge.foldTerms, Bridge.foldTermsAt, rowTerms]
  · change 1 + (fingerprintOf (B.pallas ctx evs.dropLast) B.quotientPad evs i).terms.length +
      p.quotientBits ≤ _
    rw [fingerprintOf, Cong.fingerprint_length]
    dsimp only
    have := hpn ctx evs.dropLast
    omega
  · have h1 := B.length_equationTerms_le (P := P) (bfold (B.columnTerms ctx) evs)
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left
      ((B.X.cong_length i _ _).trans h1) 1) _) hco
  · have := (B.foldTermsAt_address K _ i t ht).trans_le Ft.data_le
    omega
  · have hi := i.isLt
    change A.foldPad i + p.foldBits ≤ _
    simp only [PadAddresses.quotientStart, PadAddresses.pallasStart, PadAddresses.roundStart,
      PadAddresses.columnStart] at hqs
    simp only [PadAddresses.foldPad]
    omega
  · change ∀ t ∈ (fingerprintOf (B.pallas ctx evs.dropLast) B.quotientPad evs i).terms, _
    refine Cong.fingerprint_address _ _ _ _ (fun t ht => ?_) ?_
    · have := hpa ctx evs.dropLast t ht
      omega
    · rw [Pk.quotientPad]
      simp only [PadAddresses.quotientPad]
      omega
  · have hi := i.isLt
    change A.quotientPad (1 + i) + p.quotientBits ≤ _
    simp only [PadAddresses.quotientPad]
    omega
  · refine B.X.cong_address i _ fun t ht => ?_
    have := Pk.equationTerms_lt Ft _ t ht
    omega
  · have hi := i.isLt
    change A.quotientPad (4 + i) + p.quotientBits ≤ _
    simp only [PadAddresses.quotientPad]
    omega

end Bridge.Packed

/-! ## Such a bridge exists for every replay data with a trace-dual basis -/

/-- The bridge at the addresses `A`: its witness words pack `runBits`, and its four addresses are
those of `A`. The column terms, the Pallas congruence, the messages of the Pallas reduction, the
coordinates, the data columns, the bits `data` of the witness and the bits `gap` are
arguments. -/
def PadAddresses.bridge (A : PadAddresses) (p : Profile) (words packingLog : ℕ)
    (basis : Fin p.lanes → F128) (X : Quadratic Fq2 q) (active : ℕ)
    (data : Stmt → Wit → ℕ → Bool)
    (gap : Stmt → Wit → List (PadEv (sorts Fp Fq2) (kind p)) → ℕ → Bool)
    (columnTerms : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → Fin p.columns → List (ℕ × ℕ))
    (pallas : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → Cong)
    (other : (l : Label) → Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins →
      Sec (sorts Fp Fq2) (kind p) Wit → Option ((kind p l).Clear (sorts Fp Fq2))) :
    Bridge p words q Fp Fq2 Stmt Wit Hd Pins where
  words := fun x w pads =>
    packWords basis packingLog words
      (runBits A X (data x w) (gap x w pads) (pfold pads) (qfold pads))
  columnTerms := columnTerms
  pallas := pallas
  other := other
  X := X
  active := active
  foldPad := fun i => A.foldPad i
  columnPad := fun k => A.columnPad k
  roundPad := A.roundPad
  quotientPad := A.quotientPad 0

/-- **The bridge at the addresses `A` is packed.** For replay data `P` with a trace-dual basis
of 128 lanes (`D`, `hl`), a packing of at most the lanes (`hpk`) and witness words up to the last
pad (`hend`), the committed bits of `A.bridge` are `runBits`. -/
theorem PadAddresses.bridge_packed (A : PadAddresses) (P : Compiled p Fp Fq2 Stmt Hd Pins)
    (D : DualBasis 128 P.coord P.basis P.dual P.rho) (hl : p.lanes = 128)
    (hpk : 2 ^ P.packingLog ≤ p.lanes) (hend : A.endBit ≤ P.witnessWords * 2 ^ P.packingLog)
    (X : Quadratic Fq2 q) (active : ℕ) (data : Stmt → Wit → ℕ → Bool)
    (gap : Stmt → Wit → List (PadEv (sorts Fp Fq2) (kind p)) → ℕ → Bool)
    (columnTerms : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → Fin p.columns → List (ℕ × ℕ))
    (pallas : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → Cong)
    (other : (l : Label) → Pub (sorts Fp Fq2) (kind p) Stmt Hd Pins →
      Sec (sorts Fp Fq2) (kind p) Wit → Option ((kind p l).Clear (sorts Fp Fq2))) :
    (A.bridge p P.witnessWords P.packingLog P.basis X active data gap columnTerms pallas
      other).Packed P A data gap where
  bits := fun _ _ _ a =>
    committedBit_packWords P D hl hpk _
      (fun _ ha => runBits_end _ _ _ _ _ (hend.trans ha)) a
  foldPad := fun _ => rfl
  columnPad := fun _ => rfl
  roundPad := fun _ => rfl
  quotientPad := rfl

end Packed

/-! ## The public data whose root is that of the trees -/

section Built

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt Wit Hd Pins : Type} {p : Profile} {q words : ℕ}

/-- The rows of a bridge without the clear values of rows 1 to 13. The trees read the terms and
the congruences only, so the public root can be defined from these rows, before the replay data
that `Bridge.rows` takes. -/
def Bridge.rows₀ (B : Bridge p words q Fp Fq2 Stmt Wit Hd Pins) :
    Rows p words Fp Fq2 Stmt Wit Hd Pins where
  words := B.words
  columnTerms := B.columnTerms
  foldTerms := B.foldTerms
  pallas := B.pallas
  fingerprint := B.fingerprint
  coordinate := B.coordinate
  other := fun _ _ _ => none

variable (F : Forest p) (B : Bridge p words q Fp Fq2 Stmt Wit Hd Pins)
  (circuit : Ctx Stmt Hd Pins → Circuit F128)
  (gateWeight : Ctx Stmt Hd Pins → List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → ℕ → F128)

/-- The public data of the tables whose leaves are those of the trees `F` for the bridge `B`.
The circuit and its weights are arguments. -/
def Forest.source : Source p Fp Fq2 Stmt Hd Pins where
  leaves := F.sourceLeaves B.rows₀
  circuit := circuit
  gateWeight := gateWeight
  bindWeight := bindWeight

variable (packingLog : ℕ) (coord : F128 → Fin p.lanes → F128) (basis dual : Fin p.lanes → F128)
  (rho : F128)

/-- The replay data for `words` witness words whose public root is that of the trees `F` for
the bridge `B`, and whose constants are those of `Forest.source`. -/
@[reducible] def Forest.compiled : Compiled p Fp Fq2 Stmt Hd Pins :=
  (F.source B circuit gateWeight bindWeight).compiled words packingLog coord basis dual rho
    fun ctx evs pt => F.root B.rows₀ ctx evs none pt

/-- **`PublicFacts` for `Forest.compiled` and `Forest.source`.** Conditional on a trace-dual
basis `D`, on a packing of at most the bits of an address (`hpacking`), on the bounds `Z` on the
trees, and on the shape of the circuit (`hshape`). -/
theorem Forest.compiled_publicFacts (D : DualBasis 128 coord basis dual rho)
    (hpacking : packingLog ≤ p.logBits)
    (Z : F.Sized
      (B.rows (F.compiled B circuit gateWeight bindWeight packingLog coord basis dual rho)))
    (hshape : ∀ ctx, (circuit ctx).WellFormed p.productLog) :
    PublicFacts (F.compiled B circuit gateWeight bindWeight packingLog coord basis dual rho)
      (F.source B circuit gateWeight bindWeight) :=
  publicFacts_compiled (F.source B circuit gateWeight bindWeight)
    (fun ctx evs pt => F.root B.rows₀ ctx evs none pt) D hpacking
    (fun ctx evs i => F.sourceLeaves_below Z ctx evs i) hshape

end Built

end PQZcash.Hinoki.ZK.Recovery
