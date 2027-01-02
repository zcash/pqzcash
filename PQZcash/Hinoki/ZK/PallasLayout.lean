module

public import PQZcash.Hinoki.ZK.BridgeRunLayout
public import PQZcash.Hinoki.ZK.Fp64Rows
public import PQZcash.Hinoki.ZK.PallasFinal
public import PQZcash.Hinoki.ZK.PallasShape

@[expose] public section

/-!
# The model of the Pallas side at the pad addresses

`BridgeRunLayout` gives the committed bits of a bridge from `PadAddresses`, with bits `gap`
between the pads of the rounds and the pads of the quotients that no row of the fp64 side
reads. The Pallas side of `PallasBridge` reads them: `Pallas.Layout` asks that the 256 bits at
`pallasPad i` are the canonical representative of pad word `i` of the Pallas reduction. This
file defines these bits and the data `Pallas` at the addresses, proves `Pallas.Layout` and the
other layouts and bounds, and states the endpoint with the ideal opening for a prover with
these layouts.

## Results

* `PadAddresses.padGap`: the bit at `pallasStart + 256 * i + j` is bit `j` of the
  representative of pad word `i`, in the order of the draws; the other bits are zero.
* `PadAddresses.pallas`: the data `Pallas` whose witness words pack `runBits` with `padGap`.
* `padList_length_le`: the pad words drawn along a prefix of the schedule are at most
  `padTotal`.
* `Pallas.layout_of_packed`: `Pallas.Layout` for a packed bridge whose bits between the pads
  are `padGap`, when `padTotal` pad words fit the region.
* `PadAddresses.pallasSource`, `PadAddresses.pallasCompiled`: the public data and the replay
  data whose root is that of the trees for the rows of the model.
* `Pallas.Built`: the hypotheses of the endpoints for the rows of a bridge about the public
  data, the trees and the packing, with `Pallas.Layout`. `PadAddresses.pallas_built`: they
  hold for the prover built at the addresses, from numbers of the key, a trace-dual basis and
  the shape of the circuit.

## The order of the two definitions

`Pallas.bridge P` takes the replay data `P`, because the clear values of rows 2 to 5, 8 and 9
read the slot values in the committed bits of `P`. The public root of `P` is that of the
trees for the rows of the bridge. The trees read the terms and the congruences only
(`Bridge.rows₀`), so `pallasCompiled` is built from the bridge `pallasBridge₀` without clear
values, and `Pallas.bridge` at `pallasCompiled` has the same terms and congruences.

## Scope

The words are placed in the order of the draws, the third word of a triple included, and the
terms of word `i` are at place `i` of the Pallas congruence (`Pallas.padAt` is `id`). The Rust
places the words of the messages first and the words of product `i` from word
`messages + stride * i` (`product_start`, `masked_pallas.rs:58-60`, read at `8fd5d966`), and
lists the terms of the words by word index (`pallas_bridge`, `pcs/bitz/mod.rs:346-356`, at the
same commit). **In general the order of the draws is the model's and not the Rust's**: the two
differ by a permutation of the words of 256 bits inside the region of the Pallas pads, and by
the same permutation of the leaves of the pad words in the trees of the three fingerprints of
the congruence. At the five production keys:

* At the three keys with batched products (IronwoodJoinSplit with two and five inputs,
  OrchardRecovery) the two orders are different (`joinSplit2_rustOrder_ne_draws` and its two
  siblings, `KeyProfilesOrder.lean`).
* At the two keys with one product (`groups = [2]`: SaplingRecovery and the key switch
  authorization) the two orders coincide (`rustSlots_of_single`, `PallasOrder.lean`).

`Pallas.pallasPad` and `Pallas.padAt` are parameters of the model: the replay, the invariant
and the bridge read the address of word `i` through the first and ask `Pallas.Layout` of the
committed bits, and the congruence lists the terms of the word `padAt r` at place `r`. The
statements on the replay and the bridge are for every such data. The order is not out of sight
of the commitment: the terms are leaves of the trees of the three fingerprints, in the order of
the list, so the public leaves and the public root depend on the order. The definitions of this
file fix the order of the draws for both, and with them every endpoint at `PadAddresses`.

**`PallasOrder.lean` has the definitions and `pallas_built` of this file for every order of
the pad words** (`PadOrder`, `PadAddresses.pallasAt`, `PadAddresses.pallasAt_built`), with the
same hypotheses. There the terms of the pad words are listed by address for every order
(`PadAddresses.pallasAt_bridgeTerms`, `PadAddresses.pallasAt_pallasCong_sorted`), as the Rust
lists them, and the order of the Rust is one of the orders (`rustSlots`, `rustOrder`). The
endpoints for every order and at the order of the Rust are in `KeyOpeningRomOrder.lean` and
`KeyProfilesOrder.lean`.

At the three keys with batched products the model at `rustOrder` has the Rust's word indices
and the Rust's order of the leaves on three readings of the Rust at `8fd5d966`: that
`rustSlots` is the Rust's index arithmetic (and `rustArity` and `rustLayoutWords` the Rust's
`arity` and `Layout::words`), that the Rust's weight of word `r` is the model's weight of the
pad word at slot `r`, and that the Rust lists the terms by word index with leaf `k` of a tree
at factor `k`. The model of this file, at the order of the draws, is not the
Rust's at these keys in either respect. No theorem says that the Rust prover has these
committed bits or these leaves. The model is of the designed prover with placement S.
-/

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Oracle PQZcash.Fields Schedule Checks

/-! ## The pad words along the schedule -/

section Count

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2] {p : Profile}

/-- A step after row 10 draws no pad word of the Pallas reduction. -/
theorem padCount_after (p : Profile) :
    ∀ l ∈ bridgeSteps p ++ reductionSteps p ++ ringSwitchSteps p, padCount p l = 0 := by
  intro l hl
  simp only [bridgeSteps, reductionSteps, ringSwitchSteps, layerSteps, treeClose,
    List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap, List.mem_range,
    List.not_mem_nil, or_false] at hl
  cases l <;> first
    | rfl
    | (exfalso; cases hpt : p.pointTrees <;> simp [hpt] at hl)

/-- The pad words of the whole schedule are those of rows 1 to 10. -/
theorem sum_padCount_schedule (p : Profile) :
    ((schedule p).map (padCount p)).sum = padTotal p := by
  have h0 : ((bridgeSteps p ++ reductionSteps p ++ ringSwitchSteps p).map (padCount p)).sum =
      0 :=
    List.sum_eq_zero fun x hx => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      exact padCount_after p l hl
  rw [schedule, List.map_cons, List.sum_cons,
    show pallasSteps p ++ bridgeSteps p ++ reductionSteps p ++ ringSwitchSteps p =
      pallasSteps p ++ (bridgeSteps p ++ reductionSteps p ++ ringSwitchSteps p) by
        simp only [List.append_assoc],
    List.map_append, List.sum_append, h0, padTotal]
  change 0 + (_ + 0) = _
  omega

/-- The number of pad words drawn is the sum of `padCount` over the labels of the draws. -/
theorem length_padList (pads : List (PadEv (sorts Fp Fq2) (kind p))) :
    (padList pads).length = ((pads.map Sigma.fst).map (padCount p)).sum := by
  induction pads with
  | nil => rfl
  | cons e es ih =>
    rw [padList, List.flatMap_cons, List.length_append, length_padWordsOf, List.map_cons,
      List.map_cons, List.sum_cons]
    exact congrArg _ ih

/-- **Along a prefix of the schedule at most `padTotal` pad words are drawn.** -/
theorem padList_length_le {pads : List (PadEv (sorts Fp Fq2) (kind p))}
    (h : pads.map Sigma.fst <+: schedule p) : (padList pads).length ≤ padTotal p := by
  obtain ⟨t, ht⟩ := h
  rw [length_padList, ← sum_padCount_schedule, ← ht, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/-- A draw after row 17 has no pad word of the Pallas reduction. -/
theorem padWordsOf_late (e : PadEv (sorts Fp Fq2) (kind p)) (h : beforeTrees e.1 = false) :
    padWordsOf e = [] := by
  obtain ⟨l, u⟩ := e
  cases l <;> first
    | rfl
    | cases h

/-- The pad words of the draws of rows 1 to 17 are all the pad words. -/
theorem padList_earlyPads (pads : List (PadEv (sorts Fp Fq2) (kind p))) :
    padList (earlyPads pads) = padList pads := by
  induction pads with
  | nil => rfl
  | cons e es ih =>
    rw [earlyPads, List.filter_cons]
    by_cases he : beforeTrees e.1 = true
    · rw [ite_eq_left he, padList, List.flatMap_cons, padList, List.flatMap_cons]
      exact congrArg _ ih
    · rw [ite_eq_right he]
      have h0 := padWordsOf_late e (by simpa using he)
      change padList (earlyPads es) = padWordsOf e ++ padList es
      rw [h0, List.nil_append]
      exact ih

/-- A draw of rows 15 to 17 has no pad word of the Pallas reduction. -/
theorem padList_concat_quotient (pads : List (PadEv (sorts Fp Fq2) (kind p))) {l : Label}
    (hl : QuotientRow l) (u : (kind p l).Pad (sorts Fp Fq2)) :
    padList (pads ++ [⟨l, u⟩]) = padList pads := by
  rw [padList_concat]
  cases l <;> first
    | exact hl.elim
    | exact List.append_nil _

end Count

/-! ## The bits of the pad words and the data at the addresses -/

section Data

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt Wit Hd Pins : Type} {p : Profile} {q m : ℕ}

/-- The bits between the pads of the rounds and the pads of the quotients, for the model of the
Pallas side: bit `j` of the canonical representative of pad word `i`, in the order of the
draws, is at `pallasStart + 256 * i + j` (`pcs/bitz/mod.rs:179-198`). The bits outside this
region are zero. -/
def PadAddresses.padGap (Ad : PadAddresses) (C : Canon Fp m)
    (pads : List (PadEv (sorts Fp Fq2) (kind p))) (a : ℕ) : Bool :=
  if Ad.pallasStart ≤ a ∧ a < Ad.quotientStart then
    (BitVec.ofNat 256 (C.val (padVec pads ((a - Ad.pallasStart) / 256)))).getLsbD
      ((a - Ad.pallasStart) % 256)
  else false

/-- `padGap` does not read the draws of rows 15 to 17. -/
theorem PadAddresses.padGap_concat (Ad : PadAddresses) (C : Canon Fp m)
    (pads : List (PadEv (sorts Fp Fq2) (kind p))) {l : Label} (hl : QuotientRow l)
    (u : (kind p l).Pad (sorts Fp Fq2)) :
    Ad.padGap C (pads ++ [⟨l, u⟩]) = Ad.padGap C pads := by
  funext a
  simp only [PadAddresses.padGap, padVec, padList_concat_quotient pads hl u]

/-- `padGap` reads the draws of rows 1 to 17 only. -/
theorem PadAddresses.padGap_earlyPads (Ad : PadAddresses) (C : Canon Fp m)
    (pads : List (PadEv (sorts Fp Fq2) (kind p))) :
    Ad.padGap C (earlyPads pads) = Ad.padGap C pads := by
  funext a
  simp only [PadAddresses.padGap, padVec, padList_earlyPads]

/-- The bits of pad word `i` in `padGap`. -/
theorem PadAddresses.padGap_word (Ad : PadAddresses) (C : Canon Fp m)
    (pads : List (PadEv (sorts Fp Fq2) (kind p))) {i : ℕ} (hi : i < Ad.pallasWords)
    (j : Fin 256) :
    Ad.padGap C pads (Ad.pallasStart + 256 * i + j) =
      (BitVec.ofNat 256 (C.val (padVec pads i))).getLsbD j := by
  have hj := j.isLt
  have h1 : Ad.pallasStart ≤ Ad.pallasStart + 256 * i + j ∧
      Ad.pallasStart + 256 * i + j < Ad.quotientStart := by
    simp only [PadAddresses.quotientStart]
    omega
  have h2 : (Ad.pallasStart + 256 * i + j - Ad.pallasStart) / 256 = i := by omega
  have h3 : (Ad.pallasStart + 256 * i + j - Ad.pallasStart) % 256 = j := by omega
  rw [PadAddresses.padGap, ite_eq_left h1, h2, h3]

omit [Field Fp] [DecidableEq Fp] [DecidableEq Fq2] in
/-- Between the pads of the rounds and the pads of the quotients the bits are `gap`. -/
theorem runBits_gap {Ad : PadAddresses} (X : Quadratic Fq2 q) (data gap : ℕ → Bool)
    (ps : PState p Fq2) (qs : QState p) {a : ℕ} (h₁ : Ad.pallasStart ≤ a)
    (h₂ : a < Ad.quotientStart) : runBits Ad X data gap ps qs a = gap a := by
  obtain ⟨h1, h2, h3, -, -⟩ := Ad.regions_le
  rw [runBits, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left h₂]

/-- The data of the model at the addresses `Ad`: the witness words pack `runBits` with the bits
`data` of the witness and the bits `padGap` of the pad words; the pads of the fp64 side are at
the addresses of `Ad`; there are `Ad.pallasWords` pad words, and word `i` is at
`pallasStart + 256 * i` and at place `i` of the Pallas congruence (`padAt` is `id`). The
canonical representatives, the limbs and the gate are arguments. -/
def PadAddresses.pallas (Ad : PadAddresses) (p : Profile) (words packingLog : ℕ)
    (basis : Fin p.lanes → F128) (X : Quadratic Fq2 q) (active : ℕ)
    (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (limbBits digits slots : ℕ)
    (limbs : Ctx Stmt Hd Pins → List Limb)
    (gate : Ctx Stmt Hd Pins → (Fin p.eqLog → Fp) → Gate Fp) :
    Pallas p words q m Fp Fq2 Stmt Wit Hd Pins where
  words := fun x w pads =>
    packWords basis packingLog words
      (runBits Ad X (data x w) (Ad.padGap C pads) (pfold pads) (qfold pads))
  X := X
  active := active
  foldPad := fun i => Ad.foldPad i
  columnPad := fun k => Ad.columnPad k
  roundPad := Ad.roundPad
  quotientPad := Ad.quotientPad 0
  C := C
  limbBits := limbBits
  digits := digits
  slots := slots
  limbs := limbs
  gate := gate
  padWords := Ad.pallasWords
  pallasPad := fun i => Ad.pallasStart + 256 * i
  padAt := id
  padAt_lt := fun _ h => h
  padAt_inj := fun _ _ _ _ h => h

/-- **The bridge of the model at the addresses is packed**, for replay data with a trace-dual
basis of 128 lanes and witness words up to the last pad: its committed bits are `runBits` with
the bits `padGap` between the pads. -/
theorem PadAddresses.pallas_packed (Ad : PadAddresses) (P : Compiled p Fp Fq2 Stmt Hd Pins)
    (D : DualBasis 128 P.coord P.basis P.dual P.rho) (hl : p.lanes = 128)
    (hpk : 2 ^ P.packingLog ≤ p.lanes) (hend : Ad.endBit ≤ P.witnessWords * 2 ^ P.packingLog)
    (X : Quadratic Fq2 q) (active : ℕ) (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m)
    (limbBits digits slots : ℕ) (limbs : Ctx Stmt Hd Pins → List Limb)
    (gate : Ctx Stmt Hd Pins → (Fin p.eqLog → Fp) → Gate Fp) :
    ((Ad.pallas p P.witnessWords P.packingLog P.basis X active data C limbBits digits slots
      limbs gate).bridge P).Packed P Ad data (fun _ _ => Ad.padGap C) :=
  Ad.bridge_packed P D hl hpk hend X active data (fun _ _ => Ad.padGap C) _ _ _

variable {P : Compiled p Fp Fq2 Stmt Hd Pins}
  {A : Pallas p P.witnessWords q m Fp Fq2 Stmt Wit Hd Pins} {Ad : PadAddresses}
  {data : Stmt → Wit → ℕ → Bool}

/-- **`Pallas.Layout` from the addresses.** For a packed bridge of the model whose bits
between the pads are `padGap` and whose pad word `i` is at `pallasStart + 256 * i`, the 256
bits at `pallasPad i` are the representative of pad word `i`, after every prefix of the draws
of the schedule. Conditional on `hpad`: the `padTotal` pad words fit the region of `Ad`. -/
theorem Pallas.layout_of_packed
    (Pk : (A.bridge P).Packed P Ad data (fun _ _ => Ad.padGap A.C))
    (hpad : padTotal p ≤ Ad.pallasWords)
    (hA : ∀ i, A.pallasPad i = Ad.pallasStart + 256 * i) : A.Layout P where
  pad := fun x w pads hpre i hi j => by
    have hi' : i < Ad.pallasWords := lt_of_lt_of_le hi ((padList_length_le hpre).trans hpad)
    have hj := j.isLt
    have h1 : Ad.pallasStart ≤ Ad.pallasStart + 256 * i + j := by omega
    have h2 : Ad.pallasStart + 256 * i + j < Ad.quotientStart := by
      simp only [PadAddresses.quotientStart]
      omega
    rw [Pk.rows_bits, hA, runBits_gap _ _ _ _ _ h1 h2, Ad.padGap_earlyPads,
      Ad.padGap_word _ _ hi']

/-- The limbs of the witness slots in the data columns give `column_address`. -/
theorem Pallas.bridge_public (hq : q ≤ 2 ^ 64) (hfolds : p.folds = 2 * A.active)
    (hact : A.active ≤ 2 ^ p.columnsLog) (hlog : p.logBits = p.rowsLog + p.columnsLog)
    (hlimb : ∀ ctx, ∀ l ∈ A.limbs ctx, l.address + l.width ≤ A.active * 2 ^ p.rowsLog) :
    (A.bridge P).Public where
  modulus_le := hq
  folds_eq := hfolds
  active_le := hact
  log_eq := hlog
  column_address := A.columnTerms_address hlimb

/-- The slot values of the model are those of the bits `data` of the witness, when the limbs
are before the first pad. -/
theorem Pallas.values_of_packed {gap : Stmt → Wit →
      List (PadEv (sorts Fp Fq2) (kind p)) → ℕ → Bool}
    (Pk : (A.bridge P).Packed P Ad data gap)
    (hlimb : ∀ ctx, ∀ l ∈ A.limbs ctx, l.address + l.width ≤ Ad.firstBit)
    (ctx : Ctx Stmt Hd Pins) (w : Wit) (s : ℕ) :
    A.values P ctx w s = (slotVal A.limbBits (data ctx.stmt w) (A.limbs ctx) s : Fp) := by
  unfold Pallas.values slotVal
  congr 2
  refine List.map_congr_left fun l hl => ?_
  have hl' := hlimb ctx l (List.mem_of_mem_filter hl)
  congr 1
  refine termSum_congr fun t ht => ?_
  simp only [limbTerms, List.mem_map, List.mem_range] at ht
  obtain ⟨j, hj, rfl⟩ := ht
  exact (Pk.bits ctx.stmt w [] _).trans
    (runBits_data _ _ _ _ _ (by change l.address + j < _; omega))

end Data

/-! ## The prover built at the addresses -/

section Defs

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt Wit Hd Pins : Type} {p : Profile} {q m : ℕ}

variable (Ad : PadAddresses) (words packingLog : ℕ) (coord : F128 → Fin p.lanes → F128)
  (basis dual : Fin p.lanes → F128) (rho : F128) (g : F128ˣ) (X : Quadratic Fq2 q) (active : ℕ)
  (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (limbBits digits slots : ℕ)
  (limbs : Ctx Stmt Hd Pins → List Limb)
  (gate : Ctx Stmt Hd Pins → (Fin p.eqLog → Fp) → Gate Fp)
  (circuit : Ctx Stmt Hd Pins → Circuit F128)
  (gateWeight : Ctx Stmt Hd Pins → List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → ℕ → F128)

/-- The bridge of the model at the addresses without the clear values of rows 2 to 5, 8 and 9:
the words, the column terms and the congruence of `PadAddresses.pallas`. The trees read these
only, so the public root is defined from it. -/
def PadAddresses.pallasBridge₀ : Bridge p words q Fp Fq2 Stmt Wit Hd Pins :=
  Ad.bridge p words packingLog basis X active data (fun _ _ => Ad.padGap C)
    (Ad.pallas p words packingLog basis X active data C limbBits digits slots limbs
      gate).columnTerms
    (Ad.pallas p words packingLog basis X active data C limbBits digits slots limbs
      gate).pallasCong
    (fun _ _ _ => none)

/-- The public data of the tables for the model at the addresses: the leaves of the trees
`Ad.forest` and a circuit given as an argument. -/
def PadAddresses.pallasSource : Source p Fp Fq2 Stmt Hd Pins :=
  (Ad.forest p active g).source
    (Ad.pallasBridge₀ words packingLog basis X active data C limbBits digits slots limbs gate)
    circuit gateWeight bindWeight

/-- The replay data for the model at the addresses, whose public root is that of the trees
`Ad.forest`. -/
@[reducible] def PadAddresses.pallasCompiled : Compiled p Fp Fq2 Stmt Hd Pins :=
  (Ad.forest p active g).compiled
    (Ad.pallasBridge₀ words packingLog basis X active data C limbBits digits slots limbs gate)
    circuit gateWeight bindWeight packingLog coord basis dual rho

end Defs

section Facts

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt Wit Hd Pins : Type} {p : Profile} {q m : ℕ}

/-- What the endpoints for the rows of a bridge ask of the public data, the trees and the packing,
for the bridge of the model `A`, other than the relation and `Bridge.Incoming`, and with
`Pallas.Layout`. No field mentions a reachable state. -/
structure Pallas.Built (P : Compiled p Fp Fq2 Stmt Hd Pins) (Src : Source p Fp Fq2 Stmt Hd Pins)
    (A : Pallas p P.witnessWords q m Fp Fq2 Stmt Wit Hd Pins) (F : Forest p) : Prop where
  /-- The public facts of the tables. -/
  facts : PublicFacts P Src
  /-- The public facts of the bridge. -/
  bridge_public : (A.bridge P).Public
  /-- The leaves of the tables are those of the trees. -/
  leaves : ∀ ctx evs, Src.leaves ctx evs = F.sourceLeaves ((A.bridge P).rows P) ctx evs
  /-- The public root is that of the trees. -/
  root : ∀ ctx evs pt, P.root ctx evs pt = F.root ((A.bridge P).rows P) ctx evs none pt
  /-- The public bounds on the integers. -/
  shape : ((A.bridge P).rows P).Shape
  /-- The public bounds on the trees. -/
  sized : F.Sized ((A.bridge P).rows P)
  /-- The layout of the pads of the trees. -/
  forest : F.Layout P ((A.bridge P).rows P)
  /-- The layout of the pads of rows 11, 12 and 14. -/
  bridge : (A.bridge P).Layout P
  /-- The layout of the pad of the Pallas quotient. -/
  quotient : QuotientLayout P ((A.bridge P).rows P) (A.bridge P).quotientPad
  /-- The layout of the pad words of the Pallas reduction. -/
  pallas : A.Layout P

variable (Ad : PadAddresses) (words packingLog : ℕ) (coord : F128 → Fin p.lanes → F128)
  (basis dual : Fin p.lanes → F128) (rho : F128) (g : F128ˣ) (X : Quadratic Fq2 q) (active : ℕ)
  (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (limbBits digits slots : ℕ)
  (limbs : Ctx Stmt Hd Pins → List Limb)
  (gate : Ctx Stmt Hd Pins → (Fin p.eqLog → Fp) → Gate Fp)
  (circuit : Ctx Stmt Hd Pins → Circuit F128)
  (gateWeight : Ctx Stmt Hd Pins → List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → ℕ → F128)

local notation "𝔄" =>
  (PadAddresses.pallas Ad p words packingLog basis X active data C limbBits digits slots limbs
    gate : Pallas p words q m Fp Fq2 Stmt Wit Hd Pins)

local notation "𝔅₀" =>
  (PadAddresses.pallasBridge₀ Ad words packingLog basis X active data C limbBits digits slots
    limbs gate : Bridge p words q Fp Fq2 Stmt Wit Hd Pins)

local notation "𝔉" => (PadAddresses.forest Ad p active g : Forest p)

local notation "𝒮" =>
  (PadAddresses.pallasSource Ad words packingLog basis g X active data C limbBits digits slots
    limbs gate circuit gateWeight bindWeight : Source p Fp Fq2 Stmt Hd Pins)

local notation "𝒫" =>
  (PadAddresses.pallasCompiled Ad words packingLog coord basis dual rho g X active data C
    limbBits digits slots limbs gate circuit gateWeight bindWeight :
      Compiled p Fp Fq2 Stmt Hd Pins)

local notation "𝔅" => (Pallas.bridge 𝒫 𝔄 : Bridge p words q Fp Fq2 Stmt Wit Hd Pins)

/-- **The public data, the trees and the packing of the prover built at the addresses.** For
the data `PadAddresses.pallas`, the trees `PadAddresses.forest` and the public data
`pallasSource` and `pallasCompiled`: `PublicFacts`, the root identity, `Rows.Shape`,
`Forest.Sized`, and the layouts `Bridge.Layout`, `Pallas.Layout`, `QuotientLayout` and
`Forest.Layout` hold.

Named assumptions. The basis and the packing: `D`, `hl`, `hpk`, `hpacking`, `hend`. Numbers of
the key: `Ft`, `hpad`, `hq`, `hfolds`, `hact`, `hlog`, the limbs `hlimb` and `hcol`, and the
counts `hpc`, `hfold`, `hcount`, `hfoldS`, `hfp`, `hco`. The shape of the circuit: `hshape`. -/
theorem PadAddresses.pallas_built
    (D : DualBasis 128 coord basis dual rho) (hl : p.lanes = 128)
    (hpk : 2 ^ packingLog ≤ p.lanes) (hpacking : packingLog ≤ p.logBits)
    (hend : Ad.endBit ≤ words * 2 ^ packingLog) (Ft : Ad.Fits p active)
    (hpad : padTotal p ≤ Ad.pallasWords) (hq : q ≤ 2 ^ 64) (hfolds : p.folds = 2 * active)
    (hact : active ≤ 2 ^ p.columnsLog) (hlog : p.logBits = p.rowsLog + p.columnsLog)
    (hlimb : ∀ ctx, ∀ l ∈ limbs ctx, l.address + l.width ≤ active * 2 ^ p.rowsLog)
    (hcol : ∀ ctx, ∀ k : Fin p.columns,
      colBound limbBits digits (limbs ctx) k < 2 ^ p.columnBits)
    (hpc : p.columns * p.columnBits + Ad.pallasWords * 256 + p.quotientBits <
      2 ^ p.quotientBits)
    (hfold : 64 + p.rowsLog ≤ p.foldBits)
    (hcount : p.folds * p.foldBits + 256 * p.logBits + p.columns * p.columnBits <
      2 ^ p.quotientBits)
    (hfoldS : p.foldBits ≤ 2 ^ p.rowsLog)
    (hfp : 1 + (p.columns * p.columnBits + Ad.pallasWords * 256 + p.quotientBits) +
      p.quotientBits ≤ 2 * 2 ^ p.rowsLog)
    (hco : 1 + (p.folds * p.foldBits + 256 * p.logBits + p.columns * p.columnBits) +
      p.quotientBits ≤ 2 * 2 ^ p.rowsLog)
    (hshape : ∀ ctx, (circuit ctx).WellFormed p.productLog) :
    Pallas.Built 𝒫 𝒮 𝔄 𝔉 := by
  have Pk : (𝔅).Packed 𝒫 Ad data (fun _ _ => Ad.padGap C) :=
    Ad.pallas_packed 𝒫 D hl hpk hend X active data C limbBits digits slots limbs gate
  have KB : (𝔅).Public := Pallas.bridge_public hq hfolds hact hlog hlimb
  obtain ⟨-, hr2, -, -⟩ := Ad.regions p.foldBits p.columnBits Ft.foldBits_le Ft.columnBits_le
  obtain ⟨-, -, hr3, hr4, -⟩ := Ad.regions_le
  have hpa : ∀ ctx evs, ∀ t ∈ ((𝔅).pallas ctx evs).terms, t.1 < Ad.quotientStart :=
    fun ctx evs => (𝔄).pallas_address
      (fun k => (hr2 k (lt_of_lt_of_eq k.isLt Ft.columns_eq.symm)).trans (hr3.trans hr4))
      (fun i hi => by
        change Ad.pallasStart + 256 * i + 256 ≤ Ad.pallasStart + Ad.pallasWords * 256
        have : i < Ad.pallasWords := hi
        omega) ctx evs
  have hgap : ∀ (x : Stmt) (w : Wit) (pads : List (PadEv (sorts Fp Fq2) (kind p))) (l : Label)
      (u : (kind p l).Pad (sorts Fp Fq2)), QuotientRow l →
      Ad.padGap C (pads ++ [⟨l, u⟩]) = Ad.padGap C pads :=
    fun _ _ pads _ u hl => Ad.padGap_concat C pads hl u
  have Z := Pk.sized Ft KB g hpa (fun ctx evs => (𝔄).pallas_length ctx evs) hfoldS hfp hco
  have Pk₀ : (𝔅₀).Packed 𝒫 Ad data (fun _ _ => Ad.padGap C) :=
    Ad.bridge_packed 𝒫 D hl hpk hend X active data (fun _ _ => Ad.padGap C) _ _ _
  have KB₀ : (𝔅₀).Public := ⟨hq, hfolds, hact, hlog, (𝔄).columnTerms_address hlimb⟩
  have Z₀ := Pk₀.sized Ft KB₀ g hpa (fun ctx evs => (𝔄).pallas_length ctx evs) hfoldS hfp hco
  exact
    { facts := Forest.compiled_publicFacts 𝔉 𝔅₀ circuit gateWeight bindWeight packingLog coord
        basis dual rho D hpacking Z₀ hshape
      bridge_public := KB
      leaves := fun _ _ => rfl
      root := fun _ _ _ => rfl
      shape := Pallas.shape 𝒫 𝔄 KB hcol hpc hfold hcount
      sized := Z
      forest := Pk.forestLayout Ft KB g hpa hgap
      bridge := Pk.bridgeLayout Ft
      quotient := Pk.quotientLayout Ft hpa hgap
      pallas := Pallas.layout_of_packed Pk hpad fun _ => rfl }

end Facts

end PQZcash.Hinoki.ZK.Recovery
