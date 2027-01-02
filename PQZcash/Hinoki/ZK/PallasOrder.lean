module

public import PQZcash.Hinoki.ZK.PallasLayout

@[expose] public section

/-!
# The model of the Pallas side at the pad addresses, for any order of the pad words

`PallasLayout.lean` places pad word `i` of the Pallas reduction, in the order of the draws, at
`pallasStart + 256 * i`, and lists its terms at place `i` of the Pallas congruence. The Rust
places the words in another order and lists their terms by address. This file takes the order
as a parameter, proves for every order what `PallasLayout.lean` proves for the order of the
draws, and defines the order of the Rust.

## Results

* `PadOrder n`: an order of the pad words in a region of `n` slots. `slot i` is the slot of pad
  word `i` of the draws, `word r` the pad word at slot `r`; `slot` maps `0 … n - 1` into itself
  and `word` undoes it. `PadOrder.exists_slot`: then every slot holds one pad word, so the
  order is a rearrangement of the region. `PadOrder.draws`: the order of the draws.
* `PadAddresses.padGapAt`, `PadAddresses.pallasAt`, `pallasBridge₀At`, `pallasSourceAt`,
  `pallasCompiledAt`: the bits of the pad words, the data `Pallas`, the public data and the
  replay data of `PallasLayout.lean`, with slot `r` of the region holding pad word `word r`,
  `pallasPad i = pallasStart + 256 * slot i`, and the terms of pad word `word r` at place `r`
  of the Pallas congruence (`Pallas.padAt`). At `PadOrder.draws` they are the definitions of
  `PallasLayout.lean` (`padGapAt_draws`, `pallasAt_draws`, `pallasSourceAt_draws`,
  `pallasCompiledAt_draws`).
* `PadAddresses.pallasAt_bridgeTerms`: **for every order the terms of the pad words are listed
  by address**: place `r` has the 256 bits at `pallasStart + 256 * r` with the weight of the
  pad word `word r`. `PadAddresses.pallas_bridgeTerms`: at the order of the draws place `i` has
  the terms of pad word `i`. `PadAddresses.pallasAt_bridgeTerms_addresses`: the list of the
  addresses does not depend on the order.
* `PadAddresses.pallasAt_pallasCong_sorted`: **the terms of the Pallas congruence are in
  strictly increasing address, for every order and every log**, for addresses with
  `PadAddresses.Fits`. The congruence has no tree of its own. Its terms are leaves of the trees
  of its three fingerprints, in this order, by the definitions `Cong.fingerprint` and
  `Cong.leaves`.
* `PadAddresses.pallasAt_built`: **`Pallas.Built` for the prover built at the addresses with any
  order**, from the hypotheses of `PadAddresses.pallas_built` and no other.
* `rustSlots p`: the word index that the Rust gives each pad word of the profile `p`, listed in
  the order of the draws. `length_rustSlots`: there are `padTotal p` of them.
* `rustSlots_perm`, `Profile.Shaped.rustSlots_perm`: **for every profile whose groups have a
  factor the indices `rustSlots p` are a rearrangement of `0 … padTotal p - 1`**.
* `rustLayoutWords p`: a transcription of the Rust's `Layout::words`, with `rustArity`, a
  transcription of the Rust's `arity`, for the rounds of the product sumcheck.
  `rustLayoutWords_eq_padTotal`: it is `padTotal p` when the groups have a factor and, with
  batched products, `p.batchRounds = rustArity p.products`.
  `rustSlots` counts the rounds by `p.batchRounds`, so it is the Rust's arithmetic for such
  profiles only.
* `rustOrder p n`: the order `rustSlots p` as a `PadOrder n`, for a region of
  `n ≥ padTotal p` slots. `rustOrder_word_rustSlots`: its place `(rustSlots p)[i]` holds pad
  word `i` of the draws. `rustSlots_of_single`: **with one group of two factors the list
  `rustSlots` is the order of the draws.**

## The order of the Rust

Read in `proof/reductions/masked_pallas.rs`, `proof/reductions/pallas_gate_sumcheck/mod.rs`,
`proof/reductions/sumcheck.rs` and `pcs/bitz/mod.rs` of zakura-core at `8fd5d966`.

* A masked message takes the next word from `0` (`Exchange::private`, `masked_pallas.rs:203-210`;
  the counter has `1 + degree * rounds + terminals` values, `Layout::new`, `:35-43`). The
  messages are the linear message (`reduce`, `:398`), `degree` for each gate round and one for
  each terminal factor (`reduce_masked`, `pallas_gate_sumcheck/mod.rs:198-229`).
* Product `i`, in the order of the calls of `Exchange::mul`, has its words from
  `product_start(i) = messages + stride * i` (`:58-60`, `:240-251`), with a stride of three
  words when the products are batched and six otherwise (`product_stride`, `:50-56`).
* With batched products, round `t` of the product sumcheck has the words `batch_start + 2 * t`
  and `batch_start + 2 * t + 1`, and the last product with its sacrifice the six words from
  `batch_start + 2 * rounds`, where `batch_start = product_start(products)` and
  `rounds = arity(products)`, the least `k` with `products ≤ 2 ^ k`
  (`check_batched_products`, `:304-366`; `arity`, `sumcheck.rs:16-18`). The model counts the
  rounds by the field `p.batchRounds`.
* The third word of each triple is the product of the first two, at the indices above
  (`prepare`, `:85-98`), and the layout has `product_start(products)` words, with
  `2 * arity(products) + 6` more when the products are batched (`words`, `:76-83`).
* Word `i` is at `pallas_start + 256 * i` in the committed bits (`pcs/bitz/mod.rs:200-207`).
* The Pallas congruence lists the terms of the pad words by word index, the 256 terms of word
  `i` at `pallas_start + 256 * i`, after the pad bits of the column sums and without the words
  of weight zero (`pallas_bridge`, `pcs/bitz/mod.rs:325-358`). The congruence has no tree of
  its own. The trees of its three fingerprints have a factor for each term, in the order of
  this list (`fingerprint_bridge`, `:360-415`; `congruence`, `:303-312`), and leaf `k` of a
  tree is factor `k` (`Tree`, `:570-640`). So the order of the words is the order of leaves
  that the commitment and the openings carry, not only of addresses.

The calls come in the order of the steps of the model: `groupSteps` is the loop of
`reduce_masked` over a group, a factor and then for each further factor the factor and the
product that joins it. So the two orders differ only in where the words of the products are:
the model has the three (six) words of a product after the factor that it joins, the Rust
after all the messages.

## What is not shown

That the Rust prover is the model at `pallasAt (rustOrder …)`. Three things are readings of the
Rust, not theorems about it: that `rustSlots p` is the Rust's index arithmetic (for profiles
with `p.batchRounds = rustArity p.products`), and `rustArity` and `rustLayoutWords` the Rust's
`arity` and `Layout::words`; that the Rust's weight of word `r` is the model's weight of the
pad word of the draws at slot `r`; and that the Rust lists the terms by word index with leaf
`k` of a tree at factor `k`.

What is a theorem is on the Lean side. For every order the model's terms of the Pallas
congruence are in the order of the addresses, under `PadAddresses.Fits`
(`PadAddresses.pallasAt_pallasCong_sorted`), and the place with the index `(rustSlots p)[i]`
has the weight of draw word `i`. That the leaves of the three fingerprint trees have the order
of these terms follows by the definitions `Cong.fingerprint` and `Cong.leaves`; no separate
theorem states it. The model is of the designed prover with placement S.
-/

namespace PQZcash.Hinoki.ZK.Recovery

open PQZcash.Oracle PQZcash.Fields Schedule Checks

/-! ## Orders of the pad words -/

/-- **An order of the pad words of the Pallas reduction in a region of `n` slots of 256 bits.**
`slot i` is the slot of pad word `i`, counted in the order of the draws, and `word r` is the pad
word at slot `r`. `slot` maps the first `n` numbers into themselves and `word` undoes it there,
so each pad word has one slot and each slot one pad word (`PadOrder.exists_slot`). Nothing is
asked beyond `n`. -/
structure PadOrder (n : ℕ) where
  /-- The slot of pad word `i` of the draws. -/
  slot : ℕ → ℕ
  /-- The pad word at slot `r`. -/
  word : ℕ → ℕ
  /-- A pad word of the region has a slot of the region. -/
  slot_lt : ∀ i, i < n → slot i < n
  /-- The pad word at the slot of pad word `i` is `i`. -/
  word_slot : ∀ i, i < n → word (slot i) = i

namespace PadOrder

variable {n : ℕ}

/-- The order of the draws: pad word `i` is at slot `i`. -/
def draws (n : ℕ) : PadOrder n where
  slot := fun i => i
  word := fun r => r
  slot_lt := fun _ h => h
  word_slot := fun _ _ => rfl

/-- Two pad words of the region have different slots. -/
theorem slot_inj (O : PadOrder n) {i j : ℕ} (hi : i < n) (hj : j < n)
    (h : O.slot i = O.slot j) : i = j := by
  rw [← O.word_slot i hi, h, O.word_slot j hj]

/-- **Every slot of the region holds a pad word of the region**: an order is a rearrangement of
the `n` slots. -/
theorem exists_slot (O : PadOrder n) {r : ℕ} (hr : r < n) : ∃ i, i < n ∧ O.slot i = r := by
  let f : Fin n → Fin n := fun i => ⟨O.slot i, O.slot_lt i i.isLt⟩
  have hf : Function.Injective f := fun a b h =>
    Fin.ext (O.slot_inj a.isLt b.isLt (congrArg Fin.val h))
  obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.mp hf ⟨r, hr⟩
  exact ⟨i, i.isLt, congrArg Fin.val hi⟩

/-- The slot of the pad word at slot `r` is `r`, and that pad word is of the region. -/
theorem slot_word (O : PadOrder n) {r : ℕ} (hr : r < n) :
    O.word r < n ∧ O.slot (O.word r) = r := by
  obtain ⟨i, hi, rfl⟩ := O.exists_slot hr
  rw [O.word_slot i hi]
  exact ⟨hi, rfl⟩

/-- Two orders with the same slots and the same pad words are the same order. -/
theorem ext_fun {O O' : PadOrder n} (hs : O.slot = O'.slot) (hw : O.word = O'.word) :
    O = O' := by
  cases O
  cases O'
  cases hs
  cases hw
  rfl

/-- The order that a list `L` of the slots gives: pad word `i` is at slot `L[i]`. The list is a
rearrangement of `0 … k - 1`, and the pad words from `k` on keep their slots. -/
def ofPerm (n : ℕ) (L : List ℕ) {k : ℕ} (h : L.Perm (List.range k)) (hk : k ≤ n) :
    PadOrder n where
  slot := fun i => L.getD i i
  word := fun r => if r ∈ L then L.idxOf r else r
  slot_lt := fun i hi => by
    have hlen : L.length = k := h.length_eq.trans List.length_range
    by_cases hik : i < L.length
    · rw [List.getD_eq_getElem _ _ hik]
      exact lt_of_lt_of_le (List.mem_range.mp (h.mem_iff.mp (List.getElem_mem hik))) hk
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hik)]
      exact hi
  word_slot := fun i _ => by
    have hlen : L.length = k := h.length_eq.trans List.length_range
    have hnd : L.Nodup := h.nodup_iff.mpr List.nodup_range
    by_cases hik : i < L.length
    · rw [List.getD_eq_getElem _ _ hik, ite_eq_left (List.getElem_mem hik)]
      exact hnd.idxOf_getElem i hik
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hik)]
      have hni : i ∉ L := fun hm => by
        have := List.mem_range.mp (h.mem_iff.mp hm)
        omega
      rw [ite_eq_right hni]

/-- The slot of a pad word of the list. -/
theorem ofPerm_slot (n : ℕ) (L : List ℕ) {k : ℕ} (h : L.Perm (List.range k)) (hk : k ≤ n)
    {i : ℕ} (hi : i < L.length) : (ofPerm n L h hk).slot i = L[i] :=
  List.getD_eq_getElem _ _ hi

/-- The order of the list `0, 1, …, k - 1` is the order of the draws. -/
theorem ofPerm_range (n k : ℕ) (hk : k ≤ n) :
    ofPerm n (List.range k) (List.Perm.refl _) hk = draws n := by
  refine ext_fun (funext fun i => ?_) (funext fun r => ?_)
  · change (List.range k).getD i i = i
    by_cases hik : i < (List.range k).length
    · rw [List.getD_eq_getElem _ _ hik, List.getElem_range]
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hik)]
  · change (if r ∈ List.range k then (List.range k).idxOf r else r) = r
    by_cases hr : r ∈ List.range k
    · rw [ite_eq_left hr]
      have hr' : r < (List.range k).length := by
        rw [List.length_range]
        exact List.mem_range.mp hr
      have := List.nodup_range.idxOf_getElem r hr'
      rw [List.getElem_range] at this
      exact this
    · rw [ite_eq_right hr]

end PadOrder

/-! ## The bits of the pad words and the data at the addresses, for an order -/

section Data

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt Wit Hd Pins : Type} {p : Profile} {q m : ℕ}

/-- The bits between the pads of the rounds and the pads of the quotients, for the order `O` of
the pad words: bit `j` of the canonical representative of the pad word at slot `r` is at
`pallasStart + 256 * r + j`. The bits outside this region are zero. `PadAddresses.padGap` is the
case of the order of the draws. -/
def PadAddresses.padGapAt (Ad : PadAddresses) (O : PadOrder Ad.pallasWords) (C : Canon Fp m)
    (pads : List (PadEv (sorts Fp Fq2) (kind p))) (a : ℕ) : Bool :=
  if Ad.pallasStart ≤ a ∧ a < Ad.quotientStart then
    (BitVec.ofNat 256 (C.val (padVec pads (O.word ((a - Ad.pallasStart) / 256))))).getLsbD
      ((a - Ad.pallasStart) % 256)
  else false

/-- At the order of the draws `padGapAt` is `padGap`. -/
theorem PadAddresses.padGapAt_draws (Ad : PadAddresses) (C : Canon Fp m)
    (pads : List (PadEv (sorts Fp Fq2) (kind p))) :
    Ad.padGapAt (PadOrder.draws _) C pads = Ad.padGap C pads :=
  rfl

/-- `padGapAt` does not read the draws of rows 15 to 17. -/
theorem PadAddresses.padGapAt_concat (Ad : PadAddresses) (O : PadOrder Ad.pallasWords)
    (C : Canon Fp m) (pads : List (PadEv (sorts Fp Fq2) (kind p))) {l : Label}
    (hl : QuotientRow l) (u : (kind p l).Pad (sorts Fp Fq2)) :
    Ad.padGapAt O C (pads ++ [⟨l, u⟩]) = Ad.padGapAt O C pads := by
  funext a
  simp only [PadAddresses.padGapAt, padVec, padList_concat_quotient pads hl u]

/-- `padGapAt` reads the draws of rows 1 to 17 only. -/
theorem PadAddresses.padGapAt_earlyPads (Ad : PadAddresses) (O : PadOrder Ad.pallasWords)
    (C : Canon Fp m) (pads : List (PadEv (sorts Fp Fq2) (kind p))) :
    Ad.padGapAt O C (earlyPads pads) = Ad.padGapAt O C pads := by
  funext a
  simp only [PadAddresses.padGapAt, padVec, padList_earlyPads]

/-- The bits of slot `r` in `padGapAt` are those of the pad word at that slot. -/
theorem PadAddresses.padGapAt_slot (Ad : PadAddresses) (O : PadOrder Ad.pallasWords)
    (C : Canon Fp m) (pads : List (PadEv (sorts Fp Fq2) (kind p))) {r : ℕ}
    (hr : r < Ad.pallasWords) (j : Fin 256) :
    Ad.padGapAt O C pads (Ad.pallasStart + 256 * r + j) =
      (BitVec.ofNat 256 (C.val (padVec pads (O.word r)))).getLsbD j := by
  have hj := j.isLt
  have h1 : Ad.pallasStart ≤ Ad.pallasStart + 256 * r + j ∧
      Ad.pallasStart + 256 * r + j < Ad.quotientStart := by
    simp only [PadAddresses.quotientStart]
    omega
  have h2 : (Ad.pallasStart + 256 * r + j - Ad.pallasStart) / 256 = r := by omega
  have h3 : (Ad.pallasStart + 256 * r + j - Ad.pallasStart) % 256 = j := by omega
  rw [PadAddresses.padGapAt, ite_eq_left h1, h2, h3]

/-- **The bits of pad word `i` in `padGapAt`** are at its slot: at `pallasStart + 256 * slot i`,
for every pad word of the region. -/
theorem PadAddresses.padGapAt_word (Ad : PadAddresses) (O : PadOrder Ad.pallasWords)
    (C : Canon Fp m) (pads : List (PadEv (sorts Fp Fq2) (kind p))) {i : ℕ}
    (hi : i < Ad.pallasWords) (j : Fin 256) :
    Ad.padGapAt O C pads (Ad.pallasStart + 256 * O.slot i + j) =
      (BitVec.ofNat 256 (C.val (padVec pads i))).getLsbD j := by
  rw [Ad.padGapAt_slot O C pads (O.slot_lt i hi) j, O.word_slot i hi]

/-- The data of the model at the addresses `Ad` for the order `O` of the pad words:
`PadAddresses.pallas` with the bits `padGapAt O` of the pad words, pad word `i` at
`pallasStart + 256 * O.slot i`, and the terms of pad word `O.word r` at place `r` of the Pallas
congruence. So the terms are listed by slot, which is by address (`pallasAt_bridgeTerms`), as
`pallas_bridge` lists them (`pcs/bitz/mod.rs:346-356`, read at `8fd5d966`). -/
def PadAddresses.pallasAt (Ad : PadAddresses) (O : PadOrder Ad.pallasWords) (p : Profile)
    (words packingLog : ℕ) (basis : Fin p.lanes → F128) (X : Quadratic Fq2 q) (active : ℕ)
    (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (limbBits digits slots : ℕ)
    (limbs : Ctx Stmt Hd Pins → List Limb)
    (gate : Ctx Stmt Hd Pins → (Fin p.eqLog → Fp) → Gate Fp) :
    Pallas p words q m Fp Fq2 Stmt Wit Hd Pins where
  words := fun x w pads =>
    packWords basis packingLog words
      (runBits Ad X (data x w) (Ad.padGapAt O C pads) (pfold pads) (qfold pads))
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
  pallasPad := fun i => Ad.pallasStart + 256 * O.slot i
  padAt := O.word
  padAt_lt := fun _ hr => (O.slot_word hr).1
  padAt_inj := fun _ hr _ hr' h =>
    ((O.slot_word hr).2.symm.trans (congrArg O.slot h)).trans (O.slot_word hr').2

/-- **At the order of the draws `pallasAt` is `PadAddresses.pallas`.** -/
theorem PadAddresses.pallasAt_draws (Ad : PadAddresses) (p : Profile) (words packingLog : ℕ)
    (basis : Fin p.lanes → F128) (X : Quadratic Fq2 q) (active : ℕ)
    (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (limbBits digits slots : ℕ)
    (limbs : Ctx Stmt Hd Pins → List Limb)
    (gate : Ctx Stmt Hd Pins → (Fin p.eqLog → Fp) → Gate Fp) :
    Ad.pallasAt (PadOrder.draws _) p words packingLog basis X active data C limbBits digits
        slots limbs gate =
      Ad.pallas p words packingLog basis X active data C limbBits digits slots limbs gate :=
  rfl

/-- **The bridge of the model at the addresses is packed, for every order**: its committed bits
are `runBits` with the bits `padGapAt O` between the pads. -/
theorem PadAddresses.pallasAt_packed (Ad : PadAddresses) (O : PadOrder Ad.pallasWords)
    (P : Compiled p Fp Fq2 Stmt Hd Pins)
    (D : DualBasis 128 P.coord P.basis P.dual P.rho) (hl : p.lanes = 128)
    (hpk : 2 ^ P.packingLog ≤ p.lanes) (hend : Ad.endBit ≤ P.witnessWords * 2 ^ P.packingLog)
    (X : Quadratic Fq2 q) (active : ℕ) (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m)
    (limbBits digits slots : ℕ) (limbs : Ctx Stmt Hd Pins → List Limb)
    (gate : Ctx Stmt Hd Pins → (Fin p.eqLog → Fp) → Gate Fp) :
    ((Ad.pallasAt O p P.witnessWords P.packingLog P.basis X active data C limbBits digits slots
      limbs gate).bridge P).Packed P Ad data (fun _ _ => Ad.padGapAt O C) :=
  Ad.bridge_packed P D hl hpk hend X active data (fun _ _ => Ad.padGapAt O C) _ _ _

/-! ## The terms of the Pallas congruence are listed by address, for every order -/

/-- The addresses of the signed bits are `s`, `s + 1`, … in this order. -/
theorem signedBits_addresses {K : Type} [CommRing K] (s : ℕ) (w : K) {n : ℕ} (b : BitVec n) :
    (signedBits s w b).map Prod.fst = List.range' s n := by
  apply List.ext_getElem
  · simp [signedBits]
  · intro i h₁ h₂
    simp [signedBits]

/-- The addresses of the terms of `k` words of 256 bits from `s` are the `256 * k` addresses
from `s`, in order. -/
theorem wordTerms_addresses {K : Type} [CommRing K] (s : ℕ) (c : ℕ → K) (k : ℕ) :
    ((List.range k).flatMap fun r =>
        signedBits (s + 256 * r) (c r) (0 : BitVec 256)).map Prod.fst =
      List.range' s (256 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, ih, List.flatMap_singleton,
      signedBits_addresses, Nat.mul_succ, List.range'_append_1]

/-- The canonical terms keep the order of the terms: their addresses are a sublist of the
addresses of the terms. -/
theorem canonTerms_addresses {K : Type} [CommRing K] {m : ℕ} (C : Canon K m)
    (ts : List (ℕ × K)) : ((C.terms ts).map Prod.fst).Sublist (ts.map Prod.fst) := by
  induction ts with
  | nil => exact List.Sublist.refl _
  | cons t ts ih =>
    simp only [Canon.terms, List.filterMap_cons, List.map_cons] at ih ⊢
    by_cases h0 : C.val t.2 = 0
    · simp only [h0, ↓reduceIte]
      exact ih.cons _
    · simp only [h0, ↓reduceIte, List.map_cons]
      exact ih.cons_cons _

/-- **The terms of the bridge of the model at an order are listed by address.** After the pad
bits of the column sums, place `r` of the list has the 256 bits at `pallasStart + 256 * r`,
slot `r` of the pad region, with minus the weight in the final claim `a` of the pad word
`O.word r` that the order has at this slot. The draw order of the pad words does not enter the
order of the list. -/
theorem PadAddresses.pallasAt_bridgeTerms (Ad : PadAddresses) (O : PadOrder Ad.pallasWords)
    (p : Profile) (words packingLog : ℕ) (basis : Fin p.lanes → F128) (X : Quadratic Fq2 q)
    (active : ℕ) (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (limbBits digits slots : ℕ)
    (limbs : Ctx Stmt Hd Pins → List Limb)
    (gate : Ctx Stmt Hd Pins → (Fin p.eqLog → Fp) → Gate Fp)
    (masked : Xor.Words fun _ : Fin p.columns => p.columnBits) (a : Affine Fp) :
    (Ad.pallasAt O p words packingLog basis X active data C limbBits digits slots limbs
        gate).bridgeTerms masked a =
      (List.finRange p.columns).flatMap (fun k : Fin p.columns =>
          signedBits (Ad.columnPad k) (((2 : Fp) ^ limbBits) ^ (k : ℕ)) (masked k)) ++
        (List.range Ad.pallasWords).flatMap fun r =>
          signedBits (Ad.pallasStart + 256 * r) (-(a.weight (O.word r))) (0 : BitVec 256) := by
  refine congrArg _ (List.flatMap_congr fun r hr => ?_)
  change signedBits (Ad.pallasStart + 256 * O.slot (O.word r)) _ _ = _
  rw [(O.slot_word (List.mem_range.mp hr)).2]
  rfl

/-- **At the order of the draws the terms of pad word `i` are at place `i`**, at
`pallasStart + 256 * i`: the list of `PadAddresses.pallas` is by draw word and by address. -/
theorem PadAddresses.pallas_bridgeTerms (Ad : PadAddresses) (p : Profile)
    (words packingLog : ℕ) (basis : Fin p.lanes → F128) (X : Quadratic Fq2 q) (active : ℕ)
    (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (limbBits digits slots : ℕ)
    (limbs : Ctx Stmt Hd Pins → List Limb)
    (gate : Ctx Stmt Hd Pins → (Fin p.eqLog → Fp) → Gate Fp)
    (masked : Xor.Words fun _ : Fin p.columns => p.columnBits) (a : Affine Fp) :
    (Ad.pallas p words packingLog basis X active data C limbBits digits slots limbs
        gate).bridgeTerms masked a =
      (List.finRange p.columns).flatMap (fun k : Fin p.columns =>
          signedBits (Ad.columnPad k) (((2 : Fp) ^ limbBits) ^ (k : ℕ)) (masked k)) ++
        (List.range Ad.pallasWords).flatMap fun i =>
          signedBits (Ad.pallasStart + 256 * i) (-(a.weight i)) (0 : BitVec 256) :=
  rfl

/-- **The addresses of the terms of the bridge, for every order**: the pad bits of the column
sums in the order of the columns, then every bit of the region of the Pallas pads, from
`pallasStart`, in the order of the addresses. The right side does not mention the order. -/
theorem PadAddresses.pallasAt_bridgeTerms_addresses (Ad : PadAddresses)
    (O : PadOrder Ad.pallasWords) (p : Profile) (words packingLog : ℕ)
    (basis : Fin p.lanes → F128) (X : Quadratic Fq2 q) (active : ℕ)
    (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (limbBits digits slots : ℕ)
    (limbs : Ctx Stmt Hd Pins → List Limb)
    (gate : Ctx Stmt Hd Pins → (Fin p.eqLog → Fp) → Gate Fp)
    (masked : Xor.Words fun _ : Fin p.columns => p.columnBits) (a : Affine Fp) :
    ((Ad.pallasAt O p words packingLog basis X active data C limbBits digits slots limbs
        gate).bridgeTerms masked a).map Prod.fst =
      (List.finRange p.columns).flatMap
          (fun k : Fin p.columns => List.range' (Ad.columnPad k) p.columnBits) ++
        List.range' Ad.pallasStart (256 * Ad.pallasWords) := by
  rw [Ad.pallasAt_bridgeTerms, List.map_append, wordTerms_addresses, List.map_flatMap]
  simp only [signedBits_addresses]

/-- **The terms of the Pallas congruence of the model are in strictly increasing address, for
every order of the pad words and on every log.** The Rust lists the terms by address too
(`pallas_bridge`, `pcs/bitz/mod.rs:325-358`, read at `8fd5d966`). The statement is about the
terms of the congruence, which has no tree of its own. The leaves of these terms in the trees
of its three fingerprints have the same order by the definitions `Cong.fingerprint` and
`Cong.leaves`; no separate theorem states it. Conditional on `Ft`: the columns of `Ad` are
those of the profile and a column sum has at most 64 pad bits. -/
theorem PadAddresses.pallasAt_pallasCong_sorted (Ad : PadAddresses)
    (O : PadOrder Ad.pallasWords) (p : Profile) (words packingLog : ℕ)
    (basis : Fin p.lanes → F128) (X : Quadratic Fq2 q) (active : ℕ)
    (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (limbBits digits slots : ℕ)
    (limbs : Ctx Stmt Hd Pins → List Limb)
    (gate : Ctx Stmt Hd Pins → (Fin p.eqLog → Fp) → Gate Fp) (Ft : Ad.Fits p active)
    (ctx : Ctx Stmt Hd Pins) (evs : List (Event p Fp Fq2)) :
    (((Ad.pallasAt O p words packingLog basis X active data C limbBits digits slots limbs
        gate).pallasCong ctx evs).terms.map Prod.fst).Pairwise (· < ·) := by
  cases hout : ((Ad.pallasAt O p words packingLog basis X active data C limbBits digits slots
      limbs gate).state ctx evs).out with
  | none =>
    rw [Pallas.pallasCong, hout]
    exact List.Pairwise.nil
  | some a =>
    rw [Pallas.pallasCong, hout]
    refine List.Pairwise.sublist (canonTerms_addresses _ _) ?_
    rw [Ad.pallasAt_bridgeTerms_addresses]
    obtain ⟨-, hr2, -, -⟩ := Ad.regions p.foldBits p.columnBits Ft.foldBits_le Ft.columnBits_le
    obtain ⟨-, -, hr3, -, -⟩ := Ad.regions_le
    have hcb := Ft.columnBits_le
    refine List.pairwise_append.mpr ⟨List.pairwise_flatMap.mpr ⟨fun k _ => ?_, ?_⟩,
      List.pairwise_lt_range', fun x hx y hy => ?_⟩
    · exact List.pairwise_lt_range'
    · refine List.Pairwise.imp (fun {k₁ k₂} hk => ?_) (List.pairwise_lt_finRange p.columns)
      intro x hx y hy
      have h1 := (List.mem_range'_1.mp hx).2
      have h2 := (List.mem_range'_1.mp hy).1
      have hk' : (k₁ : ℕ) < k₂ := hk
      simp only [PadAddresses.columnPad] at h1 h2
      omega
    · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hx
      have h1 := (List.mem_range'_1.mp hk).2
      have h2 := (List.mem_range'_1.mp hy).1
      have h3 := hr2 k (lt_of_lt_of_eq k.isLt Ft.columns_eq.symm)
      omega

variable {P : Compiled p Fp Fq2 Stmt Hd Pins}
  {A : Pallas p P.witnessWords q m Fp Fq2 Stmt Wit Hd Pins} {Ad : PadAddresses}
  {data : Stmt → Wit → ℕ → Bool}

/-- **`Pallas.Layout` from the addresses, for every order.** For a packed bridge of the model
whose bits between the pads are `padGapAt O` and whose pad word `i` is at
`pallasStart + 256 * O.slot i`, the 256 bits at `pallasPad i` are the representative of pad word
`i`, after every prefix of the draws of the schedule. Conditional on `hpad`: the `padTotal` pad
words fit the region of `Ad`. -/
theorem Pallas.layout_of_packedAt (O : PadOrder Ad.pallasWords)
    (Pk : (A.bridge P).Packed P Ad data (fun _ _ => Ad.padGapAt O A.C))
    (hpad : padTotal p ≤ Ad.pallasWords)
    (hA : ∀ i, A.pallasPad i = Ad.pallasStart + 256 * O.slot i) : A.Layout P where
  pad := fun x w pads hpre i hi j => by
    have hi' : i < Ad.pallasWords := lt_of_lt_of_le hi ((padList_length_le hpre).trans hpad)
    have hs := O.slot_lt i hi'
    have hj := j.isLt
    have h1 : Ad.pallasStart ≤ Ad.pallasStart + 256 * O.slot i + j := by omega
    have h2 : Ad.pallasStart + 256 * O.slot i + j < Ad.quotientStart := by
      simp only [PadAddresses.quotientStart]
      omega
    rw [Pk.rows_bits, hA, runBits_gap _ _ _ _ _ h1 h2, Ad.padGapAt_earlyPads,
      Ad.padGapAt_word O _ _ hi']

end Data

/-! ## The prover built at the addresses, for an order -/

section Defs

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt Wit Hd Pins : Type} {p : Profile} {q m : ℕ}

variable (Ad : PadAddresses) (O : PadOrder Ad.pallasWords) (words packingLog : ℕ)
  (coord : F128 → Fin p.lanes → F128)
  (basis dual : Fin p.lanes → F128) (rho : F128) (g : F128ˣ) (X : Quadratic Fq2 q) (active : ℕ)
  (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (limbBits digits slots : ℕ)
  (limbs : Ctx Stmt Hd Pins → List Limb)
  (gate : Ctx Stmt Hd Pins → (Fin p.eqLog → Fp) → Gate Fp)
  (circuit : Ctx Stmt Hd Pins → Circuit F128)
  (gateWeight : Ctx Stmt Hd Pins → List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → ℕ → F128)

/-- `PadAddresses.pallasBridge₀` for the order `O`: the words, the column terms and the
congruence of `PadAddresses.pallasAt`, without clear values. -/
def PadAddresses.pallasBridge₀At : Bridge p words q Fp Fq2 Stmt Wit Hd Pins :=
  Ad.bridge p words packingLog basis X active data (fun _ _ => Ad.padGapAt O C)
    (Ad.pallasAt O p words packingLog basis X active data C limbBits digits slots limbs
      gate).columnTerms
    (Ad.pallasAt O p words packingLog basis X active data C limbBits digits slots limbs
      gate).pallasCong
    (fun _ _ _ => none)

/-- `PadAddresses.pallasSource` for the order `O`: the public data of the tables for the model
at the addresses, with the leaves of the trees `Ad.forest`. -/
def PadAddresses.pallasSourceAt : Source p Fp Fq2 Stmt Hd Pins :=
  (Ad.forest p active g).source
    (Ad.pallasBridge₀At O words packingLog basis X active data C limbBits digits slots limbs
      gate)
    circuit gateWeight bindWeight

/-- `PadAddresses.pallasCompiled` for the order `O`: the replay data for the model at the
addresses, whose public root is that of the trees `Ad.forest`. -/
@[reducible] def PadAddresses.pallasCompiledAt : Compiled p Fp Fq2 Stmt Hd Pins :=
  (Ad.forest p active g).compiled
    (Ad.pallasBridge₀At O words packingLog basis X active data C limbBits digits slots limbs
      gate)
    circuit gateWeight bindWeight packingLog coord basis dual rho

/-- At the order of the draws `pallasSourceAt` is `PadAddresses.pallasSource`. -/
theorem PadAddresses.pallasSourceAt_draws :
    (Ad.pallasSourceAt (PadOrder.draws _) words packingLog basis g X active data C limbBits
        digits slots limbs gate circuit gateWeight bindWeight :
          Source p Fp Fq2 Stmt Hd Pins) =
      Ad.pallasSource words packingLog basis g X active data C limbBits digits slots limbs gate
        circuit gateWeight bindWeight :=
  rfl

/-- At the order of the draws `pallasCompiledAt` is `PadAddresses.pallasCompiled`. -/
theorem PadAddresses.pallasCompiledAt_draws :
    (Ad.pallasCompiledAt (PadOrder.draws _) words packingLog coord basis dual rho g X active
        data C limbBits digits slots limbs gate circuit gateWeight bindWeight :
          Compiled p Fp Fq2 Stmt Hd Pins) =
      Ad.pallasCompiled words packingLog coord basis dual rho g X active data C limbBits digits
        slots limbs gate circuit gateWeight bindWeight :=
  rfl

end Defs

section Facts

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt Wit Hd Pins : Type} {p : Profile} {q m : ℕ}

variable (Ad : PadAddresses) (O : PadOrder Ad.pallasWords) (words packingLog : ℕ)
  (coord : F128 → Fin p.lanes → F128)
  (basis dual : Fin p.lanes → F128) (rho : F128) (g : F128ˣ) (X : Quadratic Fq2 q) (active : ℕ)
  (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (limbBits digits slots : ℕ)
  (limbs : Ctx Stmt Hd Pins → List Limb)
  (gate : Ctx Stmt Hd Pins → (Fin p.eqLog → Fp) → Gate Fp)
  (circuit : Ctx Stmt Hd Pins → Circuit F128)
  (gateWeight : Ctx Stmt Hd Pins → List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt Hd Pins → List (Event p Fp Fq2) → ℕ → F128)

local notation "𝔄" =>
  (PadAddresses.pallasAt Ad O p words packingLog basis X active data C limbBits digits slots
    limbs gate : Pallas p words q m Fp Fq2 Stmt Wit Hd Pins)

local notation "𝔅₀" =>
  (PadAddresses.pallasBridge₀At Ad O words packingLog basis X active data C limbBits digits
    slots limbs gate : Bridge p words q Fp Fq2 Stmt Wit Hd Pins)

local notation "𝔉" => (PadAddresses.forest Ad p active g : Forest p)

local notation "𝒮" =>
  (PadAddresses.pallasSourceAt Ad O words packingLog basis g X active data C limbBits digits
    slots limbs gate circuit gateWeight bindWeight : Source p Fp Fq2 Stmt Hd Pins)

local notation "𝒫" =>
  (PadAddresses.pallasCompiledAt Ad O words packingLog coord basis dual rho g X active data C
    limbBits digits slots limbs gate circuit gateWeight bindWeight :
      Compiled p Fp Fq2 Stmt Hd Pins)

local notation "𝔅" => (Pallas.bridge 𝒫 𝔄 : Bridge p words q Fp Fq2 Stmt Wit Hd Pins)

/-- **The public data, the trees and the packing of the prover built at the addresses, for
every order of the pad words.** `PadAddresses.pallas_built` with the order `O` as a parameter:
for the data `pallasAt O`, the trees `PadAddresses.forest` and the public data `pallasSourceAt O`
and `pallasCompiledAt O`, the facts of `Pallas.Built` hold. The hypotheses are those of
`pallas_built`, word for word; the order adds none. What the proof uses of the order: every pad
word of the region has its slot in the region (`PadOrder.slot_lt`), so the terms of the
congruence are pad bits; the pad word at the slot of word `i` is `i` (`PadOrder.word_slot`), for
`Pallas.Layout`; and the bits between the pads do not read the draws of rows 15 to 17
(`padGapAt_concat`), for the layouts of the trees and of the quotient. The order of the terms
(`Pallas.padAt`) enters the public leaves and the root, which are those of `pallasSourceAt O`
and `pallasCompiledAt O` by definition. -/
theorem PadAddresses.pallasAt_built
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
  have Pk : (𝔅).Packed 𝒫 Ad data (fun _ _ => Ad.padGapAt O C) :=
    Ad.pallasAt_packed O 𝒫 D hl hpk hend X active data C limbBits digits slots limbs gate
  have KB : (𝔅).Public := Pallas.bridge_public hq hfolds hact hlog hlimb
  obtain ⟨-, hr2, -, -⟩ := Ad.regions p.foldBits p.columnBits Ft.foldBits_le Ft.columnBits_le
  obtain ⟨-, -, hr3, hr4, -⟩ := Ad.regions_le
  have hpa : ∀ ctx evs, ∀ t ∈ ((𝔅).pallas ctx evs).terms, t.1 < Ad.quotientStart :=
    fun ctx evs => (𝔄).pallas_address
      (fun k => (hr2 k (lt_of_lt_of_eq k.isLt Ft.columns_eq.symm)).trans (hr3.trans hr4))
      (fun i hi => by
        change Ad.pallasStart + 256 * O.slot i + 256 ≤ Ad.pallasStart + Ad.pallasWords * 256
        have : O.slot i < Ad.pallasWords := O.slot_lt i hi
        omega) ctx evs
  have hgap : ∀ (x : Stmt) (w : Wit) (pads : List (PadEv (sorts Fp Fq2) (kind p))) (l : Label)
      (u : (kind p l).Pad (sorts Fp Fq2)), QuotientRow l →
      Ad.padGapAt O C (pads ++ [⟨l, u⟩]) = Ad.padGapAt O C pads :=
    fun _ _ pads _ u hl => Ad.padGapAt_concat O C pads hl u
  have Z := Pk.sized Ft KB g hpa (fun ctx evs => (𝔄).pallas_length ctx evs) hfoldS hfp hco
  have Pk₀ : (𝔅₀).Packed 𝒫 Ad data (fun _ _ => Ad.padGapAt O C) :=
    Ad.bridge_packed 𝒫 D hl hpk hend X active data (fun _ _ => Ad.padGapAt O C) _ _ _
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
      pallas := Pallas.layout_of_packedAt O Pk hpad fun _ => rfl }

end Facts

/-! ## The order of the Rust -/

/-- The number of masked messages of the Pallas reduction in the Rust: the linear message,
`degree` for each gate round and one for each terminal factor (`Layout::new`,
`masked_pallas.rs:35-43`, read at `8fd5d966`). -/
def rustMessages (p : Profile) : ℕ := 1 + p.degree * p.gateRounds + p.groups.sum

/-- The first word of product `i` in the Rust: after the messages, with a stride of three words
when the products are batched and six otherwise (`product_start`, `masked_pallas.rs:58-60`;
`product_stride`, `:50-56`). -/
def rustProductStart (p : Profile) (i : ℕ) : ℕ := rustMessages p + opCount p.batched * i

/-- The first word of the product sumcheck in the Rust, after the words of all the products
(`batch_start`, `masked_pallas.rs:328`). -/
def rustBatchStart (p : Profile) : ℕ := rustProductStart p p.products

/-- The number of rounds of the product sumcheck for `n` products: the least `k` with
`n ≤ 2 ^ k`. A transcription of the Rust's `arity`, `len.next_power_of_two().ilog2()`
(`proof/reductions/sumcheck.rs:16-18`, read at `8fd5d966`). -/
def rustArity (n : ℕ) : ℕ := Nat.clog 2 n

/-- The number of pad words of the model's step list, counted with the Rust's arithmetic: the
words up to the end of the products, and with batched products two for each of the
`p.batchRounds` rounds of the product sumcheck and six of the last sacrifice. The Rust has
`arity(products)` where this has `p.batchRounds` (`Layout::words`, `masked_pallas.rs:76-83`,
read at `8fd5d966`). `rustLayoutWords` transcribes the Rust's number, and the two are equal
when `p.batchRounds = rustArity p.products` (`rustLayoutWords_eq_rustWords`). -/
def rustWords (p : Profile) : ℕ :=
  rustBatchStart p + if p.batched then 2 * p.batchRounds + 6 else 0

/-- **A transcription of the Rust's `Layout::words`** (`masked_pallas.rs:76-83`, read at
`8fd5d966`): the words up to the end of the products, and with batched products two for each of
the `rustArity p.products` rounds of the product sumcheck and six of the last sacrifice. No
field `batchRounds` is read. That this is the Rust's number is a reading, not a theorem. Review
10 (`notes/review10.md`) compared this and `rustArity` with the Rust at the five production keys
and on synthetic profiles, outside the Lean. -/
def rustLayoutWords (p : Profile) : ℕ :=
  rustBatchStart p + if p.batched then 2 * rustArity p.products + 6 else 0

/-- `rustLayoutWords` is `rustWords` when the profile has the Rust's number of rounds of the
product sumcheck (`hr`). Below four products nothing is asked. -/
theorem rustLayoutWords_eq_rustWords (p : Profile)
    (hr : p.batched = true → p.batchRounds = rustArity p.products) :
    rustLayoutWords p = rustWords p := by
  unfold rustLayoutWords rustWords
  cases hb : p.batched
  · rfl
  · rw [hr hb]

/-- The word index that the Rust gives each pad word of the steps `ls`, listed in the order of
the draws, after `m` masked messages and `q` products. A message takes the next index from `m`
(`Exchange::private`, `masked_pallas.rs:203-210`). A product takes its words from
`rustProductStart p q` (`Exchange::mul`, `:240-251`). Round `t` of the product sumcheck has the
words `rustBatchStart p + 2 * t` and the next, and the last product with its sacrifice the six
words after the rounds (`check_batched_products`, `:304-366`). The other steps have no pad
word. The rounds are counted by `p.batchRounds`, as the step list of the model counts them;
the Rust has `arity(products)` (`:305`), which is the same number when
`p.batchRounds = rustArity p.products`. -/
def rustSlotsFrom (p : Profile) : List Label → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | .pallasLinear :: ls, m, q => m :: rustSlotsFrom p ls (m + 1) q
  | .pallasRound _ :: ls, m, q =>
    List.range' m p.degree ++ rustSlotsFrom p ls (m + p.degree) q
  | .terminalFactor _ _ :: ls, m, q => m :: rustSlotsFrom p ls (m + 1) q
  | .productOperands _ _ :: ls, m, q =>
    List.range' (rustProductStart p q) (opCount p.batched) ++ rustSlotsFrom p ls m (q + 1)
  | .batchRound t :: ls, m, q =>
    (rustBatchStart p + 2 * t) :: (rustBatchStart p + 2 * t + 1) :: rustSlotsFrom p ls m q
  | .batchTerminal :: ls, m, q =>
    List.range' (rustBatchStart p + 2 * p.batchRounds) 6 ++ rustSlotsFrom p ls m q
  | _ :: ls, m, q => rustSlotsFrom p ls m q

/-- **The order of the Rust for the profile `p`**: the word index that the Rust gives each pad
word of the Pallas reduction, listed in the order of the draws. Entry `i` is the Rust's index
of the pad word that the model has at `i`. A reading of the Rust at `8fd5d966` (module
docstring), not a statement about it, and for profiles with
`p.batchRounds = rustArity p.products` when the products are batched. -/
def rustSlots (p : Profile) : List ℕ := rustSlotsFrom p (pallasSteps p) 0 0

/-- Each step has as many indices as pad words. -/
theorem length_rustSlotsFrom (p : Profile) (ls : List Label) (m q : ℕ) :
    (rustSlotsFrom p ls m q).length = (ls.map (padCount p)).sum := by
  induction ls generalizing m q with
  | nil => rfl
  | cons l ls ih =>
    cases l <;> simp [rustSlotsFrom, padCount, ih] <;> omega

/-- The Rust has an index for each of the `padTotal p` pad words. -/
theorem length_rustSlots (p : Profile) : (rustSlots p).length = padTotal p :=
  length_rustSlotsFrom p _ 0 0

/-- The gate rounds take the next `degree` indices each. -/
theorem rustSlotsFrom_rounds (p : Profile) (a n : ℕ) (ls : List Label) (m q : ℕ) :
    rustSlotsFrom p ((List.range' a n).map Label.pallasRound ++ ls) m q =
      List.range' m (p.degree * n) ++ rustSlotsFrom p ls (m + p.degree * n) q := by
  induction n generalizing a m with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.cons_append, rustSlotsFrom, ih,
      ← List.append_assoc, List.range'_append_1, Nat.mul_succ, Nat.add_comm (p.degree * n),
      Nat.add_assoc]

/-- The rounds of the product sumcheck take two indices each from `rustBatchStart`, in order. -/
theorem rustSlotsFrom_batchRounds (p : Profile) (a n : ℕ) (ls : List Label) (m q : ℕ) :
    rustSlotsFrom p ((List.range' a n).map Label.batchRound ++ ls) m q =
      List.range' (rustBatchStart p + 2 * a) (2 * n) ++ rustSlotsFrom p ls m q := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.cons_append, rustSlotsFrom, ih,
      show 2 * (n + 1) = (2 * n + 1) + 1 by omega, List.range'_succ, List.range'_succ,
      show rustBatchStart p + 2 * a + 1 + 1 = rustBatchStart p + 2 * (a + 1) by omega]
    rfl

/-- The steps before the linear message, the projection, the challenges of the product sumcheck
and the last scalar have no pad word. -/
theorem rustSlotsFrom_none (p : Profile) (ls : List Label) (m q : ℕ) :
    rustSlotsFrom p (Label.headerWork :: ls) m q = rustSlotsFrom p ls m q ∧
      rustSlotsFrom p (Label.projection :: ls) m q = rustSlotsFrom p ls m q ∧
      rustSlotsFrom p (Label.batchMix :: ls) m q = rustSlotsFrom p ls m q ∧
      rustSlotsFrom p (Label.pallasFinal :: ls) m q = rustSlotsFrom p ls m q :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A number is once in a run of consecutive numbers that holds it, and not in another. -/
theorem count_range' (x s n : ℕ) :
    (List.range' s n).count x = if s ≤ x ∧ x < s + n then 1 else 0 := by
  split_ifs with h
  · exact List.count_eq_one_of_mem List.nodup_range' (List.mem_range'_1.mpr h)
  · exact List.count_eq_zero_of_not_mem fun hm => h (List.mem_range'_1.mp hm)

/-- The further factors of a group take the next indices of the messages, and the products that
join them their strides, in some order. -/
theorem rustSlotsFrom_factors (p : Profile) (g a k : ℕ) (ls : List Label) (m q : ℕ) :
    (rustSlotsFrom p ((List.range' a k).flatMap (fun j =>
        [Label.terminalFactor g (j + 1), Label.productOperands g (j + 1)]) ++ ls) m q).Perm
      (List.range' m k ++ List.range' (rustProductStart p q) (opCount p.batched * k) ++
        rustSlotsFrom p ls (m + k) (q + k)) := by
  induction k generalizing a m q with
  | zero => simp
  | succ k ih =>
    have h := ih (a + 1) (m + 1) (q + 1)
    have e : rustProductStart p (q + 1) = rustProductStart p q + opCount p.batched := by
      simp only [rustProductStart, Nat.mul_succ, Nat.add_assoc]
    rw [show m + 1 + k = m + (k + 1) by omega, show q + 1 + k = q + (k + 1) by omega, e] at h
    rw [List.range'_succ, List.flatMap_cons, List.append_assoc, List.cons_append,
      List.cons_append, List.nil_append, rustSlotsFrom, rustSlotsFrom,
      List.range'_succ (s := m),
      Nat.mul_succ, Nat.add_comm (opCount p.batched * k), ← List.range'_append_1]
    refine ((h.append_left _).cons m).trans (List.perm_iff_count.mpr fun x => ?_)
    simp only [List.count_cons, List.count_append]
    omega

/-- The steps of the gate groups take the next indices of the messages for their factors and
the strides of the products for their products, in some order. Conditional on `hd`: every group
has a factor. -/
theorem rustSlotsFrom_terminalSteps (p : Profile) (ds : List ℕ) (hd : ∀ d ∈ ds, 0 < d)
    (g : ℕ) (ls : List Label) (m q : ℕ) :
    (rustSlotsFrom p (terminalSteps g ds ++ ls) m q).Perm
      (List.range' m ds.sum ++
        List.range' (rustProductStart p q) (opCount p.batched * (ds.map (· - 1)).sum) ++
          rustSlotsFrom p ls (m + ds.sum) (q + (ds.map (· - 1)).sum)) := by
  induction ds generalizing g m q with
  | nil => simp [terminalSteps]
  | cons d ds ih =>
    have hd0 : 0 < d := hd d List.mem_cons_self
    have h1 := rustSlotsFrom_factors p g 0 (d - 1) (terminalSteps (g + 1) ds ++ ls) (m + 1) q
    have h2 := ih (fun x hx => hd x (List.mem_cons_of_mem _ hx)) (g + 1) (m + 1 + (d - 1))
      (q + (d - 1))
    have e : rustProductStart p (q + (d - 1)) =
        rustProductStart p q + opCount p.batched * (d - 1) := by
      simp only [rustProductStart, Nat.mul_add, Nat.add_assoc]
    rw [e, show m + 1 + (d - 1) + ds.sum = m + (1 + ((d - 1) + ds.sum)) by omega,
      Nat.add_assoc q] at h2
    rw [terminalSteps, List.append_assoc, groupSteps, List.cons_append, rustSlotsFrom,
      List.range_eq_range', List.sum_cons, List.map_cons, List.sum_cons,
      show d + ds.sum = 1 + ((d - 1) + ds.sum) by omega, ← List.range'_append_1,
      ← List.range'_append_1, Nat.mul_add, ← List.range'_append_1, List.range'_one]
    refine ((h1.trans (h2.append_left _)).cons m).trans (List.perm_iff_count.mpr fun x => ?_)
    simp only [List.count_cons, List.count_append, List.count_nil]
    omega

/-- After the gate groups: nothing below four products, and with batched products the indices
from `rustBatchStart` on, in order, for the rounds of the product sumcheck and the last
product with its sacrifice. -/
theorem rustSlotsFrom_tail (p : Profile) (m q : ℕ) :
    rustSlotsFrom p ([Label.projection] ++
        (if p.batched then
          [Label.batchMix] ++ (List.range p.batchRounds).map Label.batchRound ++
            [Label.batchTerminal]
        else []) ++ [Label.pallasFinal]) m q =
      if p.batched then List.range' (rustBatchStart p) (2 * p.batchRounds + 6) else [] := by
  cases p.batched
  · simp [rustSlotsFrom]
  · rw [ite_eq_left rfl, ite_eq_left rfl, List.range_eq_range']
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [(rustSlotsFrom_none p _ m q).2.1, (rustSlotsFrom_none p _ m q).2.2.1,
      rustSlotsFrom_batchRounds, rustSlotsFrom, (rustSlotsFrom_none p _ m q).2.2.2,
      rustSlotsFrom, List.append_nil, Nat.mul_zero, Nat.add_zero, List.range'_append_1]

/-- The word indices of the Rust are a rearrangement of `0, …, rustWords p - 1`, for a profile
whose groups have a factor (`hg`). -/
theorem rustSlots_perm_words (p : Profile) (hg : ∀ d ∈ p.groups, 0 < d) :
    (rustSlots p).Perm (List.range (rustWords p)) := by
  have ht := rustSlotsFrom_terminalSteps p p.groups hg 0
    ([Label.projection] ++
      (if p.batched then
        [Label.batchMix] ++ (List.range p.batchRounds).map Label.batchRound ++
          [Label.batchTerminal]
      else []) ++ [Label.pallasFinal]) (0 + 1 + p.degree * p.gateRounds) 0
  rw [rustSlotsFrom_tail] at ht
  rw [rustSlots, pallasSteps, List.range_eq_range' (n := rustWords p)]
  simp only [List.append_assoc, List.cons_append, List.nil_append] at ht ⊢
  rw [(rustSlotsFrom_none p _ 0 0).1, rustSlotsFrom, List.range_eq_range',
    rustSlotsFrom_rounds]
  refine ((ht.append_left _).cons 0).trans (List.perm_iff_count.mpr fun x => ?_)
  have e2 : (p.groups.map (· - 1)).sum = p.products := rfl
  rw [e2]
  rcases hb : p.batched with _ | _ <;>
    simp only [List.count_cons, List.count_append, count_range', rustProductStart,
      rustBatchStart, rustWords, rustMessages, hb, opCount, Bool.false_eq_true, ite_false,
      ite_true, List.count_nil, beq_iff_eq] <;>
    split_ifs <;> omega

/-- The Rust's count of the words, with `p.batchRounds` rounds of the product sumcheck, is
`padTotal`, for a profile whose groups have a factor (`hg`). That this count is
`rustLayoutWords` needs `p.batchRounds = rustArity p.products`:
`rustLayoutWords_eq_padTotal`. -/
theorem rustWords_eq_padTotal (p : Profile) (hg : ∀ d ∈ p.groups, 0 < d) :
    rustWords p = padTotal p := by
  have h := (rustSlots_perm_words p hg).length_eq
  rw [length_rustSlots, List.length_range] at h
  exact h.symm

/-- **The transcription of the Rust's `Layout::words` counts the pad words of the model**:
`rustLayoutWords` is `padTotal`. Conditional on `hg`, every group has a factor, and on `hr`:
with batched products the profile has `rustArity p.products` rounds of the product sumcheck.
`Profile.Shaped` asks `p.products ≤ 2 ^ p.batchRounds` only, so `hr` is not a consequence of
it. -/
theorem rustLayoutWords_eq_padTotal (p : Profile) (hg : ∀ d ∈ p.groups, 0 < d)
    (hr : p.batched = true → p.batchRounds = rustArity p.products) :
    rustLayoutWords p = padTotal p :=
  (rustLayoutWords_eq_rustWords p hr).trans (rustWords_eq_padTotal p hg)

/-- **For every profile whose groups have a factor, the word indices of the Rust are a
rearrangement of `0, …, padTotal p - 1`**: the Rust's order of the pad words and the order of
the draws fill the same region, each slot once. The hypothesis `hg` is the field `group_pos` of
`Profile.Shaped`. -/
theorem rustSlots_perm (p : Profile) (hg : ∀ d ∈ p.groups, 0 < d) :
    (rustSlots p).Perm (List.range (padTotal p)) := by
  rw [← rustWords_eq_padTotal p hg]
  exact rustSlots_perm_words p hg

/-- A profile with the shape has the Rust's indices as a rearrangement of its pad words. -/
theorem Profile.Shaped.rustSlots_perm {p : Profile} (hS : p.Shaped) :
    (rustSlots p).Perm (List.range (padTotal p)) :=
  Recovery.rustSlots_perm p hS.group_pos

/-- **The order of the Rust in a region of `n` slots**, for a profile whose groups have a
factor (`hg`) and whose pad words fit the region (`hn`): pad word `i` of the draws is at slot
`(rustSlots p)[i]`. -/
def rustOrder (p : Profile) (n : ℕ) (hg : ∀ d ∈ p.groups, 0 < d) (hn : padTotal p ≤ n) :
    PadOrder n :=
  PadOrder.ofPerm n (rustSlots p) (rustSlots_perm p hg) hn

/-- The slot of a pad word in the order of the Rust is its entry of `rustSlots`. -/
theorem rustOrder_slot (p : Profile) (n : ℕ) (hg : ∀ d ∈ p.groups, 0 < d)
    (hn : padTotal p ≤ n) {i : ℕ} (hi : i < (rustSlots p).length) :
    (rustOrder p n hg hn).slot i = (rustSlots p)[i] :=
  PadOrder.ofPerm_slot n _ _ hn hi

/-- **In the order of the Rust, the place with the Rust's index of draw word `i` holds draw
word `i`.** So in `pallasAt_bridgeTerms` at `rustOrder` the 256 terms at
`pallasStart + 256 * (rustSlots p)[i]` have minus the weight of draw word `i`. -/
theorem rustOrder_word_rustSlots (p : Profile) (n : ℕ) (hg : ∀ d ∈ p.groups, 0 < d)
    (hn : padTotal p ≤ n) {i : ℕ} (hi : i < (rustSlots p).length) :
    (rustOrder p n hg hn).word (rustSlots p)[i] = i := by
  rw [← rustOrder_slot p n hg hn hi]
  exact (rustOrder p n hg hn).word_slot i
    (lt_of_lt_of_le (lt_of_lt_of_eq hi (length_rustSlots p)) hn)

/-- **With one group of two factors the list `rustSlots` is the order of the draws**: the
profile has one product, all its messages come before it in the step list, and the Rust places
its six words after the messages. A theorem about the list `rustSlots`; that the list is the
Rust's arithmetic is the reading of the module docstring. -/
theorem rustSlots_of_single (p : Profile) (h : p.groups = [2]) :
    rustSlots p = List.range (padTotal p) := by
  have hb : p.batched = false := by
    simp [Profile.batched, Profile.products, h]
  have e : rustSlots p = List.range' 0 (1 + (p.degree * p.gateRounds + 8)) := by
    have hr : ∀ N : ℕ, List.range' 0 (1 + (N + 8)) =
        0 :: (List.range' (0 + 1) N ++ List.range' (0 + 1 + N) 8) := fun N => by
      rw [← List.range'_append_1, ← List.range'_append_1, List.range'_one]
      rfl
    rw [rustSlots, pallasSteps, h, hb, hr]
    simp only [terminalSteps, groupSteps, List.append_assoc, List.cons_append, List.nil_append,
      List.append_nil, Bool.false_eq_true, ite_false]
    rw [(rustSlotsFrom_none p _ 0 0).1, rustSlotsFrom, List.range_eq_range',
      rustSlotsFrom_rounds]
    generalize hN : p.degree * p.gateRounds = N
    simp [rustSlotsFrom, rustProductStart, rustMessages, h, hb, hN, opCount, List.range'_succ]
  have hlen := congrArg List.length e
  rw [length_rustSlots, List.length_range'] at hlen
  rw [e, hlen, List.range_eq_range']

/-- With one group of two factors `rustOrder` is `PadOrder.draws`. -/
theorem rustOrder_of_single (p : Profile) (n : ℕ) (h : p.groups = [2])
    (hg : ∀ d ∈ p.groups, 0 < d) (hn : padTotal p ≤ n) :
    rustOrder p n hg hn = PadOrder.draws n := by
  have e := rustSlots_of_single p h
  unfold rustOrder
  have key : ∀ (L : List ℕ) (hL : L.Perm (List.range (padTotal p))),
      L = List.range (padTotal p) → PadOrder.ofPerm n L hL hn = PadOrder.draws n := by
    rintro L hL rfl
    exact PadOrder.ofPerm_range n _ hn
  exact key _ _ e

/-- **With one group of two factors the model at the order of the Rust is the model of
`PallasLayout.lean`**: `pallasAt` at `rustOrder` is `PadAddresses.pallas`. -/
theorem PadAddresses.pallasAt_rustOrder_of_single {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp]
    [Field Fq2] [DecidableEq Fq2] {Stmt Wit Hd Pins : Type} {q m : ℕ} (Ad : PadAddresses)
    (p : Profile) (h : p.groups = [2]) (hg : ∀ d ∈ p.groups, 0 < d)
    (hn : padTotal p ≤ Ad.pallasWords) (words packingLog : ℕ) (basis : Fin p.lanes → F128)
    (X : Quadratic Fq2 q) (active : ℕ) (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m)
    (limbBits digits slots : ℕ) (limbs : Ctx Stmt Hd Pins → List Limb)
    (gate : Ctx Stmt Hd Pins → (Fin p.eqLog → Fp) → Gate Fp) :
    Ad.pallasAt (rustOrder p Ad.pallasWords hg hn) p words packingLog basis X active data C
        limbBits digits slots limbs gate =
      Ad.pallas p words packingLog basis X active data C limbBits digits slots limbs gate := by
  rw [rustOrder_of_single p _ h hg hn]
  rfl

end PQZcash.Hinoki.ZK.Recovery
