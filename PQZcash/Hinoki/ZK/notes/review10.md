# Review 10: the order of the Pallas pad words

Written 2026-12-26. Independent, read-only, focused review of the snapshot
(a scratch copy, not in this PR: `PallasOrder.lean`, `KeyOpeningRomOrder.lean`,
`KeyProfilesOrder.lean`, the Phase E block of `TrustBoundary.lean`, `notes/key-profiles.md`
section 7) against the Rust (`zakura-core/common`, `git show 8fd5d966:<path>`; paths are under
`crates/hinoki/src`). Nothing was built and nothing was run in Lean or cargo. Lean line numbers
are those of the snapshot. Scripts and log, scratch files not in this PR: `slots.py`,
`weights.py`, `diffend.py`, `log.md`.

Result: **1 blocker, 0 should fix, 4 notes.** No Lean statement is false or vacuous as far as I
checked. The blocker is a difference between the model at `rustOrder` and the Rust that the
notes do not list and that the status lines deny: the model at an order moves the pad words in
the committed bits and leaves the terms of the Pallas congruence in the order of the draws; the
Rust lists them by address. If the bar for "blocker" is a false or vacuous Lean statement, read
B1 as a should fix.

What holds, in one paragraph. `rustSlots` is the Rust's index of every pad word at all five
production profiles (every index, by an independent transcription of the Rust). The final
claim of the model, read at `rustSlots`, is the Rust's `Claim` (announced part and every
weight, checked numerically on random wires). `PadOrder` is the right condition for a
rearrangement of the region, `pallasAt` has pad word `i` at slot `O.slot i`, nothing in the
packing or the opening treats an address of the region specially, and the `_order_` and
`_rust_` endpoints have the hypotheses and numerals of the `_profile_` forms and nothing else.

## Findings

### B1. blocker, classes (c) and (b): at `rustOrder` the terms of the Pallas congruence, and so the leaves of the three fingerprint trees, are not in the Rust's order

Lean. `PallasBridge.lean:518-523`:

    def bridgeTerms (masked : …) (a : Affine Fp) : List (ℕ × Fp) :=
      (List.finRange p.columns).flatMap (fun k => …) ++
        (List.range A.padWords).flatMap fun i =>
          signedBits (A.pallasPad i) (-(a.weight i)) (0 : BitVec 256)

`i` is the pad word of the draws. `PallasOrder.lean:272` sets
`pallasPad := fun i => Ad.pallasStart + 256 * O.slot i` and changes nothing else in the
congruence. So at an order `O` the list has the 256 terms of draw word 0, then of draw word 1,
and so on, at the addresses `pallasStart + 256 * O.slot 0`, `pallasStart + 256 * O.slot 1`, …:
the order of the draws, not the order of the addresses.

Rust. `pcs/bitz/mod.rs:346-356` (`pallas_bridge`):

    for (i, &pad_weight) in claim.pallas_weights.iter().enumerate() {
        …
        let start = layout.pallas_start() + 256 * i;

`i` is the Rust's word index (`pallas_weights` is `Claim::weights`, `proof/mod.rs:305-306`,
filled by index in `finish`, `masked_pallas.rs:381-384`). The list is in the order of the
addresses.

The order of this list is the order of leaves. Lean: `Canon.terms` filters and keeps the order
(`PallasSum.lean:268-269`), `Cong.fingerprint` maps the terms in order
(`FingerprintRows.lean:108-109`), `Cong.leaves` is the constant, `termLeaves c.terms`, the pad
leaves (`MaskedLanes.lean:292-294`), and `Cong.lane`, `laneLeaf` index the leaf table by the
place in that list (`MaskedLanes.lean:305-306`, `LaneForest.lean:200-202`). Rust: `residues`
in the order of `terms` (`pcs/bitz/mod.rs:391-394`), `factors.extend(terms…)` (`:308-312`), the
tree from `factors` (`:570-583`).

Effect. The two lists hold the same pairs of an address and a weight (`weights.py`: equal as
sets at all five profiles), so the congruence is the same equation and its quotient the same
integer. As lists they differ wherever `O.slot i ≠ i`. At IronwoodJoinSplit with two inputs and
at OrchardRecovery the model at `rustOrder` has, at the places of the pad words 78 to 125, the
addresses of the words `93, 94, 95, 78, 79, 96, …, 92`, where the Rust has `78, 79, …, 125`; at
IronwoodJoinSplit with five inputs the places 88 to 135. That is 48 words, `48 * 256 = 12288`
leaves of each of the three fingerprint trees in another order than the Rust's. The public leaf
table (`Forest.sourceLeaves`, the `Source.leaves` of `pallasSourceAt`) and the messages of the
product trees computed from it are then not the Rust's. At the two keys with one product the
order is the identity and nothing differs. At `PadOrder.draws` the list is in the order of the
addresses, as in the Rust, with the pad words at other addresses than the Rust's.

So at the three batched keys neither model is the Rust prover by reading: the model of Phase D
has the Rust's order of leaves and not its pad layout; the model at `rustOrder` has the Rust's
pad layout and not its order of leaves. No Lean statement is false: the `_order_` and `_rust_`
endpoints are theorems about the model that `pallasAt` defines. I expect the same statements to
hold for the model with the terms in the order of the addresses (the generic theorems take any
compiled relation with `TableFacts`), but no endpoint states it.

Text that this contradicts or leaves incomplete:

* The working plan, lines 894-898: "The pad-word order is settled (`PallasOrder.lean`,
  `KeyProfilesOrder.lean`): the endpoints hold for every order of the pad words in the region,
  in particular the Rust's".
* The progress log, line 127 (table, S91): "the last listed model-versus-Rust difference at the
  production profiles", marked done; lines 3796-3797: "Still a reading, not a theorem:
  that the Rust prover is the model at `rustOrder` (the index arithmetic and the final-claim
  weights)". With B1 this is not an unproved reading. It is known to fail in the order of the
  terms.
* `notes/key-profiles.md:500-505` ("What is still a reading"), `:410-413`, `:43-48`, `:541-542`.
* `PallasOrder.lean:65-68` ("What is not shown"), `KeyProfilesOrder.lean:49-52` and the
  docstrings of the six `_rust_` endpoints (`:306-313` and its five siblings),
  `KeyOpeningRomOrder.lean:36-42`, `PallasLayout.lean:59-68` ("the replay, the invariant and
  the bridge read the address of word `i` through it …, so their statements do not depend on
  the order"), `TrustBoundary.lean:4550-4585` ("an order says at which slot of the same region
  a drawn word is written"; "NOT SHOWN: that the Rust prover is the model at `rustOrder`").

Smallest fix, one of two.

1. Lean (closes the difference). Give `Pallas` the pad word at each place of the list and let
   `bridgeTerms` run over the places:

       /-- The pad word whose terms are at place `r` of the Pallas congruence. -/
       padAt : ℕ → ℕ
       …
       (List.range A.padWords).flatMap fun r =>
         signedBits (A.pallasPad (A.padAt r)) (-(a.weight (A.padAt r))) (0 : BitVec 256)

   with `padAt := id` in `PadAddresses.pallas` (the existing definitions are then the same up
   to unfolding `id`) and `padAt := O.word` in `pallasAt`. Place `r` then has the address
   `pallasStart + 256 * O.slot (O.word r) = pallasStart + 256 * r` (`PadOrder.slot_word`) and
   the weight of the draw word that the Rust has there, which is `pallas_bridge`. To adapt:
   `Pallas.fieldSum_bridgeTerms` (the sum over the places is the sum over the words, for a
   `padAt` that is a bijection of `range padWords`; `PadOrder.slot_word` and `exists_slot` give
   it), `pallas_address`, and the `rfl` lemmas at `PadOrder.draws`. `pallas_length` keeps its
   count. This edits `PallasBridge.lean`, an existing file.
2. Prose only. State the difference in each place listed above, for example: "At an order the
   model moves the pad words in the committed bits and keeps the terms of the Pallas congruence
   in the order of the draws; the Rust lists them by address (`pallas_bridge`,
   `pcs/bitz/mod.rs:346-356`). At the three batched keys the model at `rustOrder` therefore has
   12,288 leaves of each fingerprint tree in another order than the Rust." Replace "settled" in
   the working plan and "the last listed model-versus-Rust difference" in the progress log, and add the
   item to `key-profiles.md` section 9.

### N1. note, class (b): `rustWords` is `Layout::words` only when `batchRounds` is `arity(products)`

`PallasOrder.lean:508-509`: `rustWords p = rustBatchStart p + if p.batched then 2 *
p.batchRounds + 6 else 0`; the Rust has `2 * arity(self.products) + SACRIFICE_WORDS`
(`masked_pallas.rs:76-83`; `arity`, `sumcheck.rs:16-18`). `rustSlotsFrom` (`:528-529`) uses
`p.batchRounds` in the same way. `Profile.Shaped` asks `products ≤ 2 ^ batchRounds` and not
equality with `arity` (`PallasFinal.lean:149-153`). So `rustWords_eq_padTotal` (`:684-685`,
"**The Rust has as many pad words as the model**: `Layout::words` is `padTotal`, for a profile
whose groups have a factor") and "the Rust's `Layout::words` is `padTotal p`" (`:32-33`,
`key-profiles.md:445`, `TrustBoundary.lean:4567-4568`) say more than the Lean: for a profile
with `batchRounds = 5` and 12 products, `rustWords` is 145 and `Layout::words` is 143
(`slots.py`, profile `wrongBatchRounds`, shows the case 3). At the three batched keys
`batchRounds = 4 = arity(12)`, so nothing is wrong there. Fix: add "with `p.batchRounds` for
the Rust's `arity(products)`" to the docstrings of `rustWords` and `rustWords_eq_padTotal`.

### N2. note, class (b): "replaces review 9's reading by a theorem"

`key-profiles.md:447-448` ("with `p.groups = [2]` the Rust's order IS the order of the draws.
This replaces review 9's reading (N1) by a theorem"), `:411-412` and `:47` ("by a theorem"),
`TrustBoundary.lean:4569-4571` ("a theorem; it replaces review 9's reading"),
the progress log, lines 3794-3795 ("now a theorem (was review 9's reading)"). The theorem
`rustSlots_of_single` is about the Lean list `rustSlots`. That `rustSlots` is the Rust's index
arithmetic is the reading, as the same texts say elsewhere. The reading is now one definition
for all profiles in place of a per-key argument; it is not gone. Fix: "reduces review 9's
reading to the reading of `rustSlots`".

### N3. note, class (b): "through `Pallas.Built` only"

`KeyOpeningRomOrder.lean:36-38`: "The order of the pad words enters `TableFacts` through
`Pallas.Built` only"; same in `key-profiles.md:482-483` and the progress log, lines 3784-3785. The proof
of `pallasAt_tableFacts_of_data` (`:180-199`) also takes the order in
`pallasAt_gateRel_of_data` and `pallasAt_relation_iff_data`, through `pallasAt_packed O`. Both
use the packing for an arbitrary `gap` and nothing of the order, so the conclusion stands. Fix:
"through `Pallas.Built` and the packing (`pallasAt_packed`)".

### N4. note, class (d) with a remark: the two one-product keys have no restated game

`saplingRecovery_rustOrder`, `keySwitchKey_rustOrder` (`KeyProfilesOrder.lean:1186-1200`) state
`rustOrder … = PadOrder.draws _`, and `PadAddresses.pallasAt_rustOrder_of_single`
(`PallasOrder.lean:754-765`) the equality of the data `Pallas`. No theorem states that a game
at `rustOrder` is `saplingRecoveryProfileRealGame` or `keySwitchKeyProfileRealGame`; there is no
`OrderRealGame` at these keys, and none at the key switch size. The step is a rewrite by the
first equality and `rfl`, so the sentence "the statements of `KeyProfilesRom.lean` at this
profile are at the order of the Rust" is supported. B1 does not touch these keys.

## Checked and sound (class (d))

### A. `rustSlots` against the Rust

* Read in full at `8fd5d966`: `Layout::new`, `batch_products`, `product_stride`,
  `product_start`, `words`, `prepare` (`masked_pallas.rs:35-99`), `Exchange::private`,
  `mask_at`, `mul`, `masked_product`, `sacrifice`, `check_batched_products`, `finish`
  (`:203-389`), `reduce` (`:392-416`), `Layout::new`, `terminal_products`, `reduce_masked`,
  `project_factors`, `degrees` (`pallas_gate_sumcheck/mod.rs:93-300`), `Layout::pad`
  (`pcs/bitz/mod.rs:156-213`).
* `rustMessages`, `rustProductStart`, `rustBatchStart`, `rustWords`, `rustSlotsFrom`: the Rust's
  arithmetic in both branches. Stride 3 or 6 (`opCount`), the rounds at `batch_start + 2t` and
  the next, the last six words from `batch_start + 2 * rounds`, `products = Σ (d - 1)` equal to
  `terminals - groups.len() - selections` for groups with a factor.
* Every index (`slots.py`): the Rust's call sequence, transcribed with its own counters, gives
  each pad word the index of `rustSlots`, with 0 mismatches at joinSplit2 (143 words),
  joinSplit5 (153), orchardRecovery (143), saplingRecovery (43), keySwitchKey (31).
  `Layout::words = rustWords = padTotal` at each. The lists at the three batched keys are
  `0..77, 93, 94, 95, 78, 79, 96, 97, 98, 80, …, 92, 126..142` (N=5: shifted by 10). The spot
  checks of `…_rustOrder_slot` are entries of these lists and their docstrings name the right
  words (78 is the first pad of the first product, 81 the first factor of the second group).
* The words of a product: `prepare` writes `start + 2` and, with stride 6, `start + 5`, and the
  last two triples from `words() - 6`; `opPads` and `padWordsOf` have `a, b, ab, a', b', a'b'`
  in that order; `masked_product` and `sacrifice` name `start + 0..5` as `opStep`, `sacStep`
  and `termStep` name `n + 0..5`.
* The order of the calls is the order of `pallasSteps`: linear, `degree` per round, per group a
  factor and then factor and product, the projection scalar, then in `finish` the mix, the
  rounds, the last product with its sacrifice, the final scalar. The Rust reads the pads from a
  committed array and never reads a third word in a message; "the order of the draws" is the
  model's order of the steps, which is the right key for the correspondence.
* The weights (`weights.py`): on one random wire per profile, the Lean replay
  (`linStep` … `finalStep`, `GState.value`) and the Rust verifier (`reduce`, `reduce_masked`,
  `finish`) give the same announced part and `weights_rust[rustSlots[i]] = (out).weight i` for
  every `i`, with no zero weight, at the five profiles. So the reading "the weights of the
  final claim per draw word are the Rust's weights at the Rust's indices" holds as far as the
  pairs of an address and a weight go. It does not cover the order of the list (B1).
  `eq_table`/`eqW` was one opaque function on both sides.

### B. "Any order"

* `PadOrder n` (`slot_lt`, `word_slot`) gives a bijection of the region (`exists_slot`,
  `slot_word`); nothing outside `n` is read: `bridgeTerms` runs over `range padWords`,
  `Pallas.Layout` asks `i < (padList pads).length ≤ padTotal ≤ pallasWords`, `padGapAt` reads
  `O.word r` for `r < pallasWords` only.
* `padGapAt` puts bit `j` of the representative of `padVec pads (O.word r)` at
  `pallasStart + 256 * r + j` and zero outside the region, so draw word `i` is at slot
  `O.slot i` (`padGapAt_word`), and `Pallas.Layout` holds with
  `pallasPad i = pallasStart + 256 * O.slot i` (`layout_of_packedAt`). The clear values use
  `padVec` by draw word and do not see the order. This is the Rust's `Layout::pad`
  (`pcs/bitz/mod.rs:200-207`) when `O` is the Rust's order.
* `pallasAt_built` has the hypotheses of `pallas_built` (`diff`: the name only), and its proof
  uses `slot_lt`, `word_slot` and `padGapAt_concat`, as its docstring says.
* The packing and the opening: `runBits` returns `gap a` on all of
  `[pallasStart, quotientStart)` (`BridgeRunLayout.lean:343`); `hwords` is a count of committed
  words (`dataWords`), `hend` and `Ad.endBit` bound the end of the pads, `hpa` asks that the
  terms are below `quotientStart`, and the counts of `KeyNumbers` use `pallasWords * 256`. No
  address of the region is treated apart.

### C. The endpoints

* `recovery16/17_order_rom_numeric_successOnly_finite_security` and
  `…_exhaustion_tier2_prob_le` against the `_pallas_` forms; `<key>_order_rom_finite_security`,
  `<key>_order_exhaustion_prob_le`, `<key>_order_sim_view_exists`, `<key>_rust_…` against the
  `_profile_` forms, for joinSplit2, orchardRecovery, joinSplit5: token diff of the statements
  after renaming shows `O` (or `<key>RustOrder slackBits`) added and nothing else
  (`diffend.py`). The numerals are the same.
* The games `<key>OrderRealGame`, `<key>OrderSimGame` are the bodies of the `Profile` games with
  `O` inserted, so the `…_draws` equalities are about the games of the `_profile_` endpoints.
* The three key sections of `KeyProfilesOrder.lean` are the same text up to the key's numerals;
  no copy-paste error between keys.
* `<key>_rustOrder_ne_draws`: from `slot 78 = 93` (88 and 103 at N=5), a slot of the region.
* All 102 declarations of the three files are pinned in the Phase E block.

### D. Prose

* "Hiding does not depend on the order, by proof" (the progress log, lines 3783-3785,
  `key-profiles.md:479-498`): supported for the family `pallasAt O`, in the sense that each
  endpoint holds for every `O` with the same hypotheses and number. The games do depend on `O`,
  as `key-profiles.md:496-498` says. That the family contains the Rust prover is B1.
* The Rust line numbers cited in the three module docstrings and in section 7 are those of
  `8fd5d966`.
* `joinSplit2_rustOrder_slot` and siblings, "What is hypothesis", the `2 ^ 17` region caveat:
  as stated.

## Not checked (class (e))

* Nothing was built; `rustSlots` was evaluated by a Python transcription, not by Lean.
* The proofs of `rustSlots_perm`, `rustSlots_of_single` and the other lemmas of
  `PallasOrder.lean` were not read beyond what fixes the meaning of the definitions.
* The profile literals and the measured values (review 9 covered them).
* `eq_table` against `eqW`, the round polynomials, the prover's clear values (`clearOf`) against
  `Wire::Prove`: outside this change.
* The generic theorems of `KeyOpeningRom.lean`, `KeyOpeningRomComplete.lean` and
  `Pallas.Built.tableFacts`.
* The working plan and the progress log beyond the status paragraph, the S91 row and the S91 entries.
* Whether the Rust tree code places leaf `k` of `Tree::factors` at row `k` of its lane
  (`gkr::AuxiliaryTree`); B1 rests on the reading of `pcs/bitz/mod.rs:570-640` and on the
  existing model (`laneLeaf`), which earlier reviews compared with the Rust.

## Follow-up after the fix (2026-12-26)

Read-only check of the fix of B1 and of N1 to N4, on a new snapshot (a scratch copy, not in this PR)
(`PallasBridge.lean`, `PallasShape.lean`, `PallasOrder.lean`, `KeyProfilesOrder.lean`,
`KeyOpeningRomOrder.lean`, `TrustBoundary.lean`; the other files as in the first snapshot) and on
the live `notes/key-profiles.md` section 7 (lines 412-627). Nothing was built. Lean line
numbers are those of the new snapshot. New scratch script: `terms.py`; the log
is continued in `log.md` (steps 10 to 16).

Result: **0 blockers, 0 should fix, 5 notes.** B1 is closed: at `rustOrder`, at all five
profiles, the list of the terms of the Pallas congruence of the model is the list of
`pallas_bridge`, pair by pair and in order, on the transcriptions (45 runs, 0 mismatches),
including when a weight is zero. N1 to N4 are closed. The five notes are about prose.

### Findings

#### F1. note, class (b): there is no tree of the Pallas congruence, only of its three fingerprints

Text: `key-profiles.md:453-454` "The list of the terms is the list of the leaves of three (four
with the congruence) trees"; `:445` "The factors of the tree of the congruence and of its three
fingerprints"; `PallasOrder.lean:36`, `:77-79`, `:427-429` (docstring of
`pallasAt_pallasCong_sorted`); `PallasBridge.lean:532-533` (docstring of `bridgeTerms`: "the
leaves of the trees of the congruence (`Cong.leaves`)"); `KeyOpeningRomOrder.lean:48-49`;
`TrustBoundary.lean:2376-2377`, `:4564-4565`.

Rust: `pallas_bridge` has one caller, `fingerprint_bridge` (`pcs/bitz/mod.rs:367`). The function
`congruence` (`:280-323`) is called for each of the three fingerprints (`:404`) and for the two
coordinate equations (`:558`), never for the Pallas congruence: `CONGRUENCES` is 5 (`:41`).
Lean: `Forest` has `foldAt`, `fingerprintAt : ℕ → Option (Fin 3)` and `coordinateAt`
(`RootRows.lean:149-163`), and the Pallas congruence enters the lanes through
`Rows.FingerprintDerived` only (`FingerprintRows.lean:346-348`). So in both the terms of the
Pallas congruence are the leaves `1 … n` of three trees, after the constant leaf and before
the leaves of the quotient bits; a tree is two lanes when it has more than `rows` leaves
(`:572-583`). "Four with the congruence" is wrong for the Rust and for the model. No statement
depends on the count. Fix: "the leaves of the trees of its three fingerprints" in each place,
and drop the parenthesis in `key-profiles.md:454`.

#### F2. note, class (b): "`Layout::words` of the Rust is 143" is a theorem about a Lean transcription, and the list of readings does not name it

`PallasOrder.lean:693-697` ("**`Layout::words` of the Rust**"), `KeyProfilesOrder.lean:121`,
`:513`, `:904` ("**`Layout::words` of the Rust at the profile of … is 143**"), `:1286`,
`:1293`, `:26-28`. `rustLayoutWords` and `rustArity` are Lean definitions that transcribe
`words` and `arity`. The lists of readings (`PallasOrder.lean:91-98`,
`KeyProfilesOrder.lean:59-66`, `TrustBoundary.lean:4611-4617`, `key-profiles.md:582-599`) name
`rustSlots` and not these two. This is N2 of review 10 for a new pair of definitions. The
transcription is right (see "Checked", item 4) and the five numbers are also the measured
`pallasWords`. Fix: in reading 1 write "`rustSlots`, `rustArity` and `rustLayoutWords` are the
Rust's index arithmetic".

#### F3. note, class (b): the theorem is about the terms of the Pallas congruence; the order of the leaves follows by definitions, with no theorem

`PallasOrder.lean:95-96`: "What is a theorem is on the Lean side: for every order the model's
terms and leaves are in the order of the addresses". `pallasAt_pallasCong_sorted` (`:433-442`)
states that `(pallasCong ctx evs).terms.map Prod.fst` is `Pairwise (· < ·)`, under
`Ft : Ad.Fits p active`. No theorem is about the terms of `Cong.fingerprint` or about
`Cong.leaves`. The step is short and I read it: `Cong.fingerprint` maps the terms in order and
appends the quotient bits (`FingerprintRows.lean:108-111`), `Cong.leaves` is the constant, the
terms in order, the pad leaves (`MaskedLanes.lean:292-294`), and the quotient pads are at or
after `quotientStart`. Also the bullet `PallasOrder.lean:34-35` ("for every order and every
log") omits the hypothesis `Fits`, which the docstring of the theorem and
`TrustBoundary.lean:4570-4571` give. Fix: "the model's terms are in the order of the addresses
(under `Fits`), and the leaves of the fingerprint trees are these terms in order, by the
definitions `Cong.fingerprint` and `Cong.leaves`".

#### F4. note, class (b): what review 10 compared

`KeyProfilesOrder.lean:61-63`: "review 10 compared it at every word of the five profiles with
an independent transcription. The weight that the Rust has at word `r` is the model's weight of
the draw word at slot `r`; review 10 compared the two on one random wire for each profile";
`key-profiles.md:487-489`; `TrustBoundary.lean:4585-4586`. Exact statement: both sides were
Python transcriptions (of the Lean replay and of the Rust verifier), and `eq_table` / `eqW` was
one opaque function on both sides, so the evidence for reading 2 does not cover the convention
of the equality table in the product sumcheck. After this follow-up the evidence is: three
random wires and five wires with a challenge that makes weights zero, at each of the five
profiles, and the whole lists of terms, not only the weights. Fix: "compared transcriptions of
the two (the equality table as one opaque function)".

#### F5. note, class (b): line numbers

* `PallasBridge.lean:27` and `:531` cite `pallas_bridge` at `pcs/bitz/mod.rs:316-349`, and
  `PallasSum.lean:267` cites `:338-340` for the skip. These are not the lines at `8fd5d966`
  (`pallas_bridge` is `:325-358`, the skip `:347-349`). The new docstring of `padAt` in the same
  structure (`PallasBridge.lean:497-500`) cites `:346-356` "read at `8fd5d966`", which is
  right. The module docstring of `PallasBridge.lean` names another commit (`aebabca8`, `:39-40`).
  Fix: name the commit of the old citations, or move them to `8fd5d966`.
* `pallas_bridge` is cited as `:327-359` (`PallasOrder.lean:77`, `TrustBoundary.lean:4616`,
  `key-profiles.md:444`); it is `:325-358`. `fingerprint_bridge` is cited as `:361-415`; it is
  `:360-415`. The loop `:346-356`, `congruence` `:303-312`, the trees `:570-640`, `arity`
  `sumcheck.rs:16-18`, `check_batched_products` `:305` and `words` `:76-83` are right.

### Checked and sound (class (d))

#### 1. B1 is closed: the list of the terms is the Rust's, at the five profiles

* Lean. `Pallas` has `padAt : ℕ → ℕ := id` with `padAt_lt` and `padAt_inj`
  (`PallasBridge.lean:497-510`). `bridgeTerms` (`:534-539`) has at place `r` the terms
  `signedBits (A.pallasPad (A.padAt r)) (-(a.weight (A.padAt r))) 0`: the address and the
  weight are of the same pad word, for every `padAt`, so the congruence is the same equation
  (`sum_padAt`, `fieldSum_bridgeTerms`). `pallasAt` sets `padAt := O.word`
  (`PallasOrder.lean:305-308`). `pallasAt_bridgeTerms` (`:375-388`) states the list: the column
  terms, then for `r = 0, 1, …` the 256 bits at `pallasStart + 256 * r` with
  `-(a.weight (O.word r))`. `rustOrder_word_rustSlots` (`:933-936`):
  `(rustOrder …).word (rustSlots p)[i] = i`. The statements say what their docstrings say.
* Rust. `pallas_bridge` (`pcs/bitz/mod.rs:325-358`): for column `i` and `j < column_bits` the
  term `(column_start + 64 * i + j, ± weight * 2^j)`, no skip; then for word `i` with
  `pad_weight != 0` and `j < 256` the term `(pallas_start + 256 * i + j, -pad_weight * 2^j)`.
* Run (`terms.py`). Model side: `bridgeTerms` with `padAt`, `pallasAt`, `PadOrder.ofPerm`
  (`slot := L.getD i i`, `word := if r ∈ L then L.idxOf r else r`), `Canon.terms`, the starts of
  `PadAddresses`, the weights of the Lean replay. Rust side: `pallas_bridge`, the starts of
  `Layout` (`:131-141`), the weights of the Rust verifier. Both at the addresses of the five
  keys (`joinSplit2Addresses` and the others) with random masked column sums. Compared as lists
  of pairs.

  | profile | terms (random wire) | equal as lists, 8 wires | the definition before the fix |
  |---|---|---|---|
  | joinSplit2 | 38,058 | yes | differs |
  | joinSplit5 | 40,643 | yes | differs |
  | orchardRecovery | 38,083 | yes | differs |
  | saplingRecovery | 12,483 | yes | equal |
  | keySwitchKey | 9,311 | yes | equal |

  The eight wires are three random ones and five with a challenge that makes weights zero
  (below). A ninth run per profile puts zero weights at a random third of the words, in the
  permuted region too, through the list builders only: equal. 45 runs, 0 mismatches.
  `len(pallas_weights) = pallasWords` at each key.
* The zero weights. On random challenges no weight is zero at any of the five profiles (three
  wires each), so there is no structural zero. A weight is zero for special challenges: the
  last gate challenge `1/2` (one word: `Mask.gateWeight r 0 = 1 - 2r`), `1` (the `degree - 1`
  words of weight `r^(k+2) - r`), `0` (every word of the earlier rounds), the last `eta = 0`
  (125, 135, 125, 40, 28 words: all but the linear message and the terminal factors), a
  challenge `1/2` of the product sumcheck (4 words). In each case the Rust skips the word and
  the model drops its 256 terms, and the lists are equal. The two rules are the same rule on
  Pallas: a term of word `r` is `-w * 2^j`, zero exactly when `w = 0` because the
  characteristic is odd, so `Canon.terms` drops all 256 terms of a word or none; a column term
  is `± 2^(20k + j)`, never zero, and the Rust has no skip there. The fingerprints keep a term
  whose residue is zero on both sides (`Cong.fingerprint` has no filter,
  `FingerprintRows.lean:108-111`; `pcs/bitz/mod.rs:391-394`). For a general `Field Fp` of
  characteristic 2 the filter would drop single terms; the model is generic in `Fp` and this is
  not the Pallas case.

#### 2. `pallasAt_pallasCong_sorted`, and whether sorted is enough

* The statement (`PallasOrder.lean:433-442`): for every `Ad`, `O`, the data, `Ft : Ad.Fits p
  active`, `ctx`, `evs`, the addresses of `(pallasAt O …).pallasCong ctx evs).terms` are
  `Pairwise (· < ·)`. It is about the terms after the filter of `Canon.terms`, column terms and
  pad terms together, and holds trivially on a log without a final claim (the empty
  congruence). The docstring says this, with the condition; of `Fits` the proof uses
  `columns_eq`, `columnBits_le` and `foldBits_le`. `pallasAt_bridgeTerms_addresses`
  (`:411-422`) has a right side without `O`.
* The Rust's list is strictly increasing too: column `i` is in
  `[column_start + 64 i, column_start + 64 i + column_bits)` with `column_bits ≤ 64` (58, 59,
  59, 59, 55 at the keys; the masked sum is a `u64`), `round_start ≥ column_start + 25 * 64`
  and `pallas_start ≥ round_start` (`:131-141`), then word `i` at `pallas_start + 256 i`.
  `terms.py` checks it on every run.
* So yes: two strictly increasing lists with the same set of pairs are the same list, and
  sorted by address pins the order. It does not pin the weights. Which weight is at which
  address is `pallasAt_bridgeTerms` with `rustOrder_word_rustSlots` on the Lean side and
  readings 1 and 2 on the Rust side.

#### 3. Draw order, the existing endpoints, and the two games at an order

* At `padAt := id` the body of `bridgeTerms` is the old body up to unfolding `id`.
  `PadAddresses.pallas` (`PallasLayout.lean:244`) does not set the field. `pallasAt_draws`,
  `pallasSourceAt_draws`, `pallasCompiledAt_draws`, `padGapAt_draws` are still `rfl`
  (`PallasOrder.lean:233-236`, `:311-319`, `:540-555`), and `pallas_bridgeTerms` (`:394-405`)
  states the old list by `rfl`. `Pallas` has two constructors with `pallasPad :=` (`pallas`,
  `pallasAt`).
* No statement text of an existing theorem changed in the six files (`diff` of the two
  snapshots): `KeyOpeningRomOrder.lean` differs in docstrings only, `KeyProfilesOrder.lean` in
  docstrings and eight new theorems, `PallasShape.lean` in one proof line. The `_profile_` and
  `_pallas_` endpoints are about `PadAddresses.pallas`, whose value is the old one. The
  `_order_` and `_rust_` endpoints keep their text and change meaning at an order that is not
  the draws, as intended: the model there now lists the terms by address.
* The two games at an order: `recovery16OrderRealGame`, `recovery16OrderSimGame` and the two
  at `2 ^ 17` take `(P := pallasCompiledAt O)` (`KeyOpeningRomOrder.lean:297-314`, `:533-548`).
  `pallasSourceAt O` and `pallasCompiledAt O` are `Forest.source` and `Forest.compiled` of
  `pallasBridge₀At O`, whose congruence is `(pallasAt O).pallasCong`
  (`PallasOrder.lean:515-537`); the prover's rows are those of `(pallasAt O).bridge`, with the
  same `pallasCong` (`PallasBridge.lean:820-823`); `pallasAt_built` has `leaves := rfl` and
  `root := rfl` (`PallasOrder.lean:652-653`). `padAt` is read in `bridgeTerms` only, and
  `pallasPad` in `bridgeTerms`, `pallas_address` and `Pallas.Layout`. So the leaves, the root
  and the rows come from one list, and the simulated game has the leaves of the real game in
  the same order, for every order. The section "What sees the order of the terms"
  (`KeyOpeningRomOrder.lean:46-66`) is accurate, up to F1.
* Pins: the 122 declarations of the three Phase E files and `Pallas.sum_padAt` are pinned (102
  before, 21 new).

#### 4. N1: `rustArity` and `rustLayoutWords`

* Rust: `arity(len) = len.next_power_of_two().ilog2()` (`sumcheck.rs:16-18`);
  `rounds = arity(self.layout.products)` (`masked_pallas.rs:305`); `words` is
  `product_start(products)`, plus `2 * arity(products) + SACRIFICE_WORDS` when
  `products >= 4` (`:76-83`).
* `rustArity n := Nat.clog 2 n` (`PallasOrder.lean:682`) is the same function: 0 at 0 and 1,
  1 at 2, 2 at 3 and 4, 3 at 5 and 8, 4 at 9, 12 and 16, 5 at 17; no mismatch for `n < 5000`.
  Below four products neither side reads it.
* `rustLayoutWords` (`:696-697`) is `Layout::words`: equal at the five keys (143, 153, 143, 43,
  31), at six synthetic profiles, two of them with `batchRounds ≠ arity(products)` (there
  `rustWords` differs and `rustLayoutWords` does not), and at twelve group lists with 1 to 17
  products.
* `rustLayoutWords_eq_padTotal` (`:898-901`) has the hypothesis
  `p.batched = true → p.batchRounds = rustArity p.products`, its docstring says that `Shaped`
  does not give it, `<key>_batchRounds` prove it at the three batched keys (`4 = clog 2 12`),
  and the docstrings of `rustWords`, `rustSlotsFrom`, `rustSlots` and `rustWords_eq_padTotal`
  now say that they count by `p.batchRounds`. N1 is closed.

#### 5. The prose after the fix

* N2: "reduces review 9's reading to the reading of `rustSlots`" (`TrustBoundary.lean:4594-4597`,
  `key-profiles.md:476-481`, the headline `:414-420`). Closed.
* N3: "through `Pallas.Built` and through the packing (`pallasAt_packed` …)"
  (`KeyOpeningRomOrder.lean:36-44`, `TrustBoundary.lean:4575-4576`, `key-profiles.md:545-547`).
  Closed.
* N4: "No game at an order is defined at these two keys … by a rewrite"
  (`KeyProfilesOrder.lean:41-49`, `:1266-1279`). Closed.
* The six `_rust_` docstrings (`KeyProfilesOrder.lean:340-351`, `:403-407` and the four
  siblings): the headline names the Rust's indices and order, and the next paragraph says that
  this is a reading and not a theorem about the Rust. Accurate.
* The lists of what is still a reading (`PallasOrder.lean:89-98`, `KeyProfilesOrder.lean:59-70`,
  `TrustBoundary.lean:4611-4617`, `key-profiles.md:582-599`): the three items are the three
  that the fix leaves, and "the model at the order of the draws is not the Rust's in either
  respect" is right at the three batched keys. Two additions: F2, and that the clause of
  reading 3 on the zero weights is a fact about Pallas that the Lean does not state (item 1
  above).
* `key-profiles.md` section 7, "What changed in existing files": matches the `diff` for the six
  files of the snapshot.

### Not checked (class (e))

* Nothing was built or elaborated; "builds green" and the `rfl` proofs are taken from the
  author. The Lean lists were evaluated by a Python transcription.
* `PallasLayout.lean` ("Scope") and `KeyProfilesRom.lean` (one bullet), which section 7 lists
  as changed in comments: not in the snapshot, not read. Review 10 cited
  `PallasLayout.lean:59-68` under B1.
* The working plan and the progress log (the texts listed under B1 and N2, N3): live files, not re-read.
* `key-profiles.md` outside section 7 (review 10 cited `:43-48` under B1).
* As before: `eq_table` against `eqW`; that the Rust tree code has leaf `k` at factor `k`
  beyond `pcs/bitz/mod.rs:570-640`; the correspondence of `witnessBits`, `folds`, `logBits` and
  `columnBits` of the five keys with the Rust's shapes (measured, review 9); the column terms
  of `pallas_bridge` against the model beyond the list comparison of item 1; the target of the
  congruence (`bridgeTarget`), which the fix does not touch.
* The proofs of the new lemmas beyond their statements.
