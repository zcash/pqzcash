# Review 14: the view of the prover in rounds, the averaged leaf bound

Reviewed: the view of the prover in rounds, `roundsProver_view_congr` (`LeafView.lean`),
`roundsProver_leaf_expect_prob_le` (`CoinHits.lean`) and `rust_leaf_expect_prob_le`
(`LeafViewRust.lean`), with their pins. Later commits of this branch address its should-fix items
on the files of this PR.

Reviewer: fresh agent, read-only. Snapshot of the work as left (293 modules). Under review:
`LeafView.lean`, `CoinHits.lean`, `LeafViewRust.lean`, the block "Hinoki ZK: the view of the
prover in rounds and a closed column of level 0" of `TrustBoundary.lean`, the docstring changes of
this work in the four files of Lemma A (`PadFibre.lean`, `LeafRank.lean`, `LeafRankNovel.lean`,
`LeafRankMembers.lean`; diffed against their earlier version: prose only),
`notes/drop-salts-lean.md` §5, the draft's section on this work, the working plan's paragraph and
the progress log's entry. Rust read at `8fd5d966`. Not built; no tool run on the Lean. Lean line
numbers are those of the reviewed snapshot. The draft, the working plan and the progress log are
not in this PR.

**Counts: 0 blockers, 4 should-fix, 7 notes; 12 items checked and sound; 5 not checked.**

No Lean statement is false or vacuous. `roundsProver` is the prover in rounds of the endpoints:
the endpoints' hashed prover `workProver₃` squeezes `(wideLayout …).prover`, which is
`romLayout`'s prover, which is `roundsProver` (`withHalt` keeps the prover). The new statements
are generic and can be instantiated with exactly those arguments. No Lean term instantiates
them there. The congruence lemmas hold the right things fixed and cover the complete
`Rounds.View`. The averaged bound is arithmetically right and `hunif` holds at the endpoints'
reading (provable, not proved). The should-fix items are about prose:

1. "the prover of the endpoints" and "the designed prover" for what is the prover in rounds;
2. "as design D1 says" for an order that D1 does not have: the existing chain does the leaf
   step before programming;
3. `hunif` described as an assumption on a parameter, when at the endpoints' reading it is a
   provable fact;
4. the Lemma A part of the short note now says less than the Lean has.

---

## (a) Errors

None in the Lean.

## (b) Overclaims in prose

### SF-1 (should fix). "The prover of the endpoints" and "the designed prover" mean the prover in rounds

Locations:

* `LeafView.lean:13-17`: "This file shows that the designed prover has this view. … the prover in
  rounds of the placement S (`CompactS.roundsProver`, the prover of the endpoints through
  `Recovery.romLayout`) are a function of that staged view".
* `TrustBoundary.lean:5003-5004`: "What is shown: the view of the designed prover is the staged
  view of [Lemma A]".
* `drop-salts-lean.md:166-167`: "the prover in rounds of `Recovery.romLayout` and so of the
  endpoints".
* The working plan's paragraph: "the view of the prover of the endpoints (`roundsProver` of
  `Recovery.romLayout`) is a function of the staged view".
* The progress log's headline: "the prover's view is the staged view of the pads, in Lean, for
  the prover of the endpoints".

What is true:

* `roundsProver` is the same object as the endpoints' prover in rounds:
  * `placementSLayout.prover := roundsProver` (`PlacementSRounds.lean:604`);
  * `romLayout` is `placementSLayout … |>.withHalt`, and `withHalt` keeps the prover
    (`PrefixRoundsS.lean:752`);
  * `wideLayout := romLayout` (`RecoveryRomSqueeze.lean:86`);
  * `workProver₃` squeezes `(wideLayout …).prover x w` (`RecoveryRomWork.lean:508-519`);
  * `keyRealGame` runs `workProver₃` with `ℰ = rustDecoder R₀.withPoints …` and
    `𝒦 = rustCode` at `Hd × (Fin G.pins → F128)` (`KeyOpeningRom.lean:131-135,170-189`).
* `rust_leaf_expect_prob_le` can be instantiated with `Γ = game (tableModel …)`,
  `Pr = E.rounds …`, `good = E.good D`, `u = blindSq …` and `R = R₀.withPoints`. No Lean term
  does so.

What is not shown:

* **The endpoints' prover is `workProver₃`, and it publishes more than `roundsProver`'s view.**
  It also has the columns of both trees. These are read directly from `wideRows₁ = rows₁` and
  `sqRows₂`, not from the messages: the opened columns of level 0 at `sqOpened₁` in the third
  chain, and those of level 1 at the end. It also publishes the roots, the salts of level 1 and
  the nonces.
* **The opened columns equal values of the view only on a passing run.** For a passing run this is
  `wideLayout_open_rows` and `placementS_rows`. A failed attempt that reached the first opening
  also leaves its columns of level 0 in the cache. They are a function of the staged view, but no
  lemma ties them to `roundsProver`'s view. When the prefix is stuck and the attempt plays on,
  they are not in its messages at all (N-3).
* **"Is the staged view" should read "is a function of the staged view".**

Smallest fix:

* Say "the prover in rounds of the endpoints' layout (`romLayout`), which the hashed prover
  `workProver₃` squeezes";
* add one sentence on the tree outputs, with the two lemmas above;
* replace "is the staged view" by "is a function of the staged view" in the pin comment and in
  the progress log's headline.

### SF-2 (should fix). "As design D1 says": D1 has the leaf step before the programming step

Locations:

* `LeafView.lean:37-39`: "That dependence is what the programming step of the random-oracle
  proof removes, at its cost `εB`; the leaf bound below is for the game after that step, as
  design D1 of `notes/drafts/drop-salts.draft` says."
* `TrustBoundary.lean:5012-5014`: "ONE STAGE IS ENOUGH HERE BECAUSE …".
* `drop-salts-lean.md:197-199`.
* The working plan: "The route is 'program the oracle first, then bound the leaves'".
* The progress log: "Route taken: program first, then bound the leaves".

What the Lean has: `fsOpenRealGame_views_error_bound` (`FiatShamirOpen.lean:1012-1080`) applies
`honestLoop₃_twoPhase_error_bound` (the leaf step, honest to delayed) first, and then
`programQueries_error_bound`. Both are applied pointwise in the states. D1 of the draft
describes this order (draft lines 175-179).

* **"Program first" is not the order of the existing chain.** It is U1 and U3. The bad event
  `Bad₀` is defined in the delayed game, which has not been programmed. Then
  `programQueries_error_bound` must be applied again: to the delayed loop, with the observer
  extended to return its leaf queries and the positions, and at the cost of a second `c · εB`.
  The draft (U3, lines 215-221 and 312-318) says this. The Lean docstring and the progress log
  cite the wrong item, and they do not say that the route reverses the existing order.
* **The claim itself is right for the model.** In `openDraw` the tapes are drawn independently
  of the state (`FiatShamirOpen.lean:970-972`). With all challenges fixed, the coins are fixed.
  So one stage is exact in the programmed game.
* **No point of the chain, as designed, needs the columns of level 0 to be unpredictable before
  programming.** In the delayed game the roots are hashes of uniform digests. So `OpenPassFail`
  and the freshness of the roots do not read the columns. The pre-phase queries are bounded
  unconditionally (`leaf_value_prob_le`). The only requirement is the transfer of U3, which is
  text.

Smallest fix: replace "as design D1 … says" by "as U3 of the draft plans: the existing chain
(`fsOpenRealGame_views_error_bound`, design D1) does the leaf step before programming, so the
route reverses that order". Add the same clause to the progress log and the working plan.

### SF-4 (should fix). The Lemma A part of the short note now understates the Lean and does not point to §5

`drop-salts-lean.md` says:

* §3 item 9, line 140: "The sum over positions and the expectation over coins are not in the
  Lean."
* §4, lines 147-150: "That the coins of a game are `novelCoins β (raw …)` … the frames of the
  endpoints are parameters"; "The sum over positions and the expectation over the field coins
  (item 9)".

This work now has these:

* `sum_expect_coinHits_le` and `roundsProver_leaf_expect_prob_le`;
* `rustFrame_coins`, used in `rust_leaf_expect_prob_le`.

The pin comment points to the statements of this work that add the last two; the note does not.
Fix: add "(see §5)" at both places.

## (c) Vacuity or hidden content in hypotheses

### SF-3 (should fix). `hunif` is true at the endpoints' reading. The prose describes it as an assumption on a parameter

Locations:

* `CoinHits.lean:38-44`: "the binding points are `R.z hd` of the header (a parameter of the
  model, `HeaderReading`; `GoodProbAssembled.lean` assumes them uniform, `hzlaw`)";
* `LeafViewRust.lean:28-30`;
* `TrustBoundary.lean:5027-5028`;
* `drop-salts-lean.md:204-207`;
* the progress log's "Hypotheses".

At the endpoints `R = R₀.withPoints` (`KeyOpeningRom.lean:131`), and `R.z hd = hd.2`
(`HeaderSampled.lean:88-97`). Under the uniform law of `f`, with `Pr = E.rounds`:

* binding point `i` is `f128OfBlock (blk (f (R₀.nh + i)) 0)`;
* DEEP point `m` of round 0 is `slotF (f (nh + np)) (1 + pins + m)` (`rustRaw`,
  `deepSlot … 0 m = 1 + pins + m`).

These read distinct challenges, or distinct blocks of one challenge, because
`1 + pins + deep₀ 0 ≤ 9 < k` (`k = 64`, or `128` at the key switch). So they are independent
and uniform: `map_f128OfBlock`, as in `withPoints_hz`.

So:

* `hunif` is satisfiable and true for the endpoints' model.
* It hides no content.
* It is false for readings with constant binding points (the miniatures), where the theorem is
  vacuous. That is harmless.

The prose cites `hzlaw` as an assumption. `withPoints_hz` already proves the binding-point
half.

Smallest fix: say that at `R₀.withPoints` the hypothesis holds by `withPoints_hz` and the slot
layout of group 0. Better, prove it: `hunif` at `R₀.withPoints` and `Pr = E.rounds`, perhaps
50 lines.

## Notes

### N-1. Closed by point, not by index

`rust_leaf_expect_prob_le` (`LeafViewRust.lean:98-100,118-120`) says "row `j` of the first
tree is not opened". The Lean condition is `∀ a, (rustRawAt …).pos₀ a ≠ bitsPoint β j`, with
`pos₀ = bitsPoint β ∘ posIdx` (`GoodProbCoins.lean:158`).

* The two conditions agree when `bitsPoint β` is injective on `Fin (2 ^ h₁)`: `β 0 … β (h₁-1)`
  independent.
* `hβ` gives that only for `h₁ ≤ n`. Otherwise the Lean event is a sub-event of "row `j`
  closed", and the bound is for the smaller event.
* At `beta128` with `h₁ ≤ 19` it is moot.

Fix: say "the point of row `j` is not an opened point", or add `h₁ ≤ n`.

### N-2. The law of the challenges is that of the interactive layer, not of the hashed game

The averaged statements take `f` uniform on `Fin (nh + np + G.groups) → Fin k → Block`. In
`keyRealGame` the shadows and the loop tapes are `default`
(`fun ω => ((ω, default), default, default)`, `KeyOpeningRom.lean:184-185`), and tapes are cut
at the stops.

* The uniform statement is the right one. The hashed prover does not read the unread blocks,
  so they may be refilled uniformly (the shadow files).
* That transfer for this event is part of "the squeeze, loop and hash layers are not unfolded".
  It should be listed in the U3 work.
* A version for any law `ν` under which `hunif` holds is a five-line change, because `hfix` is
  pointwise in `f`.

### N-3. "Failed attempts included" holds for `roundsProver`, with one gap in the hashed game

`roundsProver_msg_congr` covers every message (`stageVals` at full coins, a slice of
`laterRowsC`, `OpeningRounds.lean:234`; `openColumns₀C` is stage `lanes₀ + 3`) and the final
response (`none` on failure). So the claim is right for `roundsProver`.

In the hashed game a failed attempt that reaches the first opening reveals `rows₁` at
`sqOpened₁` from `wideRows₁`. On a completed prefix these equal values in the messages. On a
prefix that is stuck (`Stop.stuck`, no public stop, `RecoveryRom.lean:63-64`), `stageVals`
is `[]` while the hashed prover still opens. Probability zero for pairs of the relation; worth
one clause where "failed attempts included" is claimed.

### N-4. The bound drops `Pr[E]`

`roundsProver_leaf_expect_prob_le` bounds `Pr[E ∧ …]` by `|B|^-(T - coinHits)` and drops the
factor `Pr[E]` (`CoinHits.lean:299-305`). The docstrings state the result correctly ("for
every event `E`"). The relative form, with `· Pr[E]`, is only in the fixed-challenge lemma.
D5 does not need it.

### N-5. The working plan's paragraph says "is the existing game at another leaf format"

The working plan's paragraph says: "the game without level-0 salts is the existing game at
another leaf format, so it is additive". This reads as if the game existed. It is design D2 and
is not defined. Say "would be". That paragraph itself does not repeat "no game or endpoint
without salts exists"; the Lemma A sentence just before it does. Every other text of this work
says it: the three module docstrings, the pin comment, note §5 and the progress log's entry.

### N-6. The leaf hash of the Rust has no position

`hash_salted_leaf` and `hash_row` (`pcs/commitment.rs:382-397` at `8fd5d966`) hash the salt
and the 16-byte elements only. Without the salt, two equal columns of one tree have equal digests.
The pair term of U2 (`leaf_pair_prob_le`) is therefore needed and cannot be dropped. This work
does not touch it; the draft has it.

### N-7. A design remark on U2: discarded columns against queries

U2 says that for "a row of a discarded attempt … against a query" the unconditional bound
applies. But the observer's queries can depend on the discarded attempt's transcript entries
in the cache, which hold its pad-dependent values (only through a query that hits such an
entry). So the bound needs the `OpenJunkGuess`-type argument of U4, not only
`leaf_value_prob_le`. This is text, not Lean.

## (d) Checked and sound

1. **A, the prover.** The chain from `joinSplit2_profile_rom_finite_security`
   (`KeyProfilesRom.lean:546`) runs through `recovery16PallasRealGame`, `recovery16RealGame`,
   `keyRealGame` and `workProver₃` to `(wideLayout …).prover` and then to `roundsProver`.
   * Same frame (`E.frame = groupFrame …`), code (`rustCode`), decoder (`rustDecoder
     R₀.withPoints`), pin solve (`layout … .C`, read only by the halt and `realRunChecked`) and
     public check (`E.good D`, as `good`).
   * Between them:
     * the squeeze and loop (`squeeze`, `loopRules`, whose stops read `G.rounds`, a function of
       the view: `PositionsLoop.lean:506-515`);
     * the trees (`wideRows₁`, `sqRows₂`);
     * the hash layer.
   * Only the trees see the pads other than through `roundsProver` (SF-1).
2. **B, what is fixed.** `realRunChecked_congr` fixes `x, w, hc, s, (v, oc)`.
   `roundsProver_*_congr` fix `x, w, s, cs`, which determine the header coins, the prefix
   coins and `oc` (`roundsStaged`). The conclusion of `roundsProver_view_congr` is
   `Rounds.Prover.view = (rounds ω [] cs, last ω cs)`: every message with its challenge, and
   the final response. Halts, stop rules and abort reasons are functions of it.
3. **The length condition is the real number of rounds.** `hlen : cs.length = nh + np +
   G.groups` is the number of rounds of `placementSLayout` and `romLayout`.
4. **Messages.** The proof of `roundsProver_msg_congr` reads the partial coins of `cs.take j`
   with `stage_congr` (frame in rounds). It then shows that each functional of stage
   `j - (nh + np)` at the full coins is in `laterRowsC`. Prefix messages read the pins only.
   The pins are the first part of the staged view.
5. **`roundsProver_leaf_guess_prob_le`.**
   * `hJ` follows from `Frame.J_coins` and `hκ`; `hℓ'` from `resultWeights_cube`;
   * `raw` is constant in `h`;
   * the guess of the table is recovered by `map_lanesC_injective`;
   * `column₀_eq_map_columnAt` unfolds `ColumnCode.column₀` (`PlacementSColumns.lean:81-83`);
   * `rustCode_ev₀` is `rfl`.
6. **`expect_hits_le`.** `E[a^(T-h)] ≤ a^T · E[|B|^h] = a^T · ∏ E[f_i] ≤ 2^u a^T`.
   * `card_pow_eq_le_one` is the injectivity of `z ↦ z^(2^e)` in characteristic two.
   * The product of the averages is `Finset.prod_univ_sum` over `uniform (Fin u → B)`.
   * `inv_pow_sub_le` covers `c > T`.
7. **`coinHits_eq_hits`.** It matches `coinHits`: the binding points with `lanes₀`, the DEEP
   points of round `k₀` with `lanes₀ - 1`.
8. **`roundsProver_leaf_expect_prob_le`.** It does the open and the closed case, uses `t =
   coinHits`, and takes the expectation per `j`. The event is right for the ROM step: the
   guess is `str v j`, a function of the view, and may be constant in `j`. So one application
   per leaf query bounds "some closed row equals the query", with the digests, the observer's
   coins and the other attempts fixed outside.
9. **Numbers.**
   * Recovery: `pins = 2`, `deep₀ 0 = 6` (`KeyOpening.lean:63-80`, `Disclosures.lean:74`),
     so `2^8`.
   * Key switch: `deep₀ 0 = 5`, so `2^7`.
   * `lanes₀ = 4`, so `T = 8` and `|F128|^-8 = 2^-1024`.
   * At `recovery16`: `2^18 · 2^8 · 2^-1024 = 2^-998`.
10. **`encodeList_injective`.** Length, then `decodeList_encodeList`.
11. **"No game or endpoint without salts" is stated** in the three module docstrings, the pin
    comment, note §5 and the progress log (the working plan's paragraph: see N-5).
12. **The docstring changes in the Lemma A files** are prose only (diff against their earlier
    version). They say what the Lean has, except as in SF-4.

## (e) Not checked

* The build and the pin census: not run, per the rules.
* Whether the shadow-free bridge (`ShadowFree*.lean`, `ShadowUnread.lean`) transfers to the
  leaf event (N-2): not read in detail.
* That the opened columns of a failed attempt, on a completed prefix, are a function of its
  messages (N-3): argued from `laterRowsC_eq_flatMap` and `ColumnReader.columnOf₀`, not traced to a
  lemma.
* U1–U4 as a whole, the discharge of `OpenPassFail` and `OpenJunkGuess` at the endpoints:
  design text, out of scope.
* Level 1 and the Rust's loops of the positions.
