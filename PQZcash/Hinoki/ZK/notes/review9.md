# Review 9: the production profiles, the unbatched branch, the fixed-profile endpoints

Written 2026-12-26. Independent, read-only review of the snapshot
(a scratch copy, not in this PR: 245 files of `ZK/`, `PQZcash.lean`, `TrustBoundary.lean`) against
the state before the change (a scratch copy of `ZK/`) and against the Rust
(`zakura-core/common`, `git show 8fd5d966:<path>`; paths below are under `crates/hinoki/src`
unless a crate is named). Nothing was built and nothing was run in Lean or cargo. Lean line
numbers are those of the snapshot.

Result: **no blocker, 1 should fix, 5 notes.** The should-fix is one false sentence in a note;
no Lean statement is wrong as far as I checked. I found no place where the unbatched model
differs from the Rust's unbatched prover, no copy-paste error between the five keys, and no
numeral that does not re-derive.

One limit on everything called "measured" below: I did not run the probe. I used the output
files that stream S87 left in a scratch directory (`profiles/out/{js2,js5,orchard,sapling,keyswitch}.txt`, not in this PR)
and re-derived from them and from the Rust source by my own scratch scripts, not in this PR (`order.py`,
`nr.py`). If those five files are not what the probe printed, the checks marked (M) fall.

## Findings

### S1. should fix, class (b): `notes/key-profiles.md:381-382`, "the hashed items are the same"

Text: "The transcript absorbs the nonce as 8 bytes on both branches, so the hashed items are
the same; the proof bytes differ (8 bytes for a nonce, not 2), which is inside the parameter
`ser`."

Wrong for the Rust. `Opening::exchange` absorbs a tag only when compact work is on
(`pcs/mod.rs:337-339` at `8fd5d966`):

    if self.compact_work {
        transcript.absorb_slice(b"compact opening work v1");
    }

It builds both the reduction transcript and the ring-switch transcript. So at SaplingRecovery
and the key switch the headers of these two transcripts have one item fewer than at the three
other keys. `notes/schedule.md:56` and `notes/placement-s-impact.md:67` already record the tag;
section 6 of `key-profiles.md`, which says it was read line by line, does not.

Effect on the Lean: none that I found. The headers `hdr`, `hdrO₁`, `hdrO₂`, `stmt`, `frame`
are parameters of every endpoint with length hypotheses only, and no Lean file names the tag
(grep over the snapshot). The Lean docstrings on the cap (`KeyProfilesRom.lean:66-73`, `:1301-1307`,
`:1467-1473`, `RecoverySites.lean:168-174`) do not repeat the sentence.

Smallest fix: replace the sentence by "The transcript absorbs the nonce as 8 bytes on both
branches. The header of the two exchange transcripts lacks the tag `compact opening work v1`
when compact work is off (`pcs/mod.rs:337-339`); the headers are parameters of the model
(`hdr`), so no statement changes. The proof bytes differ …".

### N1. note, class (b), in the safe direction: the pad-word order caveat does not apply at the two keys with one product

Text, `TrustBoundary.lean:4391-4393`: "THE ORDER OF THE PALLAS PAD WORDS is that of the draws
at all five keys, the model's and not the Rust's (`product_start`); that the endpoints hold
for the Rust's order is NOT CHECKED". Same claim: `KeyProfilesRom.lean:100-101`,
`PallasLayout.lean:47-56`, `key-profiles.md` sections 1 and 7, the working plan ("Not in any theorem:
the Rust's pad-word order").

At SaplingRecovery and the key switch the two orders are the same sequence, by reading:

* Rust: `Exchange::private` gives message `k` pad word `k` in call order
  (`masked_pallas.rs:203-210`); `reduce` calls it for the linear message
  (`:398`), `reduce_masked` for `degree` messages per round and then for the factors in order
  (`pallas_gate_sumcheck/mod.rs:198-204`, `:224-229`); the six words of product 0 start at
  `product_start(0) = messages` (`masked_pallas.rs:58-60`). `Layout::pad` writes word `i` at
  `pallas_start + 256 * i` (`pcs/bitz/mod.rs:201-207`). With one group of degree 2:
  linear, 2 per round, factor 0, factor 1, then `a, b, ab, a', b', a'b'`.
* Model: `pallasSteps` with `groups = [2]` is `headerWork, pallasLinear, pallasRound × gateRounds,
  terminalFactor 0 0, terminalFactor 0 1, productOperands 0 1, projection, pallasFinal`
  (`Prefix.lean:316-333`), with `padCount` 0, 1, `degree`, 1, 1, 6, 0, 0
  (`PallasRows.lean:942-949`), `opPads false u = [a, b, a * b, a', b', a' * b']`, and
  `pallasPad i = pallasStart + 256 * i` (`PallasLayout.lean:233`).

So the permutation between the two orders is the identity at these two profiles (it is not
for an unbatched profile with two or three products, and not at the three batched keys, where
the model interleaves the triples with the factors). The prose says "not the Rust's" at all
five keys; at two of them the caveat is empty. This is my reading and not a theorem.

Smallest fix: in the three Lean texts and the note, say "at the three keys with a product
sumcheck" and add that at the two keys with one product the order of the draws is the order
of `product_start`.

### N2. note: the disclosure "the order of the sites was not compared" can be closed by a comparison; I made it and the orders agree (M)

Text: `KeyProfilesRom.lean:53-54`, `KeyOpeningRomPallas.lean:73`, `KeyOpeningSites.lean:33-34`,
`TrustBoundary.lean:4376`, `key-profiles.md` section 9.

I transcribed `labelSites` over `pallasSteps ++ bridgeSteps`, `reductionSteps` and
`ringSwitchSteps` (`RecoverySites.lean:382-442`, `Prefix.lean:327-352`) into a script and
compared, site by site and in order, with the first complete proof in each probe output: a
sample with its byte length, a compact search with its bits, a circuit search. For all five
keys the circuit transcript, the reduction transcript and the ring-switch transcript are
identical in order (129/693/250, 138/763/257, 132/728/240, 128/728/241, 105/583/235 sites),
after the two differences that `RecoverySites.lean:75-93` already lists: the rejection loop of
the three primes (49 to 129 samples of 8 bytes measured, 3 in the model) and the 32-byte
context sample after trace packing. This is not a Lean statement and it is one proof per key;
it does support replacing "was not compared" by "compared on one honest proof per key by
script (review 9)". The script is in my scratch directory and will not survive; the method is
the paragraph above.

### N3. note, class (b): the working plan, lines 873-874, is stale against the same paragraph

Text: "(circuit facts, plus sixteen integer facts of the profile, `KeyNumbers`, proved only for
the old single-relation profile)". The same paragraph, twelve lines down, says the sixteen
facts are proved for the five keys. Smallest fix: "proved for the old profile and, since
2026-12-26, for the five production profiles".

### N4. note, class (b): stale counts and line numbers in `notes/key-profiles.md`

The note's header says "final state after parts 2a, 2b and 2c".

* `:340` "239 of the 245 files of `ZK/` are byte-identical". Against `unbatched/before` the
  snapshot has 234 identical files and 11 changed (5 in docstrings only, 6 in code;
  the progress log, lines 3701-3704, has the right count). 239 is the count after part 2a.
* `:270`, `:322` "`RecoverySites.lean:388`": the entry is at `:391` (the docstring of
  `Site.work` grew by three lines in part 2c).

### N5. note: line numbers of two revisions of the same Rust file inside one new docstring

`PallasFinal.lean:145-147` (`Profile.Shaped`, new): "(`arity`, `masked_pallas.rs:300-303`)" and
"(`finish`, `masked_pallas.rs:372-374`, READ at `8fd5d966`)". The first is the line range at
`aebabca8` (I checked: `arity` is at `:301` there and at `:305` at `8fd5d966`). The same mix:
`PallasRows.lean:379-382` (`:364-385` and `:372-374`) and `:893-895` (`:81-95` and `:85-98`). Each number is right
for its revision, and the new ones are tagged. A reader who opens the file at one revision
finds half of them four lines off. Smallest fix: tag the untagged ones "at `aebabca8`", or
move them (the file changed only in imports and the transcript type between the two
revisions, see D4 below, so a uniform shift of +4 after line 18 is right).

## Checked and sound

### A. The unbatched model against the Rust's unbatched prover

* A1. The three checks. `sacStep` (`PallasRows.lean:305-314`) against `sacrifice`
  (`masked_pallas.rs:274-299`): `d - w[n] + τ w[n+3]`, `e - w[n+1] + w[n+4]`,
  `d e - w[n+2] + τ w[n+5] + τ e w[n+3] + d w[n+4]`, with `n … n+5 = a, b, c, a_alt, b_alt,
  c_alt`. Signs, indices and factors equal. I expanded the third at `d = a - τ a'`,
  `e = b - b'`, `c = ab`, `c' = a'b'` by hand: zero.
* A2. The six words. `opPads false` (`[a, b, ab, a', b', a'b']`) is `prepare`
  (`masked_pallas.rs:85-98`) on a stride of six. `Layout::pad` draws all `words()` field
  elements and then overwrites the third of each chunk (`pcs/bitz/mod.rs:188-200`): four
  uniform words and two products for each product, as `Triple.Factors` uniform plus the two
  products.
* A3. The messages and their order: `X = left + a`, `Y = right + b` (the two checks of
  `masked_product`, `:253-272`, are those of `opStep`), then `τ`, then `d`, `e`
  (`Triple.respond`, `Triple.lean:155`). `gstep` passes the `n` before `opStep` to `sacStep`,
  and `gnext` advances by `opCount false = 6`.
* A4. When `τ` is sampled: after `X`, `Y` are absorbed and with no search
  (`self.challenge()` at `:278`, a plain `sample`); `Kind.Sent` for `triple` applies the rule
  to `(q, (X, Y), coin)` (`Schedule.lean:418-421`), `productRule false = fun _ _ coin => coin 0`
  (`Replay.lean:397-403`), and `labelSites` gives the step `pallas 1` and no search
  (`RecoverySites.lean:390-391`). (M): the measured proofs of the two keys have exactly that
  sample at that place.
* A5. Abort on `τ = 0`: `:279-281` returns before `d`, `e` are written; `Kind.Sent` asks
  `rule … ≠ 0`; one stop for the product (`RecoveryStops.lean:175`, `:202`, `:236`;
  `pallasStopCount = 1` at both keys). The uncommitted tree changes only what the abort is
  called (`transcript.abort(PublicAbort::ZeroSacrificeChallenge)`).
* A6. The final claim: no `check_batched_products` below four products (`:372-374`), then the
  search, `η`, and the value plus the checks with the powers `η^(k+1)` (`:375-380`).
  `finalStep` (`PallasRows.lean:383-390`) with the guard `st.tOk = true ∨ p.batched = false`.
  Check order for one product: `x`, `y`, `d`, `e`, `de`, then the terminal check of row 6, in
  both.
* A7. `padTotal`: 43 = 1 + 2·17 + 2 + 6 and 31 = 1 + 2·11 + 2 + 6, the Rust's
  `messages + 6 * products` with `messages = 1 + degree * rounds + terminals`
  (`masked_pallas.rs:38`, `:76-83`).
* A8. The round of the gate sumcheck at degree 2 is the same code as at degree 5
  (`pallas_gate_sumcheck/mod.rs:198-216`, generic in `self.degree`); `Affine.gateForm`
  (`PallasSum.lean:61-64`) is generic in `d`.
* A9. The sites, (M): N2 above, all five keys, order included.

### B. Hiding for the unbatched branch

* B1. The statement is about the model of A: row 5 has the kind `.triple .pallas (.pallas 1)`
  (`Prefix.lean:285-286`), and `Kind.real_hvzk` (`Schedule.lean:461-528`) is for every rule and
  every admissible clear values; its `triple` case is the lemma row 9 of a batched key uses
  (`Triple.coinStage_hvzk_capstone`, `Compose.lean:250`). The clear values are the two forms on
  the pad words (`clearOf`, `PallasBridge.lean`), as `evaluate(left)`, `evaluate(right)` in the
  Rust.
* B2. Pads: four fresh words against four disclosed values per product; `(a, b, a', b') ↦
  (X, Y, d, e)` is a bijection for `τ ≠ 0`. `a` and `b` are used twice (in `X`, `Y` and in `d`,
  `e`); that is the joint law the triple lemma is about, not two separate uses. The words `ab`
  and `a'b'` are never sent; they enter only the final congruence, with public weights, which
  holds on honest pads (`PInv.sacrifice`), and which rows 11 to 15 open under their own masks.
* B3. `padTotal p ≤ Ad.pallasWords` is an equality at both keys (43, 31) and
  `quotientStart - pallasStart = 256 * 43` (`256 * 31`): no slack and no overlap.
* B4. No residual batched hypothesis on the path: `p.Batched` or `p.batched = true` as a
  hypothesis remains only in `RecoveryRomFullWorkPallas.lean:149`, `:215`,
  `RecoveryRomWorkPlain.lean:293` and `PallasRunMini.lean:104`, the endpoints of the `2^15` key
  (grep over the snapshot).

### C. The batched case did not change

By the diffs: `opMsg true`, `opPads true`, `opCount true` are untouched; `opSac true = none`
and `sacStep st n none = st`, so row 5 of `gstep` is `opStep` as before; the guard of
`finalStep` is `st.tOk = true` when `p.batched = true`; `frontSteps` and `AfterTerminal` are
what they were under `p.batched = true`. The statements of `Profile.Batched`,
`recovery_batched`, `recovery_padTotal` and `Pallas.incoming_batched` are textually unchanged.
`sacStep` appends its three checks whether or not the guard of `opStep` held: on the schedule
the guard always holds (`terminalFactor g 0` sets the count to 1, each `productOperands g j`
finds `count g = j`), and off it the checks are still zero on honest pads, so `PInv` is not
weakened. 234 of 245 files are byte-identical; `KeyOpeningInstance`, `KeyOpeningRom`,
`KeyOpeningSites`, `PallasLayout`, `RecoverySites` differ in docstrings only (I read each
diff); a comment-stripped token diff of `KeyOpeningRomPallas.lean` has eight changed places, all
`batched`/`Batched`/`hB` → `shaped`/`Shaped`/`hS` (the field, `recovery_keyNumbers`,
`Pallas.Built.tableFacts`, and one token in the body of `pallas_tableFacts_of_data`): the
statements of its 18 theorems with `N : KeyNumbers` are unchanged.

### D. `Profile.Shaped` and `KeyNumbers`

* D1. `Shaped` gives what `Batched` gave to `gfold_out_isSome` and `pallasCong_eq` in both
  branches (read). `incoming_shaped` has the statement of `Pallas.incoming` and says so
  (`PallasFinal.lean:1079-1083`); reviews 4 and 5 covered that pattern.
* D2. Degenerate profiles. `groups = []` and `groups = [1]` are `Shaped` and unbatched; the
  replay then has no row 5, `padTotal = 1 + degree * gateRounds + terminals`, which is the
  Rust's `words()` there (`degree` defaults to 2, `pallas_gate_sumcheck/mod.rs:121`). Nothing
  false follows; `KeyNumbers` still asks `degree_pos` and `group_le`.
* D3. Sixteen fields in `KeyNumbers` (`KeyOpeningRomPallas.lean:106-144`), as the prose says.
  The numeric fields are the Rust's `Layout::new` conditions (`pcs/bitz/mod.rs:87-97`): I
  recomputed `max_leaves` for the five keys (38107, 40692, 38132, 23068, 9360, against
  `2 * rows` = 131072, 32768 at the key switch).
* D4. The Pallas side read at `aebabca8` is the Pallas side at `8fd5d966`:
  `git diff aebabca8 8fd5d966` on `masked_pallas.rs` and `pallas_gate_sumcheck/mod.rs` is
  imports, `Blake3Transcript → Blake2sTranscript`, `std → core` and one `cfg_attr`.

### E. The profiles

* E1. Every literal of the five profiles and of the five address records in `KeyProfiles.lean`
  equals the probe line of its key (M): `eqLog`, `degree`, `gateRounds`, `groups`,
  `batchRounds`, `columnBits`, `logBits`, `folds`, `foldBits`, `columnsLog`, `rowsLog`,
  `gateLog`, `productLog`, witness bits, Pallas words, active columns, witness words.
* E2. READ constants at `8fd5d966`: `COLUMNS = 25`, `LIMB_BITS = 20`, `LIMBS = 13`
  (`pcs/bitz/mod.rs:35-37`), `QUOTIENT_BITS = 24` (`:44`), `LANES = 128`
  (`pcs/ring_switch/trace_packing.rs:14`, `PACKING_LOG = 7`), `row_log` 16 and 14 (orchard
  crate, `ironwood_join_split/proof/mod.rs:40-46`, `key_switch/authorization.rs:49-60`). Every
  line reference of the table of `key-profiles.md` section 3 and of `KeyProfiles.lean:42-56` is
  right.
* E3. Re-derived from the Rust formulas, not from the probe: the five pad starts and the end
  word of each key from `(W, pallas words, folds, logBits)` (`pcs/bitz/mod.rs:77`, `:131-149`),
  equal to the `_starts` theorems; `foldBits = 64 + rowsLog`; `columnBits` from the measured
  limb counts (`limbs * (2^20 - 1)^2 < 2^columnBits`, and `≥ 2^(columnBits-1)`); `hlimb`'s
  `active * 2^rowsLog` equals the measured `arithmetic_bits` at all five keys.
* E4. `eqLog` and `gateRounds` are independent in the Rust (`arity(equations)`,
  `proof/mod.rs:222`; `arity(max group terms + bit groups)` and the selection rounds,
  `pallas_gate_sumcheck/mod.rs:122-134`) and the pairs are consistent with the measured
  counts (Sapling: 51059 equations → 16, 130478 terms → 17; key switch: 1220 → 11, 2008 → 11).
* E5. `dataWords` at the measured witness words is the measured `committed_words` at all five
  keys (32460, 73449, 36581, 51931, 3692), below `hwords`' 63488, 128512, 6144.
* E6. Digests: `RecoveryKey::from_circuit` checks `pinned_digest(N)`
  (`ironwood_join_split/proof/mod.rs:63-75`) and the two JoinSplit tests that were measured
  build the key through it; "Nothing pins its digest" is in the source for Orchard and Sapling
  (`orchard_recovery/proof.rs:29-32`, `sapling_recovery/proof.rs:27-30`). The prose says this
  wherever it gives the numbers.
* E7. The measurement was on a clean archive of `8fd5d966`. The working tree has uncommitted
  changes (retries, `ProveError`, the structured placement as a second ladder prefix); the
  `PROFILE` ladders of the keys are unchanged in it, so the profiles are those of the tree too.

### F. The fixed-profile endpoints

* F1. Token-level diff of the five generated sections (`KeyProfilesRom.lean:457-1546`) after
  renaming the key: every numeral that differs is the key's own (`hlen` `2^58/59/59/59/55`;
  `hlimb` `40/68/87/98 * 2^16`, `16 * 2^14`; `WellFormed 21/15/22/16/17`; `Below` the key's
  `first_bit`; `Holds 2^22/23/24/23/20`; `Fin 15/16/16/16/11`; `gateSum [2,3,4,5,3] 15/15/17`,
  `gateSum [2] 17/11`; `hn` 716/732/764/720/614; geometry `recovery16` three times,
  `recovery17`, `keySwitch`; witness words and active columns). No copy-paste error.
* F2. Re-derived: `nRounds` 716, 764, 732, 720, 614; compact searches 357, 394, 369, 370, 300
  with the bit lists `[2 …, 4, 5, 6, 8, 9]` (`7` in place of `6` at N=5); circuit searches 40,
  44, 41, 43, 34; stops 1 and 18 (16 at the key switch). (M): equal to the measured proofs.
* F3. The docstrings match the hypotheses at Sapling and the key switch (read both in full):
  one product; the cap is of the model; no completeness and no `sim_view` at the key switch.
* F4. The instances (`:1550-2108`) say what they are: `Unit`, the empty circuit, the zero gate,
  no limb, "nothing follows for a circuit that constrains its bits"; the key switch instance is
  of kind (3) alone and says so.
* F5. `…_profile_sim_view_exists` is about the simulator the game runs: `recovery16SimView` is
  `keySimView` at the arguments of `recovery16SimGame` (`KeyOpeningInstance.lean:169-172`,
  `KeyOpeningRom.lean:491-496`), `keySimGame_eq_run` is `rfl` (`KeyOpeningInstance.lean:137-147`),
  and the `P` of the theorem is the `PadAddresses.pallasCompiled …` of the game.

### G. The prose

* G1. `2^10 · 370 / 2^184 = 2^-165.5`; with `e^-128 = 2^-184.66` it is `2^-166.1`. "Below
  `2^-165`" is right, and 300 in place of 370 at the key switch. A search of at most 9 bits
  fails `2^16` nonces with probability at most `(1 - 2^-9)^(2^16) ≤ e^-128`.
  `search_terms_le` (`KeyOpeningRomComplete.lean:330`) has the `2^-184` per compact search.
* G2. The Phase D comment (`TrustBoundary.lean:4344-4397`), the module docstrings of
  `KeyProfiles.lean` and `KeyProfilesRom.lean`, the last entries of the progress log and the status
  paragraph of the working plan agree with the Lean, except S1, N1, N3, N4.
* G3. Are the "in no theorem" disclosures complete? The four that the progress log lists (the cap
  gap, the pad-word order, the site order, `labelSites` not read again) are each said in the
  Lean docstrings. I looked for a fifth at the two keys with one product: what else follows
  from `selections = 0` in the prover (`git grep compact_work`, `selections`, `factored`).
  Found: the transcript tag of S1 (no theorem touched), and the proof length (inside `ser`,
  said). Nothing else. Of the four, the site order now has a comparison (N2), the pad-word
  order is the Rust's at these two keys (N1), and for the Pallas reduction a second reading
  would find the same text (D4).
* G4. `key-profiles.md` section 5: every Rust line range and every Lean line reference but the
  one in N4 is right.

### H. Anything else

Nothing more important than the above. I looked for a hypothesis of an endpoint that the
measured key could not satisfy: `hlen`, `hlimb`, `hread`, `hn` and `hwords` are satisfiable by
the measured numbers at all five keys (E3, E5). `hshape`, `hcirc`, `hrel` are circuit facts and
out of scope.

## Not checked, and why

* **Proofs.** I read statements and definitions, and proofs only where the meaning depends on
  how a definition computes (`gstep`, `finalStep`, `incoming_shaped`, the instances). The build
  is reported green and I did not rebuild.
* **The probe was not re-run** (no cargo). Everything marked (M) rests on the five output files
  of S87. The Lean literals of the profiles are not derivable without them, except what E3
  lists.
* **The general theorems under the endpoints**: `recovery16_pallas_rom_*`,
  `keySwitch_pallas_rom_*`, the numerals `1/2^149`, `1/2^152`, `187/10^6`, `48/10^6`, the
  geometries and the trees. Earlier reviews; unchanged files.
* **`Geometry.keySwitch` against the measured policy** (`packed_log 13`, levels, slacks): not
  compared beyond the frame bytes being those of the note.
* **The rows after the Pallas side** (bridge, fingerprints, product trees, ring switch) at the
  two new profiles, beyond their sites and counts: unchanged files, generic in the profile.
* **`pallas_tableFacts_of_data` and `Pallas.Built` end to end.** I read the statements and the
  one changed use; I did not re-trace `padGap` and `pallas_built` at the new addresses.
* **`RealPassAttempt.lean`, `RecoveryRomRustPass.lean`, `RecoveryStops.lean`**: only the lines
  that branch on `p.batched`.
* **`notes/rust-drift.md` and `notes/generic-geometry.md`**: read only where a claim under
  review cites them. **The progress log**: the last 250 lines. **The working plan**: the status
  paragraph.
* **Uniformity of a Pallas pad word.** The Rust draws it with `Fp::from_uniform_bytes` on 64
  bytes (`pcs/bitz/mod.rs:188-198`); the model draws a uniform field element. Not new with this
  change and not examined.
