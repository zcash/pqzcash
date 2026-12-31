# The Recovery prover's schedule, header to trace packing

> **Historical note (marked 2026-12-26).** Written before the prune of 2026-12-25
> (`prune.md`), the switch to the pruned check, the BLAKE2s hash layer (`hash-blake2s.md`) and
> the geometry-generic statements (`generic-geometry.md`). File and declaration names below may
> no longer exist, and the Rust revision is `aebabca8`, not `8fd5d966` (`rust-drift.md`). Kept
> for the reasoning; the current statements are in the working plan, "Status after the third pass".
> Files named `*.draft` below are working drafts, not in this PR.


Source: zakura-core/common at `aebabca86393697f22f0ab8c85cef682828bb7cf`, crate `crates/hinoki/src`.
Scope: every prover message, verifier challenge, work nonce and public abort of
`HinokiKey::prove_circuit_with_binary` (`proof/prover.rs:28-127`) with the stock fp64 path, the
separated binary layout, split lookups and the compact profile, from the commitment header up to
(not including) `beep::prove` (`pcs/mod.rs:397`). The verifier's replay is `verify_inner`
(`proof/verifier.rs:70-101`). Both run the same `reduce` functions, with `Wire::Prove` or
`Wire::Verify`.

Abbreviations: PR = `proof/prover.rs`, PM = `proof/mod.rs`, MP = `proof/reductions/masked_pallas.rs`,
GS = `proof/reductions/pallas_gate_sumcheck/mod.rs`, SC = `proof/reductions/sumcheck.rs`,
FB = `proof/reductions/fp64_bit_sumcheck.rs`, BSC = `proof/reductions/bit_sumcheck.rs`,
BZ = `pcs/bitz/mod.rs`, PF = `pcs/bitz/prime_fingerprints.rs`, PC = `pcs/mod.rs`,
GK = `pcs/gkr/mod.rs`, TM = `pcs/gkr/transcript_masks.rs`, BS = `proof/reductions/binary_sumcheck.rs`,
RS = `pcs/ring_switch/mod.rs`, TP = `pcs/ring_switch/trace_packing.rs`, TR = `transcript/mod.rs`.
Lean: `Schedule.lean` (the step kinds and the generic composite), `Prefix.lean` (Hinoki's labels,
kinds and schedule). The label of each row below is a constructor of `Recovery.Label`. The Lean
list `Recovery.schedule` has one more label, `slack`, first: the committed bits that no message
reads (see (d)).

## Profile parameters

The schedule's shape is a function of these numbers. "Recovery" is the pinned key
`9abdc15c…cd79`. Its values are read off the honest fixture at pqzcash `54182a09bda6`
(`PQZcash/Hinoki/Fixtures/Recovery/Honest/Fixture.lean`): the transcript event lists give every
count, and the three stream lengths 4,264, 11,306 and 45,040 confirm them against the `proof_len`
formulas (MP:58-70, PC:203-224, TM:38-46, RS:16-20).

| Parameter | Rust | Recovery | How determined |
| --- | --- | --- | --- |
| `eqLog`, coordinates of the Pallas equation batch | `arity(relation.equations.len())`, PM:216 | 15 | `.sample 64 x15` after the header nonce |
| `degree`, coefficients per gate round | `pallas_gate_sumcheck::Layout::degree`, GS:134-138 | 5 | `.absorbs 32 5` per round |
| `gateRounds` | `Layout::rounds`, GS:139 | 15 | 15 work nonces before the terminals |
| `terminals` `T`, with the degree of each group | `Layout::terminals`, GS:140, `degrees()`, GS:294-299 | 17 in 5 groups | `T + 2P = 41` and `P = T − groups`. The stream length 4,264 gives 129 fields. **UNKNOWN:** the five group degrees (they sum to 17, each at most 5, lookup selections count as 3) |
| `products` `P` | `terminal_products()`, GS:146-148 | 12 | as above. `P ≥ 4`, so the **batched branch** runs |
| `batchRounds` | `arity(products)`, MP:301 | 4 | `.sample 64 x5` = projection scalar and 4 mix coordinates |
| `COLUMNS` | `2·⌈255/20⌉ − 1`, BZ:29-31 | 25 | constant |
| `columnBits` | FB:111-116 | 58, **inferred** | the largest of the 25 masked sums has 58 bits. Not computed from the key |
| `logBits`, fp64 rounds and opening rounds | `shape.log_bits()` | 22 | fixture `logBits := 22` |
| `rowsLog` `R`, `columnsLog` `C` | `Shape` | 16, 6 | fixture `logRows := 16`, `C = logBits − R` |
| `folds` | `active_columns · 2`, BZ:91-93 | 88 | `.absorbs 10 88` |
| `foldBits` | `64 + R`, BZ:112-114 | 80 | 10-byte folds |
| quotients | `1 + 3 + 2` of `QUOTIENT_BITS = 24`, BZ:35-40 | 6 | `.absorb 3`, `.absorbs 3 5` |
| GKR layers | `R + 1`, layer `e` has `C + 2 + e` rounds, TM:18-32, BZ:142-145 | 17, with 8 … 24 rounds | 306 round or layer blocks in the reduction transcript |
| `gateLog`, coordinates batching the binary gates | `arity(gates)`, BS:36-42 | 21 | `.work 6 32`, `.sample 16 x21` |
| `productLog` `A`, binary gate rounds | `arity(products)`, BS:86 | 20 | 21 blocks after the first round |
| `LANES` | TP:13 | 128 | constant |
| compact work | `relation.compact_opening_work()`, PM:190 | on | tag `compact opening work v1` absorbed, 2-byte nonces |

Derived for Recovery: Pallas pads `93 + 3·12 + 2·4 + 6 = 143` words (MP:72-79), of which
`93 = 1 + 5·15 + 17` are message pads. Binary masks: GKR round words `2·Σ_{e≤16}(8 + e) = 544`,
GKR triples `6·17 = 102`, gate words `1 + 2·20 + 6 = 47`, opening rounds `44`, trace `130`, in all
867, so `end_word = 30,231 − 867 = 29,364`.

## The schedule

"Stage" names the generic Lean stage: `Mask` (an additive pad per sent element, `Mask.stage`; it
covers `Round.stage` and `Triple.operandsStage`), `Triple` (`Triple.stage`), `Xor` (`Xor.stage`),
`Trace` (`Trace.stage`), `coins` (verifier only, `CoinStage.publicCoins`). A work nonce is the
least valid nonce for the transcript (SC:58-63, TR:93-118), so it is a public function of the
prefix and belongs to the verifier's rule of its stage. "Pads" gives the region of the committed
vector that the stage owns. "Re-reads" lists the earlier pads that the stage's clear values read.

### Commitment header (circuit transcript `Halo2 BitZ circuit proof v1`)

| # | Label | Event | Rust | Type, count | Stage | Pads | Re-reads |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | header | root, masking seed, two binding evaluations | PR:59-64, PC:254-286, PM:196-212 | 32 + 32 + 2·16 bytes | none: the ideal header and the two uniform pins of `PrefixGame` | all (commitment) | — |
| 1 | `headerWork` | header nonce, then `eqLog` Pallas coordinates (no further work) | PR:66-67, PM:214-235, SC:39-43 | `u64`, `eqLog` × `Fp` | `coins` | — | — |

A wrong instance shape is refused before anything is sent (PR:134-136). It is a function of the
statement.

### Masked Pallas reduction (same transcript, tag `masked Pallas circuit reduction v2`, MP:174)

| # | Label | Event | Rust | Type, count | Stage | Pads | Re-reads |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2 | `pallasLinear` | linear message `Σ w_i v_i + pad` | MP:394-401 | 1 × `Fp` | `Mask` | Pallas pad 0 | — |
| 3 | `pallasRound t`, `t < gateRounds` | coefficients of degree `0, 2, …, degree`, then nonce and challenge | GS:197-216 | `degree` × `Fp`; nonce; 1 × `Fp` | `Mask` (`gateUpdate`) | pads `1 + t·degree + i` | — |
| 4 | `terminalFactor g j`, factor `j` of group `g`, `T` in all | terminal factor | GS:223, GS:227 | 1 × `Fp` each | `Mask` | message pad, in the order of GS:222-231 | — |
| 5 | `productOperands g j`, `P` in all | masked operands `X, Y` of the `mul` that joins factor `j` of group `g` | MP:236-268 | 2 × `Fp` | `Mask` (batched branch) or first half of `Triple` | triple `a, b` at `product_start(k)` | the pads of both operand `Affine`s: factor pads, and `a, b, c` of the previous product of the group |
| 5′ | the same label, then of kind `triple` | only if `P < 4`: `τ` (no nonce), abort on `τ = 0`, then `d, e` | MP:270-295 | `Fp`; 2 × `Fp` | `Triple` with 5 | `a′, b′` | `a, b` |
| 6 | `projection` | nonce and scalar `η` | MP:406 | nonce; 1 × `Fp` | `coins` | — | — |
| 7 | `batchMix` | only if `P ≥ 4`: `batchRounds` coordinates, no nonce | MP:301-302 | `batchRounds` × `Fp` | `coins` | — | — |
| 8 | `batchRound t` | constant and quadratic of the product sumcheck, then a challenge, no nonce | MP:327-337 | 2 × `Fp`; 1 × `Fp` | `Mask` (degree 2) | `batch_start + 2t`, `+ 2t + 1` | all `a_k`, `b_k` |
| 9 | `batchTerminal` | `X*, Y*`, `τ` (no nonce), abort on `τ = 0`, `d*, e*` | MP:338-358 | 2 × `Fp`; `Fp`; 2 × `Fp` | `Triple` | the last six Pallas words | all `a_k`, `b_k` |
| 10 | `pallasFinal` | nonce and the scalar that batches the checks | MP:371 | nonce; 1 × `Fp` | `coins` | — | — |

Rows 4 and 5 interleave: a group of degree `g` sends its first factor, then for each further
factor that factor and the operands of one `mul` (GS:222-231). With `P < 4` each `mul` is rows 5
and 5′ together, one `Triple`. The verifier's `Fp` challenges are 64 sampled bytes reduced modulo
`p` (SC:19-23), so their law is not uniform. The stage lemmas allow any law.

### Bridge and fp64 bit sumcheck (same transcript)

| # | Label | Event | Rust | Type, count | Stage | Pads | Re-reads |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 11 | `columns` | masked column sums, range rejection `≥ 2^columnBits`, then `COLUMNS` weights in `Fq2` (rejection sampled, no nonce) | FB:175-179, FB:150-165 | `COLUMNS` × `columnBits` bits, on the wire 8 bytes each; `COLUMNS` × `Fq2` | `Xor` | low `columnBits` bits of slot `column_start + 64k` | — (the clear sums read the witness and the public Pallas weights) |
| 12 | `fp64Round t`, `t < logBits` | constant and quadratic, nonce, challenge | BSC:261-311, SC:137-149 | 2 × `Fq2`; nonce; 1 × `Fq2` | `Mask` (degree 2) | `Padding::rounds[t]`, slots at `round_start + 256t` | — |
| 13 | `context` | 32 bytes sampled for the next transcripts | PR:99-100 | 32 bytes | `coins` | — | — |

After row 12 the prover checks its own clear claim against the terminal product and stops on a
mismatch (SC:257-259, "batched constraints fail"). See (b).

### BitZ reduction (transcript `Halo2 BitZ Akita reduction v1`, PC:333-350)

| # | Label | Event | Rust | Type, count | Stage | Pads | Re-reads |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 14 | `folds` | masked column folds, range rejection | BZ:508-534 | `folds` × `foldBits` bits | `Xor` | low `foldBits` bits of slot `first_bit + 128i` | — |
| 15 | `pallasQuotient` | masked quotient of the lifted Pallas equation, then three distinct 64-bit primes (rejection sampled, no nonce) | BZ:358-375, PF:14-30 | 24 bits; 3 × `u64` | `Xor` | low 24 bits of slot `quotient_start` | column pads, all Pallas pads (BZ:316-349) |
| 16 | `fingerprintQuotients` | one masked quotient for each prime | BZ:376-405, BZ:271-314 | 3 × 24 bits | `Xor` | slots `quotient_start + 64(1 + i)` | column pads, Pallas pads, the Pallas quotient pad |
| 17 | `coordinateQuotients` | one masked quotient for each `Fq2` coordinate, then a nonce and the root point | BZ:537-554, BZ:587 | 2 × 24 bits; nonce; `C + 2` × `F128` | `Xor` | slots `quotient_start + 64(4 + i)` | fold pads, fp64 round pads, column pads (BZ:431-468) |
| 18 | `gkrRound e t`, `e ≤ R`, `t < C + 2 + e` | one endpoint and the leading coefficient, nonce, scalar | GK:1129-1149 | 2 × `F128`; nonce; 1 × `F128` | `Mask` (`gkrUpdate`) | `masks[next_word]`, two words | every bit pad of rows 11–17 through the auxiliary leaves (BZ:608-624) |
| 19 | `gkrChildren e` | children `X, Y`, nonce, `τ`, abort on `τ = 0` or on a nonce above 65,535, then `d, e` | GK:1029-1042, TM:143-195 | 2 × `F128`; nonce; `F128`; 2 × `F128` | `Triple` | layer triple `a, b, a′, b′` | as 18 |
| 20 | `gkrJoin e` | nonce and the scalar that joins the children | GK:1038 | nonce; 1 × `F128` | `coins` | — | — |
| 21 | `gkrFinish` | nonce and `4(R + 1)` batching weights | TM:197-217 | nonce; `4(R + 1)` × `F128` | `coins` | — | — |

Rows 18–20 repeat for each layer `e = 0, …, R`, in that order.

### Ring switch (transcript `Halo2 BitZ ring switch v1`, which absorbs the whole reduction stream, PC:373-374)

| # | Label | Event | Rust | Type, count | Stage | Pads | Re-reads |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 22 | `gateBatch` | only with more than one gate: nonce and `gateLog` coordinates | BS:37-42 | nonce; `gateLog` × `F128` | `coins` | — | — |
| 23 | `gateClaim` | initial claim (`linear` in the code), no challenge | BS:82 | 1 × `F128` | `Mask` | `masks[gkr_words]` | — |
| 24 | `gateRound t`, `t < A` | constant and quadratic, nonce, scalar | BS:88-101 | 2 × `F128`; nonce; 1 × `F128` | `Mask` (`binaryUpdate`) | `masks[gkr_words + 1 + 2t]`, next | — |
| 25 | `gateChildren` | terminals `X, Y`, nonce, `τ`, abort as in 19, `d, e` | BS:114-115 | 2 + 1 + 2 × `F128` | `Triple` | gate triple | — |
| 26 | `gateEta` | nonce and scalar `η` | BS:116 | nonce; 1 × `F128` | `coins` | — | — |
| 27 | `gateFinish`, `bindingSeed`, `batchBeta` | nonce and 4 batching weights, then (separated layout) a 32-byte seed for the cell bindings, then the scalar `β` after both targets are absorbed (no nonce) | TM:197-217 via BS:119, BS:648-655, PC:445-449 | nonce; 4 × `F128`; 32 bytes; 1 × `F128` | `coins`, three steps | — | — |
| 28 | `openingRound t`, `t < logBits` | constant and quadratic, nonce, scalar | RS:412-424 | 2 × `F128`; nonce; 1 × `F128` | `Mask` (`binaryUpdate`) | `masks[affine_words + 2t]`, next | — (the clear rounds read all committed bits, including every bit pad) |
| 29 | `trace` | 128 words with the trace check, nonce and 128 weights `δ`, the blinded combination `A`, nonce and scalar `η` | TP:116-130 | `LANES` × `F128`; nonce; `LANES` × `F128`; 1 × `F128`; nonce; 1 × `F128` | `Trace` | seeds `masks[T .. T + 128]`, blind `masks[T + 128]` | every binary mask below `T` through `mask_eval` (TP:90) |
| 30 | — | 32 bytes of context for BEEP | PC:393 | 32 bytes | outside: the opening | — | — |

For Recovery, rows 1 to 29 are `(1 + 1 + 15 + 17 + 12 + 1 + 1 + 4 + 1 + 1) + (1 + 22 + 1) +
(1 + 1 + 1 + 1 + 272 + 17 + 17 + 1) + (1 + 1 + 20 + 1 + 1 + 3 + 22 + 1) = 54 + 24 + 311 + 50 = 439`
steps. With `slack` the Lean list has 440 (`Recovery.recovery_schedule_length`). Rows 0 and 30
are not steps: the header is the header of the ideal game, and row 30 belongs to the opening.

## (a) Messages not covered by an existing stage lemma

Every field element and every masked integer that the prover sends has a stage lemma. For Recovery,
798 of the 1,122 are additive (`Mask`), 76 belong to the 19 sacrificed products (`Triple`), 119 are
XOR words and 129 are trace packing (`Recovery.recovery_message_counts` checks these counts on the
Lean schedule). What the stage files do not provide, and `Schedule.lean` adds:

1. **Clear values that read the public state.** `Xor.stage` and `Triple.stage` take the clear
   values from the private state alone. The folds read the fp64 point, the quotients read the
   primes and every earlier message, and the Pallas operands read the announced values of their
   `Affine`s. In the composite the model computes the clear values of a step from both states
   (`ProverModel.clear`), and the step is the stage of its kind with these values as constants
   (`Kind.real`).
2. **A public abort between the operands and `τ`.** `Triple.stage` aborts on `τ = 0` only. In rows
   19 and 25 the prover also stops when the compact nonce of `τ` exceeds 65,535 (PC:550). The nonce
   is a function of the prefix and the operands. A `Replay` can express this abort only by a zero
   challenge. The view of a stopped product is the log, the operands and the verifier's raw coins
   of the step, without a reason. **Open:** a product kind with a public abort before the
   challenge.
3. **Prover-side failures.** The stage lemmas have no failing prover. The composite stops with
   `Stop.stuck` when the model's clear values are undefined or not admissible, an outcome that the
   simulator never produces, and `Honest.ready` requires that this does not happen on a reachable
   state. See (b).
4. **Work nonces, the three primes, the two context samples, the binding seed.** They are public
   functions of the prefix or verifier coins without a prover message. The composite keeps them in
   the verifier's rule of a step. In an interactive game they are either absent or part of the
   coins. The Fiat–Shamir layer has to account for them.
5. **The header.** The root, the masking seed and the two binding evaluations are not messages of a
   stage. The ideal game replaces them by an opaque header and two uniform pins.
6. **The trace check, word by word.** The Rust stops at the first word of trace one (TP:117-121),
   so an aborted view holds a prefix of the 128 words. `Trace.interact` checks all words and shows
   them all. For an honest prover the check never fails, so the two agree on every possible view.

No message lacks a fresh draw, and no draw is the pivot of two messages. This confirms the four
pivot records for the whole schedule.

## (b) Deterministic facts needed from the honest prover

Each is an incoming invariant of the stage named. None is proved in Lean. `Recovery.Obligations`
states them for an abstract model on the states that the real run can reach from a possible
header: `defined` (no check
of the prover fails), `columns_fit`, `folds_fit`, `pallas_quotient_fits`,
`fingerprint_quotients_fit`, `coordinate_quotients_fit`, `trace_zero` and `claim`. The rows of kind
"non-failure" and "completeness" belong to `defined`, the rows of kind "bound" to the `fit` fields,
and the last two rows to `claim`.

| Fact | Stage | Rust computation | Kind |
| --- | --- | --- | --- |
| The pads were allocated: the tail of the witness is zero and the randomness source answered | header | BZ:151-162, PC:260-267, `beep::random_fields` | non-failure |
| The Pallas pad count is the layout's, and the message and product counters end at the layout's counts | 2–10 | MP:422-424, MP:200-203, MP:237-239, MP:365-367 | non-failure, public |
| Each clear column sum is below `2^columnBits` | 11 | FB:138-148, bound at FB:111-116. Otherwise `mixes` returns `None` for the prover (FB:155-160) | bound |
| The clear fp64 claim equals the product of the two terminal table entries | after 12 | SC:257-259, reached through `.ok()?` at FB:187-190 | completeness of the Pallas relation on the witness |
| Each column fold is below `2^foldBits` | 14 | `integer_folds_prefix` (`pcs/bitz/integer_folds.rs`), width check at PC:521-523 | bound |
| The lifted Pallas equation holds over the integers with a quotient at most the number of terms | 15 | `Sum::quotient`, PF:206-223, called at BZ:366 | completeness, bound |
| Each fingerprint congruence holds, and its quotient fits 24 bits | 16 | BZ:280-289 (`sum % modulus != target`, `u64::try_from`) and PC:521-523 | completeness, bound |
| Each coordinate congruence holds, and its quotient fits 24 bits | 17 | BZ:538-553 with BZ:280-289 | completeness, bound |
| No congruence has more than `2·rows` factors | 17 | BZ:559-561 | public (term counts) |
| The GKR round and check counters end at the layout's counts | 21, 27 | TM:203-207 | non-failure, public |
| The operand list has one entry for each product | 22 | BS:45-47 | non-failure |
| The inherited mask weights have `affine_words` entries | 28 | RS:31-33 | public |
| Every clear word `Z_i` has trace zero | 29 | TP:91-113, checked at TP:119-121 | trace zero (trace-dual basis, `ρ` of trace one, and the claim before the stage) |
| Clear claims follow the clear updates: each clear round is the round polynomial of the clear tables, so the clear claim after a round is the update of the clear claim before it | 3, 8, 12, 18, 24, 28 | GS:198-215, MP:326-336, BSC:278-311, GK:1129-1149, BS:88-101, RS:412-424 | part of `claim` |
| The derived words are the products and the square: `c = a b`, `c′ = a′ b′`, last word `r²` | 5–9, 19, 25, 29 | MP:81-95, TM:55-61, PC:240-241 | part of `claim` (the model's `data`) |

Public aborts, which both worlds produce with the same law and which need no fact: a range
rejection of a masked integer (FB:155-160, BZ:515-517, BZ:265), `τ = 0` in each of the
`1 + (R + 1) + 1 = 19` sacrifices of Recovery (MP:275-277, TM:175-177), and a compact nonce above
65,535 in any challenge block of the reduction and ring-switch transcripts (PC:550). The crate has
no retry loop.

## (c) The final claim

`(ℓ, t)` is the pair returned by `trace_packing::reduce` (TP:134-159), which both parties compute
from public data: `ring_switch::reduce_masked` (RS:22-66) calls it with the claim that `batch`
(PC:439-472) forms from `bitz::reduce` (BZ:470-726) and `masked_circuit` (BS:25-134), and these
read `open_claim` (PM:284-302), that is the fp64 terminal and the Pallas claim. `ℓ D = t` for the
committed vector `D` is the composition of the following identities. Each holds on every completed
honest run, by the correction lemma named.

1. **Pallas.** Every recorded `Affine` check vanishes on the pads, so
   `claim.announced + Σ claim.weights_i pad_i = Σ_j batch.words_j v_j` in `Fp`, for the slot
   values `v` (MP:371-384). Lean: `Mask.gate_rounds_correction` for rows 3 and 8,
   `Triple.real_done_checks` and `Triple.sacrificeCheck_eq` for rows 5–9.
2. **Digits.** With weights and slot values split into 20-bit digits, `Σ_k 2^{20k} S_k` equals
   `Σ_j W_j V_j` over the integers (FB:138-148), so it is congruent modulo `p` to the left side
   of 1. With `S_k = m_k + Σ_j coeff(m_k)_j · bit_j(pad_k)` (`Xor.Masked.cast_eq`) and the Pallas
   pads as 256 committed bits, this is one integer equation in committed bits with quotient `Q`
   (BZ:316-349). Rows 15 and 16 reduce it modulo three primes, each with its own quotient.
3. **fp64.** The public claim starts at `Σ_k mix_k m_k` and the clear claim at `Σ_k mix_k S_k`.
   After `logBits` rounds the public value minus the clear value is
   `suffix · Σ_k mix_k (m_k − S_k) + Σ round_weights · round pads` (`terminal`, FB:274-290;
   Lean: `Mask.gate_rounds_correction` with `d = 2`). The clear value is the terminal weight times
   the multilinear extension of the witness bits, which is `Σ_c columns_c (fold_{c,0} + u fold_{c,1})`
   in the integer column folds. With the folds expressed by `Xor.Masked.cast_eq` this is the
   equation `fp64_equation` (BZ:431-468), two congruences modulo `q` with quotients (row 17).
4. **Product trees.** Each column fold and each congruence is the statement that a product of leaves
   `1 + (g^{d_i} − 1) b_i` over committed bits `b_i` has a public root (BZ:519-533, BZ:294-313,
   BZ:588-596). GKR reduces all roots to one evaluation claim, layer by layer: within a layer
   `Mask.rounds_correction` with `gkrUpdate`, at its end `Mask.children_masked_sub` and the product
   checks (`Mask.product_checks_charTwo`). `finish` batches the `4(R + 1)` checks into
   `(target, mask_weights)` (TM:197-217), and `project_factor` turns the leaves into a linear form
   in the committed bits (BZ:660-715).
5. **Binary gates.** The same with one layer on the gate words (BS:82-119), and the cell bindings
   as bit equalities (BS:648-).
6. **Batch.** `target_a + β target_b`, weights likewise (PC:439-472).
7. **Opening sumcheck.** The clear rounds concern the committed bits only. The difference between
   the public and the clear claim starts at the inherited mask claim, is multiplied by each
   challenge, and gains the round pads with the weights of `sumcheck_mask_weights` (RS:48-55,
   RS:72-80). Lean: `Mask.binary_rounds_correction`, `Mask.maskWeights_ofFn`.
8. **Trace packing.** `Trace.reduce_packed_capstone`: with every `Z_i` of trace zero and the honest
   transcript, `reduceTarget = Σ reduceWeights · committed`, with last weight 1 on `r²`.

`Recovery.Obligations` takes the composite of 1–8 as the single obligation `claim`, stated on
every reachable final state. `Schedule.Honest.of_invariant` reduces it to an invariant kept by
each step, which is the form in which 1–8 would be proved. `Kind.Sent` gives the equations of one
completed step for it.

## (d) The logical vector `D`

`D` is `CommittedWitness::message` before `prepare_message` applies the compact mask
(PC:256-270): the packed witness words below `end_word`, then `binary_masks`. In 128-bit words,
with bit offsets inside the first part (BZ:122-140):

| Region | Offset | Size | Content | Owner |
| --- | --- | --- | --- | --- |
| witness bits | bit 0 | `relation.bits` | arithmetic slots, binary wires. Binary-only columns are zeroed for the fp64 sumcheck but opened in full (PR:79-85) | the witness |
| free bits | up to `first_bit` | below 128 | never read | free tape |
| fold pads | `first_bit + 128 i` | `folds` slots, `foldBits` of 128 bits used | uniform bits | 14 |
| column pads | `column_start + 64 k` | `COLUMNS` slots, `columnBits` of 64 used | uniform bits | 11 |
| gap | to `round_start` | one 64-bit slot when `COLUMNS` is odd | random, never read | free tape |
| fp64 round pads | `round_start + 256 t` | `logBits` pairs of `Fq2`, each 128 bits | uniform canonical `Fq2`, by rejection (BZ:163-178) | 12 |
| Pallas pads | `pallas_start + 256 i` | `pallas.words()` slots | canonical `Fp` values, from 64 XOF bytes each (BZ:179-198). Third word of each triple is the product (MP:81-95) | 2–9. Products are derived |
| quotient pads | `quotient_start + 64 k` | 6 slots, 24 of 64 bits used | uniform bits | 15–17 |
| GKR round masks | word `end_word + 0` | `2 Σ_{e ≤ R} (C + 2 + e)` | uniform `F128` | 18 |
| GKR triples | `+ 6 e` | `6 (R + 1)` | `a, b, ab, a′, b′, a′b′` | 19. Products are derived |
| gate masks | `+ gkr_words` | `1 + 2A + 6` | claim pad, round pads, one triple | 23–25 |
| opening round masks | `+ affine_words` | `2 logBits` | uniform `F128` | 28 |
| seeds, blind, blind² | `+ T` | `LANES + 2` | uniform, the last word is `r²` (PC:240-241) | 29. The square is derived |

Unused bits of a slot (the top 48 of a fold slot, the top bits of a column or quotient slot) are
committed random bits that no stage reads. The Lean schedule gives them, the gap and the free
witness bits to the step `slack` of kind `free`, which sends nothing. Only `ProverModel.data` reads
its draw. `Profile.slackBits` is their number, **UNKNOWN** for Recovery.

## Discrepancies found

- **The working plan, package 2.** "Represent derived slots separately" and the `Layout` row are consistent
  with the code. The plan's table lists the binary gate "linear-term" slot: it masks the initial
  claim, as `pivot-binary.md` already records. The plan does not mention the prover's own terminal
  check after the fp64 rounds (SC:257-259) nor the three public count checks.
- **`pivot-pallas.md`.** Says whether a prover retries after `τ = 0` is unknown from that module.
  `proof/prover.rs:68-76` settles it: the error is returned, with no retry.
- **`pivot-bridge.md`.** Lists `chunks.prove(…).ok()?` as unread. Its only failure is the terminal
  check above. Its wire order "then 25 `Fq2` batching weights" is right, with no work nonce.
- **`pivot-binary.md`.** Unknown `R`, `C`, `A`: Recovery has `R = 16`, `C = 6`, `A = 20`, and 21
  coordinates batch the gates.
- **`pivot-trace.md`.** Its first unknown is settled: the GKR state reads `masks[0 .. gkr_words)`
  through a counter and the layer triples (TM:123-153, TM:203-207), the gate reduction reads
  `[gkr_words, affine_words)` (PC:319), the opening rounds `[affine_words, T)` (RS:39). None
  reaches the seeds.
- **`docs/piop.md`.** "A work check precedes the challenge of each gate sumcheck round, the
  projection challenge, and the final challenge" matches MP and GS. The diagram lists "Masked
  binary hash sumcheck" after GKR, and the text of the BitZ section says the gate sumcheck "runs
  first" in the ring-switch transcript: both are right, since GKR is in the reduction transcript.
- **`simulator.typ` section 04.** "Draw `X, Y` uniformly, run the actual challenge step": in rows
  19 and 25 that step includes a nonce that can overflow (item 2 of (a)). Section 05 omits the
  `ρ` term, as PROGRESS records.

## Interface changes after review

Changes of 2026-12-23 to `Schedule.lean` and `Prefix.lean` after `notes/review.md` (findings M1,
M2, M3, M5, m1, m2, m8). Old form, then new form.

**M1, finiteness out of `Sorts`.**

- `structure Sorts`: fields `elFintype`, `bFintype`, `bCharP`, `card_B` removed. New
  `class Sorts.Finite (𝔖 : Sorts Φ Γ)` holds them (`elFintype`, `bFintype`, `bCharP`, `card_B`).
- These now take the instance `[𝔖.Finite]`, with the same explicit arguments: `Kind.padLaw`,
  `Kind.simLaw`, `Kind.real_hvzk`, `proverLaw`, `simLaw`, `step_hvzk`, `Reach`, `Honest`,
  `Honest.of_invariant`, `run_hvzk`, `tapes`, `simulated`, `simulator`,
  `schedule_ideal_hvzk_capstone`, `honest_zero`. A file with `{𝔖 : Sorts Φ Γ}` adds
  `[𝔖.Finite]`.
- These do not take it: `Kind.real`, `Kind.sim`, `Kind.Sent`, `Kind.real_done`, `simStep`,
  `simulate`, `step`, `run`, `step_done`, `run_done`, `game`, `game_sim`, `ProverModel`, `Replay`.
- `Recovery.sorts`: `noncomputable abbrev sorts (Fp Fq2) [Field Fp] [Fintype Fp] [DecidableEq Fp]
  [Field Fq2] [Fintype Fq2] [DecidableEq Fq2]` is now the computable
  `abbrev sorts (Fp Fq2) [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]`. New
  `instance Recovery.sortsFinite` for finite `Fp`, `Fq2`.
- `Example.sorts` is computable, with an instance of `Sorts.Finite`.
- New: `Recovery.simulatePrefix p R x hd pins`, `Recovery.game_sim_eq_simulatePrefix`,
  `Recovery.recoverySimulatePrefix groups slackBits R x hd pins` at `PallasBaseField` and
  `Fp64.Fq2`. `Prefix.lean` now imports `CompElliptic.Fields.Pasta` and `PQZcash.Fields.Fp64`.

**M2, raw coins in the view.**

- `verdict : Option Why → V → Result Why V` is now `Result (Why × V) V`.
- `Kind.Record (triple φ c)`: `(El × El) × El × (El × El)` is now
  `(El × El) × El × (El × El) × Coin c`. The entries `.1` (operands) and `.2.1` (challenge) keep
  their place, the differences move from `.2.2` to `.2.2.1`, and the coins are `.2.2.2`.
- `Kind.Record (trace n c₁ c₂)`: `Trace.Transcript (Fin n) B` is now
  `Trace.Transcript (Fin n) B × (Coin c₁ × Coin c₂)`.
- `Kind.Stopped`: `coins`: `Why` is now `Why × Coin c`. `mask`: `(Fin n → El) × Why` is now
  `(Fin n → El) × Why × Coin c`. `xor`: `Words w × Why` is now `Words w × Why × Coin c`.
  `triple`: `El × El` is now `(El × El) × Coin c`. `trace`: `Trace.Abort (Fin n) B Why` is now
  `Trace.Abort (Fin n) B Why × (Coin c₁ × Coin c₂)`.
- `Kind.SimCoin (triple φ c)`: `(El × El) × (Coin c × (El × El))` is now
  `((El × El) × (El × El)) × Coin c`, and `Kind.simLaw` at `triple` is
  `prodLaw (prodLaw uniform uniform) (ν c)` in place of `Triple.coins (ν c)`.
- `Kind.Sent` at `triple` and `trace`: the record `e` has the coins `c.2` as its last entry.
- New lemmas: `map_prodLaw_swap`, `map_prodLaw_pure`, `map_pure_prodLaw`, `prodLaw_pure_pure`,
  `map_expose`.

**m1, possible headers.**

- `Reach.start (hw : Satisfies x w) (hd : Hd) (pins : Pins) : Reach … (start 𝔖 kind x hd pins) …`
  is now `Reach.start (hw : Satisfies x w) {hc : HC} (hhc : hc ∈ ν.header.support) (pins : Pins) :
  Reach … (start 𝔖 kind x (R.header x hc) pins) …`. Pins are not restricted: the ideal game
  draws them uniformly, so all pins are possible.
- `Honest.of_invariant`, hypothesis `hstart`: `∀ x w, Satisfies x w → ∀ hd pins,
  J sch (start 𝔖 kind x hd pins) (init 𝔖 kind w)` is now `∀ x w, Satisfies x w →
  ∀ hc ∈ ν.header.support, ∀ pins, J sch (start 𝔖 kind x (R.header x hc) pins) (init 𝔖 kind w)`.
- `simulated (H : Honest M R ν Satisfies sch)` is now `simulated (H : Honest M R ν Satisfies sch)
  (hall : ∀ x hd, ∃ hc ∈ ν.header.support, R.header x hc = hd)`. `PrefixGame.Simulated` speaks of
  every header.
- New: `prefix_eq` and `claim_eq`, the two facts of `Simulated` at a possible header.
- `schedule_ideal_hvzk_capstone` and `recovery_schedule_ideal_hvzk_capstone` keep their
  statements. The proof no longer goes through `PrefixGame.Simulated`. It repeats the proof of
  `ideal_opening_tape_hvzk_capstone` with the header coins restricted to their support. A form of
  `Simulated` for possible headers in `Ideal.lean` would remove the repetition.

**Unchanged.** `Kind`, `Kind.Pad`, `Kind.Clear`, `Kind.VCoin`, `Kind.Rule`, `Kind.Admissible`,
`Kind.padLaw` and `Kind.coinLaw` by case, `Laws`, `ProverModel`, `Replay`, `Honest` (fields),
`Obligations` (fields), `Obligations.honest`, `Profile`, `Profile.recovery`, `Label`, `kind`,
`schedule`, the four count lemmas.

**`Sampling.lean`.** Two `variable` lines gained `[𝔖.Finite]` (in `section Schedule` and in
`section ScheduleHVZK`). No statement changed otherwise.

## Replay and claim chain in Lean

Files `Checks.lean`, `Replay.lean`, `Claim.lean`, `ClaimToy.lean` (2026-12-23). Abbreviations as
above; `GK` is `pcs/gkr/mod.rs`.

**Correction to (c).** `ℓ D = t` does not need identities 1–7. `Trace.reduce_packed_capstone`
holds for any incoming claim, true or false, when the prover computed its words `Z_i` from that
claim. So `Obligations.claim` needs identity 8 and the layout of `D` only. Identities 1–7 are what
make the incoming claim true, and the incoming claim is what gives every `Z_i` trace zero
(`Checks.tr_clearWord`: `tr Z_i` is coordinate `i` of the defect of the incoming claim). They are
the proof of `Obligations.trace_zero`. The last two rows of table (b) belong accordingly: "clear
claims follow the clear updates" to `trace_zero`, and of the derived words only `r²` to `claim`.

**The replay.** `Recovery.replay P header : Replay … (Data p P.witnessWords)`. `vfold` folds
`advance` over the log and keeps the verifier's `VState`. `incoming` is the claim before trace
packing, and `query`, `target` are `Trace.reduceWeights`, `Trace.reduceTarget` for it and the
last record. `Data p W = Fin W ⊕ Fin p.maskWords ⊕ Fin p.lanes ⊕ Fin 2 → F128`, the regions of
(d) by position: witness words, mask words (`maskWords = gkrWords + gateWords + 2·logBits`),
seeds, then blind and blind². Rows 1–17 are not replayed. A rule never aborts.

The parameters `Compiled`, with no property assumed in `Replay.lean`:

| Field | Meaning | Rust |
| --- | --- | --- |
| `witnessWords`, `packingLog` | `end_word`, `PACKING_LOG` | PC:198-232, BZ |
| `coord`, `basis`, `dual`, `rho` | bits of a word, basis, trace-dual basis, word of trace one | TP:16-69, TP:86 |
| `root` | root claim of the product trees at the root point | BZ:587-596 |
| `leafConst` | constant that the projection of the leaves adds to the arithmetic target | BZ:660-715 |
| `gateConst` | constant that the projection of the gates and the cell bindings adds to the binary target | BS:812-866 |
| `weightAt` | weight of the opened bit at the final point | RS:381-410 |

**The eight identities.**

| Identity | Lean | Status |
| --- | --- | --- |
| 1 Pallas | `Mask.gate_rounds_correction`, `Triple.sacrificeCheck_eq` | stage lemmas only. Not replayed: enters through `root`, `leafConst`, `weightAt` |
| 2 Digits | `Xor.Masked.cast_eq` | as 1 |
| 3 fp64 | `Mask.gate_rounds_correction` | as 1 |
| 4 Product trees | replay: `rootStep`, `gkrRoundStep`, `childrenStep`, `joinStep`, `gkrFinishStep`. Identities: `Checks.eval_gkrRoundAffine_masked` (a round, by `Mask.gkrUpdate`), `Checks.eval_productChecks` (the four checks of a product vanish, by `Mask.product_checks_charTwo` and `Triple.checks_of_honest`), `Checks.eval_joinAffine`, `Checks.eval_finishAffine` (batched checks leave the value), `Checks.Affine.eval_eq_dense` (dense weights) | per step. Not composed along a run |
| 5 Binary gates | replay: `gateClaimStep`, `gateRoundStep`, `childrenStep`, `gateEtaStep`, `gateFinishStep`. Identities: `Checks.eval_gateRoundAffine_masked` (by `Mask.binaryUpdate`), then as 4 | per step. Not composed |
| 6 Batch | replay: `batchStep` | definition only |
| 7 Opening sumcheck | replay: `openingStep`, `incomingOf`. Identity: `Checks.runOpening_masked` (public run = clear run + tail · inherited defect + round pads with `Checks.openingWeights`) | for one block of rounds. Not composed |
| 8 Trace packing | `Recovery.replay_claim_capstone` by `Trace.reduce_packed_capstone`; last weight `Recovery.packedWeights_last`, `Recovery.replay_query_last` | **proved on every reachable final state** |

**Hypotheses of the theorems in `Claim.lean`.**

| Hypothesis | Says | Rust | Used by |
| --- | --- | --- | --- |
| `DataLayout P C M` | after the draw of trace packing, `M.data` is `Trace.committed` of `C.words`, `C.masks`, the seeds, the blind and its square | PC:234-243, PC:256-270 | `claim` |
| `TraceClear P C M R ν Satisfies` | before trace packing, `M.clear .trace` is `traceClear`: `Trace.clearWord` for the public incoming claim, with the tensor slices of `C.words` and the mask sum of `C.masks` | TP:87-115, RS:46 (`tensor_slices`) | `claim`, `trace_zero` |
| `Checks.DualBasis 128 P.coord P.basis P.dual P.rho` | `tr (dual_i x) = coord x i`, `tr rho = 1`, `x = Σ coord x a · basis_a` | TP:16-69, TP:86 | `trace_zero` |
| `IncomingHolds P C M R ν Satisfies` | before trace packing the incoming claim holds for `C.words`, `C.masks` | composite of 1–7. **Not local** | `trace_zero` |

`Recovery.LocalFacts` collects these four with the fields `defined` and `…_fit` of `Obligations`,
and `LocalFacts.obligations` gives `Obligations`. `recovery_replay_ideal_hvzk_capstone` is the
capstone under `LocalFacts`.

**Non-vacuity.** `Recovery.toy_obligations`: for every profile, a model whose gate claim sends the
witness and whose trace words are `traceClear` satisfies `Obligations` for `replay`, with `claim`
by `replay_claim_capstone`. Its basis is degenerate (`dual = 0`, `coord x _ = x² + x`), so its
trace words are masks of the incoming target and the witness has weight zero in `ℓ`. `LocalFacts`
itself has no instance: `DualBasis` and `IncomingHolds` are not shown satisfiable.

**Remaining.** (1) `IncomingHolds` from one hypothesis for each step, by induction along
`Schedule.Reach`: `Recovery.reach_labels` and `Recovery.reach_prev` give the records and draws by
position. (2) A `DualBasis` for `F128` with 128 lanes. (3) The replay of rows 1–17, to replace
`root`, `leafConst`, `weightAt`. (4) Work nonces and count checks in `rule`.

**Checked against the Rust while writing the replay.** Rounds of a GKR layer take the coordinates
of the point from the last to the first, and the join scalar is appended (GK:880-893, GK:1001,
GK:1023). The Rust numbers gate words from zero and shifts their weights by `gkr_words`
(PC:327-329), and pads the GKR weights in `batch` (PC:451-454): `Replay.lean` uses global indices
from the start. The cell bindings are sampled after the gate checks are batched, so their constant
is added in `batchStep`, not in `gateFinishStep` (BS:812-866).

### Second pass (2026-12-23): miniature instance, basis, layout by position

New files `TraceBasis.lean`, `ClaimMini.lean`. Additions to `Checks.lean` (`Affine.Below` and the
bounds `below_*`, `getD_batch_dense`) and to `Claim.lean` (`reach_init`, `eq_nil_of_append_eq`,
`tripleWords`, `roundWords`, `gkrTripleWords`, `tailWords`, `maskWordsOf`, `MasksLayout`).

**`LocalFacts` has an instance.** `Recovery.Mini.exists_localFacts`: at the profile
`Recovery.Mini.profile` (one layer of two rounds, one binary gate without rounds, no opening
round, 128 lanes, 23 steps) there are `P`, `C`, `M` with `LocalFacts P C M (replay P header) ν
Satisfies`, every `P.dual i ≠ 0`, and `MasksLayout C`. The witness bit `b` has weight one in the
incoming claim. `Recovery.Mini.chain` composes identities 4, 5 and 6 along that run with the
lemmas of the table above, and `Recovery.Mini.incomingHolds` unrolls a reachable run with
`reach_prev`. The clear round messages are zero, `gateConst = 0` and there is one layer, so the
three unpinned readings listed in `Replay.lean` stay unpinned.

**`DualBasis` is satisfiable.** `Checks.exists_dualBasis`: a field with `2 ^ n` elements has a
`DualBasis` with `n` lanes and nonzero dual words, from Mathlib's trace form. It is not the basis
of TP:16-69. For that one, a check by evaluation needs 16384 traces of 127 squarings each, too
slow for the kernel. The structural route is the power basis of `AdjoinRoot ghashPoly` with
`Module.Basis.traceDual_powerBasis_eq`, a transfer to the concrete words, and 128 equalities with
the Rust's dual words. Not done.

**Mask words by position.** `maskWordsOf pads` is the round words of all layers, then the triples
of the layers (`a, b, ab, a′, b′, a′b′`), then the gate words and the opening round words, each
region in the order of the draws (TM:18-61, PC:198-232). `MasksLayout C` says that
`C.masks x w pads k` is entry `k`.

**Still composite for a general profile.** `IncomingHolds` is identities 4 to 7 together (and 1
to 3 through `root`, `leafConst`, `weightAt`). No hypothesis for a single step replaces it yet.
The planned proof is a forward induction on `Reach` with the mask words of the final state fixed,
so that each step reads its own pads through `MasksLayout`. It needs the verifier's counter
`nextWord` to agree with the position in `maskWordsOf`, and the bound `Affine.Below p.affineWords`
kept by every step. The local hypotheses it would take: the clear children multiply to the clear
claim of their layer (GK:1029-1036, BS:96-115), the clear claim after the last layer is the leaf
projection of the committed bits (BZ:660-715), the same for the gate terminals (BS:812-866), each
clear opening round is a round of the clear sumcheck (RS:412-424) and its terminal is the
tensor-weighted sum of the committed bits (RS:381-410).

### Third pass (2026-12-24): `IncomingHolds` for every profile, from hypotheses on single steps

New files `OpeningSum.lean`, `ClaimChain.lean`, `ClaimLocal.lean`, `ClaimMiniSteps.lean`. Prose
only in `Claim.lean`. `Checks.lean`, `Replay.lean`, `ClaimMini.lean` unchanged. `BS` is
`binary_sumcheck.rs`, `IF` is `pcs/bitz/integer_folds.rs`.

**Result.** `Recovery.incoming_holds_of_steps`: for every profile and the replay
`replay P header`, the hypotheses below give `IncomingHolds`. `Recovery.StepFacts` is `LocalFacts`
with `incoming_holds` replaced by them, `StepFacts.localFacts` gives `LocalFacts`, and
`recovery_replay_steps_ideal_hvzk_capstone` is the capstone under `StepFacts`.

**Two layers.**

1. *Masks* (`ClaimChain.lean`). The clear run `clearFold` is `vstep` on field elements, with each
   masked message replaced by message plus pad. `Inv p σ pads s c` says that on every mask vector
   that agrees with the draws so far (`Compat`), each affine form of the verifier's state has the
   value of the clear state, the recorded checks vanish, and the two opening targets differ by
   the inherited mask claim. `inv_step` keeps it at every label of every profile. `sched_schedule`
   gives the position of each step (`Count`, `Ok`): the counter `nextWord`, the triple words at
   `gkrRoundWords + 6e`, the gate words at `gkrWords + …`. Result `incoming_target_eq_clear`:
   public target = committed mask words with their weights + clear target.
2. *Clear sumcheck* (`OpeningSum.lean`, `ClaimLocal.lean`). Tables are `ℕ → F128`, low bit first.
   `Checks.binaryUpdate_cubeSum` is one round, `Checks.foldAll_zero` the terminal,
   `Checks.eqTable_getD` ties `eqTable` to it. `Sums` says that the clear arithmetic claim and the
   clear opening target are sums over `bitTable`, and `reach_sums` keeps it along `Reach`.
   `bitTable_sum` splits the index into word and lane as `incomingOf` splits the point.

**The hypotheses, each on every reachable state before one kind of step.**

| Lean | Step | Says | Rust | Identity |
| --- | --- | --- | --- | --- |
| `Recovery.GkrProducts` | `gkrChildren e` | clear children `v`: `v.1 * v.2 = (clearFold …).claim` | GK:1029-1037, TM:155-166 | 4 |
| `Recovery.GateProduct` | `gateChildren` | the same for the two terminals | BS:103-115 | 5 |
| `Recovery.LeafProjection` | `gkrFinish` | `(clearFold …).claim + leafConst = Σ_i arithWeight_i · bit_i` | BZ:643-716, IF:96-123 | 4 (and 1–3 through `root`, `leafConst`) |
| `Recovery.GateProjection` | `batchBeta` | `(clearFold …).binary + gateConst = Σ_i binaryWeight_i · bit_i` | BS:116-133, BS:812-866 | 5 |
| `Recovery.OpeningRounds` | `openingRound k` | clear coefficients = `roundCoeffs` of the folded weight table and the folded `bitTable` | RS:412-446, bind RS:452-457 | 7 |
| `Recovery.WeightAtFolds` | `trace` | `weightAt` = folded weight table at index 0 (public data only) | RS:396-410 | 7 |
| `Recovery.MasksLayout` | all | mask word `k` is entry `k` of `maskWordsOf` | TM:18-61, PC:198-232 | 4–7 |
| `Recovery.WordsFixed` | `Late` steps | draws from `gkrFinish` on do not change the witness words | PC:256-270 | 4–7 |
| `StepFacts.packing` | — | `packingLog ≤ logBits` | RS:41 | 7 |

`Recovery.Tables` holds the two weight tables as functions of the public log, with no property
assumed. `wfold` folds them: `gkrFinish` fixes `arithWeight`, `batchBeta` adds `β · binaryWeight`
(identity 6, by linearity, no hypothesis), an opening round is `Checks.foldLow`.

**Which identities are local, and at which level.**

| Identity | Masks | Clear values |
| --- | --- | --- |
| 4 rounds, join, finish | no hypothesis (`inv_gkrRound`, `inv_gkrJoin`, `inv_gkrFinish`) | inside `GkrProducts` of the layer and `LeafProjection` |
| 4 children | `StepOk`, from `GkrProducts` | `GkrProducts`: one equation, true for Hinoki by the rounds of that layer |
| 5 | as 4 (`inv_gateClaim`, `inv_gateRound`, `inv_gateEta`, `inv_gateFinish`) | `GateProduct`, `GateProjection` |
| 6 | no hypothesis (`inv_batchBeta`) | no hypothesis (linearity in `sums_step`) |
| 7 | no hypothesis (`inv_openingRound`, `Checks.runOpening_masked`) | `OpeningRounds`, one round at a time, composed in `reach_sums` |

So the composite `IncomingHolds` is gone, and identities 6 and 7 are fully local. For 4 and 5
the masks are local, and the clear values are one equation for each layer: `GkrProducts` at
layer `e` says that the claim reached by the clear rounds is the product of the children. For
the Rust this is the completeness of the sumcheck of that layer. It is not split into hypotheses
on single rounds, because no table of a layer is modelled. The split needs: the tables of a
layer of the product trees (`GK:869-1025`), the claim as their sum with the equality table of the
point, and a round lemma for `Mask.gkrUpdate` like `Checks.binaryUpdate_cubeSum` (degree three in
the round variable with the equality factor removed, GK:942-1000). The same with one layer for
the gates (BS:82-102). `LeafProjection` and `GateProjection` then follow from the leaves
`1 + (g^{d_i} − 1) b_i` and the gate tables, which are not modelled either.

**Non-vacuity.** `Recovery.Mini.stepFacts`: the miniature of `ClaimMini.lean` has `StepFacts`,
with tables `arithWeight = 1`, `binaryWeight = 0`. Each hypothesis is proved by going back at most
seven steps with `Recovery.reach_back` and the lemmas `cstep_*_sent`. `Mini.chain` is not used.
`Mini.incomingHolds_of_steps` is the statement of `Mini.incomingHolds` from the general theorem.
`OpeningRounds` is vacuous there (no opening round), so no instance exercises a fold by a
challenge. The second miniature (two layers, a gate round, an opening round, nonzero clear round
messages, `gateConst ≠ 0`) is not built.

**What the general induction says about `Replay.lean`.** No error found. `inv_step` proves, for
every profile, that the word indices of `vstep` (round words at `nextWord`, the six triple words
of layer `e` at `gkrRoundWords + 6e`, the gate claim at `gkrWords`, gate rounds after it, the gate
triple at `gkrWords + 1 + 2·productLog`, opening pads after `affineWords`) are the positions of
those draws in `maskWordsOf`. This settles the third unpinned reading (word indices with several
layers) relative to `maskWordsOf`. The other two are not settled by a theorem: the order in which
`gkrRoundStep` reads the coordinates is the same in `cstep` and in `vstep`, so the mask algebra
cannot see it, and the place of `gateConst` is fixed by `GateProjection` only once that is proved
for a model of the gates. Both were re-read against GK:869-1025, GK:1057-1073 and BS:812-866 and
agree with `Replay.lean`.

**Remaining.** (1) Table models of a product-tree layer and of the binary gates, to split
`GkrProducts`, `GateProduct` into rounds and to derive the two projections. (2) An instance with
an opening round. (3) `DualBasis` for the basis of the Rust (proved since: `RustBasis.dualBasis`), rows 1–17,
work nonces: as before.

### Fourth pass (2026-12-24): a table model of the clear prover for the product trees and the gates

New files `ProductTree.lean`, `GateTable.lean`, `ClaimTables.lean`, `TablesMini.lean`. No existing
`.lean` file changed, and `Replay.lean` in particular is unchanged.

**Result.** `Recovery.tableModel P C S M₀` is a prover model whose clear values from the root
point on are round messages of tables over `bitTable P (C.words …)`. For it `GkrProducts`,
`GateProduct`, `LeafProjection`, `GateProjection` are theorems (`tables_gkrProducts`,
`tables_gateProduct`, `tables_leafProjection`, `tables_gateProjection`), `OpeningRounds` and
`TraceClear` hold by definition, and `recovery_tables_ideal_hvzk_capstone` is the capstone under
`TableFacts`. No field of `TableFacts` is an equation that holds only because earlier rounds were
honest.

**The algebra** (`Checks`, tables `ℕ → K`, coordinate `j` of a point ↔ bit `j` of the index).

| Lean | Says | Rust |
| --- | --- | --- |
| `mle`, `mle_cons`, `mle_concat` | value of a table at a point; split by the first and by the last coordinate | GK:1037-1041 for the join |
| `bindAbove`, `layerSum point m L R` | claim of a layer with the coordinates from `m` up bound, equality factor of bound coordinates dropped | GK:1126-1128 |
| `layerRound point m L R` | message: `q(1)` if `point[m] = 0`, else `q(0)`; then the leading coefficient | GK:1129-1149 |
| `gkrUpdate_layerSum` | `Mask.gkrUpdate point[m] x (layerSum point (m+1)) (layerRound point m) = layerSum (point.set m x) m` | GK:1057-1073 |
| `layerSum_length`, `layerSum_zero` | before round 0: `mle point (L·R)`; after the last: `mle point L * mle point R` | GK:1029-1037, GK:1116-1124 |
| `level`, `level_succ`, `join_level` | tree levels; a join is the next level at `point ++ [z]` | GK:1024 |
| `Factor`, `leafForm`, `mle_leaves`, `leafForm_const` | leaves `c` or `1 + coef·bit`; the leaf claim as an affine form in the bits; its constant is `1 + Σ eq_i·(c_i + 1)` | BZ:770-815, BZ:643-716, IF:122 |
| `Circuit`, `Circuit.Holds`, `leftTable`, `rightTable` | gates `linear_g = Σ left_i·right_i`, bindings; tables of the gate sumcheck | BS:172-198, BS:882-909 |
| `Circuit.form`, `Circuit.projection` | `cubeSum L R + η·L(r) + η²·R(r)` is an affine form in the bits, bindings included | BS:103-118, BS:812-943 |

The gate rounds reuse `cubeSum`, `roundCoeffs`, `foldLow` and `binaryUpdate_cubeSum` of
`OpeningSum.lean`.

**The induction** (`ClaimTables.lean`). `Follows`/`linked_schedule` give the step before each
step, for every profile. `After` is the invariant, stated after each step: after round `t` of a
layer the clear claim is `layerSum tree (len − (t+1)) L R`, after a join it is the next level at
the longer point, in the gates it is `cubeSum` of the folded tables. `after_step`, `reach_after`.
`tfold` reads leaves, point, gate point, gate challenges and `η` from the log, and `vfold_point`
shows that its point is `VState.point` for every `P`.

**What `TableFacts` assumes.**

| Field | Kind |
| --- | --- |
| `root : RootHolds` | relation: public root at the root point = `mle` of the lane products of the leaf table. `rootHolds_of_rootTable` reduces it to `RootTable` (no clear run) |
| `gates : GatesHold` | relation: the committed bits satisfy the circuit and its bindings, before `batchBeta` |
| `agrees`, `weight_at` | public: `leafConst`, `gateConst` are the constants of the two forms; hold by `rfl` for `Source.compiled` |
| `leaves_below`, `circuit_shape` | public: leaf addresses `< 2^logBits`; `products ≤ 2^productLog`, each product has a gate |
| `basis`, `data`, `masks`, `words`, `tree_words`, `packing` | basis and layout, as `StepFacts`; `TreeWordsFixed` is new (draws of the layers do not move the witness words) |
| `defined`, five `…_fit` | rows 1–17 of the base model `M₀` |

**What this says about `Replay.lean`.** No error found. With `Replay.lean` unchanged, the
general theorems go through, so the three readings are now each fixed by a theorem, up to the
scope below. (1) Coordinate order: `gkrRoundStep` reads and replaces coordinate `len − 1 − t`, and
`joinStep` appends. `gkrUpdate_layerSum` and `join_level` are exactly this, and
`tables_leafProjection` ends with the weights `eqAt point` on the leaves, so the order of the
rounds, the join and the final point are consistent with one table of leaves. (2) `gateConst`:
it is the constant of `Circuit.form` with the binding weights of the log before `batchBeta`, which
contains the binding seed, so it cannot be added at `gateFinish`. `tables_gateProjection` proves
`binary + gateConst = Σ binaryWeight·bit` at that step. (3) Word indices: `inv_step`, third pass.
Scope: the theorems fix `Replay.lean` against a table model, not against the Rust. Which leaf the
Rust keeps at which index, the permutation of products (BS:48-77) and the streaming of the tables
(GK:869-1014, BS:201-304) are in `Source` or not modelled.

**Non-vacuity.** `Recovery.TablesMini`: `columnsLog 0, rowsLog 1, gateLog 1, productLog 1,
logBits 1`, 32 steps, two layers (2 and 3 rounds), 16 leaves, two bits `b₀, b₁`. Leaves 0, 1 are
`1 + k·b₀`, the rest 1. Circuit `b₀ = b₀·b₁`, `b₁ = b₁·b₁`, binding `1 + b₁ = 0` with weight 1.
`tableFacts` (for a trace-dual basis), `gateConst_eq_one`, `round_clear` and
`round_clear_ne_zero` (first clear message of `gkrRound 0 0` is 1 or the statement, nonzero when
`k ≠ 1`), `sat_exists`, `exists_tableFacts`, `tables_mini_ideal_hvzk`. Not shown: that a state
after the first step is reachable.

**Remaining.** (1) `RootTable` and `GatesHold` for Hinoki: needs rows 14–17 (the announced values
are the lane products of the committed bits) and the Recovery circuit with its bindings as a
`Source`. (2) That the Rust's streamed tables give `layerRound` and `roundCoeffs`, and its storage
order. (3) `DualBasis` for the basis of the Rust (proved since: `RustBasis.dualBasis`), rows 1–17,
work nonces: as before.

### Fifth pass (2026-12-24): the honest integers of rows 11 and 14 to 17, and the root identity

New files `LaneForest.lean`, `MaskedLanes.lean`, `RecoveryBase.lean`, `RootRows.lean`,
`RootRowsMini.lean`. No existing `.lean` file changed. They are built by module name and are not
yet imported by `PQZcash.lean` or `TrustBoundary.lean` (`rows-census.draft` has the
imports and the 146 census lines, checked in a scratch file).

**Result.** For the prover `tableModel P H.committed Src (H.model P)`, where `H : Rows …` gives
the integers of rows 11 and 14 to 17 as functions of the committed bits:

* the five `…_fit` fields of `TableFacts` are theorems from public bounds (`Rows.Shape`);
* `RootTable` is a theorem (`Forest.rootTable`) for the leaf table of the masked folds of row 14
  and the masked fingerprint quotients of row 16, with no hypothesis on reachable states;
* `recovery_rows_ideal_hvzk_capstone` and `recovery_rows_compact_successOnly_hvzk_capstone` are
  the endpoints, and `recovery_rows_never_stuck` is `stuck_prob_eq_zero_of_perfectHVZK` for the
  first.

What stays assumed about the prover is `Rows.Incoming` (the three congruences of rows 15 to 17
on reachable states, and that rows 1 to 10, 12, 13 are defined) and `Forest.Layout` (where the
witness words keep the pad bits). The two coordinate lanes are not in the endpoints: see below.

**The algebra** (`Checks`).

| Lean | Says | Rust |
| --- | --- | --- |
| `level_eq_prod` | entry `i` of the level with `2^n` entries is `∏_k leaf (i + k·2^n)` | GK:823-838 |
| `ExpLeaf`, `ExpLeaf.factor g`, `value_factor` | a leaf is `g^e`, or `g^e` if a bit is set; its `Factor` is `.bit a (g^e + 1)` | BZ:785-791, IF:203-240 |
| `Lane`, `laneLeaf`, `laneFactors` | a lane has a list of leaves in each of the two blocks; index = lane, then block, then row | GK:795-848, AX:1-35 |
| `level_lanes`, `mle_level_lanes` | lane product = `g^(Σ exponents)`; if each lane's exponents sum to its root exponent, `mle` of the lane products = `mle` of `g^root` | BZ:587-596 |
| `termSum`, `totalWeight`, `totalWeight_lt_of_weights`, `totalWeight_limbs_le` | weighted sums of bits; `n ≤ 2^r` weights `< 2^a` sum to `< 2^(a+r)`; `n` limb products of `k` bits sum to `≤ n·(2^k−1)²` | F64:111-116, IF:127-182 |
| `padLeaves c s m`, `exponentSum_padLeaves_masked` | pad bit `j` has exponent `±c·2^j` by bit `j` of the masked word; on `m = clear ⊕ pad` they sum to `c·(masked − clear)` (`Xor.cast_toNat_xor` over ℤ) | BZ:303-311 |
| `foldLane`, `foldLane_sum` | head: the column's bits with the row weights; tail: pad leaves; root `g^masked` | BZ:508-534 |
| `Cong`, `Cong.Holds`, `Cong.quotient`, `Cong.quotient_le` | `Σ ≡ target (mod m)`, quotient `Σ / m ≤` number of terms when weights `≤ m` | BZ:271-289 |
| `Cong.leaves`, `Cong.lane`, `Cong.lane_sum` | constant `g^−(target + m·masked)`, terms, pad leaves with scale `m`; first `rows` leaves in block 0; exponents sum to `0` | BZ:293-312, 545-553 |

AX is `pcs/gkr/auxiliary.rs`, F64 is `proof/reductions/fp64_bit_sumcheck.rs`.

**Widths, with the Recovery numbers** (`recovery_widths`, by `norm_num`; the counts are the
reading of `Layout::new`, BZ:78-88).

| Row | Clear integer | Bound proved | Recovery |
| --- | --- | --- | --- |
| 11 columns | `termSum b (columnTerms i)` | `< 2^columnBits` if `totalWeight < 2^columnBits`; `n` limb products give `≤ n·(2^20−1)²` | fits 58 bits for `n ≤ 2^18`; the Rust computes the width from this bound (F64:111-116) |
| 14 folds | `termSum b (foldTerms i)` | `< 2^foldBits` if `≤ 2^rowsLog` weights `< 2^64` and `64 + rowsLog ≤ foldBits` | `64 + 16 = 80` |
| 15 Pallas quotient | `Σ / p` | `≤` number of terms | `25·58 + 143·256 = 38058 < 2^24` |
| 16 fingerprint quotients | `Σ / ℓ_i` | same | `38058 + 24 = 38082 < 2^24` |
| 17 coordinate quotients | `Σ / q` | same | `88·80 + 22·256 + 25·58 = 14122 < 2^24` |

No width fails. The item "the quotient bound by term count was not checked" of `assembly.md`
section 10 is closed for the model: a quotient is at most the number of terms because each
weight is a residue. The largest tree has `1 + 38082 + 24 = 38107 ≤ 2·2^16` leaves. When the
masked integer does not fit, `Exchange::integer` returns `None` (`pcs/mod.rs:515-523`): the Rust
prover stops, it does not reduce the value.

**The root identity** (`RootRows.lean`). `schedule_before_root` fixes the three steps before
`coordinateQuotients`. `Forest.reach_lanes` goes back three steps with `reach_prev`: row 14 sent
`ofNat (termSum …) ⊕ pad`, and row 16 was completed, so `quotients … = some v`, which gives both
that its congruences held and that it sent their quotients. `Forest.Layout` moves the bits from
the state of the row to the state after the draw of row 17. `Forest.rootTable` is then
`mle_level_lanes`. The congruences of row 16 are therefore not a hypothesis of the root identity.

**A limit of `ClaimTables.tstep`, found here.** The leaves of the two coordinate trees read the
masked quotients of row 17 (BZ:293-312 via BZ:545), which are in the same record as the root
point (BZ:587). `tstep` gives `Source.leaves` the log before that record, so no `Source` has
these leaves. In the endpoints the two lanes have no leaves. `Forest.root_after` proves the
identity with them, for the masked quotients that row 17 sends. `RootRecord.draft` has
the change to `tstep`, `RootTable` and `rootHolds_of_rootTable` that would connect it. This is a
gap between the pinned model and the Rust, not an error in the Rust.

**The miniature** (`RootRowsMini.lean`). One fold of one bit, quotients of two bits, eight lanes,
four rows, `logBits = 4` (four rounds of the 64-bit sumcheck). Twelve committed bits, one per
witness word: the witness bit `d`, the pad bit of the fold, and the pad bits of five quotients,
each read from the last draw of its row. The six congruences are `d + pad ≡ m (mod 2)` with `m`
the masked fold in the log, so their terms read a committed pad bit and their target reads the
log. `Rows.Incoming` is proved by the invariant `reach_fold`. `exists_rows_mini_ideal_hvzk` has
no hypothesis. `masked_fold_ne_clear`: with pad bit one the masked fold is `0`, the clear fold is
`1`. `quotient_eq_one`: then each quotient is `1`.

**Not done.** Rows 1 to 10 (Pallas gate sumcheck), 12 and 13 (the rounds of the 64-bit
sumcheck) are the parameter `Rows.other`. The three congruences are not derived from them
(`RowsIncoming.draft`). `Rows.columnTerms` and `Rows.foldTerms` are parameters, not the
digit tables and the row weights of the Rust.

### Sixth pass (2026-12-24): fingerprints from the Pallas congruence, rows 11 to 13, the record of row 17

Files: `FingerprintRows.lean`, `Fp64Sum.lean`, `Fp64Rows.lean`, `BridgeRows.lean`,
`RecoveryBridge.lean`, `BridgeRowsMini.lean`, `RecoveryRomRows.lean` (new), and the patch of
`RootRecord.draft` applied to `ClaimTables.lean`, `RecoverySource.lean`, `RootRows.lean`
and the three miniatures.

**Readings of the Rust that correct or sharpen earlier notes.**

* Row 16 (PF:20, BZ:351-406). The modulus of fingerprint `i` is
  `u64::from_le_bytes(bytes) | (1 << 63) | 1`, kept when prime and distinct. The model takes the
  expression (`Checks.primeOf`) and does not model primality or distinctness: no proof needs
  them. The congruence is built from the Pallas congruence: residues of its terms, then for
  `j < 24` at `pad + j` the weight `(p << j) % ℓ` when bit `j` of the announced quotient is one
  and `(ℓ - residue) % ℓ` when it is zero, target `(residue(target) + p·announced) % ℓ`.
  `Cong.fingerprint` is this, and `Cong.fingerprint_holds` proves that it holds when the Pallas
  congruence held and its quotient was sent under the pad at `pad + j`.
* Rows 11 to 13 (FB:138-197, 274-290; SC:133-176; BSC:261-312). The 64-bit sumcheck reads the
  witness BEFORE its pads (`proof/prover.rs:86-97`: `arithmetic_witness`, columns from `active`
  on zeroed), not the padded witness. The model follows: `Bridge.roundClear` reads
  `Bridge.unpadded`. Row 12 has exactly `log` rounds and the clear message of a round is
  `dot_round` of the two folded tables, plus the pad of the round.
* Row 14 (BZ:485-534, PM:260-302). The folds are computed from the unpadded data for the active
  columns: fold `i` is column `i % active`, coordinate `i / active` of the row weights
  `eq_table(row)`, at the address `column · rows + row`. There are `2 · active` folds.
* Row 17 (BZ:408-468). `fp64_equation`: target `terminal − Σ w_i · masked_fold_i`; the pad bits
  of fold `i` at `first_bit + 128 i` with weight `col[i % active]` (times `u` from `active` on);
  round weights at `round_start + 128 i`, 64 bits with `rw_i` and 64 with `rw_i · u`; columns
  at `column_start + 64 i` with `bridge_weights = −suffix · mix`. One congruence modulo `q` for
  each coordinate, terms with a zero coordinate dropped.
* BZ:698-708 ("the data forest sees zeroes at pad addresses"): pads may lie in data columns in
  general. `Bridge.Layout.data` assumes they do not, which holds when the relation has
  binary-only bits (`separated_binary.rs:290-296`). This is a scope limit of the model.

**What is proved.** `Rows.fingerprint_before`: the three fingerprint congruences hold before
row 16, with no hypothesis on reachable states. `Bridge.reach_inv` and
`Bridge.coordinate_before`: an invariant of rows 11 to 14 along `Reach` (masked column = clear
sum under its pad; public claim = sum of the bound tables + `defect` of the round pads; masked
fold = clear fold under its pad), and from it the field equation of row 17 and both coordinate
congruences. `Bridge.incoming`: `Rows.Incoming` from the Pallas congruence and the definedness
of rows 2 to 5, 8, 9 alone.

**The record of row 17.** `tstep` now gives `Source.leaves` the log with the record of
`coordinateQuotients`; `RootTable` quantifies the clear quotients `v` with
`M.clear .coordinateQuotients q t = some v`, and the leaves read
`q.events ++ [⟨.coordinateQuotients, (maskAll (encode v) u, pt)⟩]`. `Forest.sourceLeaves` is
the source for Hinoki, and `Forest.rootTable` is `Forest.root_after`: the two coordinate lanes
are in the endpoints. `Forest.root_some`: the public root does not read that record.

**Not done.** Rows 2 to 5, 8, 9 and the Pallas congruence (`PallasRows.draft`; the two
Pallas files of the Rust were not read). `Bridge.columnTerms` is a parameter. A run-level
miniature of `Bridge.Layout` (`BridgeLayoutMini.draft`). `Forest.Sized` and
`Forest.Layout` at the Recovery key.

### Seventh pass (2026-12-24): rows 2 to 5, 8, 9 and the Pallas quotient, read from the Rust

Read in full at `aebabca8`: MP, GS, `pallas_gate_sumcheck/lookup_selection.rs` (LS), SC, PR, PM,
PF; of BZ lines 20-469; of FB lines 1-330; of `circuit/relation/mod.rs` (RL) `linear_value`
(167-171), `Slot` (269-302), `witness_from_advice` (784-864). Notation: `v_s` is the value in
`Fp` of witness slot `s`, read from the committed bits without their pads (RL:284-290);
`π_i` is Pallas pad word `i` (`padding.arithmetic`, BZ:179-198: 64 XOF bytes reduced, then
`Layout::prepare` sets the third word of each triple to the product, MP:81-95); an "affine form"
is `announced + Σ coefficient · π_i`, built by both sides without reading `π`
(MP:98-170). `Affine::masked(m, i)` is `m − π_i` (MP:112-117).

**What each row is.**

| Row | Message as a function of bits, pads and challenges | Rust |
|---|---|---|
| 1 `headerWork` | no message. The equation point `e` (`sample_eq`, PM:214-235) fixes the batched relation: weights `words_s(e)`, a constant, and the factor tables | PM:214-235 |
| 2 `pallasLinear` | `L + π_0`, `L = Σ_s words_s · v_s`. Public: `lin = m − π_0`, first claim `−constant − lin` | MP:388-401, MP:199-213 |
| 3 `pallasRound t` | `degree` coefficients of the round polynomial `h_t = Σ_g Σ_i Π_j (a_{g,j,i} + (b_{g,j,i} − a_{g,j,i}) X)` of the tables bound to the earlier challenges: those of `X^0, X^2, …, X^degree`, each plus its own pad (`exchange.private` per coefficient). Then nonce and challenge `r_t`. Public claim: `claim·r + m_0 (1 − 2r) + Σ_{i≥1} m_i (r^{i+1} − r)` | GS:187-216, GS:304-330 |
| 4 `terminalFactor g j` | `f_{g,j} + pad`, `f_{g,j}` the table of factor `j` of group `g` at the point `(r_t)`. Each table entry is a linear form in the `v_s` with public coefficients (`linear_value` has no constant, RL:167-171; the last factor is scaled by `equations[eq]·coefficient`, GS:150-185; a bit group is `witness[right]` and a weighted bit sum, GS:38-49; a lookup selection is the cubic group of LS:239-316) | GS:218-233 |
| 5 `productOperands g j` | `X = left(π) + π_a`, `Y = right(π) + π_b`, where `left` is the affine form of the product of factors `0..j−1` of the group and `right` that of factor `j`, both evaluated on the pads (`evaluate(left, pads)`, MP:251-256); for the honest pads these are the clear product and the clear factor. Checks pushed: `X − left − π_a`, `Y − right − π_b`. New form: `X·Y − Y·π_a − X·π_b + π_c` | MP:236-268 |
| 6 `projection` | no message. Before it the check `Σ_g Π_j f_{g,j} − claim` is pushed (GS:234-235). `η` (with nonce); the public claim becomes `lin + Σ_i η^{i+1} F_i` over the terminal factors in flat order, and `batch.words` gains `η^{i+1}` times the coefficients of factor `i` at the point (`project_factors`, GS:239-292; LS:177-223) | MP:403-411 |
| 7 `batchMix` | no message, `arity(products)` coordinates without nonce; `weights = eq_table(mix)`; batch claim `Σ_k weights_k · π_{c_k}` | MP:300-313 |
| 8 `batchRound t` | `dot_round` of the tables `A_k = π_{a_k}`, `B_k = π_{b_k} · weights_k` bound so far: the constant and the quadratic coefficient, each plus a pad at `batch_start + 2t`, `+ 2t + 1`. These clear values read pads and `mix` only, no witness bit. Challenge without nonce; claim by `eval_round` | MP:315-337, SC:133-176 |
| 9 `batchTerminal` | `X* = left(π) + π_a`, `Y* = right(π) + π_b` with `left = Σ_k tw_k π_{a_k}`, `right = Σ_k tw_k weights_k π_{b_k}`, `tw = eq_table(point)`; then `τ` (no nonce, abort on zero), `d = π_a − τ π_{a′}`, `e = π_b − π_{b′}`. Checks: the two of `masked_product`, the three of `sacrifice` (`d − π_a + τ π_{a′}`, `e − π_b + π_{b′}`, `d e − π_c + τ π_{c′} + τ e π_{a′} + d π_{b′}`), then `product − claim` | MP:338-362, MP:270-295 |
| 10 `pallasFinal` | no message. `η′` with nonce; `value = claim + Σ_k check_k · η′^{k+1}`; `Claim { announced, weights = dense(value.terms) }` over `layout.words()` words | MP:364-385 |
| 15 `pallasQuotient` | the quotient `(Σ terms − target) / p` as an integer, XOR 24 pad bits at `quotient_start` | BZ:351-406, BZ:256-266, PF:206-223 |

**What is masked, and how.** Every message of rows 2 to 5, 8, 9 is an element of `Fp` plus one
pad word of `Fp` (additive, no width, no carry, no quotient: MP:208-213). The pad words are
committed as their canonical 256-bit representatives at `pallas_start + 256 i` (BZ:179-198).
The only integer of the Pallas side is the quotient of row 15, of 24 bits, masked by XOR. The
Rust aborts and never wraps: `Sum::quotient` returns `None` unless an exact quotient in
`0..=terms.len()` exists (PF:206-223); `masked_quotient` returns `None` when the masked word
does not fit 24 bits (BZ:265); the counters of messages and products abort on a mismatch
(MP:200-203, 237-239, 365-367, 422-424); `τ = 0` aborts (MP:273-275).

**The congruence that the Pallas quotient certifies** (`pallas_bridge`, BZ:316-349). With
`masked_k` the masked column sum of row 11, `S_k` its clear integer and `w_i` the dense
weight of pad word `i` in the final claim:

    Σ_k 2^{20k} · Σ_j ±2^j · colPadBit_{k,j} + Σ_i Σ_{j<256} (−w_i · 2^j mod p) · padBit_{i,j}
      ≡ announced − Σ_k 2^{20k} · masked_k   (mod p),

the sign of a column bit being `−` when bit `j` of `masked_k` is one. As `S_k = masked_k +
Σ_j ±2^j colPadBit_{k,j}`, it says `Σ_k 2^{20k} S_k ≡ announced + Σ_i w_i π_i`. For the honest
prover the right side is the value of the final affine form on the pads, which is
`Σ_s W_s · v_s` with `W = batch.words` after `project_factors` (every check has value zero),
and the left side is `Σ_s digits(W_s) · limbs(V_s)` over the integers (`column_sums`,
FB:138-148: `sums[limb + k] += limb value · digit_k`, 13 digits of 20 bits, FB:323-330). The
terms of the congruence are canonical representatives; a pad word of weight zero has no terms
(BZ:338-340).

**Earlier readings that are wrong or too coarse.**

1. (c) items 1 and 2 and the row 11 line say the column digits are those of `batch.words_j`.
   They are the digits of `batch.words` after `project_factors` (PR:86-95 passes
   `&batch.words` after `masked_pallas::prove` has mutated it, GS:239-292). So the terms of
   row 11 depend on the challenges of rows 1, 3 and 6, not on row 1 alone.
2. Row 8, "Witness bits read: all `a_k`, `b_k`": correct but incomplete. The tables are
   `π_{a_k}` and `π_{b_k} · weights_k` (MP:315-323); the clear coefficients are functions of
   pad words and `mix` only.
3. Row 5, the pad column: the operands are the values of affine forms on the pads
   (MP:251-256), not the clear factors. They agree for the honest pads only; the model below
   takes the Rust's form.
4. Derived count "Pallas congruence `25·58 + 143·256` terms": an upper bound. Zero-weight pad
   words are skipped (BZ:338-340), and so are zero residues of weights.
5. Row 3: `degree` coefficients are sent, and the linear one is not (GS:205-211). The count in
   the table was right; (b) spoke of "the round polynomial" without saying which coefficients.
6. The check order under `η′` (not written before): two per product in order of `mul`, then
   the terminal check of the gate, then for a batch the two of the batch terminal, the three
   of its sacrifice, and `product − claim` (MP:249-268, GS:234-235, MP:338-360).

Nothing else in rows 1 to 10 or row 15 was found to contradict the earlier tables.

**Model (Lean: `PallasSum.lean`, `PallasRows.lean`).** The designed prover with placement S:
pad words in the order drawn, the address of word `i` a parameter `pallasPad i`. The public
replay of rows 1 to 10 is a fold over the log (`gnext`), which keeps the affine forms and the
checks; the clear values of rows 2 to 5, 8, 9 are functions of the committed bits before their
pads, the draws so far and the log. The relation enters as one hypothesis: the sum of the gate
over the cube is `−constant − L` for a satisfying witness.

**Model, continued (2026-12-25; Lean: `PallasBridge.lean`, `PallasRom.lean`,
`PallasRowsMini.lean`).** `clearOf` is the clear value of rows 2 to 5, 8 and 9 as a function of
the replay state, the slot values and the pad words drawn; `PInv.next` proves that one honest
record keeps the invariant, with no run, and `Pallas.reach_inv` runs it along `Reach`. The
congruence of row 15 is `Pallas.pallasCong`: `pallas_bridge` for the final claim of the replay
and the masked column sums of row 11, lifted by the canonical representatives. `Pallas.incoming`
proves `Bridge.Incoming` from `Pallas.Public`, `Bridge.Public`, `Pallas.Relation`,
`Bridge.Layout` and `Pallas.Layout` (the 256 bits at `pallasPad i` are the canonical
representative of pad word `i`, the third word of a triple included).

Limits of the model, to be read with the endpoint `recovery_pallas_rom_successOnly_finite_security`:

1. The replay has a final claim only on the batched branch (`Exchange::mul` with at least four
   products, `masked_pallas.rs:249-268`). The branch with one sacrifice per product
   (`masked_pallas.rs:270-295` for each product) has no replay here, and its congruence is the
   empty one.
2. That the replay has a final claim on every log of the schedule of a batched profile is proved
   for the instance of `PallasRowsMini` only (`run_out`). The general statement is in
   `PallasFinalClaim.draft`.
3. The prover of a small-field congruence aborts when the congruence fails or the quotient
   does not fit a `u64` (`pcs/bitz/mod.rs:281-290`, `return None` and `.ok()?`); it does not
   wrap. The model keeps the widths of the quotients as `Rows.Shape`, as before; for
   `Pallas.pallasCong` the bounds on the weights and on the number of terms that
   `Bridge.shape` asks are `Pallas.pallas_weight` and `Pallas.pallas_length`.
