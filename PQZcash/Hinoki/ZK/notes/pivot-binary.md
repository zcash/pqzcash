# Pivot record: GKR, masked binary gate sumcheck, binary opening sumcheck

Source: zakura-core/common at `aebabca86393697f22f0ab8c85cef682828bb7cf`, crate `crates/hinoki/src`.
Scope: every prover message after the bridge quotients and before trace packing.
Abbreviations: TM = `pcs/gkr/transcript_masks.rs`, GK = `pcs/gkr/mod.rs`, BZ = `pcs/bitz/mod.rs`,
BS = `proof/reductions/binary_sumcheck.rs`, RS = `pcs/ring_switch/mod.rs`,
TP = `pcs/ring_switch/trace_packing.rs`, PC = `pcs/mod.rs`.
Lean: `Mask.lean` (additive messages and rounds), `Triple.lean` (children with their sacrifice).

All arithmetic here is in `F = GF(2^128)`, so `+` and `-` agree.
Sizes: `R = rows_log`, `C = columns_log`, `FOLD_LOG = 2`, `A = arity(binary products)`.

## Where the pads come from

`BinaryMasks::sample` (PC:234-243) draws one vector `masks` and `CommittedWitness::new` stores it in
the committed message at word `witness_words + index` (PC:267-269). Then `prepare_message` applies
the compact mask (PC:270).

| Index in `masks` | Content | Laid out by |
|---|---|---|
| `0 .. W`, with `W = 2 * sum_{e=0..R} (C + 2 + e)` | GKR round pads, in sending order | TM:18-32, BZ:142-145 |
| `W + 6k .. W + 6k + 6`, `k = 0..R` | layer `k` triples `(a, b, c, a', b', c')` | TM:63-65, TM:164 |
| `gkr_words + 0` | binary gate claim pad | TM:48-53, PC:319 |
| `gkr_words + 1 + 2t`, `+ 2 + 2t`, `t < A` | binary gate round pads | same |
| `gkr_words + 1 + 2A + 0..5` | binary gate triples | same |
| `affine_words + 2i`, `+ 2i + 1`, `i < R + C` | opening round pads | PC:198-200, RS:39 |
| `affine_words + 2(R + C) ..` | 128 trace seeds, blind `r`, `r^2` | TP:88-89, PC:240-241. Outside this record. |

- Each `F` pad is 16 bytes of a keyed BLAKE3 XOF with a fresh 32-byte `SysRng` seed
  (`pcs/beep/mod.rs:444-471`). Every 16-byte string is a field element (`from_bytes`), so there is
  no reduction bias. Uniformity is that of the XOF output: a computational or ideal-model step, not
  an exact one.
- `prepare` overwrites `c = a b` and `c' = a' b'` (TM:55-61, PC:236-239). The sampled values at these
  two positions are discarded. They are derived words, not pivots.

## Messages

"Later reads" lists every use of the draw after its message, up to the packed opening.
Every nonce row is a public function of the transcript.

| Message | Type, count | Fresh draw | Map | Sent at | Later reads of the draw | Lean |
|---|---|---|---|---|---|---|
| GKR round, endpoint `q(0)`, or `q(1)` if `y = 0` | `F`, one per round. `C + 2` rounds in layer `0`, `C + 3 + d` in layer `1 + d` | `masks[next_word]` | clear `+` pad | GK:1136 through TM:133-141 and TM:123-131 | running claim, weight `x` if `y = 0`, else `1 + x + (1 + y) x / y` (GK:1139-1146) | `Mask.stage` with `gkrUpdate` |
| GKR round, leading coefficient | `F`, one per round | next `masks[next_word]` | clear `+` pad | GK:1137 | running claim, weight `x (1 + x)` (GK:1147) | same |
| GKR child values `X`, `Y` | `F`, 2 per layer, `R + 1` layers | layer triple `a`, `b` | `left + a`, `right + b` | GK:1036, TM:149-152 | `d`, `e` below; product check (TM:165-170); link checks (TM:187-188); next claim, weights `1 + z` and `z` (GK:1038-1041) | `Triple.stage` |
| GKR sacrifice `d`, `e` | `F`, 2 per layer | layer triple `a'`, `b'` | `a + τ a'`, `b + b'` after `τ != 0` | TM:178-185 | link checks (TM:187-188); sacrifice check (TM:189-192) | `Triple.stage`, signs by `Mask.product_checks_charTwo` |
| Binary gate claim (`linear` in the code) | `F`, 1 | `masks[gkr_words]` | `sum_i a_i b_i w_i + pad`: `g(0) + g(1)` (BS:192) | BS:82 | initial round claim (BS:83); batched target (BS:117-119) | `Mask.stage` |
| Binary gate round `t`, constant and quadratic | `F`, 2 per round, `A` rounds | `masks[gkr_words + 1 + 2t]`, next | clear `+` pad | BS:89-90 | running claim, weights `1` and `x (1 + x)` (BS:92-94); the claim enters the product check (BS:115) | `Mask.gateStep`, `d = 2` |
| Binary gate terminals `X`, `Y` | `F`, 2 | gate triple `a`, `b` | clear `+` pad | BS:114 | as for the GKR children, and batched target, weights `eta`, `eta^2` (BS:116-118) | `Triple.stage` |
| Binary gate sacrifice `d`, `e` | `F`, 2 | gate triple `a'`, `b'` | as for GKR | BS:115, TM:178-185 | as for GKR | `Triple.stage` |
| Opening round `i`, constant and quadratic | `F`, 2 per round, `R + C` rounds | `masks[affine_words + 2i]`, next | clear `+` pad | RS:420-422 | running target (RS:424); `sumcheck_mask_weights` (RS:55, 72-80); `mask_eval` (TP:90) | `Mask.gateStep`, `d = 2` |
| Work nonces | `u64`, or `u16` with `compact_work`; one per challenge block | none | least valid nonce (`transcript/mod.rs:93-118`) | PC:536-569 | absorbed | part of the verifier kernel |

No other field element is sent in this range. In particular:

- `finish` sends only the nonce of its batching challenge (TM:208).
- The GKR root is recomputed from the announced column folds (BZ:588-596).
- The two targets absorbed before the batching scalar `beta` are sums of announced values with public
  weights (PC:445-449, TM:216), and they are absorbed but not written to the proof.
- The terminal value of the opening sumcheck is not sent. It stays inside the trace-packing messages.

## Clear values

- The GKR clear coefficients read the data bits and the auxiliary leaves. The leaves are values of
  bits of the padded witness (BZ:608-624, 793-800), so these messages read the XOR pads, fp64 pads,
  Pallas pads and quotient pads. The opening rounds read all padded bits (RS:46-47, PC:387). These
  reads are of frozen private state. None is a pad from the table above.
- Which endpoint a GKR round sends depends on the address coordinate `y`, which is a challenge. It
  is public.

## Corrections carried into the packed opening

An `Affine` is a public value plus public coefficients on `masks`. Each reduction ends with one.

1. GKR. A round scales the running claim by `x / y`, or by `1 + x` if `y = 0`. At the end of a layer
   the claim is replaced by `(1 + z) X + z Y`, so round pads of a layer do not reach the next claim.
   They enter only that layer's product check. The last claim carries the last `a`, `b`.
2. `finish` adds the `4 (R + 1)` checks with batching weights (TM:197-217). This gives one public
   target and one weight for each word `0 .. gkr_words`.
3. The binary gate reduction does the same with 4 checks on its own words. Its weights are placed
   after `gkr_words` zeros (PC:327-329).
4. `batch` adds the second claim times `beta`, for the target and the weights (PC:439-472).
5. The opening sumcheck starts at that target. Its clear rounds are about the witness bits only. So
   the initial difference is the inherited mask claim `<w, masks[0 .. affine_words]>`. Each round
   multiplies it by the challenge, and `reduce_masked` multiplies `w` by the product of all
   coordinates of the point (RS:48-54). This is the first term of `Mask.binary_rounds_correction`.
6. Round pads `i` get weights `T_i` and `T_i (x_i^2 + x_i)`, with `T_i` the product of the later
   coordinates (RS:72-80). This is the second term, and `Mask.maskWeights_ofFn` matches the loop.
7. Trace packing reads all these pads through `mask_eval` (TP:90, 96) and multiplies the weights by
   one public scalar for the packed opening (TP:150, 156).

## Flags

- **No field message lacks a fresh draw.** Round pads come from a counter, and `finish` rejects a
  count other than the layout's (TM:203-207). Triple `k` is used by layer `k` only (GK:841, 1022).
- **No draw is the pivot of two messages.** `a` and `b` are read again by `d` and `e`, whose pivots
  are `a'` and `b'`. This is why the children, `τ` and the differences are one `Triple.stage`, not
  two additive ones.
- **Not covered by `Mask.lean`:** the sacrifice differences, covered by `Triple.lean`. All other
  field messages in this range are additive.
- **Public aborts of an honest prover.**
  - `τ = 0` in any of the `R + 2` product checks (TM:175-177).
  - With `compact_work`, a nonce above 65535 (PC:550). The bits are `ceil(log2(3k))` for a block of
    `k` coordinates (PC:541-543), so this is rare. It is a function of the transcript.
  The prover returns an error in both cases (PC:371, 377, 389). This crate has no retry loop
  (`proof/prover.rs:28-129`). A caller that calls it again gets new pads and a new commitment.
- The pads are committed before any message is sent. The fresh draw used in Lean needs the ideal
  handle for the commitment. That is the job of the joint-hiding package, not of these stages.
- The layout takes `A` from `relation.binary.products.len()` (`proof/keygen.rs:58-60`), while the
  rounds use `sumcheck_counts` (BS:36, 86). The two counts agree: an aligned plan is built with that
  same count (`circuit/binary_circuit/mod.rs:1013`, `projection/aligned.rs:131-139`), and
  compaction keeps it (`circuit/binary_circuit/mod.rs:1054-1058`).
- The name `linear` (BS:82) and the comment at TM:40 suggest a linear coefficient. The value is the
  initial claim `g(0) + g(1)` (BS:184-198).

## Unknown

- **UNKNOWN:** the values of `R`, `C` and `A` for the pinned production key. They were not computed.
