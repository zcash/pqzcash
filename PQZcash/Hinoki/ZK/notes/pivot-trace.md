# Pivot record: trace packing

Source: zakura-core/common at `aebabca8`, crate `crates/hinoki/src`.
Scope: the prover messages of `pcs/ring_switch/trace_packing.rs::reduce`, after the binary opening
sumcheck and before BEEP.
Abbreviations: TP = `pcs/ring_switch/trace_packing.rs`, RS = `pcs/ring_switch/mod.rs`,
PC = `pcs/mod.rs`, BP = `pcs/beep/mod.rs`.
Lean: `Trace.lean`, namespace `PQZcash.Hinoki.ZK.Trace`.

All arithmetic is in `F = GF(2^128)`, so `+` and `-` agree. `LANES = 128` (TP:13, PC:30).
`H(s) = s^2 + s`. `Tr(x)` is the sum of `x^(2^j)` for `j < 128` (TP:27-32, extended to all words
through the bit mask `trace`, TP:66-68).

## Where the pads come from

`BinaryMasks::sample` (PC:234-243) draws one vector `masks`. `CommittedWitness::new` stores it in
the committed message at word `witness_words + index` (PC:267-269).

| Index in `masks` | Content | Source |
|---|---|---|
| `T + i`, `i < 128`, with `T = affine_words + 2 * rounds` | seed `s_i` | `random_fields`, PC:235 |
| `T + 128` | blind `r` | `random_fields`, PC:235. It is the last sampled word |
| `T + 129` | `r^2` | computed, PC:240-241. Not a draw |

- `T` is the length of `claim.sumcheck_weights` (RS:29-33, RS:52-55), and `reduce` splits the
  vector there (TP:88-89). `MASK_WORDS = LANES + 2` (TP:14, PC:199).
- `prepare` writes only triple products inside the GKR and binary gate regions (PC:236-239,
  `pcs/gkr/transcript_masks.rs:55-61`). It does not touch index `T` or above.
- Each word is 16 bytes of a keyed BLAKE3 XOF under a fresh 32-byte `SysRng` seed (BP:444-471).
  The Lean model takes the seeds and the blind as independent uniform words. That is the ideal
  coin model, not an exact fact about the XOF.

## Messages

| # | Message | Sent at | Fresh draw | Map | Lean |
|---|---|---|---|---|---|
| 1 | `U_i = Z_i + H(s_i)`, `i < 128` | TP:117-118, computed TP:91-113 | seed `s_i` | `s ↦ Z_i + s^2 + s`. Two-to-one onto the words of trace zero. With `Z_i = H(z_i)` it is the translation `s ↦ z_i + s` followed by `H` | `announce`, `exists_hilbert_eq`, `map_uniform_announce` |
| 2 | nonce of the block of 128 challenges | PC:546 | none | public function of the transcript (grinding) | inside the kernel `chalδ` |
| 3 | `A = r + sum_i s_i delta_i` | TP:126-129 | blind `r` | translation `r ↦ r + c`, with `c` fixed by the seeds and `delta` | `respond`, `bind_uniform_converse_add` |
| 4 | nonce of the scalar `eta` | PC:546 via PC:571-573 | none | public function of the transcript | inside the kernel `chalη` |

The verifier's answers: `delta` (TP:124) after message 1, `eta` (TP:130) after message 3. The
verifier rejects a value of trace one as soon as it reads it (TP:119-121). The honest prover runs
the same code, so it stops there too. `Trace.lean` models this as the abort `Abort.trace` and
proves it has probability zero in both worlds when every `Z_i` has trace zero.

`Z_i` is the clear word: `dual[i] * mask_eval + rho * bit_i(target) + W_i` (TP:96-97, TP:103-113),
Lean `clearWord`. It reads the witness through the tensor slices (RS:47, RS:594-620) and **all
earlier binary masks** through `mask_eval = dot(sumcheck, sumcheck_weights)` (TP:90). So trace
packing is a later read of every GKR, binary gate and opening-round pad.

## Later reads of the two draws

| Draw | Read | Where |
|---|---|---|
| `s_i` | message 1 | TP:92-95 |
| `s_i` | message 3 | TP:127-128 |
| `s_i` | compact mask and commitment | PC:270-271 |
| `s_i` | binding evaluations (the two pins) | PC:285 |
| `s_i` | BEEP opening of the packed claim, weight `delta_i^2 + eta * delta_i` | PC:397, weight at TP:157 |
| `r` | message 3 | TP:128 |
| `r` | `r^2`, stored as the last word | PC:240-241 |
| `r`, `r^2` | compact mask and commitment | PC:270-271 |
| `r`, `r^2` | binding evaluations | PC:285 |
| `r`, `r^2` | BEEP opening, weights `(eta, 1)` | PC:397, weights at TP:158 |

`reduce` never reads `r^2` (`blind[1]`). Only the commitment, the pins and the opening do.

The seeds and the blind are drawn and committed before the proof starts. `Trace.lean` draws them
inside the stage. Moving the draw is valid only after the pins and the commitment are handled:
the pins are affine in the whole committed vector, seeds and blind included. That argument belongs
to the compact layer (`Pins.lean`, `JointView.lean`) and is not in `Trace.lean`.

## The packed equation

`reduce` returns (TP:134-136, TP:151-158)

```
target' = sum_i delta_i^2 U_i + rho * sum_i delta_i^2 bit_i(target) + A^2 + eta * A
weights = [ P(packed_eq_j) for each witness word j,
            sumcheck_weights_k * sum_i dual_i delta_i^2 for each earlier mask k,
            delta_i^2 + eta * delta_i for each seed i,
            eta, 1 ]
```

Lean: `reduceTarget`, `reduceWeights`, `reduce_packed_capstone`, `reduceWeights_last`. The squares
`delta_i^2 s_i^2` from `U_i` and from `A^2` cancel. The public term `rho * sum_i delta_i^2 bit_i`
cancels the copy of `rho * bit_i(target)` inside `U_i`.

Difference from `simulator.typ` section 05: its batched expression is
`sum_i delta_i^2 U_i + A^2 + eta * A`, without the term `rho * batch.at(0, target)`. With the
tutorial's `Z_i` (which contains `rho * bit_i(target)`), the clear part left over in the Rust
equation is `sum_i delta_i^2 (Z_i + rho * bit_i(target))`. The last two weights `(eta, 1)` agree.

## UNKNOWN

- Whether the other consumers of `committed.binary_masks` stay below index `T`: the bridge and GKR
  (PC:368, through a cursor over the GKR layout) were not read line by line for this record. The
  binary gate claim reads `[gkr_words, affine_words)` (PC:319) and the opening sumcheck reads
  `[affine_words, T)` (RS:39). Both are below `T`.
- Which physical positions the compact mask gives the 130 words, and which of its pads touch them
  (`mask_layout().mask`, BP:210-213).
- Whether the `padded` witness that feeds the tensor slices (PC:387, RS:47) equals the committed
  words below `witness_words` and is zero above. `CommittedWitness::new` checks the zero tail of
  the witness it commits (PC:260-266). `Trace.lean` sums the slices over the witness words only.
- That honest inputs give `Tr(Z_i) = 0`. `Trace.lean` takes it as the incoming invariant. The
  argument uses the trace-dual basis (TP:38-63) and that `rho` has trace one (TP:86).
- `coord` in `Trace.lean` stands for the bits of a word and `basis` for `F::from_bits(1 << i)`.
  Nothing ties them to `F128`'s bit representation yet. `reduce_packed_capstone` does not need it.
