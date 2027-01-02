# Pivot record: bridge, fp64 bit sumcheck, column folds, quotients

Rust: `zakura-core/common/crates/hinoki` at `aebabca8`, read only.
Paths below are relative to `src/`. Lean side: `PQZcash/Hinoki/ZK/Xor.lean`
(XOR words) and `Round.lean` (additive fp64 round pads).

## Where the pads live

All bridge pads are bits of the committed witness message, in the tail
`[first_bit, end_word · 128)` of the padded witness.

- `bitz::Layout::pad` (`pcs/bitz/mod.rs:147-204`) requires the tail to be
  zero (`:151-156`). It then fills it with `beep::random_fields`
  (`:157-162`). That is a keyed BLAKE3 XOF from `random_seed`
  (`pcs/beep/mod.rs:444-470`), modeled as uniform bytes.
- The round slots are re-drawn until both `Fq2` coordinates are canonical
  (`:163-178`). That is rejection sampling, uniform on `Fq2`.
- The Pallas slots are overwritten with Pallas pads and triple products
  (`:179-198`, `masked_pallas.rs:81-95`). This is not a bridge pivot.
- Region offsets: folds at `first_bit + 128 i` (`:122-124`), columns at
  `column_start + 64 i`, rounds at `round_start` rounded up to 128
  (`:126-128`), Pallas (`:130-132`), quotients at `quotient_start + 64 k`
  for `k < 6` (`:134-140`).
- `BinaryMasks::sample` (`pcs/mod.rs:234-243`) draws only the words after
  `end_word`. These are the GKR, binary circuit and ring-switch masks. They
  are disjoint from every pad below (`pcs/mod.rs:260-269`).

The pad of each message is the low `w` bits of its own slot. The slots are
disjoint. **Layout obligation:** a uniform tail restricted to these
disjoint bit ranges is uniform on `Words w` and independent of the rest.
`Xor.lean` assumes this. It belongs to the `Layout` package.

## Messages

| Message | Count × width (code) | Wire | Pivot (fresh draw) | Map | Range rejection |
| --- | --- | --- | --- | --- | --- |
| Bridge column sums `S_k` | `COLUMNS = 2·13 − 1 = 25` (`bitz/mod.rs:29-31`) × `column_bits` | 8 bytes LE each (`fp64_bit_sumcheck.rs:307-321`) | Low `column_bits` bits of the 64-bit slot `column_start + 64 k`, passed as `column_pads` (`proof/prover.rs:91`) | `clear ^ (pad & mask)` (`fp64_bit_sumcheck.rs:176-178`) | Verifier `column ≥ 2^column_bits ⇒ reject` (`fp64_bit_sumcheck.rs:155-160`). Condition on message only: **public** |
| fp64 bit sumcheck rounds | `log_bits` rounds × 2 `Fq2` coefficients | 2 × 16 bytes + 8-byte work nonce (`fp64_bit_sumcheck.rs:302-305`) | `Padding::rounds[i]`, two `Fq2` from slots at `round_start + 256 i` (`bitz/mod.rs:163-178`, `prover.rs:92`) | additive: `coefficient + mask` (`bit_sumcheck.rs:270-273`) | `Fq2` decoding only. The nonce is the first valid one from 0 (`transcript/mod.rs:93-100`), a function of the public transcript |
| Masked column folds | `folds = active_columns · 2` (`bitz/mod.rs:91-93`, `pcs/mod.rs:27`) × `fold_bits = 64 + log_rows` (`:112-114`) | `⌈fold_bits / 8⌉` bytes (`:511`) | Low `fold_bits` bits of the 128-bit slot `first_bit + 128 i` (`:509-514`) | XOR (`:512-513`) | Verifier `masked > 2^fold_bits − 1 ⇒ reject` (`:515-517`): **public**. Prover-side width check in `Exchange::integer` (`pcs/mod.rs:521-523`) |
| Pallas bridge quotient | 1 × `QUOTIENT_BITS = 24` (`bitz/mod.rs:38`) | 3 bytes (`:40`) | Low 24 bits of the slot `quotient_start` (`:370`) | XOR (`masked_quotient`, `:256-266`) | Verifier `masked < 2^24` (`:265`), vacuous on 3 bytes: **public**. Prover-side width check (`pcs/mod.rs:521-523`) |
| Prime fingerprint quotients | `COUNT = 3` (`prime_fingerprints.rs:12`) × 24 | 3 bytes each | Slot `quotient_start + 64 (1 + i)` (`bitz/mod.rs:401`) | XOR (`:293`) | As above: **public** |
| fp64 coordinate quotients | `COORDINATES = 2` (`:34`) × 24 | 3 bytes each | Slot `quotient_start + 64 (4 + i)` (`:544`) | XOR (`:293`) | As above: **public** |

Order on the wire. In the circuit transcript: the 25 column sums, then 25
`Fq2` batching weights, then 22 rounds. In the reduction transcript: the 88
folds, then the Pallas quotient, then the three primes (`:375`), then three
fingerprint quotients, then two coordinate quotients, then the GKR root
point (`:587`).

## Later reads of each pivot

Each read is affine, or for GKR multiplicative, in the pad bits. Its
coefficients come from the public message bits: `+2^j` if the message bit is
0 and `−2^j` if it is 1 (`Xor.coeff`).

- **Column pads.** These are read in both fields.
  - Pallas side: `pallas_bridge` (`bitz/mod.rs:321-335`). The integer
    equation feeds the Pallas quotient (`:359-373`) and all three prime
    fingerprints (`:382-404`).
  - fp64 side: `fp64_equation` with `bridge_weights = −suffix · mix`
    (`:454-466`, `fp64_bit_sumcheck.rs:282`). This feeds the two coordinate
    congruences.
  - The same bits, `column_start + 64 k + j` for `j < column_bits`, appear
    in both. This is `Xor.cast_toNat_xor` instantiated at two rings.
- **Fold pads.** GKR column-fold product leaves `Factor::power(start + j, ±)`
  (`:519-533`), and `fp64_equation` (`:438-448`). The fold pads then enter
  the opening through `padding` (`:661-715`).
- **Round pads.** `fp64_equation` reads both 64-bit coordinates as
  integers (`:449-453`). This is valid because they are canonical, which
  `:167-172` ensures.
- **Pallas quotient pad.** Its 24 bits enter each prime congruence
  (`:386-394`).
- **Each congruence quotient pad.** Its 24 bits enter that congruence's
  product leaves (`:304-312`).

## Bounds (incoming invariant `Fits`)

- Column sums: `column_bits = ⌊log2(limbs · (2^20 − 1)^2)⌋ + 1 ≤ 63`
  (`fp64_bit_sumcheck.rs:111-116`). Each column receives at most one
  product of two 20-bit digits per limb (`:138-148`). So
  `clear ≤ limbs · (2^20 − 1)^2 < 2^column_bits`. This holds in the code,
  not as a hypothesis.
- Folds: there are `2^log_rows` row weights, each `Fq2` coordinate is below
  `q < 2^64`, and each witness bit contributes 0 or 1. So
  `fold < 2^(64 + log_rows)` (`integer_folds.rs:21-38` and the prefix
  version). The bound is strict.
- Quotients: each coefficient is below its modulus, and the number of terms
  `n` is at most `max_leaves`, which is below `2^24` (`bitz/mod.rs:78-87`).
  So the quotient is at most `n − 1 < 2^24`. This covers the Pallas bridge
  quotient (`Sum::quotient`, `prime_fingerprints.rs:206`), the
  fingerprints and the coordinate congruences. **It assumes the honest
  congruence holds.**

## Pinned geometry, checked against the plan

Recovery honest fixture `origin/fv-fixtures` `54182a0`, key
`9abdc15c…cd79`.

| Plan | Code and fixture | Verdict |
| --- | --- | --- |
| 25 column masks | `COLUMNS = 25`, `.absorbs 8 25` | ✓ |
| at most 63 bits | `≤ 63` enforced. Actual `column_bits` **inferred 58**: the 25 masked sums in the honest proof have bit lengths 51–58, max 58. A width of 59 or more would give a max below 58 with probability `2^-25`. Not computed from the key's limb count, which is UNKNOWN here | ✓, value inferred |
| 22 fp64 rounds | `logBits := 22`, 22 × `.absorbs 16 2` | ✓ |
| 44 columns, two 80-bit folds each | `logRows := 16` ⇒ `fold_bits = 80`, `.absorbs 10 88` ⇒ 88 folds ⇒ 44 columns | ✓ from the fixture. `arithmetic_bits` itself not read |
| six 24-bit quotients | `.absorb 3` and `.absorbs 3 5` | ✓ |

## Flags

- **No message without a fresh draw.** Each XOR message has its own slot.
  **No pad is the pivot of two messages.** The pads re-read by the
  congruences and GKR are reads, not second pivots. They are the joint-view
  concern, through GKR and the opening.
- **Width mismatches. None is an anomaly, all are recorded.**
  - Column sums go out as 8 bytes, but only `column_bits` (about 58) bits
    are masked. The upper bits are always zero, which is public.
  - Each quotient pad is 24 bits of a 64-bit slot. Each fold pad is 80 bits
    of a 128-bit slot. One 64-bit gap after the columns, before
    `round_start`. The unused high bits are committed random bits that no
    bridge check reads.
  - Model each message at its pad width (`Xor.Words`), not its slot width.
- **Secret-dependent prover failures.** None can fire for an honest valid
  witness, but none is proved here:
  - `Exchange::integer` width check (`pcs/mod.rs:521-523`). Excluded by the
    bounds above.
  - `congruence` returns `None` if `sum % modulus ≠ target`
    (`bitz/mod.rs:286-288`). `Sum::quotient` returns `None`
    (`prime_fingerprints.rs:206-223`). Both are completeness of the honest
    integer equations.
  - `chunks.prove(…).ok()?` (`fp64_bit_sumcheck.rs:187-190`). Its failure
    conditions are UNKNOWN, not read.

  A Hinoki instance of `Xor.xor_stage_hvzk_capstone` needs `Fits` and these
  completeness facts as part of the incoming invariant.
- **Every verifier range rejection** above reads only the message. Each
  goes into the public kernel `chal` of `Xor.stage`.
- **Not in scope here.** The compact BEEP mask later adds scaled pads to
  the words holding these bits (`pcs/beep/compact_mask.rs`). That belongs
  to the opening and joint-view layer.
