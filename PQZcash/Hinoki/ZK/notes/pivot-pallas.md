# Pivot record: masked Pallas reduction

Source: zakura-core/common at `aebabca86393697f22f0ab8c85cef682828bb7cf`, crate `crates/hinoki/src`.
Abbreviations: MP = `proof/reductions/masked_pallas.rs`, GS = `proof/reductions/pallas_gate_sumcheck/mod.rs`,
LS = `proof/reductions/pallas_gate_sumcheck/lookup_selection.rs`, BZ = `pcs/bitz/mod.rs`.
Lean: `PQZcash/Hinoki/ZK/Triple.lean` (product operands and sacrifice), `Round.lean` (masked round).

## Where the pads come from

- All Pallas pads form one vector `pads[0..Layout::words()]` (MP:72-79).
- BZ:179-190 samples it. `beep::random_fields(words*4)` gives F128 values from a BLAKE3 XOF keyed by a
  32-byte `SysRng` seed (`pcs/beep/mod.rs:444-471`). Each group of four values gives 64 bytes, and
  `Fp::from_uniform_bytes` reduces them mod p. So each pad is only *statistically* uniform. That error
  is the `εsample` term of the working plan, and the Lean lemmas assume exact uniform pads.
- `Layout::prepare` (BZ:191, MP:81-95) then overwrites each triple's third word with `a * b`. The
  products `c` and `c'` are derived words, and their sampled values are discarded.
- BZ:192-198 stores the pads in the committed witness at `pallas_start()`. The only reader after
  that is the opening, `pallas_bridge` (BZ:316-349), with the weights from `Exchange::finish`
  (MP:377-384).
- Layout:
  - message pads `0..messages`, with `messages = 1 + degree*rounds + terminals` (MP:31-38);
  - product triples from `product_start(i) = messages + stride*i`, where the stride is 6 (two
    triples) if `products < 4` and 3 if `products >= 4` (MP:40-56);
  - if `products >= 4`, also `2*arity(products)` batched round pads and then one 6-word terminal
    sacrifice region (MP:72-79, 324, 356).

## Messages

"Map" says how the message is a bijective image of its fresh draw for the fixed private state.
"Lean" names the lemma that covers that row.

| Message | Fresh draw | Map | Sent at | Later reads of the draw | Lean |
|---|---|---|---|---|---|
| Linear message | pad 0 | `clear + pad` | MP:394-401, through `private`/`mask_at` (MP:199-212) | in `initial` (MP:402-403) and `claim` (MP:407); folded in `finish` (MP:371-384) | translation (`bind_uniform_add_left_hidden`) |
| Gate round `t`, coefficient `i < degree` | pad `1 + t*degree + i` | `clear + pad` | GS:201-203 | running `claim` (GS:205-211), then `constrain` (GS:235); `finish` | `Round.stage` covers `degree = 2` only. See open item 1. |
| Gate terminal factor (lookup selections included) | the next message pad, in the order of GS:222-228 | `clear + pad` | GS:223, GS:227 | `terminal` (GS:221-235), operand of `mul` (GS:229), `project_factors` (MP:408-410, GS:239-292) | translation |
| Product operand `X`, `Y` (each `mul`, GS:229) | triple factors `a`, `b` at `start`, `start+1` | `l + a`, `r + b`, where `l, r` = `evaluate` of the operand Affines on the pads, so they may read earlier pads | MP:255-256 | operand checks (MP:257-262); product Affine `XY - Y a - X b + c` (MP:264-267); `d`, `e` (MP:278-279); in the batched branch also the tables (MP:315-323) and the terminal operands (MP:339-355) | `Triple.stage` (`products < 4`), `Triple.operandsStage` (`products >= 4`) |
| Sacrifice challenge `τ` | none (verifier) | `τ = 0` is rejected (MP:274-277) | MP:274 | coefficients of checks (MP:280-293) | public abort in `Triple.reply` |
| Sacrifice `d` | alternate factor `a'` at `start+3` | `a - τ a'`, bijective in `a'` for `τ ≠ 0` | MP:278 | check `d - a + τ a'` (MP:281-284); sacrifice check (MP:289-292) | `Triple.diffEquiv`, `real_eq_bind_recover` |
| Sacrifice `e` | alternate factor `b'` at `start+4` | `b - b'` | MP:279 | check `e - b + b'` (MP:285-288); sacrifice check | same |
| Batched round `t`, constant and quadratic (`products >= 4`) | pads `batch_start + 2t`, `+2t+1` | `clear + pad`. The clear value is `dot_round` of the tables `a_i`, `w_i b_i`, which are pads. | MP:328-330 | batched `claim` (MP:332-334), final check (MP:359-360) | `Round.stage`, degree 2, with update weights `1 - 2at` and `at(at - 1)`, the same as `Round.update` |
| Terminal product `X*`, `Y*` (`products >= 4`) | terminal triple `a*`, `b*` at `batch_start + 2*rounds` | `left + a*`, `right + b*`, with `left = Σ eq_i a_i` and `right = Σ eq_i w_i b_i` | MP:357 | as for the product operands | `Triple.stage` with `l, r` = these sums |
| Terminal sacrifice `d*`, `e*` | `a*'`, `b*'` | as for `d`, `e` | MP:358 | as for `d`, `e` | `Triple.stage` |
| Work nonces (`u64`) | none | deterministic: the least nonce with 10 bits of work over a transcript-derived seed (`sumcheck.rs:45-63`) | GS:204, MP:406, MP:371 | absorbed | public function of the prefix; no draw needed |

## Checks recorded against the Rust

An `Affine` is `announced + Σ coeff * pad[idx]`, and each recorded check must vanish at the opening.
`Affine::masked(x, i)` is `x - pad[i]` (MP:112-117).

- Operand: `X - a - l` (MP:257-262), which is `Triple.operandCheck`.
- Product: `XY - Y a - X b + c` stands for `l * r` (MP:264-267), which is `Triple.productClaim`.
- Differences: `d - a + τ a'` and `e - b + b'` (MP:281-288), which are `Triple.dCheck` and
  `Triple.eCheck`.
- Sacrifice: `d e - c + τ c' + τ e a' + d b'` (MP:289-292), which is `Triple.sacrificeCheck`.
  `Triple.sacrificeCheck_eq` shows that it equals `(a b - c) - τ (a' b' - c')`. That matches the
  comment `e = tau * e_alt` at MP:272.
- The tutorial (`simulator.typ` §04) gives the same identities with the same signs. No discrepancy.

## Flags

- **No field message lacks a fresh pad.** `private` uses a monotone counter, and `finish` requires
  the counts to match (MP:200-205, 365). Batched round pads have fixed distinct offsets. A gate
  coefficient whose clear value is zero still gets its own pad.
- Each pad has two intended reads:
  - a translation inside one message;
  - the factors `a`, `b`, which are read again by `d`, `e` and, in the batched branch, by the
    tables and the terminal operands.
  The second read is always of frozen private state before the next fresh draw is used, which is
  what `Triple.stage` and `Round.stage` allow.
- `τ = 0` makes `Exchange::sacrifice` return `None`, so the whole `prove`/`verify` returns `None`.
  The Lean model makes this a public abort in both worlds. Whether the prover retries with fresh
  pads (the "cheap prover-side retries" policy) is **UNKNOWN** from this module. A retry has to
  re-sample the pads, or else the aborted prefix becomes correlated with the retried proof.
- Lookups have no separate message stream. Each selection is a degree-3 group inside the gate
  sumcheck: 3 terminal factors, 2 `mul` calls (GS:134-140, 294-299). LS has no `exchange` calls.

## Open items

1. Gate rounds send `degree` coefficients. The claim update uses weight `1 - 2at` for the constant
   and `at^k - at` for the coefficient of degree `k ≥ 2` (GS:205-211). `Round.lean` covers only
   `degree = 2`. HVZK for degree `d` is the same translation of a `d`-vector, but it needs a
   generalized `Round` (coefficients in `Fin d → K`). The correction identity changes with it.
2. Exact uniform pads are an idealization of the 64-byte reduction (the `εsample` term).
3. The gate and batched challenges are Fiat–Shamir outputs. Here they are an arbitrary kernel, so
   the ROM programming step is separate.
