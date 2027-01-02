# Coverage of the compact BEEP mask — a pen-and-paper analysis

Working note for package 4 of the project's working plan.
Source read: `zakura-core/common` at `aebabca8`, `crates/hinoki/src/pcs/beep/{mod,compact_mask}.rs`,
`pcs/commitment.rs`, `binary_field.rs`, `docs/{protocol,piop}.md`.
Numerical companions, not in this PR: the Gate 0 harness (real profile, Rust) and a
miniature (exhaustive, tiny). My own toy scripts are scratch files, not in this PR
(`gf16.py`, `toy.py`, `e1.py`–`e5.py`,
`peel.py`, `s2.py`, `s3.py`, `s3peel.py`, `links.py`, `cantor.py`); they
re-implement the field disclosures of `prove_or_verify` over GF(2^16) at a reduced
geometry and are throwaway.

Every statement carries one of three marks.

- **PROVED** — a complete argument is given here (or it is a direct reading of the code).
- **CHECKED** — verified numerically; the note says how. Not a proof.
- **CONJECTURE** — believed, with the reason, but neither proved nor refutable by the experiments.

## 0. Summary

1. The 1,136 disclosures are all *tensor* functionals of the physical message, except
   the 14 sumcheck coefficients. Only those 14 rows of `A` depend on the witness masking
   (through `extend_weights`). Section 1.
2. The forced relations are exactly: 5 identities (last-fold DEEP values against the
   final message), `first_block/128 − 16` final words that vanish on `W`, and the
   claim relation `y₀`. So `Covers ⟺ rank(A P) = 1,126` for 30,100 data words
   (`1,127` for 30,231). Gate 0 finds exactly this on every honest sample. Section 2.
3. For the **seeded witness masking** nothing beyond counting is provable with the tools at
   hand. No pad vector is invisible to the first three fold depths, so the pairing
   between view and pads has no triangular block. Coverage for every public state is
   **false** (seven Boolean fold challenges and a column at the zero point, probability
   below `2^-889`; also classes with generic challenges, about `2^-600`). Outside
   explicit classes it is a conjecture, and Schwartz–Zippel misses `2^-128`.
   The Hall-type shortage of the miniature is a *rank* shortage at the real
   profile; the depth count reproduces Gate 0's `395 − 120k`. Section 3.
4. A **structured, seedless placement S** (1,776 pads in the same 2,048 slots) has
   an exact coverage theorem: a public predicate `good_S` on the coins implies
   `Covers` (Theorem S, from a one-step peeling lemma, a Vandermonde lemma and a
   lemma that forces the level-0 sumcheck coefficients onto the claim). Zero-point
   columns, challenges equal to 1, short data and rank shortages are excluded by
   construction; `x_k = 0` and vanishing batching scalars are public aborts. No
   event is charged to the privacy error. Section 4.3.
5. The residual rank conditions in `good_S` exist because the code keeps one novel
   basis at every fold level and that basis is not quotient-compatible. A Cantor
   basis removes them (Lemma Q). Sections 3.5 and 4.3.
6. Recommendation: placement S with `good_S` as the `good` of theorem C; estimated
   check cost 2–9 ms against 1,350 ms for the full check on the seeded layout.
   Not yet confirmed at the real profile. Section 5.

## 1. The exact disclosure map

### 1.1 Geometry and conventions (PROVED by reading the code)

Profile `Policy::new(15, [6, 8], 18, 3, 30_100, Some([14, 10]))`.

| Object | Value |
| --- | --- |
| Physical words | `N = 2^15`, index `n` |
| Level 0 code | 16 lanes, lane polynomials with `2^11` coefficients, `2^17` positions, 37 queries |
| Level 1 code | message `M' ∈ B^(2^11)`, 8 lanes, `2^8` coefficients per lane, `2^16` positions, 28 queries |
| Final message | `M'' ∈ B^(2^8)` |
| Fold rounds | `k = 1..4` at level 0 and `k = 5..7` at level 1, challenges `x_1..x_7` |
| DEEP points per round | `n_k = 6, 6, 5, 5, 5, 5, 5` |
| Binding points | 2 before the opening (`z_1, z_2`), 2 at the switch (`z'_1, z'_2`) |

Write `n = j + 16 j' + 128 B` with `j ∈ [16]` (level-0 lane, bits 0–3), `j' ∈ [8]`
(level-1 lane, bits 4–6) and `B ∈ [256]` (final index, bits 7–14). The *final lane* (the writeup's
*mixer lane*) is `λ = n mod 128 = j + 16 j'` and the *block* is `B`.

**Interleaving** (`Code::evaluate_rows`). Word `i·lanes + j` is coefficient `i` of lane
`j`. At level 0, `i = j' + 8B`. At level 1 the message is `M'` and `M'[j' + 8B]` is
coefficient `B` of lane `j'`.

**Novel basis** (`NovelBasis`). `β_b = X^b` in the polynomial basis of
`B = GF(2)[X]/(X^128 + X^7 + X^2 + X + 1)`, so `β_b = F::from_bits(1 << b)`. Let
`V_b = span(β_0..β_{b−1})`, `S_b(y) = ∏_{v ∈ V_b}(y − v)` and `Ŝ_b = S_b / S_b(β_b)`.
The code computes `normalizers[b] = S_b(β_b)` by `S_{b+1}(y) = S_b(y)(S_b(y) + S_b(β_b))`,
and `at(log, y)[i] = X_i(y) = ∏_{b ∈ bits(i)} Ŝ_b(y)` for `i < 2^log`. The same object
`NovelBasis::new(15)` is used at every level and fold.

- **Lemma N (PROVED).** `deg X_i = i`, so for every `m` the polynomials
  `X_0, …, X_{m−1}` are a basis of the polynomials of degree below `m`. Consequently,
  for any `q ≤ m` distinct points `y_1..y_q ∈ B` the `q × m` matrix `[X_i(y_a)]` has
  rank `q`. *Proof.* `S_b` is monic of degree `2^b`; the degree of a product is the sum
  over the set bits. The matrix is a Vandermonde matrix times an invertible triangular
  change of basis. ∎ This confirms the plan's remark about the first `2^7` basis
  polynomials and extends it to any initial segment.
- **Lemma Z (PROVED).** For `r ∈ V_c`, `X_i(r) = 0` for every `i ≥ 2^c`. For
  `r ∈ V_c ∖ V_{c−1}`, `X_i(r) ≠ 0` for every `i < 2^c`. In particular the column at the
  zero point sees only coefficient 0 of each lane. *Proof.* `Ŝ_b(r) = 0` iff `r ∈ V_b`. ∎
- **Lemma T (PROVED).** `at(log, y) = ⊗_{b < log} (1, Ŝ_b(y))` as a tensor over the
  index bits (bit 0 first). `equality_table(x_1..x_m) = ⊗_b (1 + x_b, x_b)`.
  `interleaved_evaluation_weights(log, L, z) = ⊗_{b<L} (1, z^(2^b)) ⊗ at(log − L, z^(2^L))`.

**Folding** (`bind_low`, `interpolate(lo, hi, x) = lo + x(hi + lo)`). Round `k`
contracts the lowest remaining index bit with `f_k := (1 + x_k, x_k)`:
`M^(k)[i] = (1 + x_k) M^(k−1)[2i] + x_k M^(k−1)[2i+1]`, `M^(0) = M`, `M' = M^(4)`,
`M'' = M^(7)`. Hence

```text
M'[j' + 8B] = Σ_j  eq(x_1..x_4; j)   M[j + 16j' + 128B]
M''[B]      = Σ_λ  eq(x_1..x_7; λ)   M[λ + 128B]            (Σ_λ eq(x; λ) = 1 for every x)
```

**Mask** (`Layout::visit`, `mask`, `extend_weights`). `start = N − active`,
`first_block = start − start mod 128`. For `n ≥ first_block`,
`M[n] = D[n − start] (or 0 below start) + s_n · p[π(n)]`; `M[k] = p_k` for `k < 2048`;
`M = 0` on `[2048, first_block)`. So `P` has columns `v_k = e_k + Σ_{π(n)=k} s_n e_n`
and `ℓ'[k] = Σ_{π(n)=k, n ≥ start} s_n ℓ[n − start]`, `ℓ' = ℓ` on data, 0 elsewhere.
`ℓ' P = 0` and `ℓ' E = ℓ`. For 30,100 words `first_block = 2,560` (block 20, 236 masked
blocks); for 30,231 it is `2,432` (block 19, 237 masked blocks). Per final lane the
pads are distinct and `π(n) mod 128 ≠ n mod 128`. **Two lanes of one block may share
a pad**; Gate 0 counts about 3.8 such repeats per block. Each pad is used
`236·128/2048 ≈ 14.75` times on average (Gate 0: min 3, max 28, none unused).

### 1.2 The disclosures, in transcript order

`M^(k)_e`, `M^(k)_o` are the even and odd halves of `M^(k)`. A functional written
`g_0 ⊗ g_1 ⊗ …` acts on index bits 0, 1, …; `e_0 = (1, 0)`, `e_1 = (0, 1)`.
`f_b = (1 + x_{b+1}, x_{b+1})`. `ev^s(y)` denotes `⊗_{b ≥ s} (1, Ŝ_{b−s}(y))` on bits
`s, s+1, …, 14`: the novel-basis evaluation of the vector indexed by bits `≥ s`. I
call `s` the **type** of the functional.

| # | Name | Count | Functional of `M` (PROVED by reading `prove_or_verify`) |
| --- | --- | ---: | --- |
| 1 | pins `h_i`, `i = 1,2` | 2 | `(1,z_i)⊗(1,z_i²)⊗(1,z_i⁴)⊗(1,z_i⁸) ⊗ ev⁴(z_i^16)` = `Σ_j z_i^j F_j(z_i^16)`, `F_j` the level-0 lane polynomials |
| 2 | DEEP, round 1, point `ζ`, parity `ε` | 12 | `e_ε ⊗ (1,ζ)⊗(1,ζ²)⊗(1,ζ⁴) ⊗ ev⁴(ζ^8)` (interleaved with 8 lanes) |
| 3 | `c_{1,0}`, `c_{1,2}` | 2 | `⟨M_e, w_e⟩` and `⟨M_e + M_o, w_e + w_o⟩` with `w = w^(0)` |
| 4 | DEEP, round `k = 2,3,4` | 12, 10, 10 | `f_0 ⊗ … ⊗ f_{k−2} ⊗ e_ε ⊗ ev^k(ζ)`: plain `basis.at(15 − k, ζ)` on a half of `M^(k−1)` |
| 5 | `c_{k,0}`, `c_{k,2}`, `k = 2,3,4` | 6 | as row 3 with `M^(k−1)`, `w^(k−1)` |
| 6 | switch pins | 2 | `f_0⊗f_1⊗f_2⊗f_3 ⊗ ev⁴(z'_i)` = `M'` evaluated as one polynomial of degree `< 2^11` |
| 7 | level-0 columns, position `r_a`, lane `j` | 592 | `e_j ⊗ ev⁴(r_a)` = `F_j(r_a)`, `r_a` the field element with bits `r_a < 2^17` |
| 8 | DEEP, round `k = 5,6,7` | 30 | `f_0 ⊗ … ⊗ f_{k−2} ⊗ e_ε ⊗ ev^k(ζ)` |
| 9 | `c_{k,0}`, `c_{k,2}`, `k = 5,6,7` | 6 | as row 3 |
| 10 | final message | 256 | `f_0 ⊗ … ⊗ f_6 ⊗ e_B` |
| 11 | level-1 columns, position `r'_a`, lane `j'` | 196 | `f_0⊗…⊗f_3 ⊗ e_{j'} ⊗ ev⁷(r'_a)`; one lane per column is not sent |

Total `2 + 14 + 14 + 12 + 12 + 2 + 592 + 36 + 256 + 196 = 1,136 = view_count()`. The
lane that `final_rows` omits is the first `j'` with `eq(x_5..x_7; j') ≠ 0`; the verifier
recomputes it from `Σ_{j'} eq(x_5..x_7; j') ρ'_a[j'] = M''(r'_a) := Σ_B M''[B] X_B(r'_a)`.
Gate 0 counts the reconstructed lane as a row (1,164 rows and 28 more identities).

**Weights and claim** (rows 3, 5, 9). With `I(z)` the pin weight vector of row 1,

```text
w^(0)   = γ_0 ℓ' + γ_1 I(z_1) + γ_2 I(z_2)                 claim = γ_0 t + γ_1 h_1 + γ_2 h_2
round k: claim ← c_{k,0} + x_k (claim + (1 + x_k) c_{k,2})          (= h_k(x_k), h_k(0) + h_k(1) = claim)
         w ← γ^k_0 · fold_{x_k}(w) + Σ_m γ^k_m b_{k,m}              b_{k,m} = DEEP weight on M^(k)
         claim ← γ^k_0 · claim + Σ_m γ^k_m ((1 + x_k) d_{k,m,0} + x_k d_{k,m,1})
switch:  claim ← γ'_0 claim + Σ_i γ'_i (switch pin i) + Σ_a γ'_a Σ_j eq(x_1..x_4; j) ρ_a[j]
         w ← γ'_0 w + Σ_i γ'_i at(11, z'_i) + Σ_a γ'_a at(11, r_a)
end:     ⟨w, M''⟩ = claim
```

So at every depth `w^(t) = Γ_t · fold^t(ℓ') + E^(t)` where `Γ_t` is a product of the
`γ_0`'s and `E^(t)` is a combination of *evaluation weight vectors* (pins, all DEEP
points so far, after the switch also `at(11, z'_i)` and `at(11, r_a)`), each folded
down to depth `t`.

**Where the witness masking enters `A` (PROVED).** Rows 1, 2, 4, 6, 7, 8, 10, 11 (1,122 rows)
depend on the verifier coins only. The 14 rows `c_{k,0}, c_{k,2}` depend on `(π, s)`
through `fold^(k−1)(ℓ')` and on nothing else of the masking:

```text
c_{k,0} = Γ_{k−1} ⟨M^(k−1)_e, ℓ^(k−1)_e⟩ + ⟨M^(k−1)_e, E^(k−1)_e⟩ ,   ℓ^(t) := fold^t(ℓ')
c_{k,2} = Γ_{k−1} ⟨M_e + M_o, ℓ_e + ℓ_o⟩ + ⟨M_e + M_o, E_e + E_o⟩ .
```

Each scale `s_n` therefore occurs in column `π(n)` of `P` and, multiplied by `ℓ[n]`
and by a product of fold factors, in the entries of these 14 rows at the anchor
`π(n)`. A minor of `A(s) P(s)` that uses one of the 14 rows is not multi-affine in
the scales without further argument (in a product `c_{k,0}(v_k)` the scale `s_n`
appears once through `v_k` and once through `ℓ'[k]`).

### 1.3 Depth of a functional

Say a functional *factors through depth `t`* if it is `ψ ∘ fold^t` (`fold^t` uses
`x_1..x_t`). A tensor functional `g_0 ⊗ g_1 ⊗ …` factors through depth `t` iff
`g_b ∥ f_b` for all `b < t`. Each generator has a depth at which it stops factoring
("dies"), and an *upper functional* on the bits above that depth.

| Depth `t` | Alive generators (die at depth `t`) | Dimension they add |
| --- | --- | ---: |
| 0 | column pairs on bit 0 (`37·8`), pins (2), DEEP₁ pairs (6), `c_{1,·}` | 304 + 2 |
| 1 | column pairs (`37·4`), folded DEEP₁ (6), DEEP₂ pairs (6), `c_{2,·}` | 160 + 2 |
| 2 | column pairs (`37·2`), folded DEEP₂ (6), DEEP₃ pairs (5), `c_{3,·}` | 85 + 2 |
| 3 | column pairs (37), folded DEEP₃ (5), DEEP₄ pairs (5), `c_{4,·}` | 47 + 2 |
| 4 | `M'(r_a)` (37), folded DEEP₄ (5), switch pins (2), level-1 column pairs (`28·4`), DEEP₅ pairs (5), `c_{5,·}` | 161 + 2 |
| 5 | level-1 column pairs (`28·2`), folded DEEP₅ (5), DEEP₆ pairs (5), `c_{6,·}` | 66 + 2 |
| 6 | level-1 column pairs (28), folded DEEP₆ (5), DEEP₇ pairs (5), `c_{7,·}` | 38 + 2 |
| 7 | final words | 256 |

A "pair" `(e_0 ⊗ ψ, e_1 ⊗ ψ)` contributes two dimensions at its depth, one of which
(`f_t ⊗ ψ`) continues to the next depth and is counted where it dies. The total is
`1,117 + 14 = 1,131 = 1,136 − 5` (PROVED as a count; CHECKED: Gate 0 reports
`rank A = 1,164 − 33 = 1,131`).

**Types (PROVED).** At level 0 the columns, the pins, DEEP₁ and DEEP₄ are lane
evaluations of type 4. DEEP₂ and DEEP₃ have types 2 and 3. At level 1 the columns and
DEEP₇ have type 7, DEEP₅ and DEEP₆ have types 5 and 6, and `M'(r_a)`, the switch
pins and folded DEEP₄ have type 4. A type-`s` functional restricted to the
coefficient bits `≥ s'` (`s' > s`) is `u ↦ Σ_i u_i X_{2^(s'−s) i}(y)`. It equals a
type-`s'` evaluation at some point only if `Ŝ_{s'−s}(β_{c+s'−s}) = β_c` for all `c`,
which holds for a Cantor (tower) basis and fails for `β_c = X^c`. Two different
types give two different moment curves in the same coefficient space, and Lemma N
does not apply across them. This is the main obstacle to an exact proof (Section 4.2).

## 2. Forced relations

All PROVED by the completeness of the honest prover for arbitrary `M ∈ B^N`, and
CHECKED by Gate 0 (`expected_in_kernel`, `relations_hold` on every sample).

1. **Lane reconstruction** (28, already removed from the 1,136):
   `Σ_{j'} eq(x_5..x_7; j') ρ'_a[j'] = M''(r'_a)`.
2. **Last-fold DEEP** (5 identities on `B^N`): `(1 + x_7) d_{7,m,0} + x_7 d_{7,m,1} = Σ_B M''[B] X_B(ζ_{7,m})`.
3. **Final words that vanish on `W`** (`first_block/128 − 16`: 4 for 30,100 words, 3
   for 30,231): blocks `16 ≤ B < first_block/128` hold zeros.
4. **The claim** `y₀`. Unrolling the claim recursion, the final check reads
   `⟨w, M''⟩ = Γ · t + (a fixed combination of rows 1–9)` with
   `Γ = γ_0 · γ'_0 · ∏_k γ^k_0 · ∏_k x_k`. If `Γ ≠ 0` this gives `y₀` with
   `y₀ A = ℓ'` on all of `B^N`, hence `y₀ A E = ℓ`, `y₀ A P = 0`. If some `x_k = 0` or
   some `γ_0 = 0` the same equation is one more identity and `t` is not determined
   by the opening (Gate 0: `claim = 0` in the kinds `x-level1-zero`, `gamma0-zero`).
   The code rejects only `x_1 = 0`. The rank form of `Covers` needs `Γ ≠ 0`.

No other relation is forced: 37 columns of lane polynomials with `2^11` coefficients, 28
columns with `2^8`, and distinct generic evaluation points are independent on `B^N`.

**Expected ranks (Γ ≠ 0, generic coins).**

| | 30,100 words | 30,231 words |
| --- | ---: | ---: |
| `rank A` on `B^N` | 1,131 | 1,131 |
| `rank A` on `W = range[E P]` | 1,127 | 1,128 |
| `Covers ⟺ rank(A P) =` | 1,126 | 1,127 |
| left kernel of `A P` | 10 = 5 + 4 + 1 | 9 = 5 + 3 + 1 |

CHECKED: the Gate 0 record `honest-small-30100-random.jsonl` (not in this PR), 1,994 honest
configurations, all with `rank_a_on_w = 1127`, `rank_ap = 1126`, `identities = 33`
(28 + 5), `zero_on_w = 4`, `claim = 1`, `leak = 0`. My toy (`e1.py`, 118 disclosures,
2 DEEP points per fold) gives `rank A = 116 = 118 − 2` and `rank(AP) = 115` on 72
honest samples.

**Special coins change the identity count, not coverage.** Coincidences among
evaluation points (`z_1 = z_2`, a DEEP point equal to the square of a binding point,
a switch pin equal to a queried position, two equal DEEP points, a DEEP point at 0)
create further relations that hold on all of `B^N`. They lower `rank A` and
`rank(AP)` together. CHECKED on the toy (`e4.py`: 23 forced kinds × 4 samples for
each layout) and by Gate 0's toy sweep (`toy-special-F1.summary.txt`): no leak in
any of these kinds.

**Other profile (CHECKED, Gate 0 `RESULTS.md`).** `recovery`
(`Policy::new(16, [6, 7], 18, 4, 33_427, None)`, 39 and 34 queries): 1,530 rows with
the reconstructed lanes, `rank(A|W) = 1,374`, `rank(AP) = 1,373`, kernel
`157 = 34 + 5 + 117 + 1`. The same four kinds of relation and no other.

## 3. Structural analysis of the seeded witness masking

### 3.1 The criterion used throughout

`R` is the row space of `A` in `(B^N)*`. A functional `φ` is *pad-free* if `φ P = 0`.

- **Dual form (PROVED; Lean `covers_iff_dual`).** `Covers ℓ E P A` iff every pad-free
  `φ ∈ R` has `φ ∘ E ∈ span ℓ`. Since `ℓ'` is pad-free and `ℓ' E = ℓ`, it suffices to
  show: every pad-free `φ ∈ R` is `c ℓ' + φ₀` with `φ₀ = 0` on `W`. This form does not
  need `ℓ' ∈ R` and so does not need the claim relation.
- **Prefix coverage (PROVED; Lean `Covers.of_ker_le`, `Covers.fst`).** If `A = G ∘ A⁺`
  then `Covers` for `A⁺` gives `Covers` for `A`. In particular every sub-view of a
  covered view is covered.
- **Depth filtration (PROVED).** A functional that factors through `fold^(t+1)`
  vanishes on every pad vector in `ker fold^(t+1)`. Let
  `Y_t = range P ∩ ker fold^(t+1)` for `t ≤ 6` and `Y_7 = range P`. The pairing of `R`
  with `range P` is block triangular for the two filtrations "dies at depth `t`" and
  `Y_0 ⊆ Y_1 ⊆ … ⊆ Y_7`. The diagonal block at depth `t` pairs the generators that
  die at depth `t` (table of Section 1.3) with `Y_t / Y_(t−1)`.
- **Counting condition (PROVED, necessary).** Coverage needs `pads ≥ rank(A|W) − 1`.
  CHECKED sharp by Gate 0: in 171,230 honest draws on seven reduced families a
  configuration leaks exactly when `pads < rank(A|W) − 1`.

### 3.2 Where the seeded pads can absorb anything

Under the seeded witness masking every pad sits in one home word and, with a random scale, in
about 14.75 data words of unrelated blocks and lanes. A pad vector lies in
`ker fold^(t+1)` only if it is killed on the home region **and** on every data block,
which is `236 · 2^(6−t) + 2^(10−t)` linear conditions on 2,048 pads.

| Depth `t` | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| conditions | 16,128 | 8,064 | 4,032 | 2,016 | 1,008 | 504 | 252 |
| expected `dim Y_t` | 0 | 0 | 0 | 32 | 1,040 | 1,544 | 1,796 |
| generators that die here | 306 | 162 | 87 | 49 | 163 | 68 | 40 |

CHECKED on my toy (`peel.py`): the seeded toy has `dim Y_t = 0, 0, 64, 128, 160, 192`,
which is the same count (`26·2^(4−t) + 192/2^(t+1)` conditions on 192 pads).
CONJECTURE for the real profile (generic rank of the condition matrix; not run).

So `Y_0 = Y_1 = Y_2 = 0`: the 555 dimensions of the view that die at depths 0–2 (all
level-0 columns but 37, the pins, three rounds of DEEP values and coefficients) are not
absorbed by any pad vector that is invisible to the rest of the view. They are
absorbed only jointly with everything else, by generic position of the scales. The
pairing has no usable diagonal block. This is the precise sense in which the seeded
witness masking has no triangular structure, and it is why the elimination in Gate 0 found "no
block or band structure in `A·P`".

**Correction to a remark in the plan (PROVED).** "The 37 first-level rows alone are
covered because the first 128 basis polynomials at 37 distinct points are
independent" is correct only for the home words. A level-0 column evaluates
`ρ_a[j](v_k) = [k ≡ j mod 16] X_(k>>4)(r_a) + Σ_(π(n)=k, n≡j) s_n X_(n>>4)(r_a)`.
The second sum is not small: lane exclusion is modulo 128, not modulo 16, so a pad
re-enters its own level-0 lane. What is true: at `s = 0` the matrix is the
Vandermonde block, so its `592 × 592` minor is a nonzero polynomial of degree at
most 592 in the scales, and the rows are independent on `range P` for all but a
fraction `592/(2^128 − 1)` of scale vectors. That is a statistical statement about
the seed, not a statement for every seed.

### 3.3 Hall-type conditions: what holds, and why it is not enough

- **Support matching of the final words (PROVED, every seed).** In final lane 0 the
  236 data blocks use 236 distinct pads, none with index `≡ 0 mod 128`
  (`Layout::visit`). The 16 pad blocks have home words `128B`, all `≡ 0`. So the 252
  final words that are nonzero on `W` have distinct representatives among the pads.
  CHECKED: Gate 0 reports `final_matching = 252/252` on every placement, including
  the forced ones.
- **It is a rank shortage that matters (CHECKED by Gate 0, explained here).** Confining
  the pads of each data block to `k` pad blocks leaks `max(0, 395 − 120k)` dimensions
  although every support matching is full. The depth table gives both constants.
  The home region alone (16 blocks, `2^11` pure-looking words) supplies
  `512, 256, 128, 64` dimensions at depths 0–3, enough for `306, 162, 87, 49`, and
  `64, 32, 16, 16` at depths 4–7. The view needs `163, 68, 40` at depths 4–6 and 252
  final words. The part that only data-attached pads can supply is
  `(163 − 64) + (68 − 32) + (40 − 16) + (252 − 16) = 395`. A pad block that is
  attached to data still owes its own 8 level-1 words, which leaves `128 − 8 = 120`.
  PROVED as a count; the match with the measured `275, 155, 35, 0` is the check.
- **Consequence.** A placement test must be a rank test at depths 4–7, not a
  matching. For the honest witness masking the requirement is "395 of the data-attached pad
  dimensions are in general position with respect to depth-4 to depth-7 functionals".
  There is no cheap certificate of that for a random placement, because the
  placement gives no vector in `Y_4, Y_5, Y_6` in closed form.
- **Can a Hall-type condition be sufficient with an algebraic argument?** Only in a
  statistical sense. A matching of rows into pads shows that one term of a minor of
  `A P` is a nonzero monomial in the scales, and Schwartz–Zippel then bounds the bad
  scale vectors by `degree/(2^128 − 1)`. This cannot give coverage for a given seed,
  and the 14 coefficient rows contain the scales a second time (Section 1.2). A
  support condition gives exact coverage only when the matching is *unique*, that is
  when the block is triangular: then the minor is one monomial, a product of fold
  weights. That is the design principle of Section 4.3. PROVED as stated; the
  statistical bound itself is not worked out here.

### 3.4 Uncovered configurations of the seeded witness masking

`p_x` denotes probability under the honest law of the coins and of the masking seed.

| Class | Mechanism | Status | `p_x` |
| --- | --- | --- | --- |
| B1: all seven `x_k ∈ {0,1}` and a level-0 column at position 0 | folding selects lane `λ*`; `M''[B] = D + s·p_π`; the column at 0 returns `p_0..p_15` (Lemma Z); leak when a block has `π(λ*, B) < 16` | CHECKED, Gate 0 (21 of 23 draws); predicted rate `1 − exp(−236·16/2032) = 84%` | `≤ 2^-889 · 2^-11.8` |
| B2: same with the level-1 column at 0 | the column returns one pad per level-1 lane, 7 usable | CHECKED (12 of 23); predicted `1 − exp(−236·7/2032) = 56%` | `≤ 2^-889 · 2^-11.2` |
| B3: six Boolean challenges, one generic, column at 0, and a block with both selected pads below 16 | two pads per final word | CHECKED (searched masking seed) | `≈ 7·2^-762 · 2^-11.8 · 2^-6` |
| B4: `j` Boolean challenges, columns at all positions below `2^c`, a block whose `2^(7−j)` selected pads are all below `16·2^c` | same, more pads opened | PROVED mechanism (Lemma Z); probability is my estimate | largest term about `2^-460` (`j = 2`, `c = 2`) |
| B5: no Boolean challenge, 32 columns at positions 0–31, a block with all 128 pads below 512 | low columns open pad blocks 0–3 entirely | PROVED mechanism; not sampled | about `2^-600` |
| B6: data shorter than about 1,536 words, column at 0, one group of 16 data words on pads 0–15 | level-1 columns determine a whole lane | CHECKED, Gate 0 (`small@N!16`, `N ≤ 1000`) | `≈ 2^-112 · 2^-11.8`, short data only |
| B7: placement confined to at most 3 pad blocks | rank shortage of Section 3.3 | CHECKED | 0 (outside the support of the masking) |

Three remarks.

1. B5 shows that Boolean challenges are not necessary. There are uncovered
   configurations with generic field coins. They need a seed event and a column
   event, each astronomically unlikely, but they are in the support of the honest
   law. So "coverage for every honest configuration" is **false** for the seeded
   witness masking (PROVED by B1; B5 is the same statement without special challenges).
2. None of B1–B5 has probability near `2^-128` at the real data lengths. B6 does
   (`≈ 2^-124`), and only below about 1,536 data words.
3. Zero-point and low columns alone are harmless at the real profile (CHECKED: 600
   draws, and `rows-low` 83 draws). They only add identities. They become harmful
   only together with a block all of whose *effective* pads are opened.

**What is not known.** Outside B1–B7 a configuration can still be uncovered for
purely algebraic reasons: a minor of `A P` vanishes at these coins. For a fixed seed
and fixed column positions that minor is a polynomial in the field coins, nonzero as
soon as one sample is covered. The set of its zeros is not empty and not explicit.

- **CONJECTURE.** For the seeded witness masking at `small`, the honest probability of an
  uncovered configuration is far below `2^-128`. Evidence: the codimension heuristic
  (a random `1126 × 2048` matrix is rank deficient with probability about
  `|B|^-(923)`), 4,300 clean honest draws, and the classes above.
- I found no route to prove it at `2^-128`. Schwartz–Zippel on the field coins gives
  about `2^-112` to `2^-118` (plan), and a union bound over "some fold challenge is
  Boolean" alone already costs `7 · 2^-127` (Gate 0).

### 3.5 The type obstruction

This obstruction is independent of the placement, so it also constrains Section 4.

At depth `t` the functionals that must be independent on the same coordinates are of
different types (Section 1.3). At depth 1, for instance, the column functionals and the
folded DEEP₁ functionals are lane evaluations of type 4, and the six DEEP₂
functionals have type 2: on the coefficient index `i` they read `X_(4i)(ζ)`, not
`X_i(·)`.

- **Lemma Q (PROVED).** `X_(2^k i)(y) = X̃_i(Ŝ_k(y))`, where `X̃` is the novel basis of
  the twisted basis `β̃_i = Ŝ_k(β_(k+i))`. *Proof.* `S_k` is `GF(2)`-linear with
  kernel `V_k`, so `S_(b+k)(y) = ∏_(w ∈ S_k(V_(b+k))) (S_k(y) − w)`, the subspace
  polynomial of `S_k(V_(b+k)) = span(S_k(β_k), …, S_k(β_(k+b−1)))` evaluated at
  `S_k(y)`. Normalise. ∎
- So a type-`s` functional restricted to coefficients is an evaluation at the point
  `Ŝ_(s'−s)(ζ)`, but of the polynomial written in the *twisted* basis. Both `X` and
  `X̃` are triangular bases of the polynomials of degree below `m` (Lemma N), yet a
  coefficient vector `u` names two different polynomials `Σ u_i X_i` and
  `Σ u_i X̃_i`. Evaluations of different polynomials at different points are not a
  Vandermonde system.
- **The two bases agree iff `Ŝ_k(β_(k+i)) = β_i` for all `i` (PROVED).** This is the
  defining property of a Cantor basis (`β_0 = 1`, `β_(i+1)² + β_(i+1) = β_i`, hence
  `S_k(β_(k+i)) = β_i` and every normaliser is 1). It fails for `β_i = X^i`.
  CHECKED in `cantor.py` over GF(2^16): with the Cantor basis the identity
  `at(8, y)[2^k i] = at(8 − k, S_k(y))[i]` holds on 200 samples; with the polynomial
  basis no point reproduces the restricted vector in 200 of 200 samples.
- GF(2^128) = GF(2^(2^7)) contains a Cantor basis of 128 elements, and the code
  needs 17. With it every evaluation functional of the opening, restricted to the
  coefficients of any later depth, is a lane-weighted evaluation of **one**
  polynomial at a mapped point (`z^16`, `ζ^8`, `S_(4−k)(ζ)`, `r_a`, and `S_3(·)` of
  these at level 1), and Lemma V of Section 4.3 applies whenever the mapped points
  are distinct.

## 4. Routes to the `2^-128` target

The budget fact that organises this section: a bad event on *field* coins has
probability at least `2^-128`, so no such event can be charged to the privacy error.
Every one of them must either be covered exactly or be a **public abort**: both
worlds test the same public predicate and stop. Then the privacy statement is an
equality, and the probability of the predicate failing is a completeness term, where
`2^-110` is harmless. Lean already has this shape: `interactive_late_checked_hvzk_capstone`
(theorem C) asks for `good hd h pub = true → Covers …` and nothing about how often
`good` holds.

### 4.1 Route (a): a predicate on the seed before commitment

**Verdict: not available for the seeded witness masking.**

- A predicate that implies coverage for *all* later coins must exclude class B1 for
  every Boolean schedule. With `x_1 = 1` there are 64 selectable lanes; the expected
  number of pairs (lane, data block) whose pad is below 16 is about
  `64 · 236 · 16/2032 ≈ 119`. So all but a fraction of about `e^-119` of the seeds
  have a leaking public state (estimate, PROVED mechanism). Such a predicate would
  reject essentially every seed.
- A predicate that implies coverage *except with probability ε over later coins*
  inherits `ε ≥` the Schwartz–Zippel bound, above `2^-128`.
- The cheap placement check that Gate 0 timed (0.90 ms) is a support matching. It is
  necessary and passes the leaking placements `%2` and `%3` (Section 3.3).
- The pin check (0.39 ms, or 0.05 ms by the two-column shortcut) is a different
  matter: it is cheap, public, and needed by theorems B and C in any route.

### 4.2 Route (b): a late full check of the seeded layout

**Verdict: correct in principle, about 40 to 80 times over budget.** Theorem C
applies with `good := (rank(A P) = rank(A|W) − 1)`. Gate 0 measured
`5.3 + 40.9 + 1,304 = 1,350` ms at `small` and 2,036 ms at `recovery`, against
16.5 ms (5%) or 33 ms (10%). `A·P` alone costs 41 ms. There is no block structure to
exploit (Section 3.2).

### 4.3 Route (c): a structured, seedless placement

#### Design rules (each is forced by a lemma below)

1. **A pure initial segment.** Words `[0, 16·m_0)` are pads that occur nowhere else.
   They absorb everything that dies at depths 0–3, by evaluation at distinct points.
2. **Replicated pads with scale 1.** A pad copied onto a full sub-cube of low index
   bits folds to itself for every fold point. Its weight cannot vanish.
3. **A private pad for every coordinate that must be free**, so that each diagonal
   block is triangular: every level-1 message word of blocks `[0, m_1)` and every
   final word.
4. **No pad reaches two places at the same depth** except through its home word,
   and each home word sits in a lane group that has its own pure pad.

#### Lemmas

`[g; ψ]_t` denotes `f_0 ⊗ … ⊗ f_(t−1) ⊗ g ⊗ ψ` for `g ∈ B²` and a functional `ψ` on
the index bits above `t`. `κ_t = (1 + x_(t+1))/x_(t+1)`.

- **Lemma F (PROVED).** `Σ_λ eq(x_1..x_m; λ) = 1`. Hence if `v` is constant on a set
  `{λ} × {i}` with `λ` running over all `2^m` values of the low bits, then
  `fold^m(v)[i]` is that constant, for every `x`. Also `fold^m` maps the vectors
  supported on `[0, 2^m c)` onto the vectors supported on `[0, c)`, for every `x`.
- **Lemma T (one peeling step; PROVED).** Let `x_(t+1) ≠ 0`, let `Y ⊆ ker fold^(t+1)`
  and `U = {(fold^t y)_even : y ∈ Y}`. Let `ψ_1, …, ψ_n` be functionals whose
  restrictions to `U` are linearly independent, and `g_1, …, g_n ∈ B²`. Then
  `Σ_i [g_i; ψ_i]_t` vanishes on `Y` iff every `g_i` is a multiple of `f_t`, and
  then the sum equals `Σ_i c_i [f_t; ψ_i]_t`, which factors through `fold^(t+1)`.
  *Proof.* For `y ∈ Y`, `fold^t y = (u, κ_t u)` in (even, odd) coordinates, so
  `[g; ψ]_t(y) = (g_0 + κ_t g_1) ψ(u)`. Independence gives `g_(i,0) + κ_t g_(i,1) = 0`,
  that is `x g_0 + (1 + x) g_1 = 0`, that is `g ∥ (1 + x, x)`. ∎
- **Lemma V (lane-weighted Vandermonde; PROVED).** Let `Π ⊂ B` be at most `m` points
  and, for each `p ∈ Π`, let `Λ_p ⊂ B^L` be linearly independent weight vectors. The
  functionals `(λ, p): u ↦ Σ_ĵ λ_ĵ Σ_(i<m) u_(ĵ,i) X_i(p)` on `B^(L·m)` are linearly
  independent. *Proof.* By Lemma N there is `h_p = Σ_(i<m) c_i X_i` with `h_p(p) = 1`
  and `h_p(p') = 0` on `Π ∖ {p}`. Evaluate a vanishing combination on `u = μ ⊗ c`
  for arbitrary `μ ∈ B^L`. ∎
- **Theorem P (strict peeling, abstract; PROVED).** Let `R = R^0 ⊇ R^1 ⊇ … ⊇ R^(F+1)`
  be subspaces of `(B^N)*` with `R^(F+1)` zero on `W`, let `S ⊆ R` consist of
  pad-free functionals, and let `Y_0, …, Y_F ⊆ range P`. If for every `t`
  `{φ ∈ R^t : φ|Y_t = 0} ⊆ R^(t+1) + (S ∩ R^t)`, then every pad-free `φ ∈ R` lies in
  `S +` (functionals zero on `W`). With `S = span ℓ'` this is the dual form of
  `Covers`. *Proof.* Induction on `t`: a pad-free `φ ∈ R^t` vanishes on `Y_t`, so
  `φ = φ' + s`; `s` is pad-free, hence so is `φ' ∈ R^(t+1)`. ∎

#### The placement S (word by word)

`n = j + 16 j' + 128 B`. Parameters `m_0 = 64` and `m_1 = 80`. The placement does not
depend on a seed, on the data length or on `first_block`. Data sit as today at
`n ≥ start`, and `start ≥ 2,048` is required (`active ≤ 30,720`).

| Blocks | Word `(j, j', B)` holds | Pads |
| --- | --- | ---: |
| `0 ≤ B < 8` (cube) | a fresh pad `c_n` | 1,024 |
| `8 ≤ B < 16` (home blocks), `j = 15` | a fresh pad `r_(j',B)` | 64 |
| `8 ≤ B < 16`, `j < 15` | home slot number `σ = j + 15 j' + 120 (B − 8)`: the pad `h_σ` if `σ < 688`, else 0 | — |
| `16 ≤ B < 80` (lane-pad blocks) | `data + h_σ` with `σ = j' + 8 (B − 16)`, the same pad for all 16 values of `j` | 512 |
| `80 ≤ B < 256` (block-pad blocks) | `data + h_σ` with `σ = 512 + (B − 80)`, the same pad for all 128 words | 176 |

"data" is `D[n − start]` for `n ≥ start` and 0 otherwise. Total **1,776 pads**, all
with home words in `[0, 2048)`. 272 home slots stay empty.

- Words 2,048 to `start − 1` are no longer zero: they hold copies of lane pads. Their
  weight in `ℓ'` is 0. I found nothing in `beep/mod.rs` or `compact_mask.rs` that
  relies on those words being zero, but this must be confirmed against the callers.
- **Weights (`extend_weights` analogue; PROVED `ℓ' P = 0`, `ℓ' E = ℓ`).**
  `ℓ'[n] = ℓ[n − start]` for `n ≥ start`. For a home slot,
  `ℓ'[home(σ)] = Σ ℓ[n − start]` over the copies of `h_σ` with `n ≥ start`. Zero on
  the cube, on the `r` words, on empty slots and on copies below `start`. In
  characteristic 2 with scale 1, `ℓ'(v_σ) = ℓ'[home] + Σ_copies ℓ' = 0`.
- **Layout facts (PROVED from Lemma F).** Write `x_L = x_1 x_2 x_3 x_4`.
  - (F0) `range P ⊇ B^[0,1024)`, and `ℓ'`, hence every `fold^t(ℓ')`, vanishes there.
  - (F1) If `x_L ≠ 0`, `fold^4(range P) ⊇ B^[0,640)`, the level-1 words of blocks
    `0..79`. *Proof.* Given a target, set each `h_σ` of a lane-pad block to the target
    of its word (Lemma F: the 16 copies fold to `h_σ`), set the block pads to 0, fill
    the cube by Lemma F, and solve
    `M'[j' + 8B] = x_L r_(j',B) + Σ_(j<15) eq(x_1..x_4; j) h_σ(j,j',B)` for `r`. ∎
  - (F2) If `x_L ≠ 0`, `fold^7(range P) = B^256`: every final word has a private
    pad with weight 1 (block pads), `Σ_j' eq(x_5..x_7; j') h` (lane pads) or through
    (F1).
  - Consequently, with all `x_k ≠ 0`, the slices of Lemma T are full coordinate
    spaces: `U_t = B^(2^(9−t))` for `t ≤ 3` (remaining level-0 lanes × 64
    coefficients, inside the cube, blind to `ℓ`) and `U_t ⊇ B^(2^(6−t)·80)` for
    `t = 4, 5, 6` (remaining level-1 lanes × 80 coefficients).

#### Batched vectors and upper functionals

Every evaluation vector that is batched into the weights is a pure tensor
`q = ⊗_(b ≥ τ_q) (1, a_(q,b))` on `M^(τ_q)`.

| `q` | `τ_q` | `a_(q,b)` |
| --- | ---: | --- |
| pin `z_i` | 0 | `z_i^(2^b)` for `b < 4`, then `Ŝ_(b−4)(z_i^16)` |
| DEEP₁ point `ζ` | 1 | `ζ^(2^(b−1))` for `b < 4`, then `Ŝ_(b−4)(ζ^8)` |
| DEEP_k point `ζ`, `k = 2..7` | `k` | `Ŝ_(b−k)(ζ)` |
| switch pin `z'_i`, column point `r_a` | 4 | `Ŝ_(b−4)(·)` |

`up_q^(t) = ⊗_(b>t) (1, a_(q,b))`, `N_q^(t) = [(1, a_(q,t)); up_q^(t)]_t`,
`θ_(q,b) = 1 + x_(b+1)(1 + a_(q,b))`, `δ_(q,b) = x_(b+1) + a_(q,b)(1 + x_(b+1))`,
`Θ_q^(t) = ∏_(τ_q ≤ b < t) θ_(q,b)`. `g_t` is the scalar by which the whole weight
vector is multiplied between depth `t − 1` and depth `t` (`γ^t_0`, times `γ'_0` for
`t = 4`). The weight vector at depth `t` is
`w^(t) = Γ_t fold^t(ℓ') + Σ_(τ_q ≤ t) ω_q^(t) Θ_q^(t) (1, a_(q,t)) ⊗ up_q^(t)`, and
`γ_0` enters `Γ_t` only.

The **upper functionals at depth `t`** are

- `Ψ_t^row`: `e_ĵ ⊗ ev⁴(r_a)` for `t ≤ 3` (37 points, `2^(3−t)` lanes) and
  `e_ĵ' ⊗ ev⁷(r'_a)` for `4 ≤ t ≤ 6` (28 points, `2^(6−t)` lanes);
- `Ψ_t^deep`: `up^(t)` of the DEEP_(t+1) weights;
- `Ψ_t^new`: `up_q^(t)` for the `q` with `τ_q = t`;
- `Ψ_t^old`: `up_q^(t)` for the `q` with `τ_q < t`.

Counts for `small`: `|Ψ^row ∪ Ψ^deep ∪ Ψ^new ∪ Ψ^old|` is `304, 162, 93, 61` at
`t = 0..3` on slices of dimension `512, 256, 128, 64`, and
`|Ψ^row ∪ Ψ^deep ∪ Ψ^new| = 161, 66, 38` at `t = 4, 5, 6` on slices of dimension
`320, 160, 80`.

#### Lemma L: the level-0 coefficients are forced onto the claim (PROVED)

Write a general `φ ∈ R` as `Σ_k (α_k c_(k,0) + β_k c_(k,2)) + T` with `T` in the span
of the 1,122 tensor rows, and `(α_k, β_k) = c_k (1/x_k, 1 + x_k) + s_k (0, 1)`,
`e_t = g_t c_(t+1) + c_t / x_t`. The claim relation is `s = 0`, `e = 0`.

**Statement.** Assume all `x_k ≠ 0`, `δ_(q,t) ≠ 0` for `τ_q ≤ t ≤ 3`, and that for
`t = 0, 1, 2, 3` the functionals `Ψ_t^row ∪ Ψ_t^deep ∪ Ψ_t^new ∪ Ψ_t^old` are linearly
independent on `U_t` (call this `(V_t)`). If `φ` vanishes on the cube `B^[0,1024)`,
then for `t = 1, 2, 3` and every `q` with `τ_q < t`:

```text
Θ_q^(t−1) · [ θ_(q,t−1) e_t  +  g_t θ_(q,t−1) (1 + a_(q,t)) / δ_(q,t) · s_(t+1)  +  (1 + a_(q,t−1))² / δ_(q,t−1) · s_t ] = 0 .
```

*Proof.* On the cube `fold^t(ℓ') = 0`, so `c_(t+1,0) = Σ_q ω_q Θ_q [e_0; up_q]_t` and
`c_(t+1,2) = Σ_q ω_q Θ_q (1 + a_(q,t)) [(1,1); up_q]_t` there. Apply Lemma T at depth
0, then 1, 2, 3, each time to all functionals of that depth. For an old `q` the total
`g` in front of `up_q^(t)` is `μ (1, a_(q,t)) + ω_q Θ_q (α_(t+1) + β_(t+1)(1 + a), β_(t+1)(1 + a))`,
where `μ` is what the previous depth left. Being parallel to `f_t` is one equation,
and the multiple that survives is `ω_q Θ_q (α_(t+1) a + β_(t+1) (1 + a)²)/δ_(q,t)`,
independent of `μ`. Substituting the survivor of depth `t − 1` into the equation of
depth `t` and using `θ δ = (x² + x)(1 + a)² + a` gives the display. ∎

**Consequences (PROVED).**

- For two vectors `q, q'` the `2 × 2` determinant of the columns `(e_t, s_t)` is
  `(a + a')(1 + a a') / (δ δ')` with `a = a_(q,t−1)`. For the two pins at `t = 1`
  this is `(z_1 + z_2)(1 + z_1 z_2)`: the pin-rank condition and one more.
- If the `3`-column system at `t = 3` has rank 3 (14 vectors available) and the
  `(e_t, s_t)` systems at `t = 2` and `t = 1` have rank 2, then
  `s_1 = … = s_4 = 0` and `e_1 = e_2 = e_3 = 0`. By the sumcheck identity
  `c_(k,0) + x_k (H_(k−1) + (1 + x_k) c_(k,2)) = ⟨M^(k), fold(w^(k−1))⟩` and
  telescoping, `φ = c_1 γ_0 ℓ' + c_5 H_4 + Σ_(k ≥ 5) (α_k c_(k,0) + β_k c_(k,2)) + T'`
  with `H_4 = ⟨M', w^(4)⟩` and `T'` a tensor combination. Lemma T at depths 0–3 once
  more shows that `T'` factors through `fold^4`.
- CHECKED (`links.py`, toy, 4 draws including `x_1 = 1` and all `x_k = 1`): the
  functionals of `R` that vanish on the cube project onto the level-0 coefficients
  `(α_1, β_1, α_2, β_2, α_3, β_3)` in a space of dimension 1, spanned by the predicted
  vector; the level-1 coefficients stay free there (total dimension 5).

The condition is free of `ℓ`. It replaces the false intuition that each depth is
absorbed separately: one functional (`c_(1,2)` corrected by the pins) survives depth 0
on every `ℓ`-blind slice and dies two depths later. CHECKED (`s3peel.py`): strict
ranks `24` of `26` at depth 0, cumulative deficiency 2, 2, 1, 1, 1, 1.

#### Theorem S (coverage of the placement S)

**Hypotheses on the profile.** `N = 2^15`, 16 and 8 lanes, 37 and 28 queries, DEEP
counts `6, 6, 5, 5, 5, 5, 5`, placement S with `(m_0, m_1) = (64, 80)`,
`start ≥ 2,048`. The numerical facts used are only `61 ≤ m_0` and
`161 + 2 ≤ 4 m_1`, `66 + 2 ≤ 2 m_1`, `38 + 2 ≤ m_1`.

**Hypotheses on the public coins `κ` and on `ℓ` (the predicate `good_S`).**

- (H0) `x_1, …, x_7 ≠ 0`, and every batching scalar is nonzero.
- (H1) `δ_(q,t) ≠ 0` for every batched `q` and `τ_q ≤ t ≤ 6`.
- (H2) `(V_t)` for `t = 0, 1, 2, 3` on `U_t = B^(2^(9−t))`.
- (H3) the rank conditions of Lemma L: the displayed system has rank 3 in
  `(e_3, s_3, s_4)` at `t = 3`, and rank 2 in `(e_t, s_t)` at `t = 2` and `t = 1`.
- (H4) `(I_t)` for `t = 4, 5, 6`: the functionals
  `Ψ_t^row ∪ Ψ_t^deep ∪ Ψ_t^new ∪ {w^(t)_even, w^(t)_odd}` are linearly independent
  on `B^(2^(6−t)·80)`.

**Conclusion.** `Covers ℓ E_S P_S A_κ`. In the dual form: every pad-free `φ` in the
row space is `c ℓ' + φ₀` with `φ₀ = 0` on `W`. With (H0) the claim relation exists,
so equivalently `rank(A_κ P_S) + 1 = rank(A_κ | W)`.

*Proof (PROVED, given the lemmas).* By (F0), Lemma L and (H0)–(H3),
`φ = c ℓ' + φ'` with `φ' = λ H_4 + Σ_(k≥5)(α_k c_(k,0) + β_k c_(k,2)) + T'`, pad-free,
all terms factoring through `fold^4`. On `Y_4` (available by (F1)),
`H_4(y) = ⟨u, w_e + κ w_o⟩`, `c_(5,0)(y) = ⟨u, w_e⟩`,
`c_(5,2)(y) = ⟨u, w_e + w_o⟩ / x_5`, and each tensor term is `(g_0 + κ g_1) ψ(u)`. By
`(I_4)` the coefficients of `w_e` and `w_o` vanish, which forces
`(α_5, β_5) = λ (1/x_5, 1 + x_5)`; then
`λ H_4 + α_5 c_(5,0) + β_5 c_(5,2) = (λ/x_5) ⟨M^(5), fold(w^(4))⟩`, a combination of
`H_5` and tensor terms. The singles have `g ∦ f_4` by (H1) and get coefficient 0; the
pairs move to depth 5 (Lemma T). Repeat at depths 5 and 6. What is left is a
pad-free functional of the final message, which is zero by (F2). ∎

Remarks.

- (H4) is the only hypothesis that depends on `ℓ`. The level-1 slices that are blind
  to `ℓ` have dimension `80, 40, 20`, below the `163, 68, 40` required, because only
  20 blocks precede the data. So the level-1 coefficients cannot be handled as in
  Lemma L. **For every `ℓ`**, if `Ψ_t ∪ {o_e, o_o}` is independent, where `o` is the
  `ℓ`-free part of `w^(t)`, then `(I_t)` fails for at most two values of `γ_0`
  (PROVED: the relevant `2 × 2` minor is a quadratic in `γ_0` with nonzero constant
  term). CHECKED (`s3.py ell`, `s3peel.py`): eleven kinds of `ℓ`, including a single
  word, even words only, and zero on all lane-pad blocks, are covered, with strict
  ranks `21 = 21` and `10 = 10` at the two level-1 depths of the toy.
- A list with a repeated functional is dependent. Two level-0 positions `r, r ⊕ 1`
  give `M'(r)` and `M'(r ⊕ 1)` the same upper functional at depth 4, so (H4) as
  stated rejects that case (probability about `37²/2^18 ≈ 0.5%`). Lemma T handles it
  (the two form a pair and one combination moves to depth 5). An implementation
  should group equal uppers; Theorem P is the statement to use if the formal
  version is to cover it.
- Nothing in the theorem refers to the data length, to `first_block`, to zero-point
  or low columns, or to `x_k = 1`.

#### What the predicate costs

| Part | Content | Work |
| --- | --- | --- |
| (H0), (H1), (H3) | about 250 field inequalities, one `3 × 3` and two `2 × 2` determinants | microseconds |
| (H2), `t = 0` | 45 points `r_a, ζ^8, z^16` pairwise distinct (then Lemma V) | microseconds |
| (H2), `t = 1, 2, 3` | ranks of `162 × 256`, `93 × 128`, `61 × 64` | see below |
| (H4), `t = 4, 5, 6` | ranks of `163 × 320`, `68 × 160`, `40 × 80`; `w^(t)` is the prover's own weight vector | see below |

Direct elimination of the six matrices is about `9 · 10^6` multiply–adds. Gate 0's
elimination of the `1164 × 2048` matrix (about `1.3 · 10^9` multiply–adds in 1,304 ms)
gives about 1 ns each on that machine, so **about 9 ms**, and about 2 ms if the row
blocks are eliminated once per lane as Vandermonde blocks. ESTIMATE, not measured.
Both are inside the 5% budget (16.5 ms). The predicate needs every coin, so it is a
late check.

#### How the placement S meets the classes of Section 3.4 and of Gate 0

| Class | For S |
| --- | --- |
| Zero-point and low columns (B4, B5, miniature lesson 8, case two) | **Excluded by construction.** Lemma N holds for any distinct points on an initial segment; a column at 0 is one more point. No data word depends on a pad that a column can open alone. CHECKED on the toy (`rows low`, `rows zero`, also with all `x_k = 1`) |
| Fold challenge equal to 1, any number of them (B1–B3) | **Covered when `good_S` holds.** Lemma F makes every weight that matters independent of `x`, except the weight `x_L` of the `r` pads. CHECKED on the toy: all `x_k = 1` with columns at zero is covered |
| Fold challenge equal to 0 | **Rejected by the public check** (H0). Not charged to privacy; completeness loses `7 · 2^-128`. It is also the "vanishing claim" case |
| A batching scalar equal to 0 (the first one of a level is the "vanishing claim") | **Rejected by the public check** (H0); about 100 scalars, so at most about `100 · 2^-128` of completeness |
| Rank shortage of the placement (B7, Gate 0 `%k`, miniature "both anchors in one pad block") | **Excluded by construction**: (F0)–(F2) are surjectivity statements, proved by triangularity, not matchings |
| Short data (B6) | **Excluded by construction**: the slices do not depend on where the data are. Lane-pad blocks without data still carry their pads. No lower bound on `data_words` is needed, only `start ≥ 2,048` |
| Algebraic coincidences (the unknown set of Section 3.4) | **Rejected by the public check** (H1)–(H4). Probability of rejection: CONJECTURE negligible (codimension at least `64 − 61 + 1 = 4`); with a Cantor basis PROVED small, see below |

So for S no error term is charged to privacy at all. Every exceptional event is
either impossible or a public abort.

#### Would a Cantor basis remove the type obstruction?

**Yes (PROVED from Lemma Q and Lemma V; CHECKED on the toy).** If `NovelBasis` used
`β_0 = 1`, `β_(i+1)² + β_(i+1) = β_i`, every upper functional would be a
lane-weighted evaluation of one polynomial per lane at a mapped point. (H2) and the
`Ψ` part of (H4) would then follow from Lemma V whenever the mapped points are
distinct, and (H4) would reduce to two dot products of `w^(t)` with explicit
annihilator vectors (a multiple of the vanishing polynomial of the points, in one
lane). The whole predicate becomes distinctness tests and a few determinants,
microseconds, and the Lean proof needs no rank hypothesis beyond Lemma V.

- Cost: it changes the evaluation domain and therefore every commitment and
  fixture. The code change is the list of `β_i` and the map from a position to a
  point. Soundness is unaffected (the code is still Reed–Solomon on an
  `GF(2)`-subspace). This is a protocol change and an owner decision.
- With a Cantor basis new *identities* appear, harmlessly: a level-0 position `r_a`
  with `S_3(r_a)` equal to a queried level-1 position makes `M'(r_a)` a combination
  of that column (probability about `37 · 28 / 2^16 ≈ 1.6%`). CHECKED (`cantor.py`): 7
  of 30 toy draws have one extra identity, all 30 are covered.
- The points to keep distinct are then `r_a`, `z_i^16`, `ζ^8`, `S_(4−k)(ζ)` at
  level 0 and their `S_3` images, `S_(7−k)(ζ)` and `r'_a` at level 1. The clean
  count needs `m_1 ≥ 79` (77 points and two spare dimensions in one lane), which is
  why `m_1 = 80`.

#### A second candidate with the 384 extra slots

`S⁺` (for 30,231 words): blocks 16–18 become home blocks too, the `r` pad of a lane
group is copied on its 8 odd words (weight `x_1`, already nonzero in the code), and
the 8 even words are home slots (704 slots for 664 pads). Same `m_0, m_1`, again
1,776 pads (88 `r` pads, 488 lane pads, 176 block pads). It buys only that (F1) needs `x_1 ≠ 0` instead of `x_L ≠ 0`. Since
(H0) is needed anyway by Lemma L and by the claim relation, **S⁺ adds nothing that
the proof uses.** The extra slots are not needed.

For `recovery` (`2^16` words, 39 and 34 queries, 117 empty blocks) the same
construction applies with its own `m_0, m_1`; the numbers must be recomputed from
its DEEP counts and are not worked out here.

#### Evidence and its limits

- CHECKED, toy `2^10` words, 8 × 4 lanes, 118 disclosures, GF(2^16), 192 pads in the
  shape of S (`s3.py`): 60 of 60 honest draws covered with ranks `116/116/115`; 26
  forced kinds × 3 covered; 11 kinds of `ℓ` × 3 covered.
- CHECKED: earlier variants (`e2.py`, `e3.py`) fail exactly as the count predicts
  when lane-pad blocks are removed (defect 1 at one block too few).
- NOT DONE: the placement S at the real profile. My scripts cannot run it (the
  level-0 domain has `2^17` points, more than GF(2^16)). The Gate 0 harness can: it
  needs a second `Layout` and nothing else.
- NOT DONE: a measurement of how often `good_S` fails. The claim "negligible" is a
  conjecture in the polynomial basis.

### 4.4 What changes

| | Seeded (today) | Placement S |
| --- | --- | --- |
| Prover, mask | XOF walk, 30,208 multiplications | 1,776 random words, 30,208 additions, no seed |
| Prover, check | none | `good_S`, estimated 2–9 ms (microseconds with a Cantor basis); on failure `prove` returns an error, as it does today for a zero sacrifice challenge |
| Verifier | `extend_weights`: XOF walk and 30,100 multiplications | 688 segment sums over 30,100 additions; does **not** evaluate `good_S` |
| Proof size | — | unchanged, minus the masking seed |
| Soundness | — | unchanged: for every `M ∈ B^N` the verifier's claim is `ℓ'(M) = ℓ(D̃)` with `D̃[i] = M[start + i] + M[home(i)]`, a fixed linear map of the committed word. The binding and list-decoding arguments do not see the mask. Rejecting `x_k = 0` for every `k` (prover and verifier) is a small soundness improvement in its own right |
| Privacy | conjectured, unproved | exact given `good_S` (Theorem S), all else public abort |

### 4.5 Comparison with other masking designs

- **Zook (ePrint 2026/391), read to Section 5 only.** Masks are spare coordinates of
  a zero-knowledge encoding (for Reed–Solomon, extra random low-degree
  coefficients), the sumcheck has its own small mask `ŝ_0 + ŝ_1(X_1 + … + X_k)`, and
  out-of-domain samples use a fresh pad with a private zero-evader. Its Corollary 2
  is perfect HVZK for the Reed–Solomon instance. The cube of S is the same idea
  for depths 0–3 (random low coefficients, bounded independence). Zook pays for
  separate masks per sub-protocol; S reuses 1,776 words for all of them and pays
  with the public predicate.
- **Bounded-independence Reed–Solomon masking alone** (only a pure initial segment)
  fails here by counting: level 1 needs 163 dimensions at depth 4 and the first 16
  blocks give 64. Data-attached pads are unavoidable (Section 3.3).
- **A random mask codeword** (commit to a second random message and open a random
  combination) is exact and simple, and doubles the commitment work. Outside the
  budget.

## 5. Recommendation

### 5.1 Ranking of the routes

1. **Placement S with the public predicate `good_S` (recommended).** Same size (1,776
   of 2,048 pads), no seed, cheaper mask and cheaper verifier weights. Privacy of the
   algebraic view is exact whenever `good_S` holds (Theorem S, proved here on paper
   from Lemmas F, T, V, L), and `good_S` is the `good` of theorem C. The estimated
   cost of the check is 2–9 ms. Open: the real-profile confirmation and the abort
   rate.
2. **Placement S with a Cantor basis.** The same theorem with (H2) and most of (H4)
   replaced by distinctness of points. The predicate costs microseconds, the abort
   rate has a proof, and the Lean development loses its only rank hypotheses. It
   changes the evaluation domain, so it is a protocol change. Worth deciding before
   fixtures are frozen.
3. **Seeded witness masking with a full late check.** Correct, 1.35 s per proof. Not viable.
4. **Seeded witness masking with no check.** Probably fine in reality (Section 3.4,
   conjecture), not provable at `2^-128` by anything I can see, and false as a
   statement about all public states.

Decisions that belong to the owner, in order of weight.

- Replace `Layout::visit` by the placement S (a protocol change of the mask only).
- Reject `x_k = 0` for every fold and a zero batching scalar, in prover and verifier.
  Today only `x_1 = 0` is rejected.
- Whether to move to a Cantor basis.
- How `prove` reports a failed `good_S`: an error like the zero sacrifice challenge
  (the crate has no retry loop), with the caller retrying on fresh pads.

### 5.2 What remains unproved

- CONJECTURE: `good_S` fails with negligible probability under the honest law in the
  polynomial basis. Proved part: for every `ℓ`, at most two values of `γ_0` per
  level-1 depth, given the `ℓ`-free rank conditions. The `ℓ`-free rank conditions
  themselves are generic statements with one toy witness.
- NOT CHECKED: Theorem S at the real profile. The proof does not depend on the size,
  but the bookkeeping of the 1,136 rows against the generator lists of Section 4.3
  was done by hand.
- The retry model. Theorem C is one attempt with the prefix visible. The
  Fiat–Shamir prover that discards a failed attempt needs the equality of the two
  worlds on every good transcript, which is what Theorem S gives, plus the oracle
  bookkeeping that Lean does not model yet.
- Everything outside the BEEP algebra: Merkle salts, grinding nonces, the ring
  switch and the outer sumcheck.

### 5.3 Proof steps for a formalizer, in order

Each item is small and independent of the later ones. `B` is any field of
characteristic 2 unless noted; `fold x : B^(2m) → B^m` is
`u ↦ (1 + x) u_even + x u_odd`.

1. **`sum_eq_one`**: `Σ_λ eq(x; λ) = 1`. **`fold_replicated`**: if `v[2^m i + λ] = c_i`
   for all `λ < 2^m` then `fold^m v = c`. **`fold_surjective_on_prefix`**: `fold^m`
   maps vectors supported on `[0, 2^m c)` onto vectors supported on `[0, c)`.
2. **`peel_step` (Lemma T).** For `x ≠ 0`, `κ = (1 + x)/x`, a subspace `U ⊆ B^m`,
   functionals `ψ_1..ψ_n` on `B^m` linearly independent on `U`, and `g_i ∈ B²`:
   `(∀ u ∈ U, Σ_i (g_i0 ψ_i(u) + g_i1 ψ_i(κ u)) = 0) ↔ ∀ i, x g_i0 + (1 + x) g_i1 = 0`.
3. **`covers_of_peeling` (Theorem P).** As stated in Section 4.3, concluding
   `Covers ℓ E P A` through `covers_iff_dual`. Pure induction over a finite chain.
4. **`novel_degree` (Lemma N)**: `X_i` has degree `i`. **`lane_vandermonde`
   (Lemma V)** as stated. Uses Lagrange interpolation only.
5. **`sumcheck_round`**: for all `M, w ∈ B^(2m)`,
   `⟨fold_x M, fold_x w⟩ = c_0 + x (H + (1 + x) c_2)` with `c_0 = ⟨M_e, w_e⟩`,
   `c_2 = ⟨M_e + M_o, w_e + w_o⟩`, `H = ⟨M, w⟩`. **`theta_delta`**:
   `(1 + x + x a)(x + a + x a) = (x² + x)(1 + a)² + a`.
6. **`layoutS_facts`**: (F0), (F1), (F2) and `ℓ' P = 0`, `ℓ' E = ℓ` for the placement
   of Section 4.3, with the hypothesis `x_1 x_2 x_3 x_4 ≠ 0`.
7. **`level0_claim_forced` (Lemma L)** with the hypotheses and the displayed
   equation of Section 4.3, and its corollary: under (H0)–(H3) a functional of the
   row space that vanishes on the cube is `c ℓ' +` (a functional factoring through
   `fold^4`).
8. **`coversS` (Theorem S).**
   `good_S κ ℓ → Covers ℓ E_S P_S ((J κ).prod (L κ))`, where `good_S` is the
   conjunction (H0)–(H4) and `J`, `L` are the pins and the later rows of Section 1.2.
   Corollary by `covers_iff_finrank`: `finrank (range (A ∘ P)) + 1 = finrank (range (A ∘ (E.coprod P)))`.
   Then instantiate `interactive_late_checked_hvzk_capstone` with `good := good_S`
   and the pin check.
9. Optional, for the abort rate: **`two_bad_gamma`** (Section 4.3, remark on (H4)),
   and with a Cantor basis **`cantor_restrict` (Lemma Q)**:
   `X_(2^k i)(y) = X_i(S_k(y))`, from which (H2) follows from distinct points.

### 5.4 Experiments worth running first

1. Add the placement S as a second `Layout` to the Gate 0 harness. Run the honest
   and forced suites at `small`, `small@30231`, short data and `recovery`. Expected:
   `rank(A P) = rank(A|W) − 1` everywhere except `x_k = 0`, no dependence on the
   data length, and no leak with all `x_k = 1` and columns at zero.
2. Implement `good_S` there and record (a) agreement with the full rank test on
   every draw, (b) its failure count, (c) its time.
3. If the Cantor basis is on the table, repeat with it and with the distinctness
   form of the predicate.
