# Working notes: Ragu + Akita proof-size work (as of 2026-10-14)

State of everything, for picking up after a context reset. Paths are relative to this
directory (`ragu-pcs`). The two substantive notes are
`zk-fiat-shamir-with-aborts.md` (zero knowledge for a lattice accumulation step) and
`pasta-proof-size.md` (proof sizes at a Pasta modulus; §6 decoupled commitment modulus;
§8 conclusions as a PCD scheme; §8.1 measured Pedersen-IPA size, group dependence, prover
word multiplications). The Akita paper is ePrint 2026/1983; `work/akita.txt` is its text.

## Code

- Akita scratch clone: `work/akita-src` at commit 60b82bc30f4f8f1130ccd71fe10b0b9bed909ab9,
  patched; the full diff is `akita-pasta-widths.patch` here (regenerate with `git diff` after
  `git add --intent-to-add` of the two new examples; regenerated 2026-10-15 with the 150-bit
  estimator changes, 22 files). Additions: `pallas`/`goldilocks` moduli
  in the estimator; `pasta_rank` example; `with_field_widths` re-pricing; `FieldWidthOverride`
  with `commitment_field_bits`; `expanded_schedule_proof_breakdown`; process-wide pricing
  override read from `AKITA_PRICING_WIDTHS=base:challenge:ext[:commitment]` by
  `gen_schedule_artifacts`; `catalog_reprice` example (`--artifacts DIR`); terminal pricing
  split (`terminal_response_planner_bytes_split`) routed into the planner's suffix search and
  the catalog estimate. Build: `RUSTUP_TOOLCHAIN=1.96.0 cargo build --release -p akita-planner
  --features catalog-security --bin gen_schedule_artifacts --examples`.
- Ragu (a local checkout of `tachyon-zcash/ragu`, branch main at 8109a41cc6b5, 2026-11-13, clean):
  upstream's wire format (`crates/ragu_pcd/src/wire/`, PR #875) gives
  `CompressedProof::<Pasta>::encoded_len::<R, HEADER_SIZE>()`, the exact encoded length with its
  28-byte envelope. Our earlier uncommitted `encoded_len` (which pinned 7,460 at the fork's
  526b0e3ecdc1) was superseded by it and dropped on 2026-11-14 (commits 1cdfcb90db21 and
  9a2388faa0aa, in the reflog only). Measure by appending a scratch test to `tests/compress.rs`
  (compiled into the lib's tests) that prints the values with `std::println!`, run with
  `cargo test -p ragu_pcd --lib <name> -- --nocapture`, and revert; only ranks 7, 13 and 14 have
  `Rank` instances.

## Data and scripts here

- `work/`: the Akita clone, the build and run logs, and earlier drafts of the scripts.
- `estimates/`: a copy of the outputs of `work/akita-pasta-estimates.sh`, whose originals with
  their logs are in `work/akita-pasta-out/` (summary.txt; L2 and Linf width
  tables for pallas and goldilocks; re-plans at all-32-byte, SIS-aware, and 64-bit-commitment
  pricing; catalog security report). Caveat: `replan-q64-catalog.tsv`'s proof_bytes column
  priced the terminal's inner images at the base width (fixed after the run); use the
  `reprice-replan-q64.tsv` figures instead.
- `work/akita-pasta-out/groups/q64-k{0,1,2,4,8,12}/`: openings with K precommitted groups
  (k0 output is unreliable; it reports two groups).
- `ragu-size-model.py`: compressed Pedersen-IPA proof size model (`search <target>` for the grid;
  `budget` for the circuit budget per rank: max endoscalings per step, min binders, fixed-circuit
  packing, gates per merge).
- `pareto-model.py` + `pareto-template.html` -> `pareto.html`: the Pareto page (Plotly from cdnjs).
- `sage-sis-check.py`, `pasta_rank.rs`, `akita-pasta-rank.csv`: estimator cross-checks.
- `hash-based/`: the user's copies of WHIR (2024/1586), Haböck's Basefold in the list-decoding
  regime (2024/1571), ARC (2024/1731), WARP (2025/753), Zook (2026/391), the 2026 SoK on
  hash-based PCS (2026/1367), Titan (2026/908), Blaze (2024/1609), FRI-Binius (2024/504), the
  small-field SoK (2026/1371) and Flock (arXiv 2607.27491); `work/2026-2103.pdf` is LaBinius
  (lattice, decoupled commitment modulus, binary evaluation field). Text extractions in
  `work/hash-based/`. Binary-field systems and LaBinius are discussed on the page and in
  pasta-proof-size.md but not plotted: Boolean arithmetizations have no Pasta circuits.
- `work/whir-src`: WizardOfMenlo/whir at afec1fac27c1c8cc7331aa5668bc9800f104d92c (MIT or
  Apache-2.0), built in release; `estimates/whir-sweep.tsv` has its proof sizes and verifier
  hashes at 2^17 and 2^18 over Goldilocks ext2/ext3 and a 256-bit field, rates 1/2 to 1/8,
  100 and 128 bits, Johnson regime (`work/whir-sweep2.log` is the raw run). The 128-bit
  security runs over the 128-bit Goldilocks extension hang: unattainable parameters.

## Key numbers

- Pedersen-IPA compressed proof: 7,908 B of payload (rank 13, 4 endoscalings/step, 5 binders,
  header 4; 7,936 with the wire format's 28-byte envelope, measured at ragu 8109a41cc6b5 on
  2026-11-14; 7,460 before Ragu's online polynomials added six (point, value) openings and two
  commitments, 448 B, to every compressed proof). The figures below are from before that change.
  5,892 B, the figure from the other agent's search, is exactly rank 14, 16 endoscalings/step,
  one binder, header 2, but the circuit budget (`python ragu-size-model.py budget`, from the
  gate counts pinned in ragu_pcd's internal tests) allows only 8 endoscalings and needs 2
  binders at rank 14. Feasible minima (header 2): rank 14 packed 5,988 B; rank 15 packed
  5,700 B (17 endoscalings, 1 binder); rank 16 no better. One more rank costs 128 B;
  endoscalings 4->8 remove 35 components, 1,120 B. Floor ~5.3 KB. The binder split
  (590/challenge + 805 overhead) is derived, not measured; the Akita merge gates are estimated.
- Akita opening at 2^14 dense: fp128 65,074; Goldilocks ~61,050; Pasta plain 101,441
  (re-planned) / 83,234 SIS-aware; Pasta with 64-bit commitments 70,725 (re-planned).
- Per-coefficient prover word multiplications: Pedersen 6,400; Ajtai at Pasta 14,200; 128-bit
  2,600; Pasta/64-bit 2,000; Goldilocks 400.
- Zero knowledge on the Pareto page (toggle): Akita with the masked witness costs about twice the
  prover work (the 2.2x rows term of the accumulation matrix, system-wide; weight-20 challenges in
  dimension 512 since the evening of 2026-11-04, 2.37 with the note's weight-32 example) and 18 more
  atoms in the zero-knowledge layer's merge, which is the merge priced; the opening bytes and the
  verifier are unchanged, since the decider's accumulator is at the ordinary length and Akita's
  internal levels and terminal keep their own bounds (since 2026-11-04; before, the length was
  charged to the opening, +1.5 to 7 KB, and to the verifier, x1.15; the same day's modelling of the
  masked rank through the terminal images' share, +36 to 59% bytes, was withdrawn, since that share
  is the floor's mechanism, not the mask's). Pedersen-IPA's blinding is free, so its points do not
  change.
- Hash-based (WHIR with ARC accumulation over Pasta, on the Pareto page): WHIR at 2^17 over a
  256-bit field, 128 bits, Johnson regime: 244/155/123 KiB at rates 1/2, 1/4, 1/8 with 2.7k,
  2.0k, 1.7k verifier hashes. ARC's verifier: 2*128/log2(1/rate) openings per input (256, 128,
  85), paths through a tree over W/rate; merge gates 3.7M/1.8M/1.3M at 288 per Poseidon node,
  so 600 to 1,800 step circuits at rank 13 and a prover of 6.5e11 to 9e11 word mults (Poseidon
  Merkle trees at 35K word mults per permutation). Goldilocks variant (Goldilocks3 rows:
  135/99/84 KiB at 2^17; width-12 rate-8 Poseidon at 480 gates and 7,200 word mults): 115 to
  228 KB, prover 1.4e11 to 1.9e11, merge 2.2M to 6.3M gates. Pasta/64-bit-limb hybrid
  (Pasta merge circuit, so Pasta Poseidon over packed limbs, 4 limbs per coefficient): 121 to
  244 KB, prover 1.7e12 to 2.3e12, worse than plain Pasta. Plonky3 variant: FRI over
  Goldilocks under ARC, same merge and prover as the Goldilocks WHIR variant, decider proof
  1.95x WHIR's (the WHIR paper's measured FRI/WHIR ratio at matched parameters); priced with
  Poseidon, not its default Poseidon2, and at 128 proven bits. All dominated by Akita on every
  measure; the advantage of the Pasta variant is a native Pasta field. Dominance treats native
  Pasta support as a requirement: a Pasta-native point is dominated only by a Pasta-native one.
  Binary-field family (Flock/Binius-style over 𝔽₂ with ARC, no rank): bytes from Ulrich
  Haböck's FRI-Binius optimizer (frib_optimizer.py, since 2026-10-22; before that FRI-Binius
  Table 1 at 100-bit unique decoding x1.3, 1.7x larger) at the merge's witness size, in two
  designs (pack 256 = challenge field 256; pack 64 with challenges in 𝔽₂^192), list decoding up
  to the Johnson bound, the row's grinding, and for ARC rows the decider's three first-round
  trees; prover = Flock's measured PIOP (scaled by the challenge field) + FRI-Binius's
  commitment counted operation by operation and calibrated to its Table 2 (see 2026-10-28/29);
  merge = 2 x openings x depth BLAKE3 compressions of ~2^13 AND gates (not comparable with Pasta
  gates). ARC, 192-bit, best grinding: 446/241/174/140/121/106 KB at rates 1/2..1/64, prover
  6.0e8/4.2e8/4.4e8/5.7e8/8.5e8/1.4e9, 74M..14M AND gates; recursive 340..81 KB at 2.5e9..5.1e9
  and 332M..76M witness bits. The prover is least at rates 1/4..1/8 (8x Akita Goldilocks's 5.1e7,
  whose proof is 68 KB); no 𝔽₂ row beats Akita on bytes and prover together. Zero knowledge (full
  mask, Diamond 2025/1015 = the optimizer's zk option, since 2026-10-30): ARC +63..265 KiB and
  x1.2..1.5 prover; recursive +30..115 KiB and x1.5..2.1; the upper bound. Zook-style (derived,
  since 2026-11-02): ARC +27..54 KiB at x1.00..1.03; recursive +32..61 KiB at x1.03..1.15; the
  lower estimate. The capacity conjectures were refuted in late 2025
  (SoK 2026/1367 §5.4), so conjectured WHIR sizes (36-187 KiB) do not apply. Basefold is
  subsumed by WHIR over RS codes; Zook makes hash-based zk free at the IOP level; Titan
  (DL-based, Pasta, 25 KB) is not post-quantum and larger than Ragu's IPA.
- Security floor knob on the page (128 / 150 quantum bits, ADPS16): since 2026-10-15 the
  Akita figures at 150 bits use per-variant rank factors from the 150-bit width tables in
  `work/akita-150-out/` (`RANK_SCALE_150` in pareto-model.py): 1.27 for the 128-bit field
  (the catalog's own q128/q64/q32 mix: summed ranks 121 -> 154 over the 115 weakest
  instances; 32 go 1 -> 2, one 2 -> 3), 1.16 for the 64-bit moduli (q64 and Goldilocks give
  identical tables for these cells: 185 -> 215; 12 go 1 -> 2, 17 go 2 -> 3, one 4 -> 5), 1.01
  for Pallas (117 -> 118, one instance moves). The factor scales the images' share of the
  opening, the prover's rows term, and the verifier; still not re-planned, and the rank-one
  compression maps (147 bits) are assumed to hold. The Euclidean ladder alone gave 12% more
  rows (`work/akita-pasta-rank-150.log`), the figure used before. Pedersen-IPA (about 126
  classical bits, Pollard rho on a ~2^254 group; nothing post-quantum) is shown at the 128-bit
  floor only and drops out at 150 (the user, 2026-10-15). WHIR proofs +18% at 150 bits
  (`work/whir-sweep-150.log`); ARC openings scale with the floor. pasta-proof-size.md §9
  discusses the Module-SIS cost models with references; `work/2015-046.pdf` is
  Albrecht–Player–Scott.
- Verifier work on the page (third measure "verifier work"; unit toggle word mults / microseconds at
  3e9 per second): Pedersen-IPA modelled (two 2^rank MSMs plus a scalar mult per folded commitment,
  ~49 ms at rank 13); Akita measured (paper Table 16, one thread: 4.2 ms fp128, 3.9 ms Goldilocks at
  2^27 bits, +0.4 ms per doubling; Pasta variants x4, an assumption); hash-based deciders = WHIR
  verifier hashes x native Poseidon cost (+1e6 for arithmetic; the ARC rows add the decider's two
  extra first-round trees, so WHIR over Pasta is 62 ms at rate 1/8 under ARC and 31 under
  recursion), Blake3-measured 0.7-1.4 ms; 𝔽₂ = the FRI-Binius verifier: auth + leaf hashes x BLAKE3
  native + field mults x clmuls, 0.2-1.4 ms; BitZ's Ligerito 1.3 ms-class verifier scaled by the
  extra trees in its ARC rows. Akita's small-field (p32) verifier is slower than p64/p128 at equal
  bits because of 4x the coefficients and degree-4 extension-field arithmetic in the sum-checks.
- Rank under Akita follows the application: the merge is cut into step circuits and opened as
  one batch, so its cost is nearly flat in rank (about 160 B and a dozen atoms from rank 13 to
  16 via per-circuit claims, against a few percent of prover padding). Under Pedersen-IPA the
  merge itself wants rank 14 or 15, so the application and the merge compete for the rank.

## Open

- 150-BIT WIDTH TABLES DONE (overnight 2026-10-15, 02:23 to 03:53, plus q32 at 08:11): the
  SIS width tables at a 150-bit ADPS16-quantum floor, the first half of the planner-backed
  150-bit policy agreed on 2026-10-14. Script `work/akita-150-tables.sh`; outputs and one log
  per step in `work/akita-150-out/`; `summary.txt` there has the step timings (q128 17 min,
  q64 7 min, pallas 58 min, goldilocks 8 min, q32 minutes). CSV only:
  `l2-width-table-150.csv` (four moduli) plus `l2-width-table-150-q32.csv`, and
  `linf-width-table-150-{q128,q64,pallas,goldilocks,q32}.csv`. Checked: every rejected width
  has a finite cost below 150 and every accepted width is certified at or above it. Where the
  floor binds, widths shrink 12 to 20 times at d >= 64; q64 and goldilocks have 83 small cells
  with no secure width. Over the catalog's 115 weakest instances, the summed rank grows 1.27
  (own moduli), 1.16 (q64 or goldilocks), 1.01 (pallas); the page uses these (Key numbers
  above). Estimator changes made for it, in the patch: a `Quantum150BitADPS16` variant of the
  estimator's `SisSecurityPolicy` (label, 150-bit constraint, CSV label parse); a `--policy`
  flag on `infinity_width_table`; `EstimateConfig::akita_infinity_table_for(policy)`, so that
  the proven-pruned certificate targets the policy's own floor (the production function
  proved "above 128.26" and stopped, which read as a width-7 boundary); and, for a
  non-production policy, a certificate that is non-finite or short of the target counts as
  insecure instead of stopping the table. Smoke check: q64, d=64, bound 1, ranks 1 and 2
  certify "above-target 150.26" at beta 567 up to the 4096 cap.
  RE-PLAN AT 150 BITS, STAGED (2026-10-15 morning; the user asked for it, to run on mains
  power). Instead of a second policy in the crate, the worktree `work/akita-src-150` (branch
  `pasta-widths-150` of the clone, with the patch applied) makes the single policy the 150-bit
  one: `Quantum128BitADPS16` renamed to `Quantum150BitADPS16` throughout (tag 1 kept, so the
  shipped artifacts still parse), the estimator's constraint set to 150, the Euclidean target
  to 150, and the six rank-one compression cells re-sized from the overnight tables at bound 1
  (q128: 508 -> 277 at d=8, 7077 -> 3806 at d=16; q64: 254 -> 138, 3538 -> 1903; q32: 127 ->
  69, 1769 -> 951; all still feasible at rank one, certified "above-target 150.26"). The
  runtime tables are regenerated there with the production emitters (`euclidean_width_table
  --format rust-split`, `infinity_width_table --format rust-split`; log
  `work/akita-150-out/replan/tables-rust-split.log`; done 08:53 to 10:02 on 2026-10-15), then
  the planner is rebuilt. The emitters' header comments hard-coded "128 bits"; in the worktree
  the infinity emitter now prints the policy's floor, the Euclidean emitter's constant says 150,
  and the two generated `mod.rs` headers were corrected by hand (they are outside the table
  digest, which covers the `q*.rs` files and `policy_audit.csv`; its domain string still says
  `128bit`, a namespace tag, left alone). The
  planner runs are in `work/akita-150-replan.sh`: the fp128 (and fp64) families at Akita's
  own, Pasta, and 64-bit-commitment pricings with the planner's `--catalog-report`; the
  per-K group sweeps (`fp128_dense`, final 14:1 plus K x `--precommitted-group
  fp128_dense:14:1`, 64-bit pricing, as the page's 128-bit K sweep was made) and the same in
  fp64; `catalog_reprice` over every output. Then: read the 150-bit openings per variant and
  K from the reprice TSVs (page recipe: fp128 = original_total of `fp128_dense final=14:1`
  in replan-base; pasta = pallas_total in replan-pallas; pasta_q64 = pallas_q64_total in
  replan-q64; pasta_sis = pallas_sis_total in replan-base; goldilocks = `fp64_dense` row;
  K>0 from the group runs), the rank growth from the reports, and replace `RANK_SCALE_150`
  on the page with planner-backed figures; update the page text, pasta-proof-size.md §9, and
  this file. Page bug fixed and published meanwhile (v50): with the view held, a change of
  work unit now carries the held ranges across the unit factor instead of rescaling.

- ADD BITZ (the user, 2026-10-15, after the Cambridge talk): BitZ, ePrint 2026/2141 (Bloemen,
  Garreta, Kostrzewa, Londhe, Soukhanov, Wu; code github.com/worldfnd/BitZ, MIT), a hash-based
  multilinear PCS over any finitely generated ring S with evaluation claims over another ring R
  through a homomorphism: the witness is bit-decomposed and committed packed over a binary
  field with recursive Ligerito openings through Flock, the claim over R is moved to Z by a
  random prime (prime fingerprinting), then to inner products over Z proved by the exponent
  lift (`prod ((x^gamma_i - 1) b_i + 1) = x^<gamma, b>`) and GKR grand products over the binary
  field; cost depends on the coefficient bit-length only, with range checks free. With S = Z and
  R = a Pasta field it is a Pasta-native hash-based point, the gap the page notes for the
  binary-field family. Numbers so far (search snippet only): about 50 ms prover, 3.3 ms
  verifier, 76 kB proof, MacBook Air M5 single-threaded, 21 ms on 10 threads, instance size
  not yet known. DONE 2026-10-15 evening: the user's PDF is `work/2026-2141.pdf` (ePrint's PDF
  is behind a browser challenge for this shell), text in `work/hash-based/2026-2141.txt`; also
  `work/2026-855.pdf` (Zinc+, Universal Constraint Systems, which BitZ supports and which are
  native over Pasta's F_p: integer witnesses with ideal membership modulo p, projected to a
  random ~192-bit prime field for the PIOP) and `work/2025-316.pdf` (Zinc), texts beside it.
  Model (`pareto-model.py`, families `bitz` with ARC and `bitz_rec`): a Pasta gate is 510
  committed bits (255-bit value and quotient); the merge is a hybrid circuit, Boolean hashing
  plus native GKR/PIOP verifiers (not counted); costs from BitZ Table 10 (rate 1/2, 100 bits,
  one thread, 2^20..2^31 bits; prover, verifier, non-Ligerito and Ligerito proof parts)
  interpolated in log2(bits), rate 1/8 by Table 9's ratios (Ligerito part 0.56, prover 1.30),
  Ligerito part x1.3 to 128 bits and the WHIR factor to 150, verifier with the floor, Zinc+'s
  PIOP from its Table 4 (1.6x the PCS prover on the application's share, 2 ms, 36 KB). Result
  at rank 13, rate 1/8, ARC, 128 bits: 188 KB, 3.9e8 word mults, 31M merge bits, 5 ms decider,
  on the frontier (Pasta-native). Revised the same evening with the measured scalings (BITZ
  MEASURED below): 302 KB, 3.6e8, 31M bits, 5 ms, still on the frontier; 3.8e8 after the
  overnight run's rate factor (2026-10-16). The page and
  pasta-proof-size.md §8.1 record it.
- NATIVE RECURSION FOR THE HASH-BASED FAMILIES (Quang Dao, with the user, 2026-10-15): price
  each hash-based scheme with its own recursion or accumulation scheme, not with ARC. For
  WHIR, Plonky3-style FRI, Flock/Binius64 and BitZ that is full recursive verification unless
  a scheme ships an accumulation scheme of its own: the merge circuit verifies the two input
  proofs (the measured verifier hash counts, e.g. WHIR's 2,700/2,000/1,700 at 2^17 per input,
  against ARC's 2 x openings x depth: 11,800 at rate 1/2), each step emits a full proof, and
  the decider verifies one proof. BitZ's measured verifier (Table 10) is the per-input cost in
  a hybrid Boolean circuit. Clarified by the user: keep the ARC rows and add native-recursion
  rows beside them, so that each scheme is compared with its ARC version; for BitZ price the
  recursion verifier over its binary extension natively (one constraint per F_{2^128}
  operation), since handling relations over several fields and rings efficiently is the point
  of the scheme, so its merge is the Ligerito hashing plus a small native part. DONE
  2026-10-15 evening: `pareto-model.py` has `*_rec` families beside every hash-based family.
  WHIR/FRI: the merge is two verifications at the measured hash counts (hashes at 2^17 plus
  queries per doubling), the prover 4/3 of encode-and-commit (folding factor 4), the decider
  unchanged. Ligerito (Flock, BitZ): Flock's instantiation, five levels at rates 1/2..1/32
  with 218/106/71/53/43 queries at 100 bits (linear in the floor), two variables folded per
  level (an assumption), a column of four elements per query; nodes priced as BLAKE3 for
  parity with the 𝔽₂ ARC row (Flock's implementation uses SHA-256: 3.8x the bits, half the
  throughput, for every row of these families alike). Findings: WHIR recursion is a wash at
  rate 1/8 and saves a fifth of the merge and half the prover at rate 1/2; FRI recursion costs
  about twice ARC; Ligerito recursion opens 491 columns per proof against ARC's 86 openings at
  rate 1/8, so it costs two to seven times ARC's hashing, and ARC stays the better row for
  Flock and BitZ.
- BITZ MEASURED (the user, 2026-10-15: "do BitZ first"): the paper's PoC,
  github.com/albert-garreta/BitZ-PoC (MIT, run only), cloned to `work/bitz-poc` at 8ced3b985a18
  (2026-10-04); rustup auto-installed its pinned toolchain 1.98.1; built with
  `RUSTFLAGS="-C target-cpu=native" cargo build --release --features unchecked,span-metrics
  --bin bitz` (`parallel` is a default feature of the crate, so `--threads 1` sets a
  one-thread rayon pool: the runs are genuinely single-threaded, as their RESULT lines say).
  Script
  `work/bitz-pcs-sweep.sh`; outputs `work/bitz-out/` (RESULT lines in `bitz-pcs-results.txt`,
  one log and one LaTeX table per profile). The raw sweep samples the claim prime after the
  commitment (q of 110 to 112 bits; no Round 1), Ligerito hashes with BLAKE3. On battery,
  2^25..2^27 bits, 3 reps: `custom:1:4` (100 bits, Johnson, rate 1/2) reproduces Table 10's
  bytes exactly (190,158 / 208,970 / 223,658 B) with prover 150 / 290 / 564 ms (commit 8 / 17 /
  34 more; the paper's M5: 80 / 151 / 298), verifier 4.3 / 6.2 / 10.5 ms; the GKR grand product
  is 119 / 234 / 478 ms of it, Ligerito 17 / 30 / 39. `custom:1:4:128` and `udr:*:128` are
  rejected by the validator (OOD or proximity-gap bits short of 128); `udrg:1:4:128` (unique
  decoding, fold grinding): 304 / 344 / 375 KB (Ligerito 256 / 295 / 325 KB), prover 145 / 315
  / 563 ms, verifier 5.4 / 8.6 / 12.3 ms; `udrg:3:4:128` (rate 1/8): 257 / 298 / 321 KB,
  prover 166 / 310 / 721 ms (the 2^27 Ligerito step 194 ms looks like an outlier), verifier
  5.1 / 7.5 / 11.9 ms; `secure` fails. Ratios applied to Table 10 on the page: 128 bits = 1.8x
  Ligerito bytes, 1.05x non-Ligerito, 1.27x verifier, 1.0x prover; rate 1/8 = 0.83x Ligerito
  bytes, 1.2x prover. Quang: the prover with grand-product GKR is just really expensive. Lower
  rates (the user: "they might be cheaper in proof size when committing to small values"):
  `udrg:4:4:128` (rate 1/16) gives 264 / 308 / 332 KB and prover 211 / 372 / 670 ms, so 3%
  more proof and 27% more prover than rate 1/8; rates 1/32 and 1/64 are rejected ("Ligerito
  requires inverse-rate exponent 1..4"). Rate 1/8 is the proof-size minimum. JOHNSON AT 128
  (the user: "try at the Johnson bound; there is analysis work in progress that can bring it to
  128 bits, potentially"): the validator caps the Johnson profile at the out-of-domain binding
  term, 118.7 bits at rate 1/2 and 117.7 at 1/8 with one OOD sample, and `ood_samples` is not
  a knob. `custom:1:4:118` on mains: proof 216,686 B at 2^25 and 239,634 B at 2^26 (Ligerito
  170,700 / 192,860, against 144,324 / 162,396 at 100 bits: x1.18, linear in the bits), verifier
  3.3 / 4.4 ms; but 18 to 20 grinding bits at the OOD round make the opening 46 s at 2^26, 99.6%
  of the prover, so the times are grinding; the user stopped the run at 2^27 ("a completely
  impractical grinding factor"). Projection to 128 bits at the Johnson bound, Ligerito bytes
  x1.28 over 100 bits: about 231 KB at 2^25 and 255 KB at 2^26, 24 to 26% below the
  unique-decoding figures (304 / 344 KB). The rows keep the certified unique-decoding numbers;
  the projection is in the text. Grinding plans (decoded from the RESULT lines' Ligerito
  JSON, per level: fold grinding, query grinding, queries): `custom:1:4` at 100 bits 12/16/183,
  9/16/90, 6/16/60, 3/16/45 (378 queries); `udrg:1:4:128` 16/0/309, 14/0/190, 12/0/156,
  10/0/143 (798 queries: the unique-decoding regime's doubling, the loose analysis);
  `udrg:3:4:128` 19/0/155, 16/0/141, 14/0/135, 12/0/132; `custom:1:4:118` 30/16/222,
  27/16/109, 24/16/72, 21/16/54. The user: grinding at 2^27 or above is not a configuration
  we would deploy and only shows as needed because the security analysis is loose, so the
  118-bit Johnson profile is out of scope; the overnight run keeps the profiles at 16 to 19
  bits. OVERNIGHT RUN launched 2026-10-15 late evening on mains (USB-C, not the Apple
  adapter): `work/bitz-overnight.sh` (the rebuild was a no-op, `parallel` being default-on;
  `custom:1:4`, `udrg:1:4:128`,
  `udrg:3:4:128` at 2^25..2^28, threads 1 and 10, 5 reps, cooldowns), outputs in
  `work/bitz-out/overnight/` (results.txt, summary.txt). DONE in 8 minutes (23:03 to 23:11
  BST, mains throughout). Single thread, 100 bits: prove 103 / 197 / 380 / 696 ms at 2^25..28
  (commit 6 / 11 / 23 / 49 more; the paper's M5: 80 / 151 / 298 / 537), so this M4 Max is 1.3x
  the paper on one thread; ten threads: 25.5 / 39.8 / 71.4 / 118.6 ms (the paper: 28.3 / 48.6 /
  87.2 / 153), a 4 to 5x speedup. Ratios: 128 bits (udrg:1:4) costs the prover 0.94 to 1.02x,
  the Ligerito bytes 1.77 to 1.88x, the verifier 1.12 to 1.25x (set 1.17; was 1.27); rate 1/8 at
  128 bits: Ligerito bytes 0.82 to 0.84x, prover (prove + commit) 1.19 to 1.31x (set 1.25; was
  1.2), verifier the same. The 2^27 rate-1/8 Ligerito step is 133 ms on mains (191 at 2^28,
  36 at 2^26): a real rise at that size, not an outlier. At 2^28 the non-Ligerito proof part
  jumps from 50 to 84 KB (more mu_j values), as in Table 10. Model and page updated. TO DO
  on mains: rerun with `RUSTFLAGS="-C target-cpu=native"` single- and multi-thread (build with
  `--features unchecked,span-metrics,parallel`, run `--sweep-threads 1,10`), repeat the 2^27
  rate-1/8 cell.
- ZERO KNOWLEDGE FOR WHIR (the user, 2026-10-15: "zk is not free for WHIR/Zook at the PCS
  level"; "Plonky3 does have zk for WHIR so it should be possible to quantify the difference"):
  Plonky3 cloned to `work/plonky3-src` (commit f98331687e47, 2026-10-13, MIT or Apache-2.0, run
  only, no dependency taken); its `whir/src/pcs/zk/` composes 2026/391 into `HidingWhirPcs`
  and `whir/benches/zk_overhead.rs` measures it. Run on battery (57%), single core, filter
  `whir_zk_overhead`, log `work/plonky3-zk-overhead.log`: KoalaBear with a quintic extension,
  folding 4, rate 1/4, 100 bits per phase under the capacity bound, 16 bits of grinding, masks
  `ell_zk` 16 at rate 1/32. Proof 30,914 B plain against 103,583 B zk at 2^16 (3.35x), 37,490
  against 110,139 at 2^18 (2.94x): an additive 73 KB. Prover 45.8 against 78.6 ms at 2^16,
  182.3 against 205.1 ms at 2^18: an additive 23 to 33 ms, 12% at 2^18. The hiding security
  report lists the mask groups (sumcheck masks per round, message length 16, 21 spot checks
  each). The octic 128-bit group of the benchmark panics at its config (RandomnessExceedsSlack),
  unrelated. Modelled on the page: ZK rows for the WHIR and FRI families (ARC and recursive)
  add 73 KB x floor/100, a prover factor 1 + 0.125 x 2^(18 - log elems), and 1,300 x floor/100
  hash checks per proof to the decider and the recursive merge; the ARC merge unchanged. Flock
  and BitZ are succinct-only by their papers and drop out of the ZK view. Published as v53; the
  user: "that now looks how Quang expected". RERUN DONE on mains with the native CPU flag
  (`cd work/plonky3-src && RUSTFLAGS="-Ctarget-cpu=native" ~/.cargo/bin/cargo bench --bench
  zk_overhead -p p3-whir -- whir_zk_overhead`, log `work/plonky3-zk-overhead-mains-native.log`;
  the first run, on battery and without the flag, lacked it, as the user asked about: the WHIR
  sweep lacked it too, BitZ's build had it; only timings are affected): bytes identical; prover
  30.7 against 53.0 ms at 2^16 and 121.1 against 139.5 ms at 2^18, an additive 19 to 22 ms,
  15% at 2^18 (12% on battery); `ZK_PROVER` set to (0.15, 18).
- AKITA'S BINARY-SOURCE COMMITMENT (the user, 2026-10-15: "see the open PRs"): LayerZero-Labs/akita
  PR #229 `feat(labinius): polynomial commitment for binary and prime evaluation claims`
  (Quang; crate `akita-labinius-pcs`, feature `labinius`, off by default; spec saved as
  `work/akita-labinius-pcs-spec.md`, PR bodies in `work/akita-prs-labinius.txt`), with #230
  (faster root opening kernels, opening 23 to 34% faster) and #240 (commit and open dense
  polynomials from signed integer blocks, i8/i16 sources without a field lift). The PCS commits
  a binary source (2^22 cells of 128-bit words at the sample geometry, fold width 2^8) by the
  LaBinius root reduction of #228 and opens, with one nested Akita grouped proof, a binary claim
  (multilinear evaluation over a binary host field F128 or F192), a prime claim (a linear
  functional of the committed bits over the proof field: `Family64` = Prime64Offset59 with Ext2
  challenges, `Family128` = Prime128Offset275), or both. Non-hiding. Sample at 2^22 cells (2^29
  bits), 16-core M4 Max, parallel: proof 91 to 104 KB (reduction 20 to 30 KB, nested Akita
  proof 70 to 73 KB), commit 0.06 s, open 0.53 to 0.67 s (0.37 to 0.48 s after #230), verify 14
  to 25 ms; commitment 343 bytes. Catalogs cover cell logs 16, 18, 20, 22 (2^23 to 2^29 bits);
  2^24 cells is not supported. Open obligations per the PR: knowledge extraction across fold
  challenges, the SIS reduction at the admitted rank, Fiat-Shamir of the composition, frontend
  soundness. Relevance: the lattice backend for bit-decomposed witnesses (Flock-style Boolean
  circuits, or BitZ's arithmetization); the prime claim is over a fixed proof prime, while
  BitZ's and Zinc+'s lift from Z needs a random prime, so a Pasta-native combination is the
  future-work item below, not a drop-in. Not on the page yet: placement to be agreed.
- BITS OVER AKITA, THE DRAFT FRONTEND (the user, 2026-10-15 evening): `work/main3.pdf`,
  "Efficient Booleanity Checking via Structured Modular Projections", internal research
  draft of 2026-09-23 (treat as provisional, may have errors; text in
  `work/hash-based/main3.txt`). The user: "the point is that you can do the boolean check
  over a large field, and then you don't need GKR for exponentiation as in BitZ." Idea: a
  committed bit table over F_q (q = 2^64 - 59) is certified Boolean by sum s(s-1) = 0 in F_q
  plus an integer norm bound Ex < Q0 with Q0 + sqrt(n Q0) < q (Theorem 1), the bound supplied by
  a structured random projection (four independent tensor chains, 160 revealed coordinates,
  balanced-ternary coefficients from AES counter mode) with certified error 2^-136 conditional
  on CertifiedJL's modular estimates. §6 (M4 Max, one thread, 2^27 bits): projection prover
  113 ms (packing 5.9, sampling 0.2, forward projection 60.8, sumcheck 45.9), the optimized
  conventional Booleanity sumcheck (histogram startup) 438 ms; verifiers 0.85 vs 0.023 ms (the
  projection verifier scans 3.1M sampled coefficients); payloads 2,592 vs 1,744 B uncompressed;
  no PCS opening, no hiding; not production Akita/Aerie times. Modelled as family `bits_q64`:
  255 one-bit digits per Pasta value over the page's `pasta_q64` accounting (same decoupled
  commitment, same open soundness), plus the check at 2.5 (projection) or 9.8 (sumcheck) word
  mults per bit, payload bytes, verifier ms, and merge gates 3,000 (sumcheck) or 3.1M
  (projection, the coefficient scan in-circuit); zk=False. Result at rank 15, 128 bits: 88 KB,
  prover 6.6e8 / 8.4e8, merge 27K / 3.1M gates, decider 11 ms; against pasta_q64 (83 KB,
  2.0e8, 24K) dominated, since three times the digits are committed and then checked; against
  BitZ (302 KB, 3.6e8, 31M-bit merge) 3.4x smaller proof and 1000x smaller merge for 2x the
  prover. Its case is a Boolean or hash-heavy application with free range checks, not the
  Pasta-arithmetic recovery circuit. The user renamed the family "BitZ over Akita". Quang: we
  are likely overestimating this prover, possibly because the (loose) security analysis
  assumes too much grinding; the page and the write-up now call the prover an upper bound. To
  revisit when the analysis tightens: the rows term (567 at the 64-bit modulus, the
  estimator's unmasked collision bound) and whether a binary source needs that rank. The user
  corrected "which the Ironwood recovery circuit is not": it is hash-heavy. ZIP 2005's cost
  section (`~/olddaira/zips.pristine/zips/zip-2005.md`, "Cost"): 7 BLAKE2b-512 compressions
  (3 multiplexed between H^rivk_ext and H^ask + H^nk + H^rivk_legacy, 1 H^rivk_int, 1 H^psi,
  2 H^rcm), 1 Commit^ivk and 1 NoteCommit (Sinsemilla), 1 fixed-base and 1 variable-base
  full-width Pallas scalar multiplication, 1 Merkle path check plus 1 MerkleCRH, and 1 BLAKE3
  compression in SoK^qsk; "the expensive parts are the 7 BLAKE2b compressions". With UCS the
  integer arithmetic simulates F_p efficiently. The user: the plot primarily considers the
  cost of recursion, since that is easier to estimate and every designer cares about it,
  whereas which other circuit to benchmark is hard to agree on, being application-dependent;
  the page text now says so. TO DO: cost the recovery circuit per component
  in the bit arithmetization (hash bits per BLAKE2b compression in a Flock/BitZ-style
  arithmetization, integer-simulated Pallas arithmetic with quotients) and compare with its
  Pasta-gate cost, instead of the page's "2^rank gates at 255 bits each".
- Quang (2026-10-15): as future work it might be possible to combine BitZ's arithmetization
  features (bit-decomposed witnesses, claims over any ring through a homomorphism, free range
  checks, the UCS constraints of Zinc+) with a lattice backend such as Akita, in place of the
  binary-field hash-based commitment. Not modelled; a note for pasta-proof-size.md's
  conclusions.
- Page bug fixed 2026-10-16 (v58): with "hold the view" off, the 2D axes autoranged to the
  plotted points with no margin, so a lone frontier point at the data's edge (BitZ with ARC
  under "verifier work", collapse on, per-family off) sat on the right border and was easy to
  lose or clip; the user read it as a Pareto collapse. The 2D view now takes the same padded
  ranges over the plotted points as the 3D view. Diagnosed by driving the page in headless
  Chrome with puppeteer-core (`work/pup/probe.mjs` reports ranges and the BitZ point per
  state, `work/pup/shot.mjs` screenshots; `work/pup/` holds the scratch npm install).
- The Pareto page is published as a private artifact at
  <https://claude.ai/artifact/CrW3rrJ8D7gUAk27y92LLm>; after changes, run `python pareto-model.py`
  and republish to that URL.
- Decoupled-modulus design needs the relation rows with quotients and a soundness write-up.
- ZK note open points 1-9 (randomizer claim, trace blinding, child data, one-fold theorem, ...).

## 2026-10-21: rate and grinding sweep for Ulrich (Shielded Labs)

Questions relayed by the user: (1) "86 openings per input is more than needed in the list
decoding regime" (true up to capacity, 43 at rate 1/8, but those conjectures are refuted; the page
is at the Johnson bound); (2) "you need a larger field than 128 bits to go up to the Johnson
bound, but then significantly fewer samples" (true: unique decoding needs 154 at rate 1/8 against
86 at Johnson; the page's ARC rows over Pasta and Goldilocks-cubic are already at Johnson, the
𝔽₂/BitZ rows are in the unique-decoding regime because F_{2^128} cannot reach Johnson at 128 bits);
(3) grinding in the query phase: t = 2(λ − g)/log2(1/ρ); the page's ARC count is ungrinded while
the WHIR measurements carry 20 bits, an inconsistency to fix; the user: choose g so that the
prover cost does not appreciably rise; (4) "rate 1/32, 16 bits of grinding, 256-bit field: how
much smaller are the proofs?" MEASURED with the reference implementation (`work/whir-src`,
`work/whir-rate-pow-sweep.tsv`, Field256, 128 bits, Johnson, folding 4, --reps 5): at 2^17,
rate 1/8 with 20 bits reproduces the page's 122.7 KiB (76 first-round samples); rate 1/32 with
16 bits is 97.7 KiB (47 samples), −20%; with 20 bits 93.4 KiB, −24%; rate 1/64 with 16 bits
89.4 KiB, −27%. Verifier hashes 1.7k → 1.5k. The reference prover (Blake3 trees) goes 58 → 151
ms (3×) at rate 1/32 and 292 ms at 1/64. Grinding cost in that prover: 20 bits adds about 10
ms at 2^17 (58.5 against 47.8 at rate 1/8), 16 bits about 1 ms. At 2^18: rate 1/32, 16 bits,
101.5 KiB (slope 3.8 KiB per doubling). ARC openings per input at rate 1/32 with 16 bits:
2·112/5 = 45 against 86, merge hashing per input 45 × 28 levels = 1,260 against 86 × 26 = 2,236,
−44%, at four times the accumulation prover's encoding and hashing. Not yet on the page: rates
1/16 to 1/64 and a grinding knob for ARC (`arc_openings`), offered to the user.

## 2026-10-21, later: the page updated for rates and grinding

`pareto-model.py` now loads `estimates/whir-sweep-grind.tsv` (both fields, rates 1/2 to 1/64,
maximum proof of work 0/16/20/24 bits, 2^17 and 2^18, 128 bits, Johnson, --reps 3; the prover_ms
column is noisy at 24 bits and two cells are blank, unused). `RATES` has six rates for the WHIR,
FRI, Goldilocks and hybrid families (ARC and recursive rows); 𝔽₂ and BitZ keep their rates.
`GRINDS = (0, 16, 20, 24)`, default 16 (the user: a grinding amount that does not appreciably
raise the prover; for the BLAKE3 families 20 bits is about half a merge's prover). Hash-based
points carry `grind`; `arc_openings(rate, floor, grind) = ceil(2 (floor − grind) / log2(1/ρ))`;
the prover adds 2^g evaluations of the family's Merkle hash per merge (`grind_prover`,
BLAKE3 at 200 word mults), the merge gates one check per input; WHIR's sizes and verifier
hashes come from the sweep at the selected grinding (`whir_meas`). Template: a Grinding radio
group, the filter and listener, the openings paragraph (224, 112, 75, 56, 45, 38 at 16 bits),
the knobs bullet, a new Grinding paragraph after Security floor, the proof-bytes bullet, and the
hash-based families paragraph's ranges (108 to 332 KB, 16 to 700 times Pedersen-IPA's prover,
0.6 to 3.2 M merge gates, 20 to 140 times Akita's). Loop nests re-indented to four spaces. At
rank 13, grinding 16: rate 1/8 157 KB, 1.09 M gates, 7.8e11; rate 1/32 118 KB, 0.69 M gates,
2.0e12. Republished to the same artifact URL.

Addendum, same evening: the user saw a prover minimum between 16 and 20 bits. Evaluated at every
integer g with the model (prover = circuits × per-coefficient + 2^g × native): the minimum is
at 17 (rate 1/8) or 18 (rate 1/32) for both Pasta and Goldilocks WHIR, shallow (within a
percent from 16 to 20); mechanism: a bit of grinding removes about one opening in a hundred,
the grinding doubles, crossing where 2^g permutations are about one percent of the prover.
Measured sizes at 8, 12, 17, 18, 19, 22 bits too, and every setting at 2^20 (the TSV has 10
settings × 6 rates × 2 fields × {17, 18, 20}; 17 and 19 bits have no prover_ms). `GRINDS` is
derived from the TSV; `whir_meas` takes the slope over the three doublings to 2^20, which
removed the non-monotone sizes (a one-doubling slope carried noise five doublings out) and
RAISED every hash-based row's bytes, since a folding round is added every two doublings: rate
1/8 pow 20 measures 122.7 / 128.0 / 149.5 KiB at 2^17 / 2^18 / 2^20, about 9 KiB per doubling
against 5 over the first. The page's default is now "best per row" (`grind="auto"` points: the
measured setting with the smallest prover, labelled "{g}-bit grinding"; the frontier pass runs
per setting), a `<select id="grind">` with the fixed settings beside it. Choices at 128 bits,
no ZK: Poseidon families 17 to 20 (mostly 18), BLAKE3 families 12 to 16. Rank 13 at best per
row: rate 1/8 177 KB, 1.07 M gates, 7.7e11; rate 1/32 133 KB, 0.67 M, 1.9e12. Text ranges:
118 to 365 KB, 16 to 650 times Pedersen-IPA's prover, 0.6 to 3.2 M gates, 20 to 140 times
Akita's. pareto.html is 8.2 MB (17,914 points). Republished to the same URL.

## 2026-10-21, night, finished 2026-10-22: Ulrich's FRI-Binius optimizer in the model

State at the end of the night session (the integration itself is the last bullets):
- `frib_optimizer.sage` is Ulrich Haböck's script (given to the user). `frib_optimizer.py` is my
  port: `^` → `**`, Sage's log/ceil/sqrt → math, plus ONE extension, `field_bits` (default 256) in
  `CAT_bits` and `optimize` (sets FIELD_BYTES = field_bits/8 and the agreement bound). Run with
  the Sage env's python: `~/miniforge3/envs/sage/bin/python frib_optimizer.py --w 25 --rate 3
  --grind 16`. Log of the first runs: `work/frib-optimizer.log`. Ulrich: ignore the zk option
  (Ligerito can take the Zook randomisation at negligible size).
- What his model is: witness of 2^w bits packed into GF(2^256) (2^(w−8) felts); 128 bits of
  security; queries t = ceil((grind − λ)/log2 α) with α = (1 + 1/(2m))·√ρ in the list regime
  (Guruswami–Sudan multiplicity m from the list size, default 2^15) or (1+ρ)/2 for unique
  decoding (list 0); the correlated-agreement term CAT = 5·list_bits − log2 3 + n − F (BCHKS25
  simplified; BCIKS20 n − F for unique decoding) with n = w + rate_bits must be ≤ −λ; folding
  schedule optimised for the compressed proof (expected multiproof hashes ≈ Merkle caps).
- COMPARABILITY CHECK (the user asked): same witness (2^17 elements of 256 bits = 2^25 bits),
  128 bits, Johnson/list regime, 256-bit field, same grinding: his queries are within 1–5 of the
  WHIR reference implementation's first-round samples at every rate and grinding (e.g. 75 vs 79
  at rate 1/8, 16 bits), his compressed sizes 10–13% below WHIR's measured (113 vs 127 KiB at
  rate 1/8; 82 vs 98 at 1/32), his CAT margin 152–165 bits. Unique decoding at rate 1/8, 16
  bits: 135 queries, 181 KiB — matches the page's OLD 𝔽₂ basis (FRI-Binius Table 1 at 100 bits
  unique decoding ×1.3 = 194 KB). So his model is at the WHIR rows' level, 1.7× below the old 𝔽₂
  rows.
- FIELD SIZE (the user asked about 128–256): with n = w + rate_bits as his check counts it, at
  2^25 bits, 16-bit grinding: 128 bits not reachable at 128-bit security in any regime (CAT
  alone ≈ 100 bits; hence FRI-Binius at 100, BitZ at 118); 160: list regime only at rate 1/8
  (list 2^1, 88 queries, 101 KiB), unique decoding elsewhere (115–123 queries, 137–144 KiB); 176:
  lists 2^3–2^4, 81/62/50/41 queries, 99/85/75/67 KiB at rates 1/8..1/64; 192: lists 2^6–2^7,
  76/57/46/39 queries, 98/82/73/68 KiB — the SMALLEST (opened values 24 B, queries within one of
  256's), and three 64-bit words (the user: still efficient on 64-bit processors); 224: 105/89/
  77/71; 256: 113/95/82/75. At 2^27 bits rate 1/32: 192 → 92 KiB vs 256 → 106. Caveat: at 192
  the CAT margin is 129–133 bits (at the target), at 256 it is ~152 (25 bits of slack).
- PAGE INTEGRATION, DONE 2026-10-22 (the first attempt, a replace script, failed on its anchor
  and wrote nothing; the edits were then made directly). `pareto-model.py` imports
  `frib_optimizer` (Nix python finds it beside the script; Pyright's "could not be resolved" is
  noise). `frib_at(w, rate_bits, floor, grind, field)` (cached) takes the largest list ≤ 2^15 with
  `frib.CAT_bits(w + rate_bits, lb, field) ≤ −floor` (his check, n = w + rate_bits) and runs
  `frib.optimize` at it; it returns (compressed bytes, queries, authentication hashes = the
  uncompressed auth bytes / 32, lb). `frib_proof(bits, rate, floor, grind, field)` interpolates
  in log2 between the whole sizes around w = log2(bits) − log2(field) + 8: the optimizer
  counts 2^(w−8) elements, and 192-bit packing has 4/3 the elements of 256-bit, so 192 is
  evaluated 0.415 doublings up (the night's 98 KiB at w = 25 becomes ~100 KB in the row); the
  queries and the list are the larger size's. Flock ARC rows run over GRINDS × FLOORS × RATES
  (now to 1/64, not 1/2..1/8) × F2_FIELDS = (192, 256): bytes = proof + instance, verify = auth
  hashes × BLAKE3_NATIVE + 1e6, `field` in the point AND in `grind_key` (else "best per row"
  keeps one packing, since the prover does not depend on the field); label "rate, F-bit
  packing, list 2^lb, t queries, openings/input, BLAKE3, AND gates". The merge (`f2_merge`) is
  unchanged: ARC openings, tree depth the same since the leaves are 256 bytes either way.
  flock_rec rows likewise over GRINDS, with `f2_rec_merge(floor, grind)`: Ligerito's queries
  now scale with (floor − grind)/100 (linear in the security level, Remark 10) plus the
  grinding check per input, so "best per row" finds a real minimum at 16 bits instead of 0 bits
  (the first run picked 0 because the rec prover did not see the grinding at all). `FRIBINIUS`
  and the 1.3× and WHIR_SCALE on 𝔽₂ bytes are gone. BitZ's Ligerito use is untouched (its
  numbers are its own measurements).
- RESULTING 𝔽₂ ROWS (floor 128, header 2, best per row = 12 bits at rates 1/4..1/64, 16 at 1/2):
  ARC, 192-bit: 257/144/105/84/71/64 KB at rates 1/2..1/64 (256-bit: 285/159/115/92/79/69 KB),
  lists 2^7 (2^6 at 1/64) against 2^15 at 256 bits, queries within one of each other, prover
  3.4e8..6.6e7, merge 74M..15M AND gates, verifier 0.4–1 ms. Recursive (16 bits), 192-bit:
  306/187/143/119/103/93 KB, prover 7.8e8, 173M witness bits, Ligerito 1.3 ms. NEW CONCLUSION:
  rate 1/64 with 192-bit packing (64 KB, 6.6e7, 15M AND gates) is on the post-quantum frontier:
  below Akita over Goldilocks's 68 KB (prover 5.1e7) on bytes at 1.3× its prover; every other
  𝔽₂ row stays dominated. Said on the page in the "Binary-field systems" paragraph.
- PAGE TEXT: the "Binary-field systems" paragraph (rewritten in the night) now matches the
  model; its merge range is "14 to 74 million from rate 1/64 to 1/2"; the "Verifier work" bullet
  splits the 𝔽₂ family into ARC rows (the optimizer's hashes) and recursive rows (Ligerito);
  the lede was stale (the user) and now lists the families (five Akita variants, WHIR ×3,
  Plonky3-style FRI, the 𝔽₂ family, BitZ, each with ARC and recursion, BitZ over Akita as a
  draft), the selectable rate, grinding, floor and zero knowledge, and the Pasta requirement;
  the model's docstring likewise. Republished to the same URL on 2026-10-22 (version 61).
  SUPERSEDED on 2026-10-29 by the entry below: the 64 KB frontier point is gone.

## 2026-10-28/29: a realistic 𝔽₂ cost model, the 192-bit design, and the ARC decider's three trees

Ulrich asked what the page assumed about GF(2^192) arithmetic (version 61 charged nothing: the 𝔽₂
prover was Flock's throughput per merge hash, the verifier a flat 1e6 for arithmetic), then, on
2026-10-23 about version 61, that the 𝔽₂ recursive prover did not grow with lower rates and that
the ARC decider's opening proof must deal with several Merkle trees (the current witness and the
accumulation polynomials), and that a stand-alone FRI-Binius at 2^25 bits and rate 1/64 is about
66 KiB (the model: 67 KB at the merge's 14M bits, 16-bit grinding). The user: use a more realistic
cost model; generalise the optimizer rather than apply ad-hoc adjustments, where the adjustment has
a principled argument. Changes:
- `frib_optimizer.py` now has three extensions, documented in its docstring: `field_bits` (the
  challenge field: agreement bound and later rounds' element size), `first_bytes` (opened bytes per
  256 witness bits in the first round: 32 under ANY packing, since the first oracle is the packed
  bits themselves), `first_trees` (separately committed oracles opened in the first round; the
  schedule is optimised with that cost).
- 192 bits is NOT ruled out. I first said the power-of-two degree ruled it out; the user corrected
  me: the degree 2^kappa gives the packing its sub-hypercube structure and the tensor algebra its
  symmetry, it is not a soundness condition (2024/504 §1.2: "We write 2^kappa for the degree of L
  over K, which we assume is a power of 2"; §1.3 "ring-switching works for any such field
  extension"). The design modelled: pack bits into 𝔽₂^64 (kappa = 6, ring switching as written),
  draw the folding and sum-check challenges from the cubic extension 𝔽₂^192, the field the
  agreement bound sees, as Plonky3 pairs a base field with an extension; it needs the ring-switching
  sum-check restated over L tensor 𝔽₂^64, which the paper does not write down. Since every design's
  first round costs opened bits / 8 per query, the 64/192 sizes equal the night's dense-192 figures
  up to the arity granularity; the later rounds' elements are 24 B against 32. `F2_DESIGNS = {256:
  pack 256, 192: pack 64}`; labels "256-bit field" / "64-bit packing, 192-bit field".
- Cost model (`f2_ops`, `f2_piop`, `f2_prover`, `f2_verify`; the comment block above them in
  pareto-model.py is the documentation). Unit: word multiplications, a 64-bit clmul as one.
  CLMULS = {128: 4, 192: 7, 256: 11} per field multiplication (Karatsuba over 64-bit limbs plus the
  reduction), mixed products one clmul per limb pair; XOR_WEIGHT 1/8; the NTT with 4 butterfly
  stages saved (the paper's interleaving, §5); BLAKE3 at 200 per compression. PIOP = Flock's
  measured 82,100 compressions/s less its PCS (Table 5, BLAKE3: witness gen 5%, zerocheck 37.3% +
  lincheck 9.1%, PCS commit 24.4% + open 24.3%), the zerocheck+lincheck scaled by 1 + (c_L/c_128
  - 1)/2: HALF the PIOP's work assumed to scale with the field's multiplication cost (an
  assumption, stated on the page). PCS commit = NTT + first tree; open = ring-switch XORs (2N x L/64
  words) + sum-checks (7 x packed coefficients x c_L: tensor expansion, ring-switch sum-check,
  BaseFold sum-check) + folds (first step over the packing field, then L x L) + folded trees;
  interpolated geometrically between whole w. Calibrated to FRI-Binius Table 2 (2^28 bits, rate
  1/2, 𝔽₂^128, SHA-256 Merkle, folding factor 4, 100-bit unique decoding, single-threaded on a c7i
  Xeon with AVX-512 and CLMUL: commit 144 ms, open 160 ms) with a hand-built schedule of ell = 2
  per round: F2_SCALE = (1.11, 1.70). ARC step prover = PIOP + k_c (NTT + 2 trees) + k_o (ring
  switch) + grinding; recursive = PIOP + k_c (NTT + tree) + k_o (switch + folds) + grinding.
  Verifier = (auth + opened/64 + grind check) x 200 + field mults x c_L, with field mults = 2 l'
  2^kappa (ring switching, the paper's Remark 3.4) + t x sum 2^ell (folds) + 6 l'. The recursive
  merge now verifies the step's own FRI-Binius proof: hashes x 8192 + field mults x KARATSUBA_ANDS
  {128: 3^7, 192: 6 x 3^6, 256: 3^8} AND gates, replacing the Ligerito verifier for this family
  (BitZ keeps Ligerito); the 2^kappa = 256 factor makes the 256-bit design's recursive merge 263M
  bits against 116M at 192 (rate 1/8). `f2_merge` (the ARC merge: openings x depth) is unchanged.
- Sanity check: at 2^25 bits, rate 1/2, 256-bit, an ARC step is 3.0e8 against Flock's whole
  measured pipeline, 1.5e8, at its own rate 1/2 over 𝔽₂^128; the PIOP alone is 1.4e8 after the
  field scaling.
- The ARC decider's three trees (Ulrich): at the root nobody has yet combined the two child
  accumulators with the root's own witness, so the decider's batched proof opens three oracles in
  its first round, each under its own root (cheaper than a separate accumulation check plus a
  stand-alone proof, which would open four). 𝔽₂: `first_trees=3` for ARC rows, 1 for recursive.
  WHIR/FRI: `whir_extra_trees` adds, per extra tree, first_samples x 16 elements x 32 or 24 B of
  leaves plus the paths as a pruned multiproof,
  `frib.expected_multiproof_hashes(height, first_samples)` x 32 B (the user, 2026-10-29: assume
  pruning of path segments or a Merkle cap; my first version counted full paths, 177 -> 362 KB at
  rank 13 rate 1/8, which the user questioned), x size_factor, to the measured stand-alone bytes,
  and the same hashes plus the leaf permutations to the verifier's hashes (post hoc, since those
  sizes are measurements; `first_samples` is now loaded from the sweep TSV; WHIR_FOLD 16 = the
  reference implementation's default folding factor). The user: pruning counts as a design change if
  the implementation does not do it. Checked: the WHIR crate at the sweep's revision prunes already
  (`src/protocols/merkle_tree.rs`, `opening_sibling_indices` merges neighbouring branches and sends
  no hint for them; the verifier mirrors it), so the measured sizes are pruned multiproofs and the
  extra trees priced the same way are not a design change for WHIR. The 𝔽₂ rows use the optimizer's
  own Merkle-cap accounting (Ulrich's expected multiproof hashes); BitZ's extra is a share of its
  measured Ligerito bytes, so pruning cancels in the ratio. BitZ ARC: the Ligerito part x (1 + 2 x
  the first level's share of columns and paths, `ligerito_first_share`), the verifier likewise as a
  bound. Effect: WHIR ARC at rank 13, rate 1/8: 177 -> 326 KB (362 with full paths); the recursive
  rows (one stand-alone proof) are a little over half the ARC rows' bytes; the WHIR-over-Pasta ARC
  verifier 62 ms at rate 1/8 (31 under recursion).
- Not changed, noted for later: the merge circuits price ARC as "t openings per input" x 2 inputs
  (ARC, ePrint 2024/1731, §1: "t = 2 lambda / log(1/rho) Merkle path openings per input"); whether
  the step's own witness oracle and the output accumulator add in-circuit openings was not
  re-examined.
- RESULTS (floor 128, header 2, best grinding per row). 𝔽₂ ARC, 192-bit: 446/241/174/140/121/106
  KB at rates 1/2..1/64, prover 6.0e8/4.2e8/4.4e8/5.7e8/8.5e8/1.4e9, merge 74M..14M AND gates,
  verifier 0.25-1.4 ms; the 256-bit design about a tenth larger and costlier. Recursive, 192-bit:
  340/182/131/106/92/81 KB, prover 2.5e9..5.1e9, merge 332M..76M bits; 256-bit: 398..101 KB,
  4.0e9..1.25e10. The 2026-10-22 "frontier point" (64 KB at 1.3x Akita Goldilocks) is GONE: with
  the three trees and the real prover, the smallest 𝔽₂ ARC proof is 106 KB at 1.4e9, 27x Akita
  Goldilocks's prover. 𝔽₂ rows still show on the post-quantum frontier through the accumulation
  measure (40 atoms against Akita's 150-230). WHIR-type ARC rows are now 171 KB-1.3 MB (whir
  197-831 KB).
- Page prose updated: lede unchanged; "Which third measure" (verifier range), "The hash-based
  families" (197-831 KB, the three trees, 226 vs 326 KB, Goldilocks a sixth), "ARC against each
  scheme's own recursion" (proofs now differ; recursion's proof a little over half of ARC's; the 𝔽₂
  family's own recursion), "Verifier work" (13/62 ms ARC, 7/31 recursion; 𝔽₂ 0.2-1.4 ms; BitZ
  scaled), and the 𝔽₂ paragraph (two designs, the ring-switching degree, the cost model, the prover
  and proof ranges). Republished to the same URL on 2026-10-29. The 2024/504 and Flock texts
  extracted for this are work/2024-504.txt, work/flock.txt, work/arc.txt.
- 2026-10-30, ZERO-KNOWLEDGE ROWS for the 𝔽₂ family. The user asked whether zk can be added to
  FRI-Binius, by what scheme, and whether we can price it with confidence; then "add the
  defensible ones". Two routes. (a) The full mask: Diamond, "Zero-Knowledge Polynomial Commitment
  in Binary Fields" (ePrint 2025/1015), which is the optimizer's zk='true' option (a mask
  polynomial of witness size under the same root, an init round opening witness and mask at the
  t positions, the commitment doubled; Zook classes it as "overhead at least 2"): priceable with
  reasonable confidence from the optimizer and the cost model. (b) Zook-style (Chiesa, Fenzi,
  Weissenberg, ePrint 2026/391: o(1) overhead, zk sum-check and code-switching IORs, code-agnostic;
  VEIL, Dalal, Hemo, Rabinovich, Rothblum, ePrint 2026/683, is the other route Flock names): NOT
  priceable: the one data point is Plonky3's HVZK-WHIR at 100 bits over KoalaBear's quintic
  extension with WHIR-tuned masks, and scaling it (elements, queries) to FRI-Binius gives ~100-120
  KB additive, MORE than the full mask's bytes, which shows the transfer is untrustworthy. BitZ /
  Ligerito: the classic random-rows zk is cheap, but there is no anchor; BitZ still drops out.
  Added: zk=True rows for flock and flock_rec in both designs. `frib_at(..., zk)` passes zk to the
  optimizer, takes the fold rounds without the init round for the operation counts, adds t field
  multiplications for the combination; `f2_prover(..., zk)` doubles the witness commitment (NTT
  and tree) for the mask; the optimizer's init round is multiplied by `first_trees` (the mask
  round opens each of the ARC decider's three oracles). Results (floor 128, header 2, best
  grinding): ARC 192-bit zk 718/388/280/225/194/171 KB at rates 1/2..1/64 (+265..+63 KiB over
  plain), prover x1.20..x1.52; recursive 192-bit zk 458/247/178/144/121/111 KB (+115..+30 KiB),
  prover x1.5..x2.1 (the commitment dominates the recursive prover). The page's zero-knowledge
  paragraph describes the rows, the upper-bound status, and the two caveats (the ring-switching
  reduction's revealed partial evaluations need their own mask, unwritten; the ARC merge is left
  unchanged, as for WHIR). Republished 2026-10-30.
- 2026-10-30, ZOOK FOR FRI-BINIUS WORKED OUT (the user: "why do the 𝔽₂ zk rows grow so much when
  Zook claims o(1); work out whether Zook's spot checks could be cheaper for FRI-Binius than
  Plonky3's parameters make them for WHIR"). Read Zook §2.2-2.7, §8, §10 (work/zook.txt). Its
  structure: (1) the main oracle is a zk ENCODING of the code (r random coefficients per
  interleaved piece, r >= the queries t; free in bytes, fits the witness padding); (2) the sumcheck
  is masked with k small masks per k-round reduction (one per variable; univariate of degree <
  l_zk), encoded in a zk code C_zk at a low rate and committed as oracles, each queried t_zk
  times, with t_zk from (1 - delta_zk)^t_zk <= 2^-lambda, i.e. t_zk = lambda / log2(1/rate_zk);
  (3) each CODE SWITCH adds a mask encoding (s, r) with l_zk >= r (Theorem 10.2: l_zk >= max r_i),
  so WHIR's masks have message length >= the main code's zk randomness ~ t ~ 100, hence oracles of
  thousands of symbols and 12-level paths (Plonky3's "twelve levels"), one group per round; (4)
  OOD samples need private zero-evaders; (5) the terminal uses the full-mask base case on a tiny
  instance. Check against Plonky3's HVZK-WHIR: 5 groups x 21 checks x (12 x 32 B + leaf) ~ 50 KB +
  OOD, messages, terminal ~ the measured 73 KB. FRI-Binius has NO code switching (oracle skipping)
  and NO OOD samples, so its masks are the sumcheck masks only: degree ~3 -> l_zk ~ 4 (+ r_zk =
  t_zk for the mask's own zk encoding), grouped per committed round (ell masks per group, 3-5
  groups), at mask rate 1/256: t_zk = 16, oracle ~5k positions, path 13 (9 after multiproof
  pruning over 16 queries), leaf ell x 32 B: ~7-9 KB per group -> 30-45 KB; plus ONE larger mask
  for the ring-switching claim (the revealed element of A has 2^kappa L-components, so l_zk >=
  2^kappa: 64 or 256 coefficients, ~8 KB); masks are per proof, not per oracle, so unchanged under
  ARC's three trees. ESTIMATE: ~40 KB (35-55) additive at 128 bits, prover ~x1.0, independent of
  the rate and of the tree count; against the full mask's +35 KiB stand-alone / +103 KiB under
  ARC and x1.4-1.9 prover. So Zook-style IS cheaper for FRI-Binius than Plonky3's WHIR numbers
  suggest, because the expensive part of WHIR's masking is the code-switching masks, which
  FRI-Binius does not have. Confidence: a first-principles count with the Plonky3 measurement as
  the only cross-check (reproduced to the right order); the ring-switch mask is my design.
- 2026-11-02, ZOOK-STYLE ROWS ADDED (the user: "yes please do that second zk variant"): points
  carry `zkv` in (None, "mask", "zook") beside the boolean `zk` (the page's filter), `zkv` in
  `grind_key` so "best per row" keeps both variants; labels ", ZK, full mask" / ", ZK, Zook-style,
  derived". `zook_masks(rounds, terminal, floor, chal, pack)` -> (bytes, hashes, prover ops):
  per folding round a group of ell masks of ZOOK_MASK_COEFFS = 4 coefficients, plus one group
  with a 2^kappa-coefficient mask for the ring-switching claim, each mask with t_zk = floor/8
  random coefficients, encoded at rate 1/256 (ZOOK_MASK_RATE_BITS), t_zk spot checks with
  `frib.expected_multiproof_hashes`, leaves masks x elem bytes, the masks' claimed sums, and the
  terminal's full mask; prover = the masks' NTTs and trees (tiny); the recursive merge verifies
  the spot checks (2 x zook hashes), which is where its prover's +3..15% comes from. `f2_bytes`,
  `f2_prover(..., zk)`, `f2_verify(..., zk)`, `f2_rec_merge(..., zk)` take the variant. RESULTS
  (floor 128, header 2, best grinding, 192-bit; 256 a little more): ARC Zook +44/+30/+27/+27 KiB
  at rates 1/2, 1/8, 1/32, 1/64, prover x1.00-1.02 (full mask +265/+103/+71/+63, x1.2-1.5);
  recursive Zook +45/+36/+32/+34 KiB, prover x1.04-1.15 (full mask +115/+46/+28/+30, x1.5-2.1).
  So under ARC Zook-style is 2.3-6x cheaper in bytes than the full mask; under recursion the two
  are close in bytes (the full mask's init round is one tree there) and Zook wins on prover.
  Page: the zero-knowledge paragraph describes both variants, the upper/lower status, the
  Plonky3 cross-check, and the caveats. Also on 2026-11-02: pareto-model.py got blank lines
  between top-level functions and constant blocks (the user's readability request); only
  whitespace changed. Republished 2026-11-02.
- 2026-11-02, PROSE REVIEW (the user: "review the text for anything stale or incomplete"; the
  extracted prose is work/page-prose.txt). Fixed: the binary-field section's "zero knowledge is
  not modelled"; BitZ's ARC row figures (302 KB / 31M bits / 5 ms -> 500 KB with the three
  trees / 28M / 7.5 ms) and the frontend's "3.4 times smaller" (-> 5.7); "What the axes mean"
  now mentions the extra trees and the 𝔽₂ and BitZ sources for bytes, prover and atoms, and
  AND gates / witness bits for merge gates; the Grinding paragraph's BLAKE3 settings (12 to 18
  bits, not "lower"); the Pasta-requirement list adds BitZ and the frontend; the Knobs list
  gains 𝔽₂ and BitZ entries; the Security-floor paragraph says the 𝔽₂ optimizer runs at the
  floor; the zero-knowledge checkbox label is "(see text)". Republished.
- 2026-11-02, THE DIRECT 191-BIT DESIGN (Ulrich: why pack into GF(2^64) elements for the
  192-bit strategy; "I would have gone for packing into the 191/192 bit field, for the
  efficiency of field arithmetics"; the user: consider a direct 191-bit construction). Added as
  the third design, `F2_DESIGNS[191] = dict(pack=191, twiddle=7, ...)`: bits packed straight
  into GF(2^191), a prime-degree field with the trinomial x^191 + x^9 + 1 and no subfields;
  the witness laid out as 191 columns that the PIOP batches, the ring switching in one step of
  degree 191 (the paper's hypercube packing needs 2^kappa, so this is a design change like the
  64/192 one). Model changes: F2_DESIGNS gained `twiddle` (clmuls per NTT butterfly: 4 for the
  256-bit tower, 1 for 64-bit symbols, 7 = a full-field multiplication for GF(2^191), which has
  no subfield to hold the evaluation domain), used by `f2_ops` instead of pack//64; CLMULS[191]
  = 7 (six limb products + one trinomial reduction) and CLMULS[192] raised 7 -> 8 (six limb
  products + six limb reductions + the cubic reduction) for fairness (the 192 rows' prover
  +2%); KARATSUBA_ANDS[191] = 6 x 3^6; `elem_bytes` (ceil, 24 B for 191) and `limbs` (ceil, 3
  for 191; the earlier `chal // 64` undercounted the ring-switch XORs for 191) helpers; the
  port's FIELD_BYTES is now ceil(field_bits/8). RESULTS (floor 128, header 2, best grinding),
  ARC: bytes identical to the 192 design at every rate (108 vs 106 KB at 1/64, a list of 2^6
  vs 2^7); prover 191 vs 192: -6% at rate 1/2, -2% at 1/4, +3% at 1/8, +7% at 1/16, +10% at
  1/32 and 1/64 (the NTT's full-field twiddles, 2x per bit, outweigh the cheaper reduction and
  the half-size folds at low rates; at rate 1/8 ntt 8.1e7 vs 3.8e7, fold 2.9e7 vs 5.2e7, piop
  1.03e8 vs 1.12e8). Recursive: 191 costs 3-10% more bytes and 8-75% more prover, since the
  in-circuit ring-switching verifier does 2 l' x 191 field multiplications instead of 2 l' x 64
  (168M vs 116M witness bits at rate 1/8). So for Ulrich: packing into GF(2^64) was for the
  ring switching's power-of-two packing and the NTT's subfield twiddles; a direct prime-degree
  field is as good on bytes and a wash on the prover under ARC (better at high rates, worse at
  low), and worse under recursion. Page: the binary-field paragraph (three designs, the
  trinomial, the twiddles, the clmul counts 4/8/11 and 7, the prover comparison), the
  recursion paragraph (168M bits), the Knobs entry; the zk ratios re-read (1.8x rec full mask;
  Zook one to four percent). Republished 2026-11-02.
- 2026-11-02, later: the hover text wraps the row label at commas into lines of about 60 characters
  (`wrapLabel` in the template; the user: the detail window was too wide to read). A Signal summary
  for Ulrich of the 2026-10-28 to 11-02 changes is keep/ulrich-summary-2026-11-02.md.
- 2026-11-02, STATE OF THE STUDY: the user and Ulrich agree that refining the estimates without an
  implementation has reached diminishing returns; Suyash (Shielded Labs) is exploring the hash-based
  branch by implementation, and the plan is two prototypes, one hash-based and one lattice-based, to
  decide on. Ulrich is "not so much convinced of using ARC, or maybe not baked into each recursive
  proof". The user's reading of the 191-bit result: it does not pay off, except a little in prover
  cost at larger proof sizes (high rates). Open design question from the user: Pasta is needed only
  for the Ironwood recovery circuit, but recovery and non-recovery transactions must aggregate
  together; can Goldilocks and the Pasta-claims variant be combined? (Answered in the chat: emulate
  Pasta non-natively inside the recovery circuit over a Goldilocks arithmetization, or carry a
  second Pasta-claims accumulator.) The user: the Merkle path is native, since the Ironwood
  commitment tree is public and can be rehashed with whatever hash the arithmetization likes; so the
  recovery circuit's Pasta-only content is the two full-width Pallas scalar multiplications and the
  two Sinsemilla commitments, 3-6k Pasta multiplications, 0.3-0.6M Goldilocks constraints
  non-natively, while its seven BLAKE2b compressions get cheaper over a 64-bit field; the emulated
  recovery leaf is plausibly no larger than the native Pasta one, so the Goldilocks route wins at
  any recovery share. RETRACTED 2026-11-03 by keep/recovery-circuit-cost.md (the user: estimate more
  precisely in Ragu's R1CS variant, read ZIP 2005): Ragu has no lookups, so an emulated Pallas
  multiplication is ~1,100 gates (nine 29-bit limbs, the user: limbs need not be powers of two); the
  recovery circuit is ~570k gates native over Pasta (the hashes and Sinsemilla's generator
  selections dominate, field-independent) against ~16.5M over Goldilocks (the five fixed-base and
  one variable-base complete scalar multiplications, 160 Sinsemilla additions and the nullifier's
  Poseidon over Pallas's base field, ~14.5k emulated multiplications); a recovery leaf costs 6x more
  under Goldilocks at the page's per-coefficient prices, so Goldilocks wins only below a 6-10%
  recovery share. The user's remarks: lookups are possible in Bootle16 but probably do not pay off
  here, and would also make XOR cheap, not only the selection and range checks. The rehashed Merkle
  path is priced two ways at the user's request (designs are moving to conventional hashes for
  assurance): Poseidon 1.1 in the arithmetization's field at a free width (the user: not Poseidon2,
  because of cryptanalysis against it and out-of-circuit optimisations of Poseidon 1.1 that close
  most of the gap; Pasta width 3 at 288, Goldilocks width 12 at ~470 since 128-bit collision
  resistance needs a four-element capacity: 9.5k / 15.6k gates for 33 nodes) or BLAKE3, the cheapest
  conventional hash in a lookup-free R1CS at 14.9k per compression, 492k for the path in either
  field, which nearly doubles the native circuit to ~1.05M and costs every Ironwood step with a path
  the same; break-even then 6-19%. The user's reading (2026-11-03): 16-30x gate overhead for the
  recovery circuit without native Pasta, against 4.12x slower prover with Pasta claims (the page's
  1.98e8 / 4.81e7), so the trade-off runs toward Goldilocks. Other fields considered in chat: 31-bit
  fields (BabyBear, KoalaBear, Mersenne31) make the emulation ~3x worse (12-bit limbs) and need a
  quartic extension for soundness, for a commitment only ~2x cheaper, and Akita's p32 variant is
  slower by the paper's own verifier numbers; a 128-bit field eases the emulation to ~700 gates per
  multiplication (61-bit limbs) but costs 6.5x per coefficient (the page's 2,600 against 400);
  Mersenne-61 lacks the 2-adicity Akita's ring X^64 + 1 needs (q = 1 mod 128); a quadratic-extension
  circuit field over Goldilocks doubles every coefficient for a third off the emulation, a wash. A
  prime just above 2^64 (the user: 2^64 + 13, 2^64 + 2^21 - 1, with a flag for the 65th bit) does
  NOT pay the 128-bit cost, which I first claimed: one 64x64 product and a fold 2^64 = -c, like
  Goldilocks's reduction, with only c residues needing the flag; it lets 64-bit hash words fit whole
  (BLAKE2b additions 65 instead of 67 gates, ~1% of the native circuit), buys nothing for the
  emulation (30-bit limbs already fit Goldilocks's column bound; 29 was used), and loses the NTT
  structure unless chosen with q = 1 mod 128 for Akita's ring (those two examples have 2-adicity 2
  and 1). The user asked for a search: prime-search.py (p = 2^n -+ c, 64 <= n <= 68, c of signed
  weight <= 3 below 2^48, 2-adicity >= 7; 563 primes; log work/prime-search.log; write-up
  keep/field-candidates.md). The user's pick, 2^65 - 2^42 + 1: 65 bits (one flag bit), 2-adicity 42,
  p - 1 = 2^42 x 47 x 178481, α = 3 allowed, quadratic extension x^2 - 3 (130 bits; no binomial
  cubic since 3 does not divide p - 1); Poseidon with α 3 at width 12 is 278 gates against
  Goldilocks's 472 (R_F 8, R_P 43 from the official calc_round_numbers.py in the user's fork
  ~/olddaira/research/pasta-hadeshash/code, which reproduces halo2's 8/56 and Plonky2's 8/22
  exactly; width 14: 310; width 3: 130; α 5 would be 369), so option A's path ~9.2k and the lattice
  merge's absorption ~40% cheaper; native multiplication folds three times where Goldilocks folds
  twice; the emulation is unchanged.
- 2026-11-03, LOOKUPS EMULATED IN RAGU (the user: consider the cost, halo2's argument, Plookup,
  logUp etc.; survey the literature and papers citing logUp; assume a challenge after committed
  values is possible even if not implemented for application circuits; the user saved the
  papers under keep/: 2022-1530 logUp, 2022-1763 cq, 2023-1216 Lasso, 2025-946 logUp*,
  2025-1876 the SoK). Write-up: keep/lookups-in-ragu.md; the width sweep is spread-widths.py
  (log work/spread-widths.log). Findings: Ragu's staging chapter already describes
  commit-then-hash-to-a-challenge; logUp is the one to emulate (1 gate per lookup, 2 per
  table entry, sums free; halo2/Plookup 3-6 per row; Lasso/cq need sumcheck or pairings);
  tables are paid per step circuit; the user's pointers: table widths need not be powers of
  two, and halo2_gadgets' SHA-256 spread technique (the gadget was unsound, the technique was
  not) gives XOR by adding spread forms, one (tag, dense, spread) table for every width, and
  free rotations by cutting pieces at the rotation amounts. The decisive point: soundness
  (lookups + entries)/|F| per challenge, so Goldilocks and the 65-bit field need three
  challenges (3 gates per lookup) where Pasta needs one. The spread width w must be weighed
  against the per-step table (the sum of 2^k over the width classes used, times 2L): the
  sweep over w = 4..16 at ranks 13-16 is in the note. Caveats since logUp: the characteristic
  bound (Eagen-Haböck 2024/2067 lifts it for binary fields; vacuous here), logUp* (no
  commitment of looked-up values in sumcheck systems; no effect on gates), the SoK's
  projective-ratio warning, and lookup accumulation (Protostar, nLookup, FLI) as the
  design-change route that would remove the in-circuit challenge cost. The sweep: over Pasta
  w = 8 is best from rank 14 (BLAKE2b 10.7k effective at rank 16 against 51.6k) and w = 6 at
  rank 13 (18k); over Goldilocks lookups cost more than they save below rank 15 and give 28%
  on hashes and 38% on an emulated multiplication at rank 16 (w = 8). Recovery circuit at rank
  16 with lookups: ~110k over Pasta claims (5x smaller), ~12.0M over Goldilocks (1.4x).
  WHAT IT DOES TO THE BREAK-EVEN (the user's question): without lookups Goldilocks wins below
  a 5-19% recovery share (keep/recovery-circuit-cost.md). With lookups the recovery gap widens
  (2.2e8 against 4.8e9 per leaf at rank 16) AND the ordinary steps' gap narrows, because a
  hash-heavy ordinary step shrinks 5x over Pasta and 1.4x over Goldilocks, which cancels most
  of Goldilocks's 4x per-coefficient advantage: with S = 200k hash-heavy, the ordinary step
  costs 8.0e7 over Pasta against 5.7e7 over Goldilocks, so the break-even falls to about 0.5%;
  if the ordinary step does not benefit from lookups, 6.5%. At rank 13 (Pasta lookups only,
  w = 6, no Sinsemilla table): 1.3% to 5%. So adopting lookups makes Pasta claims the better
  route unless recoveries are very rare; the lever that would restore Goldilocks is lookup
  accumulation (fractional sums proven by GKR or folded in the accumulator), a Ragu design
  change.

## 2026-11-03: moved into the Post-Quantum Zcash repository

This directory is now `ragu-pcs/` in the pqzcash repository (private at zodl-inc/pqzcash for
now), whose book presents the study as a comparison of candidates; no commitment scheme has
been chosen, and the directory's name was chosen not to suggest otherwise. Tracked: the notes,
the scripts, the page template, `estimates/`, and the FRI-Binius optimizer with its port.
Not tracked: `work/` (the scratch clones, logs and texts; the `akita-src-150` worktree link
was repaired after the move), `keep/` (the three 2026-11-03 write-ups and the saved papers),
`hash-based/` (the user's paper PDFs), `pareto.html`, and the nine TSVs of 2026-10-13 at the
top level, which are older copies of what `estimates/` holds. The book is built from the
repository root with `nix develop --command scripts/build-book.sh`, which regenerates
`pareto.html` and serves it as the book's PCS frontier page. Open: the optimizer's licence
(Ulrich's script came without one) must be settled before the repository goes public.

## 2026-11-04: the masked witness's length charged to the zero-knowledge layer only

The user: the 14 MB masked accumulator applies to the split accumulation of zk steps, not to the
folds above them. Agreed, from the note's own protocol: §3.2 step 5 decomposes z into nine digit
slices, each committed; the aggregator's first fold range-checks them and folds them back to N
digits with its other inputs, as every lattice fold decomposes and folds. What persists above is the
Module-SIS rank, 2.4x, since §5.2's extraction argument needs one matrix for the whole chain.
Changes: pareto-model.py no longer adds log2(9) to the decider's `log_len` (opening bytes and
verifier) and no longer multiplies the verifier by 1.15; MASK_RANK stays on the rows term
everywhere; MASK_SUMCHECK_ATOMS, now derived from MASK_LENGTH, stays in the merge, which the page
describes as one at the zk layer, merges above paying the rows term only. Effect at 128 bits: the zk
rows' bytes equal the plain rows' (before: +1.5 KB Goldilocks to +7 KB Pasta variants), the verifier
is 13% lower, prover and atoms unchanged (Goldilocks rank 13: 67,866 B both; prover 4.81e7 ->
9.84e7; atoms 231 -> 249). Prose: the page's zk paragraph and verifier bullet;
zk-fiat-shamir-with-aborts.md §5.4, whose witness-size bullet is corrected and which gains a bullet
on where refinements change the figures (the shared matrix; the digit base, α and the challenge
weight; the witness size); pasta-proof-size.md's accumulator-witness paragraph. Then, the same day
(the user: model the masked rank's effect on the opening and the verifier): the masked rank composes
with the floor's factor (`rank_factor = rank_scale * MASK_RANK`) and goes through the 150-bit
mechanism, the inner images' share of the opening and of the verifier. The user then asked whether
the zk bytes had grown (they had, from this) and for corrections based on the inner-image share, so
IMAGE_SHARE is now derived from the shipped terminal geometry (pasta-proof-size.md §6.1: 1,344 clear
t coordinates, 16 B each at fp128, the same bytes at a 64-bit modulus, 32 B with Pasta for
everything) over the opening at K = 0: fp128 0.33, Goldilocks 0.35, q64 0.30, pasta_sis 0.26 (was
0.5), pasta 0.42 (was 0.5); the verifier scales through the same share (was: wholesale), which also
lowers the 150-bit verifier figures a little. At 128 bits, rank 13, header 2, plain -> zk: fp128
72,253 -> 105,093 B (+45%), verify 8.1e6 -> 1.21e7 (x1.49); goldilocks 67,866 -> 100,581 (+48%);
pasta_q64 83,371 -> 118,136 (+42%); pasta_sis 96,941 -> 131,763 (+36%); pasta 122,849 -> 195,203
(+59%); prover x2 as before; atoms +19 (18 plus one circuit). Caveat stated on the page: the share
is the shipped geometry's, and a schedule planned at the masked rank would replace it. The same day:
the cross-references between the notes and from the page became links; 𝔽₂ is written with the
double-struck letter; the table's unit heading no longer reads MS under the CSS uppercase transform.
The book is rebuilt after every change the user is to review:
`nix develop --command scripts/build-book.sh` from the repository root.

Later on 2026-11-04 (the user: try harder to reduce the zk proof-size overhead; why does the
DL trick, folding with a random proof, not transfer; zk could be applied only at a trust
boundary): re-examining which matrices the masked bound binds showed that it is the
accumulation matrix only. The fold identity is checked under it and every accumulator shares
it; Akita's internal levels and terminal open the final accumulator's ordinary witness under
their own matrices (Akita §5: inner images are carried onward as digit-decomposed auxiliary
data of lower order; the terminal's images are under A_term). So the masked-rank effect on
the opening and the verifier modelled earlier in the day (+36 to 59% bytes, x1.4 to 1.6
verifier) was the floor's mechanism misapplied and is withdrawn; the zk rows' bytes and
verifier equal the plain rows' again, and the mask is charged to the prover's rows term and
the zk-layer merge only. IMAGE_SHARE keeps its derivation from the terminal geometry, which
the floor's factor still uses. The page, both notes and the model's comments say which
matrix the mask binds. Consequence for the user's aim: Akita's zk overhead in the final
proof is essentially nil; what the mask costs is the prover's 2x (root rows), the zk-layer
accumulator (14 MB) and the zk-layer merge's sum-checks, and the levers (α, the challenge
set's ℓ1 norm, block-wise masking) act on those. The hash-based families' 73 KB of masks
remain the real zk proof-size overhead on the page. Exact extraction (an opening
(c - c')^{-1}(z - z') instead of a relaxed one) was explained as unlikely to beat the relaxed
bound: it needs the inverse's operator norm, 1 over the smallest canonical embedding of
c - c', to be small for every pair in a 2^128-size set, and the quotient to be integral,
neither of which holds for large ternary challenge sets; monomial sets have small
denominators but a factor of order d and far too few challenges.

Same day, the user's list (reduce the zk overhead), items 1 and 2: (1) the mask's parameters
are priced in zk-fiat-shamir-with-aborts.md §5.6 (α and the challenge set's ℓ1 norm, with the
challenge-set sizes at the accumulation matrix's ring dimension, 512 in the catalog at 2^14):
α = 6 with weight-20 challenges in dimension 512 brings the rank factor 2.37 -> 2.11 and the
masked accumulator 14.2 -> 12.6 MB for 7.5 attempts; pareto-model.py now derives MASK_RANK
(2.372, was the rounded 2.4), MASK_LENGTH and MASK_SUMCHECK_ATOMS from MASK_ALPHA and
MASK_CHALLENGE_L1 via `masked_log_beta`, keeping the note's α = 12, ‖c‖₁ = 32 as the page's
default; the page's zk paragraph says so. (2) §5.7 is the block-wise masking write-up for the
user to judge: per-block challenges need B commitments per vector (12,000 atoms at B = 256,
not attractive); one challenge with k candidate masks per block and a published index (the
index leaks nothing, the acceptance probability being independent of the secret) costs k
times the sampling and a binding of kB candidates, a Merkle tree over compressed images
opened at B leaves in the zk-layer merge (about a million gates at B = 256), and would give
four bits off the bound (factor 1.94, or 1.70 with §5.6's parameters) and an 11 MB
accumulator; open. Items 3 (re-plan the accumulation matrix under Akita's policy) and the
exact-extraction lever were not pursued.

Same day, later (the user: the fold's seconds are too expensive for one zk step on a cheap
phone): §5.4 now derives the per-attempt cost (2^24.6 multiplications for the commitment at
340 Pasta rows, 0.3 s at 3e9 word mults/s; Karney sampling of 2^22 coordinates comparable;
about a second per attempt, 3 s per fold at α 12, 8-10 s at α 6) and §5.8 moves it off the
device: precomputed candidate masks (sampled and committed in idle time, bound before the
challenge, first accepted index published, batch discarded; k+1 rewinds for extraction) and
deferral of the slice decomposition and the range/norm obligations to the aggregator's first
fold (open point 7), leaving online a sparse ring product and a vector addition (~2^27
additions, 0.1 s on a phone core) and the ~13 MB transfer of z, which is intrinsic.

Later on 2026-11-04 (the clock had not yet passed midnight in the user's zone): the page's default
challenge set is weight 20 in the accumulation matrix's ring dimension 512 (MASK_CHALLENGE_L1 = 20;
free, §5.6), rank factor 2.22 instead of 2.37; α stays
12. The zk note's §5.8 (candidate masks precomputed offline, obligations deferred to the
cross-transaction aggregator's first fold, which is the party untrusted for privacy) answers
the user's point that seconds of masking work are too much for one zk step on a phone.

Later on 2026-11-04 (the user: the zk effect on a typical transaction is hard to see, since the
rejection is a large fraction of it; expose it as a third measure): the page has a fourth third
measure, "transaction prover", with a knob for the transaction's size in application gates (2^16 to
2^20, default 2^17). Per point the model supplies `step_prover` (one application step circuit's
commitments at the family's per-coefficient cost; for the 𝔽₂ family, which has no rank, BitZ's
convention of 510 bits per Pasta gate in steps of 2^13) and `fold` (Akita zk rows: `mask_fold` =
MASK_ATTEMPTS x N x (masked per-digit commitment cost + 900 word-mult equivalents of Karney sampling
at 300 ns), plus the fold's own merge; 0 elsewhere); the page computes transaction = (G / 2^rank) x
(step_prover + prover) + fold and uses it in the dominance test, the hover, a table column and the
axis title. At G = 2^17, rank 13, 128 bits: fp128 1.6 s plain -> 5.0 s zk (fold 42%), Goldilocks 0.3
-> 1.5 s (64%), pasta_q64 1.2 -> 6.1 s (61%), Pedersen 29 s, WHIR ARC rate 1/2 about 3,000 s (Pasta)
/ 630 s (Goldilocks). The page's prose (Which third measure; a Transaction prover paragraph after
Grinding) says it is total work, not latency, §5.8 moving the fold off the device. Republished.

## 2026-11-11 22:36 UTC: hashes in circuits, pruning, ranks 12 and 17, the licence, LaBinius

Ulrich (relayed by the user) asked whether the page took Akita's transcript hashing into account
or assumed Poseidon; it assumed Poseidon 1.1 everywhere but the 𝔽₂ family and BitZ. The user's
ruling: arithmetic hashes on the merits (Tachyon uses Poseidon 1.1; no attack near a break at
large fields and our widths), but conventional hashes by default for future-proofing (decisive
for long-term storage), with an "arithmetic allowed" option. Done, six commits on main (the user
pushes): 1341eadb513d licence headers (Ulrich agreed MIT or Apache-2.0 for frib_optimizer.sage,
2026-11-11; the port the same, extensions as the repo), eaac5f684603 the hash-policy setting
(`HASH_POLICIES`, points carry `hashes` in blake3/poseidon/any; Akita's transcript at 14,900
gates per 64 bytes absorbed, `akita_absorbed_bytes` = sum-check elements and claims at the claim
width + K × 128; `hv(variant, hp)` swaps the WHIR-type trees to BLAKE3 at one compression per
node and the leaf's bytes in 64-byte blocks; Pedersen rows hashes="poseidon"; `akita_circuits`
returns None where a circuit's claim costs more to absorb than the budget: ranks 13-14, and 15
for Pasta claims, under BLAKE3), 4327503ee148 pruning (rows dominated within their family on every
plottable measure among rows selectable only together: rates, and the post-quantum header-4
twins; the header knob now acts on Pedersen only; family_label dropped from the JSON; the
table's assumption column covers the _rec, bitz and bits_q64 families; page 21 → 8.7 MB),
1be960f4a112 marker sizes on a log scale over the plotted points (5-22 px; the 50-px cap had every
hash-based marker at the cap), a96599eff72d prose (lede's four third measures, per-circuit claims in
the bytes and atoms bullets, docstring), then ranks 12 and 17 (RANKS 12-17; HASH_RANKS 13-16 for
the WHIR-type rows; Pedersen skips ranks where no binder challenge fits). Verified: each of the
first five commits runs the model on its own (git archive + run). Numbers at 128 bits, header
2, no zk: Akita BLAKE3 rank 16: fp128 75.7 KB / 8.55e9 / 0.83M gates / 51 circuits (Poseidon
rank 16: 72.2 KB / 3.35e8 / 25k / 2); Goldilocks 70.7 KB / 1.31e9; pasta_q64 97.7 KB / 1.61e10 /
2.0M / 122; rank 17: fp128 7.38e9, Goldilocks 1.13e9, pasta_q64 1.14e10 (−14 to −29%). WHIR
Pasta ARC rate 1/8 rank 13: BLAKE3 385 KB / 1.49e12 / 64.6M gates / 31,536 circuits / verify
2.5e6, Poseidon 326 KB / 7.7e11 / 1.07M / 524 / 1.86e8; the asymmetry is real: the hash-based
prover was hashing-dominated (180k → 5k per coefficient), so cheaper hashing offsets the 60×
circuits, while Akita's per-coefficient cost is Ajtai and unchanged, so its 26× circuits go
straight to the merge prover. Rank 12: BitZ −1% bytes, −12% merge prover; Pedersen infeasible.
Page prose: a "Hashes in circuits" paragraph (rationale in the user's words, the figures), the
Knobs entry, the Circuit budget paragraph (claims fixed point; splitting a compression across
circuits assumed free), the Rank paragraph (12 and 17), and policy qualifiers wherever
Poseidon figures are quoted. Artifact republished to the same URL. The screenshot script
work/pup/default-shot.mjs shoots the default view under both policies.

Ulrich's updated optimizer (github.com/ulrich-haboeck/scripts, ada1e7792154, 2026-11-10; revisions
saved under work/ulrich-scripts/): automatic list size (his counts the codeword in elements,
w − 8 + rate_bits, where the original and our port count bits: 8 bits of slack); zk restructured
(CORRECTED, see the 2026-11-12 entry: the first version of this paragraph said his model charged
MORE than ours; it charges much less): the separate opening round of the original (witness and a
witness-size mask opened at t positions of the full tree, which our rows used) is gone; since
c5bef266357d "corrected leaf blinders" the FIRST round's leaves carry one mask row (a field element)
plus a 32-byte blinder, the recursion passes zk='false' so later rounds carry neither, and a
schedule with no reduction opens witness, mask and blinder before the reveal; the header
comment still says "dense mask of the same size as the witness", which is the state before
c5bef266357d (2^ell mask rows); a constant 2 KiB Galois-orbit overhead; verifier hashes = pruned
paths + opened leaves (our port counted unpruned paths). He says the full-entropy mask in a
batching step before FRI is the only secure randomization for FRI-Binius, which contradicts our
derived Zook-style rows. Questions sent to him (keep/ulrich-zk-question-2026-11-12.txt): one
mask row or witness-size; what hides the opened columns of the first oracle (a zk encoding with
random padding, with the row masking only the batched row?); mask and blinders in the first
round only, and the direct-reveal case.

LaBinius (ePrint 2026/2103; the user asked why it is not on the graph): the old reason (no Pasta
circuits) lapsed with the 𝔽₂ family's own accounting. The paper gives a decider only: native
proofs are the amortised opening v = W c, √N-sized (307 KiB at 2^18 elements to 2.9 MiB at 2^24,
commitments 283 KiB to 2.4 MiB), LaBRADOR compresses to 73-86 KiB constant at a 10× prover and a
77-713 ms verifier, all at 100 bits over 𝔽₂₁₆₂; Table 1 = PCS alone vs BaseFold/WHIR/Ligerito/
Brakedown, Tables 2-4 Binius outer system (Keccak/SHA-256/BLAKE3), Tables 5-6 Flock outer system.
No accumulation or recursion layer: folding the √N commitment in a Boolean circuit ~1e8-1e9 AND
gates, in-circuit LaBRADOR unpriced. The practical combination is Akita's binary groups:
LayerZero-Labs/akita#285 (tracking; the LaBinius root reduction and nested PCS of PR #229 are
REPLACED by binary groups opening inside one ordinary grouped Akita opening on `dev`, feature
`binary`; LaBinius crates deleted in #421). Data: PR #312 (full-size binary-source measurements,
2^22/2^23 F128 carriers = 2^29/2^30 bits: 82.7-84.6 KB proofs) and PR #428 (P64/E64 root, stage
6: at 2^22 carriers P128 82.8 KB / prove 648 ms / verify 8.5 ms, P64 79.2 KB / 1,045 ms / 11 ms;
plus-ordinary shapes 84 KB; shared M4 Max, parallelism unstated; security ledger open, q24
certificate open, "no security claim"). Specs saved under work/akita-binary/*.md. The user
wants it on the graph: the row is a Flock-style Boolean arithmetization over Akita's binary
groups, priced like bits_q64 (Akita per-digit prover at one digit per bit, Akita merge in AND
gates with BLAKE3 absorption native and the Z_q folding emulated, the decider from #312/#428
scaled to the merge's bits, pasta=False, zk=False, 510 bits per Pasta gate in the transaction
measure), flagged experimental. NOT DONE YET.

Also pending: the user's knob-simplification question (proposal in chat: merge Header and Fixed
circuits into a Pedersen-IPA group; cut Grinding to best/none/16/20/24; merge Axes, Scale and
Camera into one View group; fold Transaction size into Third measure); rates that are not
negative powers of two (answered in chat: possible over prime fields with mixed-radix FFT domains
and for expander codes, not over 𝔽₂'s additive domains; the trade-off is smooth between the
powers of two, so nothing new on the frontier); BitZ reruns on mains and the recovery circuit
per component (older).

## 2026-11-11 23:49 UTC: the optimizer port and fewer knobs

Commits 3e2402942c9f (port) and bba3d6478bde (knobs) on main, unpushed. `frib_optimizer.py` is now
his ada1e7792154 with our three extensions (`field_bits`, `first_bytes`, `first_trees`) and an
optional `list_bits` (automatic by default, as his). The mask row is charged at FIELD_BYTES +
HASH_BYTES per opened leaf of the first round, times `first_trees` under ARC; `frib_at` no longer
searches the list (F2_LIST_CAP gone), takes `out["list_bits"]`, counts the verifier's auth hashes
over pruned paths, and returns `mask_share` = 2^-ell1, the mask row's commitment as a fraction of
the witness's, which `f2_prover` uses instead of doubling. Results (192-bit design, best grinding,
rates 1/4..1/64; rate 1/2 rows are pruned as dominated by 1/4): ARC plain 235/169/138/119/105 KiB
(unchanged within 1 KiB; lists 2^8-2^9 instead of 2^7; 256-bit lists 2^20-2^21 instead of the old
2^15 cap, queries equal), mask +19/+12/+9/+8/+6 KiB at x1.07-1.13 (was +143..+63 KiB at x1.27-1.52),
Zook unchanged (+35..+27 KiB), now above the mask rows everywhere; recursive plain 165/123/98/92/75
KiB with provers 1.05e9..4.2e9 (was 177..79 KiB, 1.6e9..5.2e9: the in-circuit verifier hashes pruned
paths, merge 85M bits at 1/8 instead of 116M), mask +7..+2 KiB at x1.06-1.10 (was +64..+29 at
x1.5-2.1); 𝔽₂ verifier 0.1-0.4 ms (was 0.2-1.4). Page text updated (binary-field paragraph: lists,
margins, ranges, verifier; recursion paragraph: merge bits and prover ratio; zk paragraph: his
model, the question, the Zook rows' status; verifier bullet). Knobs: Header + Fixed circuits merged
into a "Pedersen-IPA" group; Grinding select = best per row, none, 16, 20, 24 (GRIND_OPTIONS filters
the other measured settings out of the data after the best-per-row choice); Axes + Scale + Camera =
one "View" group; Transaction size under the transaction-prover radio. Page 4.3 MB, 9,363 points.
Artifact republished (version 81). Pending: Ulrich's answers (then drop or keep the Zook rows;
revisit the mask row's prover charge); the Flock-style-over-Akita-binary-groups family; the 150-bit
re-plan (staged, ~1 h on mains, expected single-digit percent); BitZ reruns on mains; the recovery
circuit per component.

## 2026-11-12 00:42 UTC: zero knowledge paid at the handoff

The user: in our model the cost of zk is paid when moving from private to public accumulation; the
port does not change that. Fixed what did not match it: the hash-based zk rows charged the masked
prover per merge (𝔽₂ x1.07-1.13, WHIR's Plonky3 factor). Now (commit after 02ef54952d03): per-merge
prover of a zk row = plain; fold = the masked prover's extra (𝔽₂ ARC at 1/8: 4.1e7 against a
4.45e8 step; WHIR Goldilocks ARC: 3.1e7); under ARC the masks stay in the decider's bytes and
verify (𝔽₂ +12 KiB, WHIR +91 KiB at 128 bits); under recursion the zk rows equal plain but for
the fold (the decider verifies a public proof). The dedup key (meant for Pedersen's E variants)
had folded the now-identical rec zk rows into their plain twins; it keys on zk/zkv/grind/rate/
field now. Page text: the zk paragraph (WHIR and 𝔽₂ parts), Which third measure, Transaction
prover. Also earlier today: the held camera is passed back explicitly in the 3D view (02ef54952d03;
the user's report that toggling zk turned the camera; a second report for the floor was a stale
page). The binary-groups family: data gathered (specs under work/akita-binary/, the measurement
table of binary-p64-root.md: 2^22/2^23 carriers, P128/P64, 79-85 KB, prove 0.65-1.65 s, verify
8.5-20 ms on a loaded M4 Max, parallelism unstated), NOT yet modelled.

## 2026-11-12 01:10 UTC: the two-matrix design written up

The user asked whether Akita can avoid every step paying the masked rows term. Written up as
§5.9 of zk-fiat-shamir-with-aborts.md (commit 6823a20bcd68; §5.2 and §5.4 point to it; open point
10; the page's zk paragraph refers to it): a second matrix A' for the zero-knowledge layer,
with the user's chain and the public merges under the ordinary A, would confine the rank, but
the change of matrix at the handoff must be PROVED (the claims do not bind the witness: a
dishonest user could mask a different short s' with the same claim values), and no
homomorphic route exists (nothing linear takes As to A's). A sum-check proof of A's = C'
needs the verifier to evaluate the multilinear extension of A'^T r, dense and pseudo-random,
so Θ(N) work; the stacked-matrix variant is §5.2's prefix construction. The form that works is
an opening at the boundary (Akita's levels down to a terminal the verifier recomputes),
verified in the first public merge: that seals the handoff as recursion does, but its
transcript alone (an ~85 KB opening proof absorbed in-circuit) is ~2e7 gates with BLAKE3 or
~2e5 with Poseidon, against the rows term it saves (~0.25 s of a 1.5 s zk transaction over
Goldilocks at 2^17 gates), so dearer with conventional hashes and close with Poseidon.
Conclusion: the rank stays with the shared matrix; revisit if a succinct switch for a
structured A' appears or an in-circuit opening becomes cheap. Artifact at version 85.

## 2026-11-12 01:22 UTC: STATE for resumption (context low)

Everything through 745cb56e0730 is pushed and CI is green (book, Lean, zizmor). Artifact version 85
(https://claude.ai/artifact/CrW3rrJ8D7gUAk27y92LLm; this session published it, so a publish with
that url updates it). Page: 4.3 MB, ~9,400 points. Pending Ulrich's answers to
keep/ulrich-zk-question-2026-11-12.txt (sent on Signal, attributed to Claude): then drop or keep
the Zook-style rows and revisit the mask row's prover charge (now 2^-ell1 of the witness's
commitment, in the fold).

NEXT: the Flock-style-Boolean-over-Akita-binary-groups family ("bits over Akita's binary groups",
experimental). Facts gathered: LayerZero-Labs/akita#285 is the tracking issue; binary groups
(bits) open inside one ordinary grouped Akita opening on `dev`, feature `binary`; PR #229's
LaBinius root reduction and nested PCS are replaced and deleted (#421). Measurements: PR #428's
table (copied in work/akita-binary/binary-p64-root.md lines 197-210): 2^22 carriers (a carrier =
128 bits, so 2^29 bits) P128 binary-claim 82,764 B, commit 174 ms, prove 648 ms, verify 8.5 ms;
P64 79,236 B / 207 / 1,045 / 11.0; 2^23 carriers P128 84,590 B / 296 / 922 / 9.5 (so ~1.8 KB
per doubling of the witness); "plus-ordinary" shapes ~84 KB. CONDITIONS: scripts/binary-full-size.sh
builds with features parallel,binary-measurements,transcript-blake2b, so the times are
MULTI-THREADED on a shared M4 Max (load 7.7-13.9): assume ~10x for a single-thread equivalent
and say so. Security: the q24 SIS certificate and the full ledger are open; "no security claim"
(#312); P64 root grinding to 2^-128 per query. Specs saved: work/akita-binary/{binary-groups,
binary-checkpoint,binary-multigroup,binary-p64-root,binary-q24-certificate}.md; the per-stage
byte/atom tables are in specs/binary-opening.md on dev (298 KB; NOT fetched; path
`specs/binary-source-opening.md` no longer exists).

Pricing plan (state the assumptions on the page): family `bits_akita`, pq, pasta=False, no
rank (like flock), zk=False, hashes="any" (its merge hashes natively in a Boolean circuit at
8,192 AND gates per BLAKE3 compression under either policy), change="design", assumption
Module-SIS + random oracle, label "experimental: Akita dev branch, security ledger open".
- bytes: the measured opening extrapolated down from 2^22 carriers to the merge's witness
  (14-37M bits = 2^17-2^18 carriers) at 1.8 KB per doubling (82.8 KB - 4-5 x 1.8 = ~74-76 KB)
  + the instance (6 images x 128 B + claims), header 2.
- prover per merge: the merge's AND-gate witness x per-bit cost; per-bit cost = (commit + prove)
  single-thread-equivalent / 2^29 bits = (174 + 648) ms x ~10 / 2^29 = ~15 ns/bit = ~45
  word-mult equivalents per bit at 3e9/s (against ~18 for the FRI-Binius step). Flag the x10.
- merge (gates, in AND gates): Akita's merge in a Boolean circuit: the transcript's ~3 KB
  absorbed in BLAKE3 at 8,192 AND per 64 B (~45 compressions = 0.37M), the fold of 6 images x
  128 B in Z_q24 arithmetic (~0.1M), the sum-check verifier (120 atoms in E64/F_{2^128},
  ~0.4M) => ~1M AND gates, i.e. 25x smaller than the F2 family's ARC merge at rate 1/8 (25M).
  OUR ESTIMATE; say so.
- accumulation atoms: Akita's (~170).
- verify: measured 8.5 ms (P128) scaled to the merge's bits by the Akita slope (0.4 ms per
  doubling): ~7 ms => 2.1e7 word mults.
- transaction measure: BitZ's convention, 510 committed bits per Pasta gate in steps of 2^13.
Expected result: ~75 KB, merge prover ~4e7 (1M bits x 45), verify 7 ms: would dominate the F2
family on bytes and merge prover (169 KiB / 4.45e8) and lose on the verifier (0.3 ms). Present
with the caveats (parallelism, our merge estimate, open security ledger, no Pasta, no zk).

Then: the 150-bit re-plan (staged; work/akita-150-replan.sh; ~1 h on mains; expected
single-digit percent); the lookup option as a flagged design change (logUp emulated: hash gates
/5 over Pasta claims, -28% over Goldilocks; from keep/lookups-in-ragu.md); BitZ reruns on mains;
the recovery circuit per component in the bit arithmetization.

## 2026-11-12 03:30 UTC: the binary-groups family, the transaction's application, the bit arithmetizations

Six commits on main after 590383032d4c, unpushed: 9933707 (the 𝔽₂ decider absorbs its proof),
15f9b41ee879 (the transaction's application in each arithmetization), 8609bc050246 (the draft
frontend's merge in digits), 4790353b1308 (Flock-style circuits over Akita's binary groups),
78d9db4c2c34 (the measure is called decider work), 77a0fa7f4908 (ranks to 24 for BitZ and 23 for the
frontend). Each runs the model on its own (git archive + run, work/verify/). The split was done by
work/split-commits.py with per-line pairing for the template's adjacent paragraphs
(PAIR_BY_POSITION). Artifact republished.

- FAMILY `bits_akita` ("Flock/Binius-style over Akita's binary groups, lattice (experimental)",
  brown): P128 root measurements (82,764 B at 2^29 bits, commit 174 + prove 648 ms, verify 8.5 ms,
  parallel feature, loaded M4 Max; BINARY_MEASURED). Merge = Akita's fold in AND gates
  (bits_akita_merge_ands): transcript 2.7 KB by BLAKE3 at 8,192 AND (0.35M), the twelve images
  folded by adders at the page's challenge weight 20 (0.27M), 120 proof-field multiplications at
  `mult_ands(128) + reduce_ands(128)` = 16,366 + 768 (2.1M): 2.7M AND gates in all (the user asked
  whether Karatsuba or Toom-Cook help: `mult_ands` takes the cheapest of schoolbook, Karatsuba and
  Toom-Cook 3 at each width, free XOR, one AND per full adder; schoolbook 32,640 at 128 bits,
  Karatsuba 16,664, Toom-3 16,366, i.e. a few percent, not the 10-15% I first said). Bytes: the
  measured opening extrapolated to the merge's 2^21.3 bits at the planner's 563 B/doubling with the
  stage groups at fp128's growth (the measured pair's 1.8 KB/doubling is one difference between
  single runs, not a slope): 84,780 B. Prover: (commit + prove) × 10 for one thread / 2^29 = 46
  word mults per bit + Flock's PIOP 2.3 → 1.29e8 per merge (upper bound). Decider 5 ms. Pasta=False,
  floor 128 only, zk none, hashes="any", security ledger open. On the post-quantum frontier under
  BLAKE3. Under the recovery-circuit transaction it is 46 s (a Boolean circuit pays 120k AND gates
  per Pallas multiplication), so it is a row for Boolean applications.
- TRANSACTION MEASURE (the user: "Please try to compensate for" the Goldilocks rows' application
  being priced as native gates; then "the application gates measure is unclear. we need to
  estimate it for the recovery circuit and for a circuit with a given number of Merkle path
  checks (the latter should respect whether Poseidon is allowed)"): the knob is now an application
  (`#txapp`: the Ironwood recovery circuit, or 1/2/4/8/16/64 Merkle path checks of 33 nodes),
  costed in each arithmetization's unit under the hash policy (DATA.applications, from
  `recovery_cost`/`path_cost`), divided by the step's capacity `step_units` (2^(rank-2) gates of
  four coefficients for the field families, which the old G/2^rank formula undercounted 4×;
  2^rank bits/digits for BitZ and the frontend; 2^22 ANDs for the Boolean rows), rounded up (a
  transaction smaller than a step pays a whole step). Recovery circuit: Pasta 567,600 (Poseidon
  path) / 1,049,800 (BLAKE3) gates; Goldilocks 16.5M/17.0M (1,100 per emulated multiplication);
  fp128 10.7M/11.2M (700, the 2026-11-03 figure); Boolean 1.73G ANDs (14,500 × 2.5 × 47,824: the
  product plus a Montgomery reduction at 1.5 products; hashes 24,576 ANDs per BLAKE2b); BitZ 8.43M
  bits (510 per multiplication, 50,560 per BLAKE2b, one per wire bit); draft frontend 4.73M digits
  (255 per multiplication, no quotient). One path: 9,500 Pasta / 15,600 Goldilocks or fp128
  (Poseidon), 491,700 gates (BLAKE3), 270,336 ANDs, 497,376 bits/digits. The table is in
  keep/recovery-circuit-cost.md ("The bit arithmetizations"). Costing the recovery circuit
  component by component in the bit arithmetization, the open step of 2026-10-15, is thereby done.
- THE DRAFT FRONTEND'S MERGE IN DIGITS (the user: "make the recosting cover the merge circuit"):
  `frontend_merge_digits`: a bit gate one digit (BLAKE3 compression 15,072, image reductions one
  per bit, the projection's 3.1M-coefficient scan), a multiplication 255 (Poseidon 72 × 255 per
  atom, sum-check 400, claims 4 per circuit, the Booleanity sum-check's verifier 3,000); a step
  commits 2^rank digits; circuits at a fixed point, None where a claim's digits exceed the circuit
  (rank 13; rank 14 under Poseidon). BLAKE3 is now cheaper than Poseidon for this family's merge.
  Rank 17 BLAKE3 sumcheck: 81,718 B, 7.5e7, 2.1M digits, decider 7 ms; Poseidon 84,005 B, 1.5e8,
  4.4M. The 64-bit Pasta-claims variant's BLAKE3 merge prover is 150× larger (1.14e10 at rank 17)
  because every hash wire is a 255-bit value (four coefficients per gate, 8,064 word mults per
  bit gate against 26 here). BitZ's step witness is 2^rank bits (was 2^rank × 510).
- RESULTS, recovery circuit per note, one core: frontend 0.97 s at rank 17 → 0.14 s at rank 21
  (3 merges); BitZ with ARC 5.9 s at 17 → 0.30 s at 24 (one step); Pasta claims/64-bit Poseidon
  3.2 s at rank 17 (18 steps; its floor is the step commitment, 1.5 s, of which the seven
  BLAKE2b are two thirds) and 128 s with BLAKE3; Goldilocks Poseidon 26 s, BLAKE3 204 s; bits_akita
  46 s; 𝔽₂ ARC 72 s; Pedersen rank 14 243 s (139 steps × 1.7 s merges). The user: "we clearly have
  a problem: proving the recovery circuit is *very* expensive, especially considering that it's
  per recovered note"; then, on the single-core figures and the rank extension, "we have a clear
  winner" (the draft frontend). Caveats recorded in the chat reply of 03:30: no zk modelled for
  the frontend (its rows drop out under the zk toggle; the projection form reveals coordinates,
  the sum-check form could take Akita's mask), the Booleanity draft is provisional with
  conditional certificates, the decoupled commitment modulus has no soundness argument yet, the
  figures are our component counts (BitZ's PCS is measured, the frontend's is not), and Quang
  thinks the frontend's prover is overestimated (which would widen the win). Levers for the field
  arithmetizations: lookups (hash gates /5), Poseidon in the path (1.8×), batching notes under one
  key (≤ 2×: 45% of the gates are per key).
- SMALLER: the 𝔽₂ decider now absorbs its proof bytes (1,200-3,700 compressions; 0.2-0.5 ms; the
  FRI-Binius paper: under a millisecond at 2^28 bits, 0.35 MiB); "verifier work" → "decider
  work" everywhere; the BitZ ranks under the transaction measure stay on the frontier because
  the merge count falls with rank while the proof grows slightly (the user asked why they do not
  collapse). work/pup/tx-probe.mjs selects the transaction measure and dumps the table.
- PENDING: zero-knowledge rows for the draft frontend (Akita's mask on the rows term plus a zk
  Booleanity sum-check; the user will want them, since Ironwood transactions are private);
  Ulrich's answers (Zook rows); the 150-bit re-plan; BitZ reruns on mains; the notes' older
  items. The nine root TSVs are still untracked.

## 2026-11-12 03:40 UTC: zero-knowledge rows for the draft frontend; four recovery inputs

The user pushed everything through aa652aa2f9d2. Then 0dd8ef711279 (zk rows) and fd79a3a42f2f (the
option), unpushed, each verified from git archive; artifact v87.

- ZK ROWS (`bits_q64`, sum-check form only; the projection form reveals coordinates and has
  none): Akita's mask as the lattice rows have it. The per-digit price at the masked rank (23.7
  → 45.3 word mults, ×1.9) on every step; 18 more atoms in the zk-layer merge, hashed in digits
  (+136k under BLAKE3, +330k under Poseidon); the fold = MASK_ATTEMPTS × K × 2^rank digits ×
  (masked per-digit + 900 for Karney sampling) + the fold's own merge; opening and decider
  unchanged. The accumulator is K × 2^rank digits, one per committed bit (the lattice rows'
  mask_fold has 85 per coefficient), so the fold grows with the rank where the merges shrink.
  Recovery circuit per note, one core, BLAKE3: rank 17 2.41 s, 18 2.31 s (the minimum; the
  fold 4.2e9 is 1.4 s of it), 19 3.3 s, 21 11.2 s, 23 43.7 s; without zk 0.97 → 0.14 s at 21.
  Poseidon: 3.08 s at rank 18. Akita with Pasta claims, zk: 44.7 s at rank 13 (fold 1.1e10),
  63.7 s at 17 (fold 1.7e11). So zero knowledge costs the frontend 16× at its optimum, nearly
  all of it the mask's sampling at 300 ns a sample (900 word mults); the levers are a faster
  Gaussian sampler, fewer attempts (α) and a smaller zk-layer accumulator; §5.8 moves the work
  off the device but not away.
- THE OPTION `recovery:4`, "a transaction with 4 Ironwood recovery inputs" (the user: "4
  Ironwood recovery inputs in a single tx, so only one zk step"): the page's formula already
  added the fold once per transaction whatever it proves, since the masked accumulator is the
  step's size; the text says so now. Four inputs on the frontend: without zk 0.47 s at rank 21;
  with zk 4.9 s at rank 18 or 19 (the fold amortises: 2.3 s for one input); Pasta claims zk 73
  s at rank 15; BitZ without zk 0.91 s at rank 24.
- The user's reading: "it's interesting that we actually need the faster prover of the
  post-quantum schemes to make it fast enough to prove the recovery circuit": Pedersen-Ragu at
  rank 14 is 243 s per note in the model (139 merges of about fifty 2^14 commitments; the
  Pippenger price of 6,400 per coefficient is on the pessimistic side, a 2^14 Pasta MSM being
  nearer 1,000 to 2,000 in practice, so one to four minutes), against 0.14 s on the frontend;
  the enabling ingredient is the bit arithmetization (a hash bit as one committed bit, 26 word
  mults, against four field elements), which BitZ also has at 0.30 s; the lattice adds the
  tiny merge and the small proof.

## 2026-11-12 04:06 UTC: BitZ's zero-knowledge rows; the hash option adds rows

Pushed through 22e0619ec939 by the user. Then aae91d6980b0 (BitZ zk rows) and 6972628 (the hash
option adds rows), unpushed; artifact v89.

- BITZ ZK ROWS (the user: the hash-based BitZ options dropped out under zk; "yes please"):
  derived, since the paper offers succinctness only. Ligero's random row per Ligerito level
  (one symbol of 16 B in every opened column: 491 columns × floor/100 × (1 + the ARC decider's
  extra trees) → about 20 KB under ARC at 128 bits, nothing under recursion) and a Libra-style
  mask polynomial per sum-check (zero-check, lincheck, Zinc+'s PIOP, and each GKR layer: 4 ×
  (3 log N + log N (log N + 1)/2) elements, 1,600 at 2^25 bits) committed as extra rows of the
  same Ligerito matrix and opened with the witness; the masks' share of the witness goes to the
  fold (2-3e6 word mults, under a percent). Zook-style spot-checked oracles were considered and
  rejected: with ~325 GKR rounds they would cost ~100 KB (masks × 16 spot checks × 16 B). So
  the zk BitZ row stays at 0.30 s per recovery note at rank 24 with 20 KB more proof. ARC's zk
  preservation unexamined, as for the other hash-based rows. `bitz_point(..., zk)`,
  BITZ_ZK_ELEM, BITZ_ZK_SUMCHECKS, bitz_zk_queries, bitz_mask_elements.
- THE HASH OPTION (the user: "saying 'Poseidon allowed' should just add extra points for the
  Poseidon options, unless they are dominated"): the page's filter now keeps the BLAKE3-priced
  rows always and adds the Poseidon-priced ones under the option (`p.hashes === 'any' ||
  p.hashes === 'blake3' || hashes === 'poseidon'`); the transaction's application is hashed
  under the row's own policy (`p.hashes`), the "any" rows under the selected one; the model's
  frontier printout follows. The within-family pruning still keys on `hashes`, so a BLAKE3 row
  dominated by its Poseidon twin stays (it is selectable alone).

## 2026-11-12 04:40 UTC: the 150-bit re-plan is blocked on the compression maps

work/akita-150-replan.sh ran on mains (log work/akita-150-replan.log; outputs
work/akita-150-out/replan/): every planner step failed at once, for two reasons.
1. `--catalog-report` needs `--check-catalog` or `--catalog-baseline`; the 128-bit script never
   used it. Drop it, or add `--check-catalog`; the rank growth can also be read from the
   catalog snapshots and the reprice TSVs.
2. The real one: "no compression SIS rank for profile=Q128OffsetA7F7 d=16 width=4096", for every
   fp128 family and every group run (fp64 families would hit the Q64 cells the same way).
   Akita's compression maps are rank one by construction: crates/akita-params/src/compression.rs
   rejects any other rank ("compression map must be rank one"), sis/compression.rs's
   `min_compression_secure_rank` returns 1 only when the width fits the cell's rank-one maximum,
   and compression/chain.rs always builds rank 1. The six rank-one cells re-sized at 150 bits
   give Q128 at d=16 a maximum width of 3,806 (7,077 at 128 bits; generated_sis_table/q128.rs,
   row (16, 1): [3806, 214722, 4083861, ...] by rank), and the chain's first map at d=16 has
   width 4,096 (512 coefficients × 128 bits / 16). So at 150 bits the rank-one compression maps
   do NOT hold at the catalog's geometry, which the page assumes ("the rank-one compression
   maps, which reach 147 bits, are assumed to hold"). Fixing it is a design change to Akita,
   the user's call: (A) allow rank-2 maps (rank 2 covers width 214,722 at d=16): take the
   secure rank from the table's ladder in CompressionMapPlan::new, pass it through chain.rs,
   and let output_coefficients = rank × d flow into the planner's bytes (the tests that pin
   "exactly the six rank-one cells" and the rank-one assertions would change); or (B) split the
   first map's input into two rank-one maps of width 2,048 with the same total output. Either
   doubles the compressed images at that level, so the 150-bit page figures would move by more
   than the single-digit percent expected. Not started; the worktree is as it was.

## 2026-11-14 02:40 UTC: the floor is 147 bits and re-planned; Ulrich's answer; the slopes

Three commits on main after dcb83afc2cd8, unpushed: 6ef6bea76388 (Ulrich's mask correction),
4d47199403e5 (the opening slope over ten doublings), 9792ba767528 (the 147-bit floor, re-planned).
Separate by the user's request. Artifact to republish.

- THE USER'S DECISION on the compression maps: neither rank 2 nor the split; "change 150 bits
  to 147 bits", the most the rank-one maps allow (the d=16 map at width 4,096 certifies at
  147.34 bits with the proven-pruned profile; 150.255+ at widths 3,806 and 2,048 and for rank 2
  at 4,096; the d=8 map at width 256 above target and 128.0 at 512; 128.26 at 7,077). The
  certified figures come from `sis_estimator_once --profile proven-pruned` in the worktree.
  Rank 2 and splitting are equal in bytes (both double the images at both levels, since the
  second map's input doubles too) and splitting halves the maps' arithmetic; recorded for later.
- THE PIPELINE work/akita-147-pipeline.sh (run under `caffeinate -i`): commits the 150-bit
  state in the worktree (branch pasta-widths-150, 81a489e585f4), branches pasta-widths-147, renames
  Quantum150BitADPS16 → Quantum147BitADPS16 everywhere (the generated tables' module names it
  too, which the first run missed), sets minimum_log2_rop and the Euclidean target to 147,
  regenerates the runtime tables (the certified infinity table took 11,164 s, three hours, not
  the hour of 2026-10-15), re-sizes the six compression cells from the "(d, 1)" rows (q128 d=8
  302, d=16 4,138; q64 d=16 151, d=32 2,069; q32 d=32 75, d=64 1,034), rebuilds, commits
  (2478c43f24ce), and runs the re-plan without `--catalog-report` (work/akita-147-replan.sh,
  outputs work/akita-147-out/replan/, 21 minutes, every step ok). Resumable with
  SKIP_TABLES=1. The commit inside the background script waited an hour on a permission
  prompt, which the log cannot show.
- PAGE INPUTS: `python work/akita-150-page-inputs.py work/akita-147-out/replan` gives AKITA_147
  (fp128 72,443 at K=0 .. 82,521 at K=12; goldilocks 65,669 .. 69,810, planned in the fp64
  geometry; pasta_q64 77,227 .. 86,697; pasta_sis 91,755 .. 104,425; pasta 110,106 ..
  139,881). The base and q64 runs selected the same schedule at K=0 (the q64 pricing override
  was applied; see replan-q64.log). RANK GROWTH by work/rank-scale.py (the production rust
  tables for each instance's own profile; the Goldilocks CSV tables for the 64-bit mapping,
  since the production q64 table lacks the other profiles' cells; the 147 Goldilocks CSV took
  79 minutes): own 121 → 150, 1.240, 29 move; q64 185 → 211, 1.141, 26 move; the method
  reproduces the recorded 150-bit 1.273 and 1.162 exactly. Pallas: 1.01 carried from 150 (its
  147 table would take an hour). WHIR_SCALE 1.16 and the verifier-hash factor 1.13 at 147 are
  interpolated from the 150-bit measurements (1.18, 1.15).
- MODEL: AKITA and SLOPE are keyed by floor; `akita_bytes(variant, K, log_len, floor)`; at 147
  the opening is the plan (no rank_factor_share on bytes; it stays on verify); FLOORS = (128,
  147); RANK_SCALE_147 = {fp128 1.24, goldilocks 1.14, pasta_q64 1.14, pasta_sis 1.01, pasta
  1.01}. Results at rank 17 under BLAKE3: Goldilocks 76,133 B (70,145 at 128), fp128 85,538
  (75,076), pasta_q64 95,352 (87,654), pasta_sis 112,430, pasta 146,830; the frontend 87,102
  (81,054). The page: radio "147 quantum bits (the most Akita's rank-one compression maps
  allow; the catalog re-planned)", the Security floor paragraph, the margin paragraph, the
  zk and binary-groups mentions; pasta-proof-size.md §9's margin paragraph rewritten with the
  history (150 tried, blocked by the maps, 147 planned).
- THE SLOPES (4d47199403e5): the page's per-doubling opening slope was the 2^14 → 2^16 rows
  (steepest; fp128's 563 was even half of that pair's 1,126). Now the 2^14 → 2^24 rows at
  both floors: 128: fp128 592, goldilocks 555 (scaled), pasta_q64 953, pasta_sis 1,112,
  pasta 1,371; 147: 584, 662 (2^14 → 2^26), 1,104, 1,118, 1,175. Rows with many circuits
  lose a few KB (pasta_q64 rank 17 BLAKE3 94 → 88 KB; the frontend 82 → 81, 84 → 83; the
  Hashes paragraph's per-claim growth 3 to 4 KB / 9 to 12 KB).
- ULRICH'S ANSWER (6ef6bea76388; keep/ulrich-zk-answer-2026-11-12.txt; his commit 1187ef3cfb4a
  "corrected zk mask size", saved as work/ulrich-scripts/frib_optimizer-1187ef3c.sage): the
  mask must be as large as the witness (double rows in the first round; one row was a slip),
  the full-entropy mask lets later rounds run non-zk, the leaf blinders could be dropped but
  stay for a clean analysis, and only the private witness needs masking, not public
  polynomials. Port: `rows = 2 if zk`, `blinder = HASH_BYTES`, leaf = rows × 2^ell × unit +
  blinder; `mask_share = 1`. 𝔽₂ ARC mask rows: +40/+27/+20/+17/+14 KiB at rates 1/4..1/64 with
  fold 0.50–0.93× a step (were +19..+6 KiB, 0.07–0.13×); Zook rows +35..+27 KiB, fold ≈ 0.01×,
  kept as the derived lower estimate ("ways to be more stingy ... zk-ify also the sumcheck
  rounds"). The ARC decider masking all three first-round oracles is an upper bound by his
  "only the private witness" remark; said on the page.
- PENDING: the Pallas factor at 147 (an hour's table) if wanted; BitZ reruns on mains; the
  zk-fold levers for the frontend; the 128-bit slopes' effect on older notes' figures (notes
  keep history).

## 2026-11-14 13:24 UTC: Ragu upstream at 8109a41cc6b5; the online polynomials; the TSVs; BitZ scripts

- The nine root TSVs (older copies of estimates/) moved to work/.
- RAGU UPSTREAM (the checkout's main fast-forwarded 526b0e3ecdc1 → 8109a41cc6b5, 2026-11-13; 268
  commits; udon unchanged at zakura-udon 0.1.0). Our uncommitted `encoded_len` was superseded by
  upstream's wire format (PR #875: `crates/ragu_pcd/src/wire/`, a 28-byte versioned envelope,
  `CompressedProof::encoded_len::<R, HEADER_SIZE>()`, fuse fixtures pinning payload bytes) and
  dropped; the user keeps branch `encoded-len-probe` (1e75f342bf44 over 8109a41cc6b5) with a test
  that prints the sizes (`cargo test -p ragu_pcd --lib probe_sizes_for_the_study -- --nocapture`;
  the crate is no_std, so `std::println!`). MEASURED: compressed r13 h4 7,936 B (7,908 payload), r13
  h2 7,808, r14 h4 8,064, r14 h2 7,936; uncompressed Proof r13 h4 26,480,800 B; Standard profile 50
  native + 45 nested components; Derived 5, OPENED 4, NUM_ONLINE_POLYNOMIALS 2. The +448 B over
  7,460 is exactly the ONLINE POLYNOMIALS (PRs #944, #961 "polynomial oracles"): two unblinded
  polynomial slots per proof, six (point, value) openings per step at ζ (left, right, output slots),
  one opening each, Schwartz–Zippel identities between committed polynomials without coefficients in
  the circuit; Tachyon (research/tachyon at 73031f7a57bd, 2026-11-13) uses them for tachygram set
  polynomials (relations/enforce.rs: poly_equal, poly_product, poly_roots). This is the
  commit-then-challenge mechanism keep/lookups-in-ragu.md assumed. Model: ragu-size-model.py gained
  ONLINE_POLYS = 2 and the `online` term (7,908 at CHECKED_IN; minima 6,436 at rank 14 packed, 6,148
  at rank 15; the 1,120 B and 288 B endoscaling savings unchanged); prose updated in
  pareto-model.py, pareto-template.html (Proof bytes bullet), pasta-proof-size.md §8 and §8.1. STILL
  STALE: the circuit-budget constants (NATIVE_FIXED, NESTED_FIXED, STEP_*): upstream's
  internal/tests.rs pins them now: native Hashes1 1793, Hashes2 1874, Collapse 1455 (the two
  collapses merged), ComputeV 1948, BindChallenges 2032–2048 (FOUR binders), BindBeta 1889,
  BindEndoscalar 940, EndoscalingStep 1995; nested EndoscalingStep 2016, Collapse 1598 (Export
  merged in), ComputeV 1504, Loading 566; stage sizes: native OuterError 186 → 20, InnerError 399 →
  42 (quotient folding, PR #921), PointsWalk 89 → 144; nested inner_error 254 → 37, outer_error 73 →
  11. ProductionRank still R<13>, 4 endoscalings per step; R<14> added 2026-10-28 for the extension
  profiles (the user and Tal found 14 optimal). Refreshing the constants is an hour and a separate
  commit; it moves the Pedersen rows' feasibility at ranks 14–16 by a few percent.
- THE ACCUMULATION-PROOF PROXY (the user asked): the page prices a fold from first principles
  (SUMCHECK_ATOMS 120 + K images + claims), not from the 4.4 KB level figure, which is a
  cross-check within ~20%; the real uncertainty (whether Ragu's step under Akita needs exactly a
  level's two norm sum-checks and images) is within ×1.5 on ~5 KB: ±2.5 KB per edge, ±25% on the
  Akita rows' atoms and BLAKE3 merge gates; decider bytes and prover unaffected.
- SPIKE OF BITZ OVER AKITA (the user asked): two stages, a Python toy (Booleanity sum-check,
  projection norm bound, one Pasta claim; 2–3 days) then Akita's binary groups on `dev` with GKR
  replaced by the Booleanity check (1–3 weeks; risk: the claim machinery for a custom prime).
- BITZ RERUNS: work/bitz-rerun.sh (per profile; `build` was a no-op, the binary already has the
  native flag and `parallel`) and work/bitz-summary.py; outputs bitz-out/rerun/. Not yet run.

## 2026-11-14 14:45 UTC: header 9, the spike, Ragu against Halo 2 measured, BitZ reruns

Commits on main after 5747218: aed6141ba036 (Pedersen header 9, Tachyon's HEADER_SIZE; 8,228 B at
rank 13; artifact v91), 5411a14a1c42 (spike/: the Python spike of the Booleanity-by-projection
frontend, tracked at the user's request; README.md maps it to the page's bits_q64 row). All pushed?
No: the user pushes.

- RAGU AGAINST HALO 2, MEASURED ON THIS M4 MAX (16 cores, mains). Ragu 8109a41cc6b5, zakura-udon
  0.1.0, `cargo bench -p ragu_pcd --features multicore --bench criterion_fuse` (the nontrivial
  Merge2 step at the production rank; logs ragu/work/bench-fuse*.log): one worker 1.45 s (1.46 on
  rustc 1.100.0), 16 workers 0.65 s (0.63–0.70); the accelerated backend equals the reference one.
  So the page's 1.81 s per Pedersen step (pedersen_per_coefficient 6,905 at rank 13) is 24% high,
  not the 3–6× the notes once guessed; a calibration would be ~5,630 word mults per coefficient (NOT
  applied yet). Ragu's capacity chapter's 0.2 s per fuse was another machine. Orchard
  (research/orchard at be4f65946733 = 0.15.5, halo2_proofs 0.3.5, halo2_gadgets 0.5.0, pasta_curves
  0.5.2 glv; and crates.io 0.16.0 with halo2_proofs 0.4.1, halo2_gadgets 0.6.0, pasta_curves 0.6.1),
  its benches/circuit.rs proving group with the recipients widened to 1, 2, 4, 8, 16 in scratch
  projects orchard/work/bench-0.15 and bench-0.16 (the checkout untouched; 0.16's own bench copied
  from the registry for its rand 0.10 `UnwrapErr<SysRng>`; rustc 1.100.0 via RUSTUP_TOOLCHAIN=stable
  since aes 0.9.4 needs 1.89 and the checkout pins 1.88; logs bench-*.log there). Seconds per bundle
  (a 1-recipient bundle is padded to 2 actions):

  | actions | 0.15.5 all cores | 0.16.0 all cores | 0.15.5 one thread | 0.16.0 one thread |
  |---|---|---|---|---|
  | 2 | 0.48 | 0.46 | 3.05 | 2.77 |
  | 4 | 0.89 | 0.83 | 5.77 | 4.89 |
  | 8 | 1.68 | 1.60 | | |
  | 16 | 3.31 | 3.15 | | |

  The compiler (1.88 vs 1.100) made no difference to 0.15.5. TACHYON'S STEPS per transaction
  (stamp.rs `Stamp::prove`): a spend is SpendBind + SpendAction (two fuses, plus an ActionLift per
  anchor span when the spendable lags the plan's anchor); an output is OutputBind (a seed) +
  OutputAction (a fuse); ActionMerge per action beyond the first; FeeFuse; a rerandomize (counted
  as a fuse; its cost unmeasured). The capacity chapter puts a seed at 1.75 fuses. On this machine:
  1 spend + 1 output 11 s one thread / 5.0 s all cores (6 fuses + 1 seed); 2 + 2: 21 / 9.4 s;
  8 + 8: 79 / 35 s (41 fuses + 8 seeds). Against Halo 2's 3.0 / 0.48 s (2 actions) and 22 / 3.4 s
  (16, the one-thread figure extrapolated at 1.4 s per action): 3.5–7× on one thread, 10–20× on
  all cores, because the fuse parallelizes 2.2× on 16 cores against Halo 2's 6.3× (the user: scope
  for optimization; also proving the tree's independent leaves concurrently, which Stamp::prove
  does not). Not counted on either side: Tachyon's per-note background proofs (NoteSeed/
  NullifierDerive, SpendableInit/UnspentFuse per epoch, AnchorSpan) and Ragu compression (left to
  aggregation). Phones, by Geekbench-6 single-core ratios (8 Gen 3 ≈ 1.8× slower, A54's Exynos
  1380 ≈ 4×) and multi-core gains of 1.5–2 for Ragu and ~3 for Halo 2: 1+1 actions A54 25–45 s
  Ragu vs 4–12 s Halo 2, 8 Gen 3 11–20 vs 2–5.5 s; 8+8 actions A54 3–5 min vs 0.5–1.5 min, 8 Gen 3
  1.3–2.4 min vs 13–40 s. Extrapolations, not measurements. The user's concern (a regression over
  Orchard/Ironwood proving) is confirmed by the model and the measurements; whether the Tachyon
  project has compared against Orchard is not visible in its repositories. IDEAS: calibrate the
  Pedersen step to the measured fuse; add "Tachyon transaction" application options (1+1 and 8+8
  actions in Tachyon's own step shapes) beside the Merkle paths.
- BITZ RERUNS DONE (work/bitz-rerun.sh, bitz-out/rerun/{results,summary}.txt; mains; the build was a
  no-op, the binary already had the native flag and `parallel`): the three profiles at 2^25..2^28,
  threads 1 and 10, 5 reps, plus the 2^27 rate-1/8 cell at 10 reps. Everything within 3–5% of the
  2026-10-15 overnight run (slightly faster): e.g. udrg:3:4:128 at 2^27 one thread prove 469–471 ms
  (487), Ligerito 122–123 ms (133); 2^28 806 ms (840). The 2^27 rate-1/8 Ligerito rise (33 → 122 ms
  from 2^26) is real and stable. No model change; the 2026-10-15 TO DO is closed.
- PENDING: calibrate the Pedersen step cost; Tachyon transaction applications on the page; refresh
  the circuit-budget constants from ragu's internal/tests.rs table; the zk-fold levers for the
  frontend; the Pallas rank factor at 147 if wanted.

2026-11-14 14:59 UTC, addendum: with assembly. Neither benchmark above used assembly: pasta_curves
0.6.1 has an `asm` feature (AArch64 and x86_64 backends; the user's ARMv7E-M work is separate) that
orchard does not enable, and zakura-udon 0.1.0 has `aarch64-asm`, which ragu's workspace does not
enable (features traits, poseidon only). Rebuilt with them on rustc 1.100.0: Orchard 0.16.0
(bench-0.16 with `pasta_curves = { version = "0.6.1", features = ["asm"] }`): all cores 0.34 / 0.35
/ 0.62 / 1.16 / 2.35 s at 1 / 2 / 4 / 8 / 16 actions (was 0.47 / 0.46 / 0.83 / 1.60 / 3.15), one
thread 1.83 / 1.88 / 3.75 s at 1 / 2 / 4 (was 2.55 / 2.77 / 4.89): 24–32% faster. Ragu fuse with
`--features multicore,udon/aarch64-asm`: one worker 1.27 s (was 1.46), 16 workers 0.59 s (was
0.63–0.70): 8–13% faster; the accelerated backend still equals the reference. So with assembly on
both sides a Tachyon 1+1-action transaction is 9.8 s one thread / 4.6 s all cores against Halo 2's
1.88 / 0.35 s for two actions (5.2× / 13×), and 8+8 actions 70 / 33 s against 16 actions' ~14
(extrapolated at 0.93 s per action) / 2.35 s (5× / 14×). Logs:
orchard/work/bench-0.16/bench-*-asm.log, ragu/work/bench-fuse-asm.log.

## 2026-11-14 16:08 UTC: Tachyon statements written; Tachyon runs Ragu's MOCK; gate-count probe blocked

- THE STATEMENTS (the user: "write the circuit in the same style it is written in the protocol
  spec and ZIP 2005 ... the high-level statement, with algorithms spelled out"):
  keep/tachyon-statements.md, from tachyon 73031f7a57bd's stamp/proof/{output,spend,stamp}.rs,
  digest/poseidon.rs, gadgets/, keys/, value.rs, primitives/sets.rs, relations/enforce.rs:
  Notation (tagged Poseidon sponge, generators, fixed-base scalar forms, amounts, value
  commitments, notes and keys, epochs and nullifier groups, actions, set polynomials and their
  Pedersen commitments on Vesta, bridge hash, headers), then Output Bind, Output Action, Spend
  Bind, Spend Action, Action Merge, Fee Fuse statements with named conditions, what a stamp
  proof states and what Proof::verify checks natively, and a cost table from the step comments.
  Rendered dark with pandoc + MathJax to work/tachyon-statements.html (work/dark.css inlined);
  the user viewed it in Firefox. Not tracked; the user may want it tracked.
- POSEIDON (the user asked whether the tree uses Poseidon 1.1 and what the circuit commitments
  are): all in-circuit hashing is zakura-udon's Poseidon over Fp, width 5, rate 4, x^5, 8 full +
  56 partial rounds, constants from hadeshash via the daira/pasta-hadeshash fork (same
  generation as Orchard's, width 5 not 3; udon does not say "1.1"); tagged sponge, capacity =
  16-byte domain as an LE integer, no padding (ragu_primitives Sponge). No Merkle path per
  spend: membership via the spendable lineage and set polynomials; the evidence tree is a
  Poseidon 4-ary tree over sealed QR buckets. Commitments: cv = [v]V + [rcv]R with Orchard's
  z.cash:Orchard-cv generators ([-v] for outputs), rk = ak + [alpha]G (Orchard's G), fee
  commitment with a derived trapdoor; sets = prod (X - m) committed as Pedersen vector
  commitments under Ragu's host generators (Vesta), carried as the two online polynomials;
  BridgeHash(C) = [x(C)]G_x + [y(C)]G_y (nested generators of the bridge stage).
- TACHYON RUNS RAGU'S MOCK. crates/tachyon/Cargo.toml depends on the `ragu` facade crate (git
  rev a1395401ae97) with features ["mock"] (dev: + "test-utils"); the facade's `mock` feature
  re-exports src/mock/ (1,675 lines), "an API-level mock of ragu_pcd ... so downstream
  consumers can integrate against it ahead of the real implementation". Its Application::fuse
  commits the online polynomials with real Pedersen generators and checks them, derives zeta by
  BLAKE2b over the step index, the children's header hashes, the commitments and the staged
  values, runs the step's `witness` with a `Simulator` driver (gadget execution, no circuit
  synthesis), and makes a "proof" of BLAKE2b hashes (proof.rs). So: Tachyon's steps implement
  the MOCK's `Step` trait; no real Ragu proof is produced anywhere in Tachyon today; the Ragu
  fuse benchmark and the step counts from Stamp::prove are a projection of what Tachyon will
  cost once ported to ragu_pcd, with the same step shapes (the mock mirrors the API: seed/fuse,
  headers, two online polynomials, staging, bridge hash). The 2,048-gate budget is not checked
  by the mock except for the stage. The Ragu capacity chapter's "0.2 s per fuse" and the user's
  question whether the project has compared with Orchard: the project could not have measured
  transaction proving on Tachyon itself yet.
- GATE-COUNT PROBE (the user: "measure the gate counts"), BLOCKED by the above. Built:
  worktree ~/olddaira/research/ragu-tachyon-pin (branch tachyon-pin-probe at a1395401ae97, the rev
  Tachyon pins) with `pub fn step_synthesis_counts<C, S: Step<C>, R, const HEADER_SIZE>(step,
  stage_size) -> Result<(gates, constraints)>` appended to crates/ragu_pcd/src/lib.rs
  (uncommitted; uses step::internal::adapter::Adapter::with_stage and
  ragu_circuits::testing::synthesis_counts, which needs ragu_circuits' `test-utils` feature);
  probe crate tachyon/work/gates (Cargo.toml: zcash_tachyon by path, ragu_pcd/core/circuits
  by the same git rev, [patch."https://github.com/tachyon-zcash/ragu"] mapping all eight ragu
  crates to the worktree; src/main.rs lists the 39 registered steps, stage size 5, header 9).
  It fails to compile because Tachyon's steps implement ragu's mock `Step<Pasta>`, not
  ragu_pcd::step::Step. Ways forward: (a) a wrapper implementing ragu_pcd's Step for a mock
  Step, delegating witness/staged/polynomials (the Oracles types differ: the mock's
  step/oracles.rs vs ragu_pcd's step/oracles.rs; both expose zeta/query/staged/bridge_hash, so
  a thin adapter may work); (b) a counting Simulator-like driver inside the mock (count mul
  gates and linear constraints as the Simulator executes `witness`) — simplest and faithful to
  what the real Adapter would synthesize, since gadgets are the same; (c) ask the Tachyon team.
  Not pursued further (context low).
- STATE: pqzcash main has 7 commits after 539cccacbf0f unpushed (through 0896b50b579c); the artifact
  is v91; the Ragu checkout is clean on main 8109a41cc6b5 with branch encoded-len-probe
  (1e75f342bf44) and the worktree above; the Orchard checkout is clean with scratch projects under
  work/; Tachyon is clean on main 73031f7a57bd with work/gates. PENDING: calibrate the Pedersen step
  to the measured fuse (1.46 s one core; pedersen_per_coefficient ~5,630); Tachyon-transaction
  application options on the page; refresh the circuit-budget constants from ragu's
  internal/tests.rs; the gate-count probe via (b); the zk-fold levers; the Pallas factor at 147.

## 2026-11-14 17:28 UTC: gate counts measured through the mock; the Pedersen step calibrated; Tachyon transactions on the page

- GATE COUNTS (the user: "measure the gate counts") DONE, through a counting adapter added to Ragu's
  mock in the worktree ~/olddaira/research/ragu-tachyon-pin (branch tachyon-pin-probe over
  a1395401ae97, the rev Tachyon pins): ff0e4eba12a9 adds ragu_pcd's own check, the adapter's counts
  for its test step (11 gates, 28 constraints: SYSTEM gate, zeta and bridge hash, the step's packed
  pair, one query and five openings at zeta; 27 instance elements and ONE); 8ad598ed2c9a adds
  `ragu::counting::step_synthesis_counts` (feature `test-utils`, which now also enables
  ragu_circuits/test-utils): a `Circuit` that mirrors ragu_pcd's adapter over the mock's types
  (stage block, staged values bound by equalities, the mock Oracles, the step's `witness`, the
  unqueried slots opened at zeta by a new `Oracles::finish`, the instance of zeta, twelve opening
  elements, bridge hash and three padded headers) run through ragu_circuits' Counter; its test gets
  the same 11/28 for the same step, so the two adapters agree. The probe crate is tachyon/work/gates
  (ragu by git rev with features mock,test-utils, every ragu crate patched to the worktree;
  `cargo run`; run.log). The earlier ragu_pcd-side helper was dropped. BUDGET at rank 13: 2,048
  gates (n = 2^(rank-2)) and 8,191 constraints; Tachyon's HEADER_SIZE 9, stage 5. ALL 39 STEPS FIT,
  and all compile under the Empty counting driver, so they are written against the driver
  abstraction as the real Ragu needs. Gates/constraints: FeeFuse 1934/3910 (94% of the budget),
  SpendAction 1649/3329, FeeSeed 1639/3316, SpendBind 1630/3270, OutputBind 1467/2948,
  NullifierDerive 1378/2767, OutputAction 1351/2739, EvidenceTreeDescend 1226/2432,
  EvidenceTreeLeafPair 1221/2433, NoteSeed 987/1984, QrBucketSeal 656/1321, EvidenceTreeOpen
  616/1238, UnspentLift 454/878, QrUnspentInit 409/792, SpendableInit 366/743, EvidenceTreeFuse
  353/705, SummaryAdvance 326/665, EvidenceTreeCap 326/660, QrStampIntakeSeed 325/663,
  AnchorSpanSeed 325/665, SummarySeed 324/663, QrSpendableInit 126/253, UnspentFuse 102/212,
  UnspentBind 101/210, NullifierFuse 100/212, SpendableLift 81/169, QrSideDescend 81/160,
  QrIntakeMerge 66/133, EvidenceTreePairFuse 63/129, QrSideSelect 42/86, QrIntakeSplit 41/89,
  QrSummaryIntake 37/85, QrEmptyIntakeSeed 36/85, StampMerge 21/50, StampUnmerge 21/50, StampLift
  19/48, AnchorSpanFuse 18/47, ActionMerge 17/50, ActionLift 17/48. The adapter's share at stage 5
  and header 9 is about 13 gates and 43 constraints.
- CALIBRATION (commit ba52493d1482): pedersen_per_coefficient is now the measured fuse, 1.46 s x
  3e9 / (96 commitments x 2^13) x 13/rank, about 5,570 at rank 13 (was 6,905, +24%); an
  assertion holds the checked-in row's step and merge to 1.46 s; the knob text, the
  Transaction paragraph and pasta-proof-size.md's prover table say so. Pedersen for the
  recovery circuit: 406 s in 278 steps at the checked-in configuration, 151 s at rank 17 with
  70 endoscalings. The paragraph's Goldilocks (17 s) and zero-knowledge Pasta-claims (29 s at
  rank 15) figures no longer matched the model and were corrected: the prose figures are hand
  maintained; a table generated from the model would stop the drift (TO DO).
- TACHYON TRANSACTIONS (commits 3956b76b8d5e and c5807b6fc4d8; artifact v93): txapp options
  tachyon2, 4, 8, 16 (half spends, half outputs; placed before the Merkle paths at the user's
  request). APPLICATIONS["tachyonN"] is a per-node list in each arithmetization and policy: nodes
  SpendBind + SpendAction per spend, OutputBind + OutputAction per output, ActionMerge per action
  after the first, FeeFuse, Rerandomize (20 gates, the adapter's); the page sums ceil(node /
  step_units) over the nodes. A node costs perms x hash(policy) + windows x (2 in Ragu's Pasta
  gates, 4 bit monomials elsewhere) + the rest x mult(arith), the rest taken as Pallas
  multiplications (an overstatement where a gate checks a bit). Figures at floor 128 on one core: 2
  tachyactions, 7 nodes: Pedersen checked-in 10.2 s (7 fuses), Akita Pasta claims 64-bit 0.54 s
  (rank 13), BitZ 0.70 s (rank 20), frontend 0.20 s (rank 19, BLAKE3), Goldilocks 5.2 s in 153
  steps, F2 20 s in 130 steps; zk: Pasta claims 3.7 s, frontend 1.4 s, BitZ unchanged. 16
  tachyactions, 49 nodes: 71.5 / 3.8 / 4.9 / 1.4 / 35 s. The range of step counts is the emulation
  of Pallas arithmetic: 27-36 Goldilocks steps of rank 17 or 23-30 Boolean steps per node. HEADER
  RULE (c5807b6fc4d8, the user's point): a Tachyon application needs header 9, so the page then
  shows the Pedersen rows at header 9 only and adds 7 x 64 bytes to the post-quantum rows (every
  family prices a header element at 2 x 32 bytes; the model exports TACHYON_HEADER and
  HEADER_ELEMENT_BYTES); the 2 and 4 boxes are disabled meanwhile.
- ANSWERED IN CHAT: Qr in Tachyon's step names is quadratic residuosity (qr.rs: an epoch's
  tachygrams partitioned by the residue side of x + R_j); Ragu's fuse samples its blindings
  (application stage blinded, eval-stage blindings rejection-sampled) but fuse/mod.rs says the
  construction does not yet establish zero knowledge, which `rerandomize` is meant to provide,
  so the measured fuse is the only fuse and the rerandomization is counted as a node; the
  Recovery Statement's primary input (ZIP 2005: rt, rk, nf, SigHash) is 5-6 field elements,
  so its header is 6-7 with the suffix and fits Tachyon's 9, which header 2 or 4 does not.
- STATE: pqzcash main at c5807b6fc4d8 plus this entry, unpushed after f6420514abb0; the Ragu
  worktree ragu-tachyon-pin clean at 8ad598ed2c9a; the Ragu checkout clean on main; Tachyon clean
  (the probe under work/). PENDING: refresh the circuit-budget constants from ragu's
  internal/tests.rs; the zk-fold levers for the frontend; the Pallas factor at 147; generate the
  Transaction paragraph's figures from the model; a header for the recovery application as for
  Tachyon's; keep/tachyon-statements.md's cost table now carries the measured counts (its HTML
  render is stale).

## 2026-11-14 18:14 UTC: the recovery header; the circuit budget refreshed; the Tachyon tree re-packed per rank; a 3D unit fix

- HEADER (the user): the recovery-circuit options force header 9 as the Tachyon ones do
  (2c80e9228af2), since the Recovery Statement's primary input (ZIP 2005: rt, rk, nf, SigHash) needs
  six or seven elements with the suffix.
- CIRCUIT BUDGET REFRESHED (c78874c169c8) from ragu 8109a41cc6b5's internal/tests.rs: native fixed
  circuits Hashes1 1793, Hashes2 1874, Collapse 1455 (the two collapses merged), ComputeV 1948,
  BindBeta 1889, BindEndoscalar 940; nested Collapse 1598 (Export merged in), ComputeV 1504,
  Loading 566; an endoscaling step of four points 1995 gates / 3502 constraints (nested 2016),
  split as 451 per point + 191 (constraints 874 + 6), only the four-point step being pinned;
  binders: NUM_BINDERS = challenges::NUM / 2 = 4, so EIGHT challenges, two per binder,
  2032-2048 gates each (590 per challenge + 860 overhead, derived), CHECKED_IN binders 4 (was
  5), rows up to 4 binders, "code" below 4. The model's point counts were wrong by the online
  openings: nested::num_endoscaling_points = 1 + 2(native_rx + 4) + 6 + NUM_ONLINE_QUERIES
  while nested::pcs::num_batched_points = 1 + 2(nested_rx + 4) + 6; with that the fixed point
  is 48 native + 43 nested rx (25 and 29 endoscaling steps; native rx = 19 + 4 binders + 25),
  matching upstream's 50 + 45 components (+2 each) and the measured 7,908 bytes at header 4.
  Emax per rank unchanged (4, 8, 17, 35; 72 at rank 17); min binders 4, 2, 1, 1. Budget
  report: rank 14 E8 2 binders 6,692 / 6,820 B (H2 / H4), packed 6,468 / 6,596; rank 15 packed
  6,244 / 6,372; today 7,780 / 7,908. Prose updated in the page (budget paragraph, knobs) and
  pasta-proof-size.md (§8: 50 + 45 components, 54 steps, 4 binders; 6,372 at rank 14 E16 1
  binder H2; floor about 6.2 KB; smallest 6,468 / 6,244 against 7,780). The PEDERSEN_FUSE_
  COMMITMENTS = 96 assertion still holds (91 circuits + 4 + the step).
- 3D UNIT FIX (da24f3632825, the user's report): with the view held and transaction prover as the
  third measure, a unit change rescaled the points but not the held z range (only the decider
  measure carried it): now both work-unit measures carry it.
- TACHYON TREE RE-PACKED PER RANK (166e65e9c6fa, the user: "the proof tree should be automatically
  optimized per-rank"): the page bins the nodes' circuits first-fit decreasing into the rank's
  step capacity (a node larger than a step takes whole steps, its remainder joins the rest; the
  rerandomization is its own step). Two tachyactions: rank 13 six steps (the 17-gate merge
  rides with FeeFuse), rank 15 two steps; Pedersen checked-in 8.76 s (Tachyon's own 7-fuse tree
  10.2 s), rank 15 / 16 endoscalings / 4 binders 5.4 s (2 steps), best code-change row 4.2 s;
  Akita Pasta claims 0.18 s (rank 15, 2 steps), BitZ 0.27 s (rank 22), frontend 0.09 s (rank 21,
  BLAKE3), Goldilocks 5.2 s / 151 steps, F2 20 s / 129; zk: Pasta claims 3.4 s, frontend 1.3 s.
  Sixteen tachyactions: Pedersen 49.6 s / 34 steps at rank 13, 21.5 s / 8 steps at rank 15;
  Pasta claims 0.53, BitZ 0.56, frontend 0.28, Goldilocks 35 s. The recovery and path options
  were already packed to the capacity (ceil(units / step_units), a circuit may straddle steps).
  Artifact v94. Both intermediate commits of the split were checked by running the model from
  git archive (the first split put two line-for-line constants lines in the wrong commit; the
  class regexes were widened and the split redone).
- STATE: pqzcash main at 166e65e9c6fa plus this entry, unpushed after aedc6a21a62a. PENDING: the
  zk-fold levers for the frontend; the Pallas factor at 147; generate the Transaction paragraph's
  figures from the model; re-render keep/tachyon-statements.md.

## 2026-11-14 18:26 UTC: the second and third measures chosen independently

- (the user) The page's vertical axis was always prover work. Commit b1a58a03b16d: a "Second
  measure" radio group (prover work by default) beside the third (merge gates by default), both
  over the same five measures (prover, merge gates, accumulation atoms, decider work,
  transaction prover); the choice on one side is greyed out on the other. `frontierAmong(pts,
  second, third)` takes the frontier on bytes and both; `measureTitle(m)` replaces
  `thirdTitle`; each axis takes its type (atoms linear, the rest per the scale radio), title
  and held range from its measure, with the work-unit carry on whichever axes are in work
  units (WORK_MEASURES); the transaction select is its own group and applies to either side,
  as does the forced header. The "Which measures" paragraph says so ("Merge gates is the
  default third measure since every family has an estimate of them", the user's wording).
  Artifact v95. The model's pruning is unchanged (PRUNE_MEASURES plus step+merge prover and
  fold, so a row better on any shown measure survives).
- STATE: pqzcash main at b1a58a03b16d plus this entry, unpushed after aedc6a21a62a (seven commits).
  PENDING unchanged: the zk-fold levers for the frontend; the Pallas factor at 147; generate
  the Transaction paragraph's figures from the model; re-render keep/tachyon-statements.md.
- 18:32 UTC, addendum: the two measure groups share one full-width group laid out in two columns
  (bbd7dbe6bef3), since the two-column controls grid had put them diagonally; artifact v96. Main at
  bbd7dbe6bef3 plus this line.

## 2026-11-14 19:22 UTC: the accumulation prover measure (the fold's sum-checks were missing)

- THE USER noticed the frontend's merge prover is flat over ranks 18-21. Two causes: (1) the
  prover measure is the merge circuits' commitments, and the merge circuit (~1.97M digits with
  BLAKE3, ~3.76M with Poseidon) rounds up to the same 2^21 (2^22) digits however it is chopped,
  with the per-circuit claim absorption (8,500 / 19,000 digits a circuit) the only rank term
  below 18 and the padding of one circuit above 21; (2) the model LEFT OUT the fold's own
  prover work: Akita's two norm and range sum-checks over the accumulator, K groups of 2^rank
  coefficients in digits, linear in the step size, where the merge circuit verifies them in
  log size ("Folding and sum-check work is not in these figures", which the user's intuition
  caught). Fold prover (the accumulation argument's native prover) vs merge prover (committing
  the merge circuits): clarified in chat; the page's `fold` field is the zk mask handoff, so the
  new term is called the ACCUMULATION PROVER.
- COMMIT c2a9cf6a5b59 (artifact v97): accumulation_prover = prover + accumulation_sumchecks(variant,
  K, rank, digits): (2 sum-check passes x 5 field mults + 1 for the fold's linear combination)
  x WORD_MULTS[variant] x K x 2^rank x digits (DIGITS[variant], or 1 per bit for the
  frontend); the 5 field mults per digit a pass come from the frontend's measured Booleanity
  sum-check (437.7 ms / 2^27 bits one core = 9.8 word mults per 64-bit digit; an assertion
  ties the constant to BOOL_CHECK). Other rows: accumulation_prover = prover (Pedersen: the
  measured fuse includes its native folding, batching 95 polynomials of 2^13 (2.5e7) and a
  100-point linear combination (1.8e7) = 1% of the fuse; hash-based: the ARC step already
  hashes the new accumulator, one of its two trees, <10% with BLAKE3 and ~half with Poseidon;
  binary groups: the measured opening includes its sum-checks). The measure is the default
  second measure (radio value accumulation_prover, in WORK_MEASURES, table column, hover); the
  transaction measure charges step_prover + accumulation_prover per step; PRUNE_MEASURES
  includes it. Effect: frontend BLAKE3 accumulation prover 1.05e8 at rank 18 -> 3.5e8 at 21
  (prover 7.0e7 flat); Akita Pasta claims rank 17: 1.73e9 vs prover 2.6e8 (85 digits per
  coefficient). Transaction figures (floor 128, one core): recovery: Pasta claims 12 s (was
  3.2), BLAKE3 144 s, Goldilocks 65 s (was 17), frontend 0.41 s at rank 20 (was 0.14 at 21),
  zk frontend 2.5 s, zk Pasta claims 38 s; 2 tachyactions: Pasta claims 0.42 s (was 0.18),
  frontend 0.21 s, Goldilocks 20 s; 16: Pasta claims 1.7 s, frontend 0.83 s, Goldilocks 132 s.
  Pedersen, BitZ, F2 unchanged. Prose: the Which measures and knobs (new Accumulation prover
  bullet) paragraphs, the Transaction, Tachyon and Zero knowledge figures, pasta-proof-size.md
  (prover table caveat; "commitments nearly flat in rank, the sum-checks grow").
- OPEN MODELLING QUESTIONS the user asked about (what else is left out): the claim-field
  sum-check for the Pasta-claims rows (if the evaluation claim's sum-check runs in Pasta's
  field it adds 5 x 32 x K x 2^rank per fuse: under 10% of the digit sum-checks for Akita's
  85-digit coefficients, but up to 8x the frontend's accumulation term if its claims are not
  limb-wise over the small field; the spike says limbs, so probably not); witness generation
  (native hashing for the merge circuit's witness, small against commitments); the
  aggregator's opening/compression of the final accumulator (Akita's catalog levels and
  compression maps; Pedersen's IPA ~2% of a fuse), paid once per transaction off the device
  under the zk note's handoff; accumulator MEMORY (Akita Pasta claims at rank 17: 6 x 2^17 x 85
  digits x 8 B = 535 MB per accumulator; the frontend at rank 21: 100 MB; Pedersen 25 MB), a
  phone constraint the page does not show; native transcript hashing (tiny); phone
  parallelism (the fuse's 2.2x on 16 cores). Not changed.
- STATE: pqzcash main at c2a9cf6a5b59 plus this entry, unpushed after aedc6a21a62a. PENDING
  unchanged: the zk-fold levers; the Pallas factor at 147; generate the prose figures from the
  model; re-render keep/tachyon-statements.md; maybe a memory column or note.
- 19:44 UTC, addendum: a crosshair pointer over the plot in both views (ad78671c4c0d, CSS on
  Plotly's drag layer and 3D canvas), since the arrow covered the hover box; artifact v98. Main at
  ad78671c4c0d plus this line.
- 20:00 UTC, addendum: the measure radio labels are "accumulation prover" and "prover work
  (commitments only)" (3e2e2551e8f1); artifact v99. Main at 3e2e2551e8f1 plus this line.

## 2026-11-14 20:07 UTC: accumulator memory as a measure

- (the user) Commit 31f4a07c0003, artifact v100: `memory` per row, bytes the prover holds between
  fuses, a seventh measure for either axis, in the table (Accumulator bytes column) and the
  hover, and in PRUNE_MEASURES. Lattice rows: accumulator_bytes(variant, K, rank, digits) =
  K x 2^rank x digits x DIGIT_BYTES[variant] (the commitment field's element: 8 B at 64 bits
  (pasta_q64, goldilocks), 16 at fp128, 32 at Pasta's modulus; packed 4-byte storage would be
  a quarter or less since the accumulated norm is below 2^32); the frontend one digit per bit
  at 8 B. Pedersen: commitments x 2^rank x 32 B = 24.9 MB at the checked-in rank 13 (the
  uncompressed Proof measured 26,480,800 B). Hash-based under ARC: arc_accumulator_bytes =
  the codeword (2^log_len x elems x 1/rate elements at ELEM_BYTES, 32 Pasta / 24 Goldilocks
  cubic extension) plus the tree at 2 nodes of 32 B per 16-element leaf; under recursion the
  previous proof (the setdefault to bytes). BitZ (ARC) and F2: packed codeword bits x 1/rate x
  5/32 B (the codeword at 1/8 B per bit plus a tree of 256-byte leaves); bitz_rec the proof;
  binary groups K x 2^bits_akita_log / 8. Figures: Pedersen rank 13 25 MB; Akita Pasta claims
  rank 17 535 MB, Goldilocks rank 17 138 MB; frontend rank 21 101 MB; BitZ rank 20 rate 1/8
  40 MB; F2 rate 1/8 37 MB; binary groups 2 MB; WHIR + ARC with BLAKE3 at rank 13 rate 1/8
  92 GB (39,115 merge circuits x 2^13 x 8 x 32 B), with Poseidon at rank 16 about 3 GB: the
  BLAKE3 merge circuits multiply the accumulator too. The knob text says a fuse holds the
  step's witness and one or two accumulators: two with two real children, one when the other
  child is the bootstrap proof (the fixed base case, recognised by its dummy suffix), as in a
  chain or Tachyon's SpendAction/OutputAction (the user asked; answered in chat).
- STATE: pqzcash main at 31f4a07c0003 plus this entry, unpushed after aedc6a21a62a. PENDING
  unchanged: the zk-fold levers; the Pallas factor at 147; generate the prose figures from the
  model; re-render keep/tachyon-statements.md.
- 20:15 UTC, addendum: the memory knob's "packed storage a quarter or less" was wrong for the 64-bit
  rows; corrected in 904d78e759a2 (32-bit integers: half at 64 bits, a quarter at 128, an eighth at
  Pasta's modulus; the field form made on the fly per sum-check pass), artifact v101. The Akita and
  frontend rows' memory is the same under either hash policy (K x 2^rank digits); WHIR + ARC at rank
  16 rate 1/8 is 74 GB with BLAKE3 and 1.2 GB with Poseidon. The user pushed main through
  50ddcfc6eab0.
- 20:23 UTC, addendum: the memory measure now counts the lattice rows' accumulator at the packed
  width of its norm bound (65f58f7fd0b5, artifact v102; the user: a known per-level bound lets each
  accumulator be stored at its exact width): 21 bits a digit at the handoff, the certified l2 bound
  of about 2^19 plus a sign, five bits fewer per level below the top, the measure being of the top
  level; the field form (8/16/32 B) is computation. Figures: Akita Pasta claims rank 17 175 MB (was
  535), Goldilocks 45 MB, fp128 89 MB, frontend rank 21 33 MB, BitZ rank 20 32 MB, F2 29 MB,
  Pedersen 25 MB. Norm growth: each fold multiplies the entries by up to 40 (ternary challenges of
  l1 weight 20, two children), about five bits a level, so the 2^19 handoff bound is a tree of three
  or four levels; growing beyond costs rows as the square of the bound's bits (five more bits about
  +40%), decomposing costs a recommitment of the accumulator, so within a transaction growth is the
  design and the aggregator decomposes (answered in chat).

## 2026-11-14 21:13 UTC: BitZ's prover in two phases; the family named Kishu; the review of Ulrich's and Quang's statements begun

- BITZ PROVER (the user: check the GKR handling; then "price the two phases separately"; commit
  da6d65f0ea03, artifact v103): the rows scaled Table 10's whole prover by 1.25 at rate 1/8, a ratio
  measured at 2^27. The reruns' phase timings (work/bitz-out/rerun/summary.txt, one thread,
  mains) show the grand-product GKR, which lifts the integer claims into the exponent of a
  generator of F_2^128 and does not depend on the rate, at 79-85% of the prover from 2^25 to
  2^28 (custom:1:4: 82/104, 154/194, 310/367, 566/663 ms), and the whole-prover rate-1/8 ratio
  at 1.00, 1.09, 1.28, 1.18 by size (the Ligerito phase's jump at 2^27). BITZ_PHASES holds the
  GKR share and the Ligerito factor by log bits; bitz_prover_scale(rate, log_bits) = share +
  (1 - share) x factor; BITZ_RATE keeps only the Ligerito bytes. The frontier rows at 2^24.7 to
  2^25.4 bits lose about a fifth: rank 13 rate 1/8 prover 2.1e8 (the page said 3.5e8, stale);
  recovery 0.25 s (was 0.30), two tachyactions 0.21 s (was 0.27), sixteen 0.45 s (was 0.56).
  Also checked: Table 10 is near-linear in bits (2.0-2.4 ns a bit), so the log-linear
  interpolation errs under 2%; the 128-bit prover factor 1.0 holds (the GKR phase is the same at
  100 and 128 bits); this M4 Max is 1.25-1.3x the paper's M5 on one thread; the GKR
  parallelizes 3x (2^25) to 6.5x (2^28) on ten threads, not shown by the one-core figures.
- KISHU (the user chose the name; "Shiba" has no prior use among proof systems but is the
  memecoin; commit 2a7e271b6c52, artifact v104): the BitZ-over-Akita family is Kishu, a Japanese
  breed like Akita and Hachi (the lattice PCS names are dog breeds: Greyhound, Hachi, Akita,
  Grand Danois, Maltese, Jindo); the label, the page's prose, pasta-proof-size.md and the spike
  README say Kishu; the key bits_q64 and the frontend_* identifiers stay.
- THE REVIEW OF ULRICH'S AND QUANG'S STATEMENTS (the user: "check everything they've said that
  was not already contradicted"; the session logs also hold private security-triage material,
  which is excluded): statements collected from WORKING-NOTES, keep/ulrich-*.{md,txt} and the
  user turns of the session logs since 2026-10-13 (the scratch extraction is not kept). Quang:
  (1) price each hash-based scheme with its own recursion rather than ARC; (2) the grand-product
  GKR is the expensive part of BitZ; (3) Kishu's prover is probably overestimated, the loose
  security analysis assuming too much grinding; (4) for a fixed norm bound SIS gets harder as
  the modulus grows, so the module rank shrinks by about the ratio of bit lengths; (5) the QROM
  proof of Akita "in progress, not long" (2026-10-14). Ulrich: (6) 86 openings per input is
  more than the list-decoding regime needs; (7) a field over 128 bits is needed to reach the
  Johnson bound, then far fewer samples; (8) query-phase grinding cuts the samples; (9) a
  stand-alone FRI-Binius at 2^25 bits, rate 1/64 is about 66 KiB; (10) packing straight into a
  191/192-bit field would be more efficient; (11) the ARC decider's first round opens three
  oracles; (12) for FRI-Binius the only secure randomisation is a full-entropy mask in a batching
  step before FRI, while Ligerito takes Zook-style randomisation at negligible cost; (13) the mask
  must be witness-size, blinders droppable, only the private witness masked. Already settled in
  the record: his one-row mask (his own slip, corrected the same day) and (10) (a wash on the
  model). CHECKED SO FAR: (2) holds, 79-85% of the prover measured; (5) NOT DONE as of the
  2026-10-15 revision of ePrint 2026/1983, which says the proofs are in the ROM and the QROM is
  future work (introduction, sections 10 and 14), and none of Quang's later ePrints (2501, 2056,
  2424, 2157) is it; the user will ask him. FINDING on the way: Kishu's rows omit the application's
  constraint PIOP (Zinc+'s UCS sum-checks over the digit table), which BitZ's rows charge at 1.6x
  the PCS prover on the application's share; for the recovery circuit (4.7M application digits
  against 2M of merge) that is roughly a third more on Kishu's figure; not yet modelled. Also
  explained in chat: Kishu has no GKR (a prime field makes the integer recomposition linear; the
  Booleanity certificate replaces what the binary field gave for free), and it beats BitZ on the
  transaction measure through its merge (2.0M digits against 28M bits), not per bit (26-33
  against 9 word multiplications). TO CHECK NEXT: (1), (3), (4), (6)-(9), (11)-(13).
- STATE: pqzcash main at 2a7e271b6c52 plus this entry, unpushed after 50ddcfc6eab0 (nine commits).
  PENDING: the review's remaining checks and its record under keep/; Kishu's application PIOP;
  the zk-fold levers; the Pallas factor at 147; generate the prose figures from the model;
  re-render keep/tachyon-statements.md.
- 21:19 UTC, addendum: Kishu's application digits now pay Zinc+'s constraint PIOP (4cfc722438d3,
  artifact v105): ZINC_PIOP_PER_DIGIT = 1.6 x BitZ's Table 10 prover per bit at 2^25 = 11.4 word
  multiplications a digit, on the step's digits only (the merge circuit's own PIOP is not charged,
  as for BitZ). Effect about 5%, since the fold's sum-checks dominate Kishu's step at ranks 19-21:
  recovery 0.43 s (was 0.41), zk 2.6 s, two tachyactions 0.22 s, sixteen 0.88 s; the earlier "a
  third more" guess predated the accumulation prover. The review finding is closed; the other checks
  continue.
- 21:23 UTC, addendum: the review of Ulrich's and Quang's statements is done, record
  keep/ulrich-quang-review.md (fourteen statements with verdicts and evidence; all hold or are
  judgements except the Akita QROM proof, still future work, and "86 openings is more than needed",
  true only up to the refuted capacity regime; the 2026-10-21 sweep had settled U1-U3). Main at
  fede238cdf62 plus this line, unpushed after 50ddcfc6eab0.
- 21:49 UTC, addendum: EVIDENCE PLAN agreed with the user (pen and paper with computational checks
  first, Lean once the statements hold still; the decoupled modulus first). The statements are
  drafted in keep/kishu-soundness-note.md for review before any proof. Findings while writing them:
  Kishu does NOT use the decoupled modulus (its claims live in F_q = 2^64 - 59 = the commitment
  modulus, over E = F_q[u]/(u^2 - 2); Pasta values come from 32-bit limbs, Lemma B3), so its
  obligations are Akita's own 64-bit soundness, the Booleanity certificate and the limb lemma, and
  the page's "same open soundness obligation" is wrong; design A (pasta_q64) is the one needing the
  no-wrap knowledge-soundness proof, where two details may bite: the quotient k's width grows with
  the accumulated norm (up to 2^49 at N = 2^22, 17 digits, not the 11 of pasta-proof-size.md 6.3),
  and a digit-range product identity over F_p cannot lift for accumulated witnesses (magnitude
  2^270), so the range check must be the l2 norm or apply to fresh digits only. Cost consequence:
  design A's fold sum-checks run over F_p (32 word multiplications a multiplication), so the
  pasta_q64 accumulation term is low by 3-4x (Kishu unaffected: E at 64 bits, measured). Not yet
  changed on the page.

## 2026-11-14 21:54 UTC: STATE for resumption (context low); the Pasta-claims sum-check field fixed

- PASTA-CLAIMS FIX (c8aa3302edbb, artifact v106): accumulation_sumchecks takes the CLAIM field's
  multiplication cost (CLAIM_WORD_MULTS: 32 for the Pasta variants, 8 fp128, 1.5 Goldilocks);
  Kishu passes the 64-bit rate explicitly (its claims live in F_q = 2^64 - 59, E-extension,
  Pasta values from 32-bit limbs). pasta_q64 figures: recovery about 140 s at rank 16 (was 12),
  zk about 170 s; two tachyactions 3.2 s at rank 12 (was 0.42), zk 5.9 s; sixteen 16 s (was
  1.7). Page text: the Kishu paragraph no longer says Kishu shares the decoupled commitment's
  obligation; the accumulation-prover knob says the sum-checks are in the claim field. The
  BLAKE3 figure for the Pasta-claims recovery row was dropped from the Transaction paragraph
  (not recomputed).
- THE EVIDENCE PLAN (agreed): pen and paper with computational checks first; Lean (Lemma L, the
  limb lemma, then the reduction in VCVio, CertifiedJL's tails imported) once the statements
  hold still. The statements are in keep/kishu-soundness-note.md, AWAITING THE USER'S REVIEW:
  Lemma L (no wrap), Lemma B3 (limbs), Theorem B (Kishu's claim reduction: Booleanity via
  Theorem 1 + the projection certificate, the batched sum-check with limb terms, error
  eps_proj + (2m+2)/|E| + Akita's), Theorem A (the decoupled variant's knowledge soundness, to
  be stated once the protocol is written; the non-mechanical points: the quotient k's width per
  level, up to 2^49 = 17 digits at N = 2^22 and the handoff norm against the note's 11; and the
  range check, which must be the l2 norm or fresh digits only, since a digit-range product
  identity cannot lift at 2^270). Proposed order: Theorem B first (Kishu's), with the spike
  extended by the adversarial cases named in the note's §6; then the independent recomputation
  of the draft's 2^-136 certificate at its parameters (four chains 43,43,43,43,40; radices
  2^14,16,8,8,8; geometric grid 1/1024 ratio 33/32, 192-bit CDF rounding, moment order 20);
  then Theorem A adapted from LaBinius; then Lean. Three decisions for the user: the statements
  as written; Theorem B first; (the page fix is now done).
- ASK QUANG (the user will): the QROM proof of Akita (future work as of the 2026-10-15
  revision); whether the composed-chain certificate is on CertifiedJL's roadmap; whether a
  tighter analysis of the rows term exists.
- STATE: pqzcash main at c8aa3302edbb plus this entry, unpushed after e822512dd264 (two commits plus
  this). Untracked: keep/kishu-soundness-note.md, keep/ulrich-quang-review.md (both to keep),
  the scratch extraction of the session logs is in the session scratchpad only. Artifact v106.
  PENDING: the review-record items above; the zk-fold levers; the Pallas factor at 147; generate
  the prose figures from the model (they drift: this entry's figures were hand-updated again);
  re-render keep/tachyon-statements.md; the Transaction paragraph's BLAKE3 figure for the
  Pasta-claims row.

## 2026-11-15 01:00 UTC: the soundness note tracked

- THE SOUNDNESS NOTE is tracked as ragu-pcs/kishu-soundness-note.md (2644176), updated to
  record that the PCS frontier page's Kishu paragraph and the sum-check pricing were corrected
  in c8aa3302edbb, with the draft cited by title and date in place of its local path. The statements
  themselves are unchanged and still await the user's review (Lemma L, Lemma B3, Theorem B,
  Theorem A; Theorem B first). The review of Ulrich's and Quang's statements stays under keep/
  (the user's decision): keep/ulrich-quang-review.md.
- PASTA-PROOF-SIZE.MD's BitZ paragraph said Kishu's Pasta claims go "through the decoupled
  commitment"; corrected to the limb recomposition in the 64-bit field. The rest of that
  paragraph's Kishu figures (88 KB at rank 15, 6.6e8 or 8.4e8, "the 64-bit Akita variant
  dominates it") predate the accumulation prover measure and the Pasta-field sum-check fix, so
  they belong to the pending "generate the prose figures from the model" item.
- STATE: pqzcash main at 6f030d0dccca plus this entry, unpushed after c8aa3302edbb (e1f8fd1d8038,
  2644176, 6f030d0dccca and this). Untracked and kept: keep/ulrich-quang-review.md. Artifact v106.
  PENDING: unchanged from the 21:54 entry, less the note.

## 2026-11-15 02:17 UTC: the prose figures generated from the model; claims guard the wording; sizes in kbytes

- PROSE FIGURES (the user: "please do the generation of figures from the model"; commits
  7588e3ad48a9, 58f2f77ef334, 95da46e6d79d, 09d379daef59; artifact v108): every model-derived figure
  in pareto-template.html and pasta-proof-size.md sits between markers,
  <!--fig:NAME-->value<!--/fig-->, invisible when rendered. The model fills them when it writes
  pareto.html; `python pareto-model.py --fill` writes the values back into the tracked files;
  the default run (and so the book build) FAILS when a tracked value is stale or a claim no
  longer holds, printing the stale markers as old -> new. `--figures` lists every figure.
  The definitions are in define_figures() at the end of the model: shown(family, policy, zk,
  floor, **where) selects rows as the page does (grind "auto" only, the Poseidon option adding
  rows), pick() one row, best_for(family, app, policy) the least-transaction row with tx_steps
  and tx_work, a Python copy of the page's txStepsFor; the page checks the two copies against
  each other on the quoted rows (DATA.tx_checks, a red line at the top if they differ). Names:
  _s seconds, _ms milliseconds, _minutes, _kb kbytes, _pct percent, _min/_max a range's ends.
  Formatting: sig() two significant figures, three from 100 up for sizes and millions.
- CLAIMS (the user: "for wording that is too difficult to generate, you can write assertions
  that will be broken if the wording goes stale"): claim(text, holds) entries fail the run;
  e.g. rank 14 packed beats rank 13 on bytes, prover and atoms; Kishu dominates the 64-bit
  variant under BLAKE3 on every measure but the merge's count; BitZ's zk prover unchanged.
- WHAT THE FIRST FILL CORRECTED: the budget table (binders 4 not 5 at rank 13; 3, 1 fixed
  circuits packed at rank 14, not 4, 2; 72 endoscalings at rank 17, not 70); Pedersen's best
  recovery row 1.9 minutes at rank 17 (was "two and a half"); rank-15 Tachyon 4.2 s and 17 s
  (were 5.4 and 22); Kishu zk 2.5 s (was 2.6); the hash-based ranges widened (WHIR with
  Poseidon 171 to 1,280 kbytes, 27 to 1,900 times Pedersen's prover). Claims that FAILED and
  the wording fixed: BitZ's recursion row has a SMALLER proof than its ARC row (381 against
  489 kbytes) at 7.4 times the prover, so "the proof grows with the merge" was wrong; the limb
  hybrid's prover FALLS 2.2 times under BLAKE3 (its Poseidon over limbs is dear natively), so
  "the prover 1.3 to 2 times" holds for the other three WHIR-type rows only; the F2 family's
  rate-1/2 row is no longer pruned (its accumulator memory is smaller); the 256-bit design is
  up to 7 percent dearer, not a tenth; rank 17 under BLAKE3 saves 0.6 kbytes at the small
  fields, not "a few kilobytes"; BitZ at rank 13 is no longer unbeaten among Pasta-claims rows
  (Kishu beats it on bytes and prover), so the claim is restricted to the hash-based families;
  "the 192- and 191-bit proofs equal" (173 against 174 kbytes) dropped. pasta-proof-size.md:
  the BitZ row (489 kbytes, 2.1e8, 28 million bits, 7.4 ms; was 302, 3.8e8, 31, 5), the WHIR
  measured sizes in kbytes, Goldilocks WHIR 273 to 658 kbytes (was 115 to 228), the F2 row 173
  kbytes and 4.4e8 (was 194 and 1.3e8), the smallest Pedersen proofs with six and three fixed
  circuits packed into three and one (was seven and four into four and two; 6,468 and 6,244
  bytes, 6,372 for the infeasible rank-14 E16 one-binder configuration), the eight challenges
  (was ten), and the Kishu passage rewritten (it said the 64-bit variant dominates Kishu and
  that costing the recovery circuit was the open step). Also fixed: the lede, the frontier
  chapter and the note said "a third measure".
- UNITS (the user: KB is ambiguous; "use kbytes for units of 1000 bytes"): kb() writes
  kbytes, mb() Mbytes; every KB/KiB/MB in the template and the three notes is now kbytes or
  Mbytes (KiB figures converted: 307 KiB -> 314 kbytes, 73 to 86 KiB -> 75 to 88 kbytes, Flock
  200 to 386 KiB -> 205 to 395 kbytes, LaBinius under 100 KiB -> under 103 kbytes, 8 KiB ->
  8192 bytes). The user's other wording fixes: "between BLAKE3 which is the default, and
  Poseidon 1.1"; "Japanese dog breed"; the transaction-prover description in short sentences.
- STATE: pqzcash main at 09d379daef59 plus this entry, unpushed after c8aa3302edbb (e1f8fd1d8038,
  2644176, 6f030d0dccca, a763ce7d7e59, 95da46e6d79d, 7588e3ad48a9, 7f08ab52ee9e, 58f2f77ef334,
  09d379daef59 and this). Each commit was checked by running the model from its archive. Artifact
  v108. PENDING: the user's review of the soundness statements (ragu-pcs/kishu-soundness-note.md),
  then Theorem B; the zk-fold levers; the Pallas factor at 147; re-render
  keep/tachyon-statements.md; the Transaction paragraph's BLAKE3 figure for the Pasta-claims
  recovery row (now easy as a figure).
- 02:37 UTC, addendum: CLAIMS for ARC against recursion (the user asked whether ARC rows are now
  dominated by recursive ones: not under BLAKE3, nor BitZ's or the F2 family's under either hash;
  with Poseidon trees the rate-1/2 recursive rows of WHIR over either field and the limb hybrid
  dominate their ARC rows on all seven measures; both sentences are on the page and claimed), and
  for the page's NEGATIVE statements (rows that do not exist, measures that do not move; the
  user: "the negative claims also need to be guarded"). Two caught stale text: under BLAKE3 the
  small fields have Akita rows from rank 14 (1,740 circuits) and the Pasta variants from 15
  (1,471), not 15 and 16; zero knowledge moves Akita's decider by up to 7% where the 18 atoms
  need one more circuit (edb7659af69a). LAYOUT (the user: walls of text; narrow margins; 70-80
  characters too narrow; tables full width, the budget table may stay in the column; the
  Configuration column wider): bold lead-ins -> h3, the axes list -> headed paragraphs, long
  paragraphs split at topic changes (27 headings, 137 paragraphs), text in a centred column of
  64em at 16px (about 120 characters); the tables sit in the column too, the frontier table
  scrolling sideways, and only the plot keeps the full width (04320b31cac0). Artifact v111.
  STATE: main at 04320b31cac0 plus this line, unpushed after c8aa3302edbb.

## 2026-11-15 09:34 UTC: the Pallas factor at 147 computed; WHIR measured at 147; the width shrink recovered and recomputed; the regeneration document; one family per paragraph

- PALLAS AT 147 (8828a4fb6090): the Pallas infinity-norm width table at 147 bits ran overnight in
  the 147 worktree
  (`infinity_width_table --policy Quantum147BitADPS16 --profiles pallas --format csv --profile local-minimum`,
  work/akita-147-out/linf-width-table-147-pallas.csv and .log): 19,834 s, 5.5 hours, since the
  pipeline's estimator build lacks the `parallel` feature (the 150-bit run with it took 58 minutes).
  rank-scale.py now takes the Pallas CSVs as a third mapping; against the 150 table it reproduces
  1.009, and at 147 the result is the same: 117 -> 118, one instance moves, factor 1.009 -> 1.01
  (the carried bound stands as computed; rounding up is the conservative side). The model holds
  RANK_INSTANCES = 115 (one row per catalog schedule: 79 fp128, 17 fp64, 19 fp32) and RANK_SUMS_147
  per mapping, derives RANK_SCALE_147 from them, and the margin paragraph's sums, factors and moves
  are figures.
- WHIR AT 147 (same commit; scripts/whir-sweep-147.sh, work/whir-sweep-147.log): the reference
  binary at 2^17, both fields, rates 1/2 to 1/8, pow 20, Johnson, --reps 3, at 128 and 147 bits:
  proof ratios 1.164/1.156/1.161 (Field256) and 1.154/1.151/1.152 (Goldilocks3), mean 1.156 ->
  WHIR_SCALE[147] = 1.16 as interpolated; hash ratios mean 1.116 -> WHIR_HASHES_SCALE[147] = 1.12
  (was the interpolated 1.13 literal). WHIR_147 holds the measurements; ARC_FLOOR_PCT = 15. The
  user was confused by the margin paragraph running the WHIR sentence after the Module-SIS rank
  growth (and by my message implying the WHIR change depended on the overnight table); the
  hash-based rows' lambda-only adjustments now have their own heading.
- WIDTH SHRINK (961032ae3dc0): the 150-bit medians' method was not in the notes; recovered from the
  2026-10-15 session log (an inline script: policy_audit.csv at 128 against the 150-bit CSVs,
  cells with w150 < w128, median of w128/w150 by ring dimension). Reviewed: it did not consult
  hit_cap, so a cell capped at 128 but finite at 150 counted as cap/width; with hit_cap excluded
  the medians change little (the x62 cells at the largest dimensions are genuine) so the old
  sentence was sound. My first recomputation (rust-split tables, no strict-decrease filter) was the
  wrong one. scripts/width-shrink.py is the cap-aware method; at 147: 2.1-3.0 at d <= 32, 64:
  q128 10.0, pallas 9.7, goldilocks 5.3, q64 4.9, q32 4.4; 128: 11.5-12.5 (q32 4.5); 256:
  12.9-13.3 (q32 5.3); 512: 14.0-15.3 (q32 6.1, pallas 35.8); 1024: 14.7 (q128 36.2, q32 6.3);
  2048: 36.1. WIDTH_SHRINK_147 in the model; the page's and the note's sentences are figures
  (ranges by dimension group, the 32-bit modulus at the low end, the ~36-fold outliers apart).
- REGENERATING.md (ca653123561e; the user: "make sure that it is documented how to regenerate all
  the numbers", current situation only, no history, no mains-power requirement, a one-line
  `caffeinate -i` note): the figure/claim mechanism, the external checkouts with revisions and
  patches, and per input group the script, invocation and outputs. The scripts moved from work/ to
  ragu-pcs/scripts/ (copies; work/ keeps the originals) with the checkout directory taken from
  RAGU_PCS_WORK (default ../work); scripts/patches/ has akita-pasta-widths.patch (moved),
  akita-147-policy.patch (code-only diff 60b82bc30f4f..2478c43f24ce of the worktree; the tables are
  regenerated by the pipeline) and ragu-counting-adapter.patch (a1395401ae97..8ad598ed2c9a);
  scripts/tachyon-gates/ is the probe crate (its manifest expects ../../crates/tachyon and the
  worktree ../../../ragu-tachyon-pin).
- PARAGRAPHS (2a20f4f52623; the user: "look for other cases where putting different families in the
  same paragraph might cause confusion"): a script listed paragraphs naming three or more
  families; the comparisons stay, the walk-throughs split (Rank's tail, Proof bytes, Accumulator
  memory, Prover work, Decider work, Security floor, BitZ's zk tail, the zk section's Pedersen and
  WHIR paragraph, the transaction paragraph's arithmetizations).
- STATE: pqzcash main at 2a20f4f52623 plus this entry, unpushed after 3ab8793f3d72 (the user pushed
  through it). Artifact v114. PENDING: the user's review of the soundness statements, then Theorem
  B; the zk-fold levers; re-render keep/tachyon-statements.md; the Pasta-claims recovery row's
  BLAKE3 figure. The Pallas factor at 147 is done.
- 09:38 UTC, addendum: the 2D view opened scaled to the whole dataset (the hold box was on from the
  start and its first ranges came from DATA.points), so Pedersen-IPA's hidden rows set the axes; the
  hold box now starts unticked, and ranges taken under the hold come from the plotted points
  (32e212ca8052). Zero knowledge is on by default (e47747c97624). Artifact v115. STATE: main at
  e47747c97624 plus this line, unpushed after 3ab8793f3d72.
- 09:56 UTC, addendum: DEFAULTS and CONTROLS (the user): third measure = transaction prover
  (recovery circuit), unit = microseconds (ae592ea345f9); controls reordered: families; measures
  with the transaction selector (now full width); view, unit, frontier; floor, zk, hashes, changes;
  rank, "PCD headers" (was labelled Pedersen-IPA; it sets every family's headers), Pedersen-IPA's
  fixed circuits, grinding (936d7d01dcfc). Artifact v116.
- 10:22 UTC, addendum: the WHIR-type families and Plonky3 start unticked (the user; Akita dominates
  them and their rows crowd the picture), said in the hash-based families paragraph (8afe39b8e24a).
  Artifact v117.
- 10:41 UTC, addendum: WHIR-type and Plonky3 unticked by default (8afe39b8e24a); the Orchard
  all-cores sentence reworded (0a0f4788d495); the controls REGROUPED after a headless-Chrome render
  (the user: look first; `Google Chrome --headless=new --screenshot --window-size=1920,2300` on a
  copy with the panel's max-height removed, cropped with sips; work/layout-controls*.png): View |
  unit and frontier; Security (floor, zk) | Allowed changes (hashes, parameter filter); rank boxes
  wrapped full width; PCD headers | Family knobs (fixed circuits, grinding) (215ddbb25835). Artifact
  v120.
- 10:45 UTC, addendum: the regrouping revised after the user's look at the render: unit and
  frontier, and fixed circuits and grinding, are separate groups stacked beside View and PCD
  headers; eyebrows simplified and item labels clarified ("conventional hashes only (BLAKE3)" etc.);
  the ranks a 7-column grid of bare numbers, their meaning in the Rank paragraph (073a408b12c7).
  Artifact v121.
- 10:49 UTC, addendum: the grinding select full width below the headers row with "best per row
  (smallest prover)" (the row's prover, which for the hash-based rows is also the accumulation
  prover) (1e2a9a90569c). Artifact v122.
- 10:52 UTC, addendum: thin rules between the controls sharing a group (View: projection, scale,
  hold; Security: floor, zk; Allowed changes: hashes, parameter filter) (9f530ce3de76). Artifact
  v123.
- 11:02 UTC, addendum: every heading has an id and the cross-references are fragment links that say
  "section" (the user: the former paragraphs are sections now); links in the accent colour;
  the Rank section's Pedersen-IPA sentences in their own paragraph (852af0ab76b2, 1a84ce454c72).
  Artifact v125.
- 11:15 UTC, addendum: the table references link to #frontier-table; the table takes its natural
  width (it was squeezed to the column, wrapping the Assumption and Changes cells and setting
  every row's height), the short text columns nowrap, Family 26-30ch and Configuration 40-46ch,
  so rows take up to four lines (checked in the headless render) (6ccd8c965e52). Artifact v127.
- 12:38 UTC, addendum: the unit option is MILLISECONDS (unitFactor 1/3e6; fmtWork: three significant
  figures below a second, whole ms from a second up; the hold carry uses the same factor); the
  model's secs()/minutes()/decider ms figures are three significant figures; the BitZ "unchanged
  with zk" claims allow 1% (3456ff3a7735). Artifact v128.

## 2026-11-15 12:41 UTC: STATE for resumption (context low)

- DONE TODAY, all committed: the prose figures generated from the model with markers and claims
  (REGENERATING.md documents the regeneration; scripts/ holds the scripts and patches); sizes
  in kbytes/Mbytes; the Pallas factor at 147 computed (1.01 stands); WHIR measured at 147 (16%,
  hashes 12%); the width shrink recovered, reviewed and recomputed at 147; one family per
  paragraph; headings with ids and section links, "section" not "paragraph"; the page's
  defaults (transaction prover as the third measure with the recovery circuit, milliseconds, zk
  on, hold off, WHIR-type and Plonky3 unticked, axes from the plotted points); the controls
  reordered and regrouped after headless-Chrome renders (Google Chrome --headless=new
  --screenshot; crop with sips; work/layout-*.png, table-test*.png); the frontier table's
  references linked, its natural width with Family 26-30ch and Configuration 40-46ch (rows up
  to four lines); milliseconds with three significant figures below a second and whole ms
  above, prose times at three significant figures.
- STATE: pqzcash main at the notes commit after 3456ff3a7735; the user pushed everything through
  3456ff3a7735, so only this entry is unpushed. Artifact v128. Tree clean. Shannon's memory-seed has
  uncommitted edits to feedback_durable_prose, feedback_git_safety, feedback_external_reports and
  feedback_readable_prose (the generated-figures rule, the bare-rebase rule, machine details out of
  tracked files, one subject per paragraph).
- PENDING: the user's review of the soundness statements (ragu-pcs/kishu-soundness-note.md),
  then Theorem B with the spike's adversarial cases, the certificate recomputation, Theorem A,
  Lean; the zk-fold levers; re-render keep/tachyon-statements.md; the Pasta-claims recovery
  row's BLAKE3 figure (one more fig()); the user to ask Quang about the QROM proof and
  CertifiedJL's roadmap. Open question from the user: whether the prose seconds should be at
  millisecond resolution too (they are at three significant figures).

## 2026-11-15 14:55 UTC: the zero-knowledge note joins the prose files; the decider ranges; the claims' layout; table units

- The user edited REGENERATING.md (pasta_curves 0.6.1 for the Halo 2 benchmark; e8fa64ed84df). The
  bench crate's Cargo.lock confirms 0.6.1 (orchard 0.16.0, halo2_proofs 0.4.1); its compiled
  artifacts are gone, so the lock file is the record. The table row now says a crate over the
  orchard release, not an Orchard checkout (0817985).
- The BitZ "unchanged with zero knowledge" claims lost their `secs(w) == figure or` branch
  (d5056cec47eb). The user's point: an `or` in a check makes it only as strong as its weaker branch,
  and nothing had established which that was. A failing assertion is replaced by the intended
  test, never widened.
- zk-fiat-shamir-with-aborts.md is a PROSE_FILE (5154b04f3b3f): §5.4's commitment 0.275 s, sampling
  1.26 s at 300 ns a coordinate (4.6 times the commitment), attempt 1.53 s, fold 4.18 s at
  α = 12 and 11.4 s at α = 6 at the note's own parameters (the §5.3 rows in dimension 128,
  N = 2^22); the user proof it is compared with is two to four dozen rank-13 steps over Pasta,
  23.9 to 47.8 s at the page's step plus accumulation prover (0.957 s a step); §5.6's attempt
  about 1.5 s. The old "about a second / three seconds / eight to ten / about ten seconds" had
  assumed ~200 ns sampling and no accumulation prover. Claims guard §5.8's "seconds" and §5.4's
  "noticeable fraction" (4.18 s is a sixth of 23.9 s). pasta-proof-size.md's "about five seconds
  a row" is the planner's runtime, no model figure, left as is.
- Every claim's predicate on its own line aligned under the text (30217a7e4a4a). Python layout rule
  from the user: blank lines between functions and around compound statements inside one, none
  at the start of a block; ruff format next session.
- The decider sentence (c907d448af3f): the Pasta variants, Kishu and BitZ 7.09 to 26.7 ms,
  Pedersen-IPA 41.9 to 384, WHIR over Goldilocks with Poseidon 4.76 to 30.8, WHIR over Pasta 22.4 to
  158, as figures; a claim holds the 64/128-bit lattice, binary-field and BLAKE3 hash-based deciders
  under 10 ms. The "a few milliseconds" at the hashes section was already claimed.
- The frontier table's units are in each cell (816a30aae86d): headings Proof size, Prover,
  Accumulation prover, Decider, Transaction, Accumulator memory, Accumulation, Merge circuit;
  cells "x bytes", "x ms" or "x 64‑bit muls", "x atoms", "x gates"; the JS heading update and
  the `.unit` rule removed. NOT yet looked at in a render.
- STATE: main at 0817985 plus this entry; unpushed from 0151e0ae0ebb on. Artifact v129. PENDING:
  ruff format over pareto-model.py; a look at the table's render; the user's review of the soundness
  statements, then Theorem B; the zk-fold levers; re-render keep/tachyon-statements.md; the
  Pasta-claims recovery row's BLAKE3 figure; the user to ask Quang about the QROM proof and
  CertifiedJL's roadmap; whether the prose seconds should be at millisecond resolution.
- 14:59 UTC, addendum: the page's fmtMs drops trailing zeros (8.9 ms for 8.90:
  `Number(v.toPrecision(3))` before `toLocaleString`); the model's sig() is right. Fix next session:
  keep toPrecision's digits, separators only for the whole-millisecond branch.

## 2026-11-16 19:27 UTC: ruff at 100; the millisecond formatter; the table render; the PCD-headers eyebrow

- The user pushed through d22b90fc02be.
- fmtMs keeps a trailing zero (7934d2a1e4f8): `v.toPrecision(3)` alone below a second. The frontier
  table's render checked in headless Chrome: units in each cell, rows at most four lines.
- pareto-model.py is formatted with ruff at line length 100 (ragu-pcs/ruff.toml; 719f51b365ae), the
  user's choice from 88/100/120/150 with 3,136/2,598/1,984/1,607 changed lines; the page is
  byte-identical before and after. Ruff's choices stand even where odd (a subscript split as
  `CLAIM_BYTES[` / `variant` / `] + K * 128`): the user wants no hand-edits of the formatter's
  output. No format option affects such splits (the options are exclude, preview, indent-style,
  quote-style, nested-string-quote-style, skip-magic-trailing-comma, line-ending,
  docstring-code-format, docstring-code-line-length; preview and skip-magic-trailing-comma were
  tried, same result); only the line length does. After editing the model run
  `ruff format pareto-model.py`; `ruff format --check` passes. The other Python files under
  ragu-pcs/ are not formatted yet, though ruff.toml covers them.
- The PCD-headers eyebrow (61d268112b07): the post-quantum rows sit at header 2, since the header
  boxes select Pedersen-IPA's rows only, so the header-4 post-quantum rows are dominated within
  their families and pruned (9,606 post-quantum rows, all at 2; Pedersen-IPA 178 at each of 2, 4
  and 9), and a Tachyon or recovery transaction reprices them at 9 with 448 bytes more. The
  eyebrow had explained the first half; it now refers to the Proof bytes section, which says
  both, and a claim guards the headers. Control eyebrows refer to the text rather than explain
  (the user).
- The width question: at 120 ruff would avoid the CLAIM_BYTES split but not a `math.log2(` /
  `circuits` / `)` split caused by a long trailing comment; at 150 neither. The user: leave it
  at 100.
- STATE: main at 61d268112b07 plus this entry; unpushed from 7934d2a1e4f8 on. Artifact v132.
  PENDING: the user's review of the soundness statements, then Theorem B; the zk-fold levers;
  re-render keep/tachyon-statements.md; the Pasta-claims recovery row's BLAKE3 figure; the user to
  ask Quang about the QROM proof and CertifiedJL's roadmap; whether the prose seconds should be at
  millisecond resolution; the other Python files under ragu-pcs/ through ruff, if wanted.

## 2026-11-16 19:59 UTC: the PCD header is one application-level setting

- The user: the PCD header is an application-level choice set by its circuit tree, so a row at
  one header is not an alternative to the same row at another and cannot be dominated by it;
  each header entry is a packed Pasta field element for every scheme alike (the native field
  would not be a fair comparison). Done (77680dd0b05f): the rows carry no header and are priced
  without one (every byte formula lost its 2 · H · 32 term; Pedersen-IPA's size() is called with
  H = 0, so it has one row per configuration, 178 instead of 534); the control is a radio of
  PCD_HEADERS = (2, 4, 9), default 2; the page adds the chosen header's bytes to every row
  (HEADER_ELEMENT_BYTES = 64: one packed Pasta element in each of the left and right child's
  copies, the two headers that a merge's instance carries in ragu-size-model.py); a Tachyon or
  recovery transaction forces 9, greys the radio out, and the user's choice returns afterwards
  (userHeader / lastForced in the page). The new rows were checked against the old page: each
  of the 9,784 rows is its old header-2 twin less 128 bytes, and the recursive rows' memory,
  which is their proof, is also 128 less and is left without the header on the page (at most
  576 bytes). The eyebrow refers to the Knobs section, whose new first paragraph explains the
  header; the per-family "header size" knobs are gone; the figures in the text are without a
  header unless they say otherwise, which the note's two least-proof figures do (kept at header
  2, as their sentence says). Three kbytes figures fell by one. PEDERSEN_FUSE_RANK stays (the
  user: fine as is).
- STATE: main at 77680dd0b05f plus this entry; unpushed from 7934d2a1e4f8 on. Artifact v133. PENDING
  as before: the user's review of the soundness statements, then Theorem B; the zk-fold levers;
  re-render keep/tachyon-statements.md; the Pasta-claims recovery row's BLAKE3 figure; the user to
  ask Quang about the QROM proof and CertifiedJL's roadmap; whether the prose seconds should be at
  millisecond resolution; the other Python files under ragu-pcs/ through ruff, if wanted.
- 20:13 UTC, addendum: the Booleanity draft ("Efficient Booleanity Checking via Structured Modular
  Projections", 2026-09-23) and its extracted text moved from work/ to
  keep/bool-checking-private-main3.pdf and .txt, at the user's request; the 2026-10-15 entry names
  the old paths.

## 2026-11-16 20:53 UTC: the Booleanity exposition, on a private branch

- The user: the Booleanity-by-projection technique "sounds plausible but it's exactly the kind of
  thing I would want a Lean proof of", and the draft PDF is obviously AI-written (Quang said it
  needed a lot of cleanup); so an expository book chapter that teaches how it works, for
  cryptographic engineers without a lattice background, with the background results
  referenced (Cauchy–Schwarz, Johnson–Lindenstrauss, Markov, Schwartz–Zippel, Thaler's book
  for sum-check and multilinear extensions; Fiat–Shamir assumed known). The draft is
  unpublished and the user will not scoop or preempt Quang and his colleagues, so the chapter
  lives on the branch `booleanity-exposition` (3225356: book/src/proof-systems/
  booleanity-by-projection.md and its SUMMARY.md line), kept in the private repository even
  when the rest is published, until they agree. Its last section lists the proof obligations
  in dependency order as the Lean targets. CertifiedJL's repository is private (404), so the
  chapter names it without a link; VCVio is linked.
- Rendering gotcha: with mdbook-katex, `\tilde` renders a literal `~` inside KaTeX's spans, and
  mdbook's Markdown pass then pairs the tildes as strikethrough ("unclosed HTML tag `<span>`
  while exiting Strikethrough"); `\widetilde{...}` renders as an SVG and is safe. The included
  notes use no `\tilde`.
- The user cut a paragraph naming "a multiple of q in [0, q) is zero" as Lemma L from the
  chapter as trivial ("AIs often have difficulty deciding which things humans will consider
  trivial"); the soundness note still has Lemma L as its own shared lemma.
- STATE: main at this entry; unpushed: the Booleanity draft's move (1e4cf454f1b8) and this entry;
  the branch booleanity-exposition at 3225356 is unpushed too (the user decides where it goes).
  Artifact v133. PENDING as before.
- 01:42 UTC, addendum: the chapter revised on the branch after the user's reading (its commit
  amended, now db32ab67847c): "Composing the layers" is a subsection; it recalls the lower-tail
  estimate where $z$ is used, explains that $z$ is the argument of $Z_c$'s distribution function
  (not a chosen ratio: the one-layer bound holds for all $z$ at once, $z = 0$ being the zero-output
  event of probability $K^c$), defines stochastic dominance with a link and the coupling in plain
  words (quantile functions of one uniform); a figure of the law of $Z_c$ at widths 43 and 40
  (density, and the distribution function on a log scale), drawn by ragu-pcs/scripts/zc-figure.py
  into book/src/proof-systems/booleanity-zc.svg, with a caption; the Lemma L paragraph cut as
  trivial; sentences split after the long-sentences check. The user left for a meeting with the
  chapter open in Firefox. STATE: main at this entry (unpushed from 1e4cf454f1b8 on: the draft's
  move and two notes commits); branch booleanity-exposition at db32ab67847c, unpushed, the checkout
  left on it. Artifact v133.
- 02:01 UTC, addendum: the chapter's commit amended again (now 1033e1f555a1 on
  booleanity-exposition): the composition subsection is four paragraphs with the figure after the
  one that defines $Z_c$; "the ratio" is named as the energy ratio $E'/Q$; the magnitude paragraph
  says the zero-ratio atom is the floor of any certificate on this estimate, with the draft's within
  about a bit of it; the figure's labels have real subscripts and superscripts (shifted tspans from
  zc-figure.py's fmt()); every inline math span is on one source line (my first re-wrap cut spans at
  spaces; mdbook-katex does not join them; the check is an odd count of `$` on a line without `$$`),
  and §3's display equations are back on their own lines inside the list items. The user asked, for
  n = 2^27, the valid range of r (the revealed coordinates) and its prover/verifier trade-off;
  answered in chat: r ≥ 156 from the terminal atoms alone at 2^-136 (K^r), 160 is near the floor, r
  barely moves either party's cost; the geometry at fixed r is the trade-off, and n enters through
  Theorem 1's cap on Q_0.
- 02:52 UTC, addendum: KISHU USES THE CONVENTIONAL BOOLEANITY SUM-CHECK, NOT THE PROJECTION (the
  user, after the shares and the recursion trade-off were computed). The Booleanity check is 22% of
  Kishu's step prover, 29% of its merge commitments, 10-15% of the accumulation prover, 12-16% of
  the transaction prover, 0.3% of the decider and 39% of the merge gates in the sum-check form at
  the page's rows (ranks 19 and 20); the projection form exists only from rank 23, where it saves 7%
  of the transaction at 0.8 ms more decider and twice the merge. In recursion each projection
  coefficient is a committed digit of the merge (26 word mults) against the 7.3 per bit the
  projection saves, so it is ahead only where 2^rank ≳ 3.6 V − 4.6 V_s − H (rank 23 at the draft's
  geometry); the widths are set by the error target and the first layer's V × S = (g c_1)^2 n, so
  geometry trades verifier description for prover memory only; one digit per coefficient is generous
  (regeneration and E-arithmetic per coefficient, ~100 digits). Ranks of 21 and up are too slow for
  a Zcash transaction (the user). So formally verifying the projection is NOT a blocker for Zcash's
  use of Kishu: the model's comment says so (ba6021aa8b94); the soundness note's Theorem B is
  restated for the sum-check form, error (4m+1)/|E| plus Akita's, no integer lift, with the
  projection form kept as Theorem B′ and its certificate recomputation marked not a blocker
  (87d5315ce74f, amended); the chapter's §7 on the branch says the same (its commit amended). r at n
  = 2^27: floor 156 from the terminal atoms (K^r) at 2^-136, 160 near it; r barely moves either
  party's cost.
- 03:17 UTC, addendum: a cheaper Booleanity for Kishu was proposed and REFUTED against the Akita
  paper (ragu-pcs/work/akita.txt): taking the energy bound from Akita's own norm certification and
  checking the unweighted identity Σ s² = Σ s (one evaluation claim at (1/2, …, 1/2)) does not work,
  because Akita's range and norm checks (§6) cover the successor witness, the decomposed response,
  and the fresh source is bound only as a weak opening (Definition 10.22, a short unit times the
  source is short), so nothing certifies the committed table's integer energy; and a field identity
  Σ s² = v cannot bound integers by itself. Smallness per entry is certified by a vanishing identity
  per entry under random weights, i.e. the conventional check; the group-sum range check the user
  floated has the same gap (small field sums do not lift; x² − x − 1 = 0 has roots when 5 is a
  square). The saving left is batching the Booleanity identity into another sum-check over the same
  table (the step's constraint check). The chapter's §7 records both the recursion trade-off and
  this dead end (branch commit 87aecbc2234d). The pinned Akita checkout's book (mdbook-katex +
  mermaid) renders with `mdbook build --dest-dir` inside the nix shell to ragu-pcs/work/akita-book/
  (opened once in Firefox; the user reloads); its chapters on the fold, the sum-check stages,
  security and binding are the relevant ones; main's book may be newer, which needs the user's
  fetch.
- 03:28 UTC, addendum: the user fetched the Akita checkout; a worktree ragu-pcs/work/akita-main at
  origin/main (d50f700fb1a2, 2026-11-12) has its book rendered to ragu-pcs/work/akita-book-main/ (41
  chapters differ from the pinned 60b82bc30f4f; the pinned render is ragu-pcs/work/akita-book/). The
  book's Jolt chapter is Jolt proving Akita's verifier, not Akita as Jolt's commitment. Answered in
  chat: (1) Akita's "optimized digit range check" (§2.3, §6.1) is not the projection: it is the
  per-entry vanishing check of the alphabet, made cheaper by the involution w -> w(w+1) that halves
  the degree and by a product tree of degree-2/4 sum-checks, still under random equality weights;
  the projection replaces the weighted per-entry check by an unweighted integer identity plus a
  sketched norm bound. (2) Lookups for Booleanity: for a bit-valued committed table a lookup into
  {0,1} is no cheaper, since logUp needs committed inverses (a field element, ~22 Akita digits, per
  bit) plus a per-entry product identity of the same shape as s(s-1) = 0, or LogUp-GKR with a
  log^2-round verifier in the merge; the real form of the idea is a word-level arithmetization
  (k-bit words committed as one digit each, ranges and bit operations by lookups, Lasso-style small
  committed values suiting Akita), a Jolt-style frontend rather than Kishu's, whose lookup verifier
  must be accumulated in Ragu's PCD to pay, as keep/lookups-in-ragu.md concluded (logUp is the
  argument to emulate; accumulation is a Ragu design change).
- 03:38 UTC, addendum: the user asked whether q = 2^64 − 59 can be exploited, e.g. a 64-bit value as
  i + j with i any field element and 0 <= j < 59. Answered: j needs 60 values (0 <= j <= 59) to
  reach 2^64 − 1, since i <= q − 1 = 2^64 − 60; any field element is already an integer in [0, q),
  so the range of i costs nothing and only j (6 bits, excluding 60..63) and carries need Booleanity;
  and 2^64 ≡ 59 (mod q) turns 64-bit carries into a + b = c + 59·carry in F_q and 128-bit limb
  products into a·b = lo + 59·hi, both with free-range field elements lo, hi. So a word-level
  arithmetization over F_q (non-native Pasta arithmetic in four 64-bit limbs, each a field element
  plus a 6-bit correction) would confine Booleanity to corrections, carries and genuinely bitwise
  values, commit about 112 Akita digits per Pasta value (4 × (22 base-8 digits + 6 bits)) against
  Kishu's 255 bits, cut the constraint work for field arithmetic from bit circuits to a few
  quadratic constraints per limb product, and give four limb claims instead of eight; its soundness
  is elementary lifts with explicit bounds, with no decoupling (it sidesteps Theorem A). Canonical
  form: j > 0 only with i = q − 1, enforced by j·(i − (q−1)) = 0. A new frontend to price, not a
  change to Kishu as modelled.
- 03:49 UTC, addendum: the 64-bit-word frontend was NOT built: checked before pricing, the
  representation is unsound for arithmetic over F_q. The field identity a + b = c + 59·carry for a
  64-bit addition also accepts (c − 59, carry + 1) and (c + q, carry), since the identity only fixes
  the integer relation modulo q and q is the word size; a 64 × 64 -> 128-bit split a·b = lo + 59·hi
  has one passing lo for every hi, so it fixes nothing. Disambiguation needs sub-word information,
  i.e. range-checked decompositions, which the free range of a field element does not compose with
  (i = low + 64·high is not unique without bounding high). So the only sound word-level route is the
  standard small-limb emulation already on the page as the Goldilocks variant (a 64-bit field is a
  64-bit field; 1,100 gates a Pasta multiplication without lookups), dominated by Kishu. Verified
  numerically. FOUND MEANWHILE, to raise with the user: Kishu's recovery cost still charges 255
  digits per Pasta multiplication "no quotient", the 2026-11-12 accounting for the DECOUPLED design
  (claims native over Pasta); since 2026-11-14 Kishu is design B (F_q claims, limbs, Zinc+'s integer
  PIOP), under which a·b = k·p + r needs the committed quotient as BitZ's 510 bits do. With 510
  digits a multiplication the recovery circuit is 8.4M digits instead of 4.7M (see the chat for the
  transaction figures).
- 03:56 UTC, addendum: the user's refinement, a free-range 64-bit word plus 32 Booleanity checks
  implicitly checking the other 32 bits, for 32 × 32 -> 64-bit products: also not sound. W = L +
  2^32·H with L the checked low half leaves H free: a fake L + 1 has a passing H = (W − L − 1)·2^−32
  mod q, a 64-bit field element; and a·b = W with a 32-bit and W free pins b only modulo q, so any b
  passes. A field identity pins an integer relation only when every term is bounded within one
  modulus; the free range of one element never bounds a term scaled by 2^32 or by an unbounded
  factor. The one sound use is a product of two already bounded 32-bit values, which is below q
  (margin 2^33) and so needs no range check on its output; but in a limb multiplication the products
  are single constraints anyway, and the cost is the carries' and limbs' bounds (about 1,000 bits a
  Pasta multiplication, the Goldilocks-style 1,100), worse than the integer PIOP's 510 bits.
  Numerically checked. No frontend built.

## 2026-11-19 02:37 UTC: Kishu's Pasta multiplication carries its quotient; the Flock zk rows' history

- The user agreed: Kishu's claims are in the 64-bit field, so a Pasta multiplication is BitZ's
  integer relation with the value and the quotient committed, 510 digits, not the 255 of the
  decoupled design (f419f570dd1b). The recovery circuit is 8.4 million digits as in BitZ; per note
  on one core Kishu takes 0.736 s at rank 21 (was 0.426 s at rank 20), 3.40 s with zero
  knowledge (was 2.55 s); two tachyactions 0.326 s (was 0.217 s; BitZ 0.214 s), sixteen
  1.47 s. The page's arithmetization paragraph says so; the model's comment likewise. Checked
  from the archive: figures and claims pass, the page identical. Artifact v134.
- OPEN, the same origin: the merge's arithmetic is still priced at 255 digits a multiplication
  (the Poseidon permutations, which are Pasta arithmetic, so 510 by the same argument; and the
  sum-check, claim and Booleanity-verifier multiplications, which are over E = F_q[u]/(u^2 - 2),
  where an F_q product is a 64-bit value and a 64-bit quotient, 128 digits, and an E product
  three of them, about 384). A scratch run with those (Poseidon at 510, E at 384) moves the
  Kishu rows a little further: recovery 0.853 s, two tachyactions 0.361 s, rank-17 merge
  2.6 million digits under BLAKE3 and 10.0 million under Poseidon, and the claim that Kishu's
  Poseidon merge prover is about half the 64-bit variant's fails (0.65 to 2.5 of BitZ's). For
  the user's decision.
- The Flock/Binius proof sizes the user remembered were the 2026-11-11 rows (d3c6211ab317): the
  recursion rows' zero-knowledge variants then priced the full mask into the final proof
  (124,480 B at rate 1/64, floor 128, no grinding, against 92,720 plain). Commit 58e60aeebddd
  (2026-11-12, zero knowledge paid once per transaction at the handoff) made the recursion
  rows' zk proofs equal the plain rows, since the public merges and the decider's proof are of
  public data and only the user's handoff is masked, so that row became 89,023 B (now 88,895,
  the header removed). The ARC rows keep the mask in the decider's proof: at rate 1/8 the
  surcharge is 32 kbytes after Ulrich's witness-size mask (6ef6bea76388). Otherwise the family's
  minima have moved by at most 4% since 2026-11-11 (list size 2^7 -> 2^8 from his updated
  optimizer; the header).

## 2026-11-19 04:43 UTC: Kishu's merge arithmetic native over the 64-bit field; both hashes as variants, each a family

- BITZ'S ARITHMETIZATION, read from the paper (§1.2, §2.1, §2.4, §5, §7.4) for the user's
  question whether it can express 64-bit-field constraints or is purely bit-oriented. BitZ is a
  PCS, bit-oriented only in how it commits (every witness element as its bits, pay per bit) and
  in how it proves the one final linear claim (bits in the exponent of F_2^128). Constraints
  live in a separate PIOP over the ring itself (R1CS, CCS, AIR or Zinc+'s UCS), native, one
  constraint per multiplication, no bits; for a finite field the fingerprinting step is skipped
  (§5 step 2). Every witness element of that PIOP is committed, so native F_q arithmetic costs
  64 committed bits per wire and 128 per E wire, with no quotient ("both schemes commit to all
  the bits of witness elements separately", §7.4). The 510 for a Pasta multiplication comes from
  writing Pasta arithmetic as an integer relation with a committed quotient so that the PIOP can
  run over a small random prime (Zinc+'s v - u^2 + n mu in (X - 2)); §5 also allows a PIOP
  natively over F_p at 255 bits a wire with a 255-bit sum-check field. For Kishu the quotient is
  forced, since its PIOP field is F_q. The user's R1CS analogy (bits only at the inputs and
  outputs) holds for constraints and fails for the commitment, which would hold only for a
  layered, GKR-style PIOP that Kishu does not have.
- THE MERGE RE-PRICED (f4abfe822da7; artifact v135): `frontend_merge_digits` charges the sum-check,
  claim and Booleanity-verifier multiplications at E_MULT_DIGITS = 128 (was BITS_PER_VALUE =
  255), and the Poseidon option as Poseidon over F_q at width 12, rate 8, with the x^3 S-box (3
  does not divide q - 1): R_F 8, R_P 42 at 128 bits with the margin from the user's fork of
  calc_round_numbers.py, which reproduces the Goldilocks 8/22 and the 65-bit prime's 8/43 rows
  exactly; 138 S-boxes, 276 multiplications a permutation at 64 digits each (was Pasta's
  Poseidon, 72 x 255 per atom). At rank 17: BLAKE3 1.6M digits in 13 circuits, prover 5.7e7 (was
  2.1M, 17, 7.5e7); Poseidon 1.9M digits, 6.6e7 (was 4.4M, 1.5e8); Kishu's merge prover against
  the 64-bit variant's 200x under BLAKE3 (was 150x) and 4.0x under Poseidon (was about 2x);
  against BitZ 3.3 to 3.8x (was 1.4 to 2.9x); recovery with zk 3.07 s (was 3.40), two
  tachyactions 0.291 s (was 0.326), with zk 1.56 s (was 1.76); the recovery figure 0.736 s at
  rank 21 unchanged. Rows now exist at rank 13 under BLAKE3 (the per-circuit claim 8,000 digits
  of 8,192; 10,365 circuits) and at rank 14 under Poseidon (9,300). Claims restated: the ranks;
  "Poseidon merge prover about half the 64-bit variant's" became a figure (4.0) with a claim
  that it is smaller. The recovery paragraph's hand-written "4.7 million digits", missed by
  f419f570dd1b, is now the generated 8.4 million. The comment introducing the family no longer says
  the claims go through the decoupled commitment.
- BLAKE3 AGAINST POSEIDON FOR KISHU'S MERGE (the user's point): the digit measure charges no
  constraints, and the merge circuit's own PIOP is not charged (as for BitZ), while a BLAKE3
  compression is 7,904 constraints (one relation per 32-bit addition, one per XOR bit;
  BLAKE3_CONSTRAINTS) against a Poseidon permutation's 276, so constraints favour Poseidon. On
  digits Poseidon is 17% more per absorbed byte; the break-even is a constraint at about a third
  of a committed digit (a digit about 56 word multiplications: Ajtai 24, Booleanity 10, the
  fold's sum-checks 22; a degree-2 sum-check row 18 to 24), right where a plausible estimate
  sits. The user: too close to call, many modelling choices could sway it either way, so both
  hashes are kept as variants of Kishu, and the arithmetic-hash option must show both; the
  dominance checking and the frontier collapse then do the right thing. The former sentence
  "with a conventional hash the merge is cheaper here" is gone from the page and the comment.
- EACH VARIANT A FAMILY (8e85e0621782; artifact v136): the Poseidon rows are the family
  `bits_q64_poseidon` ("Kishu ..., Poseidon (draft)", gold: #c9a000 light, #ffd740 dark), the
  BLAKE3 rows stay `bits_q64` ("..., BLAKE3 (draft)"), so each has its own colour, checkbox and
  per-family frontier; the page's filter shows the BLAKE3 family under either option and adds
  the Poseidon one under the arithmetic-hash option, the prune key already included the policy,
  and `kishu_best` takes the better of the two for the figures that quote Kishu's best row.
  The family list is in three sections separated by rules (`GROUPS` in the template):
  Pedersen-IPA; the lattice-based schemes (the five Akita variants, the two Kishu variants, the
  binary groups); the hash-based ones. Checked in a headless-Chrome render
  (work/shot-families.png).
- FOUND, NOT CHANGED: Kishu's transcript and instance bytes use pasta_q64's 32-byte claim width
  (`akita_absorbed_bytes("pasta_q64")`, `CLAIM_BYTES["pasta_q64"]`), whereas Kishu's sum-check
  messages and evaluation claims are E values of 16 bytes (plus 32 bytes of limb values per
  circuit's Pasta claim), so its absorbed bytes and claim bytes are overstated by up to 2x. Also:
  a 64-bit decomposition of an F_q element is not canonical for values in [q, 2^64), harmless
  inside field arithmetic, needing a cheap range check where a wire's bits are hashed. For the
  user's decision.
- STATE: main at 8e85e0621782 plus this entry, unpushed from 1e4cf454f1b8 on (the user pushes); the
  branch booleanity-exposition at 87aecbc2234d, unpushed. Artifact v136. PENDING as before: the
  user's review of the soundness statements, then Theorem B; the zk-fold levers; re-render
  keep/tachyon-statements.md; the Pasta-claims recovery row's BLAKE3 figure; ask Quang about
  the QROM proof and CertifiedJL's roadmap; the other Python files through ruff, if wanted.
- 05:08 UTC, addendum: BitZ and Flock first in the family list's hash-based section (b7a94f2aa506).
  Then the three items found, in 784d422cb8cc (artifact v138): Kishu's transcript and claims at E's
  16 bytes (`CLAIM_BYTES["kishu"]`, `ATOMS_PER_COMMITMENT["kishu"]` = 8, a pseudo-variant outside
  VARIANTS), the Booleanity sum-check's 1,744-byte transcript absorbed with them, and under BLAKE3 a
  range check against q on every prover-supplied word before hashing (RANGE_CHECK_DIGITS = 63: 57
  products for bits 63 to 6, about five for the low six, one constraint; the images are instance
  data and need none; Poseidon absorbs field elements and needs none). Effects: the per-circuit
  claim 4,400 digits under BLAKE3 and 4,900 under Poseidon (were 8,000 and 9,300), so Kishu has rows
  from rank 13 under both hashes (402 circuits at rank 13 under BLAKE3) and the rank claim is
  restated; rank-17 proofs 80 kbytes; the Poseidon merge 1.7M digits, prover 6.1e7. The family
  list's swatch box now takes the label's first line, level with the checkbox (the user's report;
  checked in a render). FOUND, NOT CHANGED: Kishu's decider is priced with the Pasta-claims factor
  of four (`akita_verify("pasta_q64")`) although its claims are E values at the 64-bit profile,
  where the Goldilocks entry applies; and its opening bytes come from the Pasta-claims plan
  (`akita_bytes("pasta_q64")`), whose extra bytes over the Goldilocks plan are Pasta-width elements.
  For the user's decision. The user asked how a claim's prose is kept in sync with it: it is not,
  mechanically; the claim's text is a label, the sentence has no marker, and the correspondence is
  by reading (answered in chat, with a marker-and-hash mechanism proposed).
- 05:27 UTC, addendum: CLAIMS TIED TO THEIR SENTENCES (7fc1cf492df3; the user: "tie claims to a
  short name in the same way we do for figures"). `claim(name, text, holds)`; the guarded sentence
  sits between `<!--claim:NAME:HASH-->` and `<!--/claim-->` in the page or a note, HASH the first
  six hex digits of SHA-256 over the claim's text (several claims on one sentence: names
  comma-separated, the hash over their texts joined); the run fails on a stale hash, a failed claim,
  a claim with no marker in any file, a marker naming no claim, or unbalanced markers; `--fill`
  writes the hashes and prints each reworded claim's text; `--figures` lists the claims too.
  Sixty-three claims (one was a single-line call the first pass missed), fifty-eight sentences: 41
  in the template, 7 in pasta-proof-size.md, 2 in the zk note. The mapping from claim to sentence
  was made by a scratch keyword-and-neighbouring-figure matcher over the prose, then reviewed by
  hand; the scratch scripts are not kept. REGENERATING.md describes the markers. FOUND BY THE
  MAPPING: pasta-proof-size.md's BitZ sentence still said "nothing with Pasta claims has both a
  smaller proof and a cheaper prover", which Kishu falsified on 2026-11-15 when the page's copy was
  restricted to the hash-based families; it now matches the page. Then (d2ef4f5466d4; artifact
  v139): the family list under the headings Pre-quantum, Lattice-based and Hash-based in place of
  the group's eyebrow and the two rules, and the labels shorn of "(not post-quantum)", ",
  hash-based" and ", lattice" (the user). Checked in a render.
- 05:30 UTC, addendum: KISHU ON THE GOLDILOCKS PLAN (9f77d802c3fc; artifact v140): its opening bytes
  and decider follow the Goldilocks variant (`akita_bytes("goldilocks")`,
  `akita_verify("goldilocks")`, log_len in that variant's 22-digit coefficients, its rank scale and
  image share), since Kishu's claims are at the 64-bit profile in a small extension as that
  variant's are; the Pasta-claims plan had Pasta-width elements and the decider the Pasta factor of
  four. Rank 17: proof 69 kbytes (was 80), decider 2.26 ms (was 6.55), 7.1 times smaller than BitZ's
  proof (was 6.1), the Pasta-group decider range from 2.22 ms; under Poseidon Kishu's proof is 10
  kbytes smaller than the 64-bit variant's (new claim kishu_poseidon_proof_smaller on that
  sentence's marker). The two items found and not changed earlier today are thereby closed. STATE:
  main at this entry, unpushed from 1e4cf454f1b8 on; artifact v140. PENDING: constraint costs for
  the bit arithmetizations (not charged anywhere); the 2026-11-14 open modelling questions; the
  Pasta-claims recovery row's BLAKE3 figure; the zk-fold levers; the user's review of the soundness
  statements.
- 05:38 UTC, addendum: the frontier table sorted every column as text since the units moved into the
  cells (816a30aae86d): the sort now takes the leading number and ignores the unit (bf12dd4e3985;
  artifact v141; the user's report).

## 2026-11-19 13:06 UTC: constraint costs charged; Kishu's multiplication by two routes; the Pasta arithmetic column; the 3D default view

- THE PASTA COLUMN (ad3a8427c654; the user: "native" conflated support for Pasta claims with the
  efficiency of Pasta arithmetic, and "claims are over Pasta" overstated it too). Setting
  efficiency aside, every scheme can prove statements about Pasta values, so the dominance
  requirement is a threshold on cost. The table's column is now "Pasta arithmetic", per row:
  native (a gate over Pasta's field), relation (integer relations over committed bits with the
  result, quotient and carries committed and no committed intermediate wires), limbs (limb
  products as committed wires in another field), bits (a Boolean circuit); PASTA_ARITH in the
  model sets it per family, the Kishu and BitZ rows add their route; the dominance rule counts
  native and relation (PASTA_COUNTS); the page's "Pasta as a requirement" section says so, and
  that how efficiently each realisation performs is what the transaction measure's application
  costs show. The claim pasta_native_list was restated, and its marker's hash went stale and
  was refilled, as designed.
- KISHU'S PASTA MULTIPLICATION IS NOT ONE RELATION (found while counting constraints): BitZ
  checks a b = k p + r over the integers by projecting it to a random prime, which needs
  evaluation claims modulo that prime; Akita gives claims in one fixed field, and modulo a
  fixed q the relation is unsound (the prover chooses r). Two sound routes, BOTH modelled as
  rows of each Kishu family (the user: "both ... the point of the comparison matrix is to
  compare"), a `route` attribute in the label, the prune and dedup keys and the Pasta column:
  limbs, the relation checked coefficient by coefficient over 29-bit limbs that are linear in
  the bits (virtual), 17 coefficient constraints of up to 9 product terms each bounded below
  q/2, a committed carry of 34 bits per coefficient, so 1,088 digits and 98 product terms a
  multiplication; fingerprint, BitZ's check in three PIOP instances over random 52-bit primes
  (a nonzero 510-bit integer vanishes modulo one with probability about 2^-43; three
  independent instances for 128 bits), 510 digits a multiplication, and per step about
  sqrt(2^rank) integer column sums per instance from BitZ's tensor split, each exact as one
  claim in F_q (below q/2), committed as 61-bit digits (265,000 digits a step at rank 21) with
  three more transcripts for the merge above. The fingerprint route is about half the limb
  route's prover on arithmetic-heavy circuits and heavier in design and verifier; the user had
  guessed the opposite. BitZ keeps its single relation (its commitment proves integer claims
  exactly). The soundness note does not yet state either route's lemmas: the limb route's
  coefficient identities (Lemma L at each coefficient, the carry ranges) and the fingerprint
  route's exactness of the column sums; to add when the user reviews it.
- CONSTRAINT COSTS CHARGED (0dd5f71092e6; the user: "let's charge the constraint costs"). For Kishu:
  a product term of a constraint costs CONSTRAINT_TERM_WORD_MULTS = 9.8 word multiplications
  (the measured Booleanity sum-check's per-entry rate, a degree-2 relation under eq weights;
  asserted equal to BOOL_CHECK), a nonzero of a linear form 2 (small or power-of-two constant)
  or 4 (field constant) as one extension-element multiplication in the matrix-evaluation
  phase, linear forms over word entries (the table laid out by bit position, a word's
  evaluation a batch of column claims). Per component (terms, nonzeros): an XOR bit (1, 4), a
  32-bit addition (1, 4) with 33 bits, a 64-bit addition two halves (2, 8) with 66 bits since
  a 64-bit sum can wrap modulo q (BLAKE2B_BITS_KISHU 50,944), BLAKE3 (7,904, 31,616), BLAKE2b
  (26,368, 105,472), a Sinsemilla chunk its 1,013 products plus two selected coordinates
  materialized as 510 committed bits with one 1,279-nonzero linear constraint each (otherwise
  a 1,024-bit linear form enters every limb product), the reductions (4,000, 12,000), Poseidon
  over F_q (276, 13,800 field nonzeros: about fifty state words per form after the partial
  rounds' layers), range checks (63, 189), an E multiplication (3, 12), a bit gate (1, 3).
  The application's PIOP work per application and route is PIOP_WORK, exported as DATA.piop
  and added by the page's txWork and the model's tx_work (recovery: 0.0120 s by limbs,
  0.00409 s by fingerprint on one core); ZINC_PIOP_PER_DIGIT is gone. The merge: its own
  constraints' PIOP (now in the accumulation prover, 88aa22a3dfe2, after the user's question what
  "prover work" means: the merge's commitments alone), its own sum-check transcript absorbed
  by the merge above (four E elements a round, log2(digits) + 1 rounds) and the child's
  transcript verified (four multiplications a round); an application step pays its
  transcripts' absorption and verification in the merge above and, by the fingerprint route,
  its column sums (kishu_step_overhead_digits). The circuits-per-merge fixed point measures
  the marginal circuit at six against five, since at two against one the merge's own
  transcript gains a round. With commitments and constraints charged, per 64 bytes absorbed,
  BLAKE3 costs 670,000 word multiplications and Poseidon over F_q 650,000, within 3% (claim
  hash_within_quarter); both stay as variants. The page documents the BLAKE3 accounting (the
  user asked). Results at rank 17 under BLAKE3: merge 1.9M digits in 15 circuits (was 1.6M,
  13), prover 6.6e7, proof 69 kbytes, decider 2.33 ms; the recovery circuit 17 million digits
  by limbs and 8.5 million by fingerprint; best rows: recovery 0.781 s at rank 21 by
  fingerprint (was 0.736 by the single relation), with zero knowledge 3.90 s, two tachyactions
  0.385 s at rank 20 with Poseidon by fingerprint, sixteen 1.56 s; Kishu's merge prover 170x
  the 64-bit variant's under BLAKE3 and 3.5x under Poseidon; 2.9 to 3.3x BitZ's.
- THE PAGE (5730da6d96cb, 0f55a46fcf3a): the 3D view is the default, camera eye (-1.25, -1.25, 1.0)
  at the corner where bytes and both measures are smallest, bytes receding to the right and the
  second measure to the left, perspective (the user: orthographic looked wrong as the default), with
  an "orthographic projection in 3D" checkbox in the View group; a swap button between the measure
  groups exchanges the second and third measures. The default axes stay accumulation prover and
  transaction prover with the recovery circuit, log, milliseconds.
- STATE: main at the commits above plus this entry, unpushed from ad3a8427c654 on (the user pushes).
  Artifact v145. PENDING: the soundness note's lemmas for the two routes and the user's review
  of it; the 2026-11-14 open modelling questions (the Pasta-claims rows' claim-field sum-check,
  witness generation, the aggregator's opening, phone parallelism); the Pasta-claims recovery
  row's BLAKE3 figure; the zk-fold levers; constraint costs for the other families' merges
  (Ragu's PIOP is evaluation-based and in the claims already, but the hash-based rows' PIOP
  verifiers in their merges are not counted, as the BitZ paragraph says).
- 13:10 UTC, addendum: toggling the orthographic projection carries the live camera, so only the
  projection changes (0d5b4a496b05); the measure eyebrows shortened to "2D vertical axis" and "2D
  marker size, 3D vertical axis" with two lines reserved, since the swap column had made them wrap
  unequally (the user's report). Artifact v146.
- 13:20 UTC, addendum: the commitments-only measure is "prover commitment work" everywhere it is
  named (4bceec616dda; the user), the two rank claims restated with it and their marker refilled;
  artifact v147; unpushed from 4bceec616dda.
- 13:36 UTC, addendum: the user asked why the table never shows "relation, limbs": the two routes
  differ only in the application's cost, so under the transaction measure the fingerprint row
  dominates its limb twin (half the digits on the recovery circuit) and under any other third
  measure the rows are identical and both appear. Found on the way: the fingerprint route's per-step
  cost was charged on every step; now only on applications with multiplications (`route_step`,
  DATA.has_mults), so the routes tie on the path applications. The Pasta classes are a list on the
  page. Commits 4bceec616dda, 7c23f5aef66c, b748596628d0 and this one, unpushed; artifact v150.

## 2026-11-20 03:08 UTC: Kishu's zero-knowledge cost; the mask's width and the sampler; rounded Gaussians

- WHERE KISHU'S ZERO-KNOWLEDGE COST GOES (the user, late on 2026-11-19: "Kishu is paying a lot
  in tx prover cost for zk. can we improve it?"). The 3.90 s recovery with zk (rank 18,
  fingerprint route) is: the fold 1.39 s (the sampling 1.29 s at 300 ns a coordinate, the masks'
  commitments under the masked matrix 0.065 s, the fold's own merge 0.039 s); the steps and
  merges 2.50 s, 33 at 75.8 ms, against 0.777 s plain (5 steps at rank 21), since the masked
  rank factor 2.22 raises the Ajtai rate from 23.7 to 45.3 word multiplications a digit and the
  fold, which grows with the rank, pulls the optimum down to rank 18; the constraint PIOP 4 ms.
  Why rejection sampling (the user's question): flooding would need σ about 2^λ times ‖cs‖ and
  the rank with it; rejection sampling gives the exact centred Gaussian at σ = α‖cs‖ for
  M = exp(12/α + 1/(2α²)) attempts; a one-shot abort-free mask by a Rényi argument is a
  judgement call, not taken.
- THE COST OF A WIDER MASK (the user's question): each doubling of α adds one bit to the masked
  bound's log (39.2 / 40.2 / 41.2 / 42.2 / 43.2 at α = 6 / 12 / 24 / 48 / 96, against 27
  unmasked), so the rank factor is 2.11 / 2.22 / 2.33 / 2.45 / 2.56, the masked digit 43.4 /
  45.3 / 47.3 / 49.3 / 51.4 word multiplications, the slices a coordinate 8 / 9 / 9 / 9 / 10, the
  attempts 7.5 / 2.7 / 1.7 / 1.3 / 1.1, and the recovery with zk 6.09 / 3.90 / 3.31 / 3.00 /
  2.89 s at ranks 17 / 18 / 19 / 19 / 19. Bytes and the decider do not move. A sampler at
  100 ns gives 2.62 s (rank 19) and, with α = 24, 2.28 s. A transaction with four recovery
  inputs pays the fold once: 2.21 s a note at rank 19.
- THE MODEL (8d7efa746446; artifact v151): `kishu_costs(K, circuits, rank, hp, check, floor, zk,
  route, alpha, sample)` returns a Kishu row's fields and the fold's parts (sampling, masks,
  merge), and the row loop takes its fields from it; `mask_rank`, `mask_length` and
  `mask_attempts` take α, `ajtai_per_coefficient` takes α; `kishu_zk_best(app, alpha, sample,
  count)` recomputes the page's zk rows at another width or sampler cost (the circuits stay,
  since the zk-layer merge's extra atoms depend only on the slices' rounded log, asserted) and
  `kishu_zk_optimum` minimises over MASK_ALPHA_GRID (4 to 1024 by quarter octaves) at
  SAMPLER_RATES page / fast / cheap / free (900 / 300 / 60 / 0 word multiplications, 300 / 100
  / 20 / 0 ns); `--figures` prints the per-application table (KISHU_ZK_ALPHA). The row data is
  unchanged (both pages' DATA parsed and compared; only the self-check list grew). The page's
  zero-knowledge section has the breakdown, the sampler, the α table and the sweeps, guarded by
  the claims kishu_zk_steps_over_fold, kishu_zk_rank_below_plain, kishu_zk_falls_with_alpha,
  kishu_zk_sampler_larger_lever, rounded_gaussian_negligible and alpha_choice_near_optimum.
  `th .sym` keeps α and β out of the table headings' uppercase, which rendered them as Latin A
  and B (the user's report; the µs fix of 96c874866e2a had gone with the microseconds).
- THE WIDTH THAT MINIMISES EACH APPLICATION'S ZK TRANSACTION (the user's question), with the
  recovery per note and the seconds at the optimum against α = 12:

  | application | 300 ns | 100 ns | 20 ns | free sampler |
  |---|---|---|---|---|
  | recovery | 181: 2.87 (3.90) | 181: 2.09 | 76: 1.54 | 64: 1.32 |
  | 4 recovery inputs | 181: 6.79 (8.84) | 181: 5.21 | 64: 4.09 | 32: 3.76 |
  | 2 tachyactions | 152: 1.51 (2.05) | 181: 1.06 | 64: 0.778 | 32: 0.697 |
  | 4 tachyactions | 304: 2.14 (2.83) | 108: 1.47 | 90: 1.13 | 45: 0.977 |
  | 8 tachyactions | 181: 2.97 (4.05) | 181: 2.23 | 64: 1.67 | 32: 1.51 |
  | 16 tachyactions | 108: 4.61 (5.93) | 108: 3.34 | 90: 2.64 | 45: 2.34 |
  | 1 path | 215: 0.567 (0.801) | 256: 0.388 | 90: 0.252 | 90: 0.193 |
  | 2 paths | 128: 0.824 (1.17) | 152: 0.535 | 128: 0.354 | 64: 0.282 |
  | 4 paths | 256: 1.16 (1.63) | 256: 0.804 | 90: 0.533 | 90: 0.415 |
  | 8 paths | 128: 1.75 (2.45) | 152: 1.17 | 128: 0.807 | 64: 0.664 |
  | 16 paths | 215: 2.57 (3.44) | 256: 1.85 | 90: 1.31 | 90: 1.07 |
  | 64 paths | 215: 6.13 (7.85) | 90: 4.76 | 76: 3.71 | 38: 3.39 |

  The optima are high (the user: "much higher alphas than I expected") because each attempt
  samples and commits the accumulator's K·2^rank digits, six steps' worth, while a doubling of
  α costs about four percent on each step's digits, and because the measure counts the user's
  prover only: the rows term on every public merge (the matrix is shared), the masked
  accumulator's tenth slice from α = 64 (the transfer and the aggregator's range checks) and
  the memory are outside it. Even a free sampler leaves the optima at 32 to 91, since each
  attempt still commits the mask. The minimum is shallow: within two percent from 76 to 860 at
  300 ns and from 32 to 260 at 20 ns for the recovery circuit. The user: about 80 is more than
  sufficient; checked, α = 80 is within 2.6% of the least for every application at every
  sampler rate (the claim alpha_choice_near_optimum). The page keeps α = 12.
- ROUNDED GAUSSIANS IN PLACE OF THE EXACT DISCRETE SAMPLER (the user's question: has it been
  considered, how hard, and the saving; papers in keep/ as 2017-1025.pdf, 2026-2583.pdf,
  2019-1011.pdf, 2008.03855v1.pdf, 2017-480.pdf, 10770212.pdf). Hülsing, Lange and Smeets (PKC
  2018, ePrint 2017/1025) put rounded Gaussians into Lyubashevsky's scheme and BLISS: the
  rejection lemma's analogue holds with the same M (their Lemma 3.1 and Theorem 3.1, σ =
  ω(‖v‖√log m)), the rejection rate unchanged; their AVX Box–Muller sampler takes 27,672
  cycles per 1,024 coordinates, 47,576 with its ChaCha20 randomness, on a 3.5 GHz Haswell (7.7
  and 13 ns); their §5.2 bounds the finite-precision loss by the Rényi divergence of order ∞.
  Jeudy (ePrint 2026/2583, October 2026), Theorem 3.1: with Sheppard's correction σ(s) =
  s − 1/(24s), the rounded Gaussian over Z^n at any centre is the discrete Gaussian of
  parameter s to a Rényi divergence of order a of 1 + 73an/(33177600 s^8) + o(s^-9); so the
  proof replaces the real rounded mask by the ideal discrete one at that loss, which at our s
  of 2^20.9 (α = 12) and N = 2^22 is below 2^-163: the rejection-sampling theorem and the
  simulation of the note's §4 are untouched. The remaining question is finite precision. The
  PKC 2018 bound is about 2τσ·2^-p a coordinate for p bits: at p = 53 and τσ = 14σ = 2^24.7
  that is 2^-27 a coordinate and 2^-5 over a fold of 2^22, enough for search-type security by
  Prest's order-a Rényi bound (ASIACRYPT 2017, ePrint 2017/480) but not for the simulation's
  closeness. The same 2^-27 is the fraction of coordinates that double precision leaves
  undecided between two integers (a coordinate's error is its size times 2^-53), one coordinate
  in 32 folds; refining those in higher precision, with a rigorous error bound on the double
  computation (the error from the uniforms' 53-bit truncation is about 2^-29 a coordinate by
  the Box–Muller derivatives, and a correctly rounded libm gives the evaluation's), makes the
  rounding exact and leaves no precision argument. COSAC (PQCrypto 2020, ePrint 2019/1011) is
  the other route, rejection from the rounded Gaussian to the exact discrete one at about two
  trials a sample, which needs an exp per trial. Karney's 300 ns is corroborated: Du, Fan and
  Wei (arXiv 2008.03855, Table 1) measured RandomLib's exact normal sampler at 2.1 to 3.5
  million samples a second on an i7-8550U. The saving, at 20 ns a coordinate (the measured
  rate with randomness plus the boundary check and scaling, MASK_CHEAP_SAMPLE_WORD_MULTS = 60):
  recovery with zk 1.80 s at α = 12 (rank 20) and 1.54 s at α about 76, against 3.90 s; what
  remains is the masked rank on the steps. Difficulty: low; a paragraph in the zero-knowledge
  note citing Jeudy, and the exact-rounding sampler as implementation work. The note's §5.4
  sentence that Karney's sampler or a high-precision CDT is the standard answer is now out of
  date; not changed, for the user's wording.
- STATE: main at 8d7efa746446 plus this entry, unpushed from 8d7efa746446 (everything through
  3336531 was pushed). Artifact v151. PENDING: whether to set α (80?) on the page and in the note's
  example; the note's §5.4 sampler sentence and a remark in its §5.6 that the transaction measure
  prefers a wider mask; then as before: the soundness note's lemmas for the two routes and the
  user's review; the 2026-11-14 open modelling questions; the Pasta-claims recovery row's BLAKE3
  figure; the hash-based rows' PIOP verifiers in their merges.
- 03:30 UTC, addendum: THE PAGE'S MASK IS NOW α = 48 WITH THE 20 NS ROUNDED-GAUSSIAN SAMPLER
  (847ec5f982f7; artifact v152; the user: "use α = 48 and 20 ns", after the comparison of 48, 64 and
  80: the worst excess over each application's optimum across the four sampler rates is 6.5% at 48,
  3.7% at 64 and 2.6% at 80, all at Karney's rate on the path-only shapes, and under 1% at 20 ns or
  free; 48 is the widest of the sweep's widths with nine slices a coordinate, 64 and 80 take ten,
  and its rows term on the public merges is 3% below 80's). MASK_ALPHA = 48 (rank factor 2.45, log β
  42.2, 49.3 word multiplications a masked digit, 1.28 attempts), MASK_SAMPLE_WORD_MULTS = 60;
  KARNEY_SAMPLE_WORD_MULTS = 900 and NOTE_MASK_ALPHA = 12 keep the zero-knowledge note's §5.3 and
  §5.4 example as it was, under the note's own figure names note_mask_attempts and note_sample_ns
  (its figures did not move). SAMPLER_RATES are now page (20 ns), karney (300), fast (100) and free.
  Results: Kishu's recovery with zk 1.54 s a note at rank 20 (was 3.90 at rank 18): fold 0.336 s
  (sampling 0.162, the masks' commitments 0.133, the fold's merge 0.041), nine steps at 134 ms, 1.20
  s; with Karney's sampler it would be 3.00 s at rank 19, at 100 ns 2.19 s; four recovery inputs
  1.02 s a note at rank 21; two tachyactions 0.780 s (was 2.05); Akita with Pasta claims 149 s (was
  167) and two tachyactions 4.25 s (was 5.86). The α table on the page is at the page's sampler: 6 /
  12 / 24 / 48 / 96 give 2.41 / 1.80 / 1.59 / 1.54 / 1.54 s at ranks 19 / 20 / 20 / 20 / 20, so the
  claim kishu_zk_falls_with_alpha now says it falls to 48 and is within two percent at 96. The
  optima at the page's sampler are 64 to 130 (recovery 76, within two percent from 32 to 260), at
  Karney's 110 to 300, at 100 ns 91 to 260, free 32 to 91; the page's 48 is within 2.8% of every
  application's optimum at its sampler (2 and 8 paths are the worst) and 6.5% at Karney's (the claim
  alpha_page_near_optimum, at three and seven percent). The page's zero-knowledge prose now says the
  page's sampler is the rounded Gaussian and quotes Karney's as the exact alternative; "a Gaussian
  width of twelve times the norm" became the figure mask_alpha; the transaction-prover paragraph no
  longer says the sampling is the larger part, which the Pasta variants' masked digit now outweighs.
  The zk note's §5.4 sentence on Karney and the CDT is still to be reworded, and its §5.6 could say
  what the page chose. The per-application table of the 03:08 entry stands, with the "20 ns" column
  now the page's.
- 03:43 UTC, addendum: THE ZERO-KNOWLEDGE NOTE'S WORKED EXAMPLE IS AT THE PAGE'S PARAMETERS
  (b584a4422502; the user: "use the new parameters for the zk notes"). §5.3 now assumes weight-20
  challenges in the accumulation matrix's ring dimension of 512 and α = 48: ‖cs‖₂ ≤ 2^17.3, σ ≈
  2^22.9, ‖z‖₂ ≈ 2^34.9, ‖z‖∞ ≈ 2^26.7, J = 9, masked β ≈ 2^42.2, masked rank 350 field elements
  (11.2 kbytes) by the (log β)² rule that §5.5 confirms at its bounds (Akita's estimator at 2^42.2
  was started in the background at the end of the session,
  `cargo run --release --example pasta_rank -- 128 4194304 42.2 42.6 43.2` in work/akita-src, log
  work/pasta-rank-48.log; if it gives a different row count, the §5.3 row and note_masked_rows in
  the model should take it), padding ≈ 30K digits; the mask costs 2.45 times the rank, 9 times the
  witness, 1.3 attempts. §5.4: the commitment is N/d = 2^13 NTTs of size 512, 2^24.4
  multiplications, 2^29.4 word multiplications, 0.232 s; the sampling 0.0839 s at 20 ns as a rounded
  Gaussian, an attempt 0.316 s, a fold 0.406 s (0.854 s at α = 12, 2.33 s at α = 6, 1.91 s with
  Karney's sampler); the fold is under three percent of a two-dozen-step proof (claim
  mask_fold_small_fraction, which replaces mask_fold_noticeable_fraction); the challenge-set point
  says why d = 512 and weight 20; the sampling point now carries Jeudy's theorem, the PKC 2018
  sampler's rates, the exact-rounding argument and Karney's rate as the alternative (the §5.4
  sentence "Karney's exact sampler or a high-precision CDT is the standard answer" is gone). §5.6's
  table has the weight-20 rows for α = 96, 48, 24, 12, 6, 4 first (10 slices and 15.7 Mbytes at 96),
  then the weight-32 and weight-16 rows, and its text records the page's choice and the measure's
  limits. §5.7: the block factor 2.00 instead of 2.45, eight digits, 12.6 Mbytes; k = 9 candidates a
  block. §5.8: the claim mask_fold_phone_seconds (renamed from mask_fold_under_second at the user's
  request, for what the sentence says: a fraction of a second on a fast core, a few seconds on a
  phone) replaces mask_fold_seconds; batches of 4 / 11 / 33 candidates for one percent at α = 48 /
  12 / 6; the transfer 14 Mbytes at 27 bits a coordinate. §5.9: 350 rows, a fold of under half a
  second. The example's figures are generated from the page's constants (note_* figures in
  define_figures; NOTE_MASK_ALPHA is gone). The page itself did not change (artifact v152 stands).
  The sentence-length check was run on the rewritten passages and the new sentences split; the
  pre-existing long ones in §5.8 were left.
- STATE: main at b584a4422502 plus this entry, unpushed from 8d7efa746446 (the user pushes).
  Artifact v152. PENDING: the estimator's row count at 2^42.2 for §5.3 (above); then as before: the
  soundness note's lemmas for the two routes and the user's review; the 2026-11-14 open modelling
  questions; the Pasta-claims recovery row's BLAKE3 figure; the hash-based rows' PIOP verifiers in
  their merges. A measurement of a rounded-Gaussian sampler on the M4 Max (Box–Muller in doubles
  with the boundary check) would replace the 20 ns assumption; not started.
- 03:44 UTC, addendum: the estimator run finished in seconds (726f62bdf8fa): Pallas needs 349 rows
  at 2^42.2 (the rule's 350), 356 at 2^42.6 and 366 at 2^43.2, all at block 484; §5.3's masked rank
  row is the estimator's again (NOTE_MASKED_ROWS = 349 in the model, asserted within a percent of
  the rule), §5.5's ladder has the three new bounds, estimates/pasta-rank.csv was regenerated with
  them (the earlier rows reproduced exactly) and scripts/akita-pasta-estimates.sh lists them. So
  nothing is left to run overnight; the one open measurement is the rounded-Gaussian sampler's rate
  on the M4 Max. STATE: main at this entry, unpushed from 8d7efa746446 (the user pushes); artifact
  v152 (the page did not change after 847ec5f982f7).
- 03:54 UTC, addendum: SHORTER SENTENCES ON THE PAGE (3eefd98cd856; the user, on the zero-knowledge
  section's first sentence: "this is too long; look for other long sentences in existing prose"): a
  scan of the template's paragraphs found 127 sentences of 40 words or more; the zero-knowledge
  section's long ones (about twenty) and every sentence of 60 words or more elsewhere were split at
  clause boundaries, one claim to a sentence, with the markers kept; the eight of 60 or more that
  remain are lists of parallel values (the decider ranges, the three packings, the NTT's operations,
  the BLAKE3 accounting, the Boolean merge's parts, the per-scheme result lists, the shrink ranges).
  About ninety sentences of 40 to 59 words are left for a later pass. The claim
  bitz_recovery_zk_unchanged's sentence now says "since the masking fold grows with the rank" (it
  said the mask's sampling, which is small now). Artifact v153. STATE: main at this entry, unpushed
  from 8d7efa746446.
- 10:11 UTC, addendum: the two parenthetical section links, "prover commitment work (the section
  below)" and "with exact rounding (the zero-knowledge section)", are links on the phrases
  themselves (0809eb1a67bd; the user: "Just link \"prover commitment work\". Look for similar
  cases"); the other in-page links are clauses ("as the Hashes section says") and the controls'
  "(see text)" is the deliberate pattern, both left; the notes' "(§5.5)" references are section
  numbers, left. Artifact v154.
- 10:14 UTC, addendum: the controls' "(see text)" and "(see the Rank/Knobs section)" are gone; the
  zero-knowledge checkbox label and the Rank and PCD header eyebrows are the links themselves, with
  the page's ordinary link underline and colour (ecee0e182f79; the user: "(see text) can also just
  make the label a link", "they should have the normal underline and highlight cues"; checked in a
  render of the three groups). Artifact v155.
- 10:19 UTC, addendum: EVERY CONTROL EYEBROW IS A LINK (43854d8bc939; the user: "all of the eyebrows
  have things they can usefully link to", and "can't that just be <a href class=eyebrow>"): second
  and third measure to #measures, the transaction select to #transaction-prover, view to #axes, work
  unit to #prover-work, frontier to #frontiers, security floor to #security-floor and zero knowledge
  to #zero-knowledge, allowed changes to #changes, rank, PCD header to #knobs, the fixed circuits to
  #circuit-budget, grinding to #grinding, and the family headings (GROUPS carries the href now)
  Pre-quantum to #circuit-budget, Lattice-based to #trust, Hash-based to #hash-based. An eyebrow
  that is wholly a link is `<a class="eyebrow">`, with
  `.group a.eyebrow { color: var(--accent-ink) }` so the muted eyebrow colour does not win over the
  link colour; one with a tail keeps `<span class="eyebrow"><a>…</a> tail</span>`. Checked in
  renders. Artifact v156.
- 10:20 UTC, addendum: zero knowledge is its own control group with its own linked eyebrow, stacked
  under the security floor in the left column with the allowed changes on the right, as the view row
  is laid out (4319af93337a; the user: "make Zero knowledge its own eyebrow"); the checkbox label is
  plain again. Checked in a render. Artifact v157.
- 10:25 UTC, addendum: the grinding eyebrow's tail is "(query phase proof-of-work)" so that it fits
  on one line (7f3429f8fe11; the user). Artifact v158.
- 10:27 UTC, addendum: the limb hybrid is defined at its first mention in the ARC-against-recursion
  section (WHIR with the Pasta witness as four 64-bit limbs a coefficient tested over Goldilocks, a
  Pasta merge circuit; the family list's "Pasta claims, 64-bit limbs" rows), with an id that the
  later mentions link to, and the Knobs entry calls it the limb hybrid too (8ad075e8535e; the user:
  "the limb hybrid is not explained"). Artifact v159.
- 10:27 UTC, addendum: the lede's sentence on the drafts is the user's wording, naming Kishu ("Two
  experimental drafts join them: BitZ's arithmetization over Akita, called Kishu; and Flock-style
  Boolean circuits over Akita's binary groups.") (39bd0385a0fe). Artifact v160.
- 10:32 UTC, addendum: THE SCHEME SECTIONS ARE REGROUPED (08a868d9ccdb; the user: headings
  "Pedersen-IPA", "Lattice-based" and "Hash-based" at the same level, "families" rather than
  "schemes" for consistency; "Knobs" is "Control knobs"): h2 Pedersen-IPA (h3 Circuit budget, id
  kept), h2 Lattice-based families (h3 Akita: the merge estimate and the circuits fixed point that
  were in Circuit budget; h3 Kishu; h3 the binary groups), h2 Hash-based families (h3 WHIR and FRI:
  the hash-based merge estimate from Circuit budget; h3 The 𝔽₂ family, id binary-field-systems kept;
  h3 BitZ). The Frontiers subsection "The hash-based families" is "Where the hash-based families
  stand" to avoid the clash; the family-list headings link to the three new sections; the two
  "binary-field section" links say "𝔽₂ family section"; Kishu's first mention of BitZ links to its
  section, which now follows it. The trust section stays its own h2. Artifact v161.
- 10:36 UTC, addendum: the Frontiers subsection "Where the hash-based families stand" is gone
  (47af194e083a; the user): its first sentence, that the WHIR-type and Plonky3 families start
  unticked since Akita dominates them, is the lede's last sentence, and the rest (Poseidon-tree
  figures, WHIR with ARC dominated, the decider's three oracles, the lower rates and grinding,
  Goldilocks and the limb hybrid, what the hash-based route has) opens the Hash-based families
  section before "WHIR and FRI"; the id hash-based had no other links. Artifact v162.
- 10:40 UTC, addendum: the Hash-based families section opens with two short paragraphs
  (bbdaf48fe58d; the user: an introduction that reads first, without excessive detail): the families
  and what the route has that Akita does not, then the Poseidon-tree convention and a one-sentence
  verdict (WHIR with ARC dominated; the F2 family and BitZ the efficient end). The WHIR and FRI
  subsection took the detail: the dominance figures, the decider's three oracles, the rates and
  grinding with the extrapolation, Goldilocks and the limb hybrid, then its merge estimate ("The
  merge is estimated, as Akita's is", no longer "also"). The claims whir_rate32_third_off and
  whir_gold_sixth_off moved with their paragraphs. Artifact v163.
- 11:03 UTC, addendum: THE PAGE IS A NATIVE BOOK CHAPTER (429af2d59483; the user: the iframe
  integration was clunky; keep the artifact updating; "the plot and controls should retain the dark
  background for contrast; the rest can follow the theme of the book"). One template, two outputs:
  `pareto.html` as before for the artifact, and for the book `pareto-book.html` (the text, no h1, no
  blank lines, so Markdown sees one HTML block; included by `{{#include}}` in pcs-frontier.md, which
  is now just the heading, a full-width style line and the include), `pareto.css`
  (write_book_files/scope_css in the model: every rule under `#pareto`, the page's variables mapped
  to mdbook's `--bg`, `--fg`, `--icons`, `--quote-border`, `--links`, `--mono-font`; the light
  family palette on `#pareto` and the dark one under `.coal`, `.navy`, `.ayu`; `#pareto .top`
  carries the standalone dark theme for the plot and controls; the page's body, h1–h3 and p rules
  and its font families dropped so the book's typography applies; mdbook's table striping and header
  background undone inside the page), `pareto.js` (the script in an IIFE over `window.PARETO_DATA`,
  with a message in #selfcheck if the data is missing) and `pareto-data.js` (the data as a script,
  not JSON fetched: a fetch fails from a file: URL, which the user hit, and a script keeps the 5
  Mbytes out of mdbook's search index, which now holds the page's text). build-book.sh copies the
  four into book/src/proof-systems/ (ignored); the old pareto.html copy there is gone. The template
  now reads its theme from `#pareto .top` and the swatches use `var(--c-…)` in place, so the same
  script serves both pages; `#plot` is border-box so it matches the controls' height (the user
  noticed the 2 px). Checked: the built chapter from a file: URL in headless Chrome with software
  WebGL (rust theme; the prose area follows the theme, the panels stay dark; the frontier table in
  the theme), the standalone page unchanged in look, the search index holds the prose and not the
  data. mdbook-katex sees no `$` since the script is external and the prose has none. Artifact v164.
- 11:08 UTC, addendum: the plot overlapped the controls after the book's sidebar was toggled (the
  user's screenshot): Plotly's responsive option follows window resizes only, so a ResizeObserver on
  #plot now calls Plotly.Plots.resize, debounced to a frame, and #plot clips its overflow (07043b27ae85).
  Artifact v165.
- 11:25 UTC, addendum: the one-column layout is a container query on `.wrap` (container-type:
  inline-size), so it applies at the page's own width in the book's column as in the standalone page
  (the user: that behaviour is good and should be retained in both); the camera's eye scales by
  max(1, 600 / plot width) at the first render and on width changes, through the ResizeObserver,
  since Plotly's vertical field of view is fixed and a narrow plot crops the scene sideways;
  css_rules skipped no whitespace before a comment, so the rule after a comment came out unscoped,
  found when the container rule did not fire in the book (bf732212ba8e). Checked at 1300 px (one
  column), 1700 px (two) and the standalone at 900 px (one). Artifact v166.
- 12:11 UTC, addendum: FIREFOX WHEEL GESTURES OVER THE EMBEDDED PLOT, OPEN. The user (Firefox 158 on
  the MacBook, trackpad): on the book chapter the plot zooms much faster under a two-finger vertical
  scroll than on the artifact, and a horizontal scroll rotates only when zoomed far out; the
  standalone `pareto.html` opened as a file: URL behaves like the artifact, so the book page is the
  difference; Chrome is fine on both. Firefox's console warns on the book page about a scroll-linked
  positioning effect, which is mdbook's menu bar positioned from a document scroll handler (book.js
  `controllMenu`); staktrace.com/spout/entry.php?id=834 explains that Firefox scrolls wheel input on
  the compositor without waiting for the page. Plotly 2.27's 3D wheel handler (3d-view-controls): if
  |dx| > |dy| it rolls the camera about the view axis by dx·π·rotateSpeed/innerWidth, else it zooms
  by exp(zoomSpeed·dy/innerHeight·(now − lastT)/20), lastT the camera clock that the scene's rAF
  loop refreshes each frame; mouse-wheel scales line-mode deltas by the canvas's ex height.
  Measured, and all the same on both pages: the camera clock stays 17–25 ms behind (user's Firefox
  and headless); the user's event captures show pixel-mode deltas of 1–3 at 8–20 ms spacing, dy 1 →
  factor 1.0011, 2 → 1.0024, 3 → 1.0025–1.0065, exactly the rule, on both pages; dragmode and camera
  mode are turntable on both; headless Firefox through geckodriver with real WebDriver wheel input
  (bursts of 20 × 8 px) zooms ×1.07 per 50 px on both and never rolls on dx; one wheel listener on
  the canvas on both (render() re-runs on mdbook's root-class changes at load but Plotly.react adds
  no listener); no Plotly resize, relayout or react calls and one ResizeObserver callback over 3 s
  idle and 15 wheel events on both. Ruled out: a stale camera clock, doubled listeners, a resize
  feedback loop, line-mode deltas, the camera mode, my MutationObserver. Still open: whether the
  document scrolls under the pointer during the gesture on the book page (Firefox's compositor may
  scroll before the page's handler prevents it; the user was asked to log document scroll events);
  the plot is narrower in the book (574 px against 890 at a 1400 px window with the sidebar), with
  the eye scaled out by 600/574. The harnesses are ragu-pcs/work/firefox-wheel*.py, firefox-count.py
  and firefox-resize.py (geckodriver and python selenium are now in the user's nix profile; headless
  Firefox renders WebGL). Everything above 8d7efa746446 is unpushed; artifact v166.
- 12:12 UTC, addendum: the document does not move while scrolling over the plot on either page (the
  user), so page scrolling under the pointer is ruled out too; every measured quantity is now
  identical between the two pages and the Firefox difference stays unexplained. Untested ideas for
  the next session: compare the pages at the same plot width (the book's plot is 574 px against 890,
  which changes the eye scale and the scene's size in the view); the `container-type: inline-size`
  and `overflow: hidden` on the plot's box interacting with Firefox's wheel transactions; mdbook's
  `<html>` being in standards mode where the standalone, with no doctype, is in quirks mode; and
  recording a whole gesture's events and camera on both pages into a file for a side-by-side plot of
  distance against time.
- 12:37 UTC, addendum: THE FIREFOX DIFFERENCE WAS STATE IN THE TAB, NOT THE PAGE. The user suggested
  quirks mode first: the standalone with a doctype added (standards mode) and the built chapter with
  its doctype removed (quirks mode) both behaved correctly on the trackpad. So did seven more
  variants in standards mode: the chapter without book.js, without the chrome stylesheet, with the
  content column's overflow visible, with the body's horizontal overflow visible, with the sidebar
  and menu bar hidden, with the menu bar alone hidden, and the standalone at the chapter's column
  width (plot 576 px). The original chapter still misbehaved in its own tab; then the user reloaded
  that tab and the misbehaviour did not reproduce. Nothing had changed: the tree is at 624b2135b711
  and the book's copies of pareto.js, pareto.css, pareto-data.js and pareto-book.html are identical
  to the model's outputs. The four slashes in the user's URL were a red herring (headless Firefox
  keeps `file:////` as the href and lays the page out the same). Headless probe
  (work/firefox-compat.py, log work/firefox-compat.log): the only quirks-mode differences are the
  scrolling element (body against html) and which of the two carries the viewport height. The plot
  box, the canvas, the camera and the zoom from twenty 8 px wheel events are the same on all four
  pages. The user's conclusion: something in the browser's state was broken and is no longer broken;
  closed, not to be pursued unless it recurs (reload first). The variant files are
  work/pareto-standards.html, work/pareto-standards-narrow.html and pcs-frontier-*.html in the
  book's output directory, which the next build wipes; the harnesses work/firefox-compat.py,
  firefox-loadcheck.py and firefox-href.py. STATE: main at this entry, unpushed from 8d7efa746446
  (the user pushes); artifact v166.
- 12:51 UTC, addendum: THE BOOK'S TABLES FILL EVERY ROW (647547f9d1e5; the user: the cells had the
  page's background, which looked odd, and after a first fix with mdbook's own striping, "I'd mildly
  prefer alternating between slightly contrasting and slightly more contrasting"). The book
  stylesheet's extra rules had switched off mdbook's header fill and striping, and `--surface` is
  the book's `--bg`, so the tables were flat. Now odd rows take `--table-alternate-bg`, even rows
  `color-mix(in srgb, var(--table-alternate-bg), var(--fg) 6%)`, the header mdbook's
  `--table-header-bg`, and the page's rule under each row stays in place of mdbook's cell grid.
  Checked in headless Firefox element screenshots (work/firefox-tables.py; rust and navy;
  work/tables-*.png); the user: "significantly better in all themes". The standalone page is
  byte-identical, so the artifact stays at v166. STATE: main at this entry, unpushed from
  8d7efa746446 (the user pushes).
- 13:49 UTC, addendum: THE PAGE'S FORMULAS ARE LATEX, RENDERED BY KATEX (18de1389ff47; the user:
  "can we have the math in KaTeX? (not plain numbers…)", "use your judgement about what counts as a
  plain number"): exponents, Greek symbols, norms, the binary fields (written `\mathbb{F}_{2^n}`
  throughout, GF dropped at the user's request), the attempts, openings and BKZ expressions are in
  `$…$`; counts, times, sizes, rates and ranks stay plain, as do the data labels. mdbook-katex
  renders them inside the included HTML block (tested with a marker: katex runs after links). The
  standalone page loads KaTeX 0.16.11 and its auto-render from cdnjs with MathML output, which needs
  no stylesheet, so the artifact's host cannot block it. The page now has a doctype: auto-render
  finds nothing to render in quirks mode (a minimal page: standards mode renders, the same page
  without a doctype renders nothing, Plotly irrelevant; the standards-mode copy had already passed
  the user's Firefox test with the same layout). `th .katex, th math { text-transform: none }`
  replaces `th .sym`. The conversion was work/tex-prose.py (a hand list of the composite expressions
  plus patterns); checked by counting formulas and leftover dollar signs on both pages
  (work/firefox-math.py) and by screenshots. A FIGURE MARKER NEVER SITS INSIDE A MATH SPAN
  (d403159a4a1e): the zero-knowledge note's thirteen markers inside `$2^{…}$` had rendered the
  comment text literally since the 03:43 change (the user: "where are the figure markers in
  $...$?"); the twelve figures that stand as powers of two carry the whole span through tex_pow2
  (note_cs_bound, note_sigma, note_z2, note_zinf, note_beta, note_ntts, note_pointwise, note_mults,
  note_word_mults, mask_rounded_divergence, mask_double_undecided, mask_double_undecided_folds), the
  note's and the page's markers wrap the span, and the relation sits in its own `$\le$` or
  `$\approx$`. HEADINGS IN THE BOOK (546c4580ecd8; the user: clicking a section title gave no link
  or » cue): the book writer wraps each h2 and h3's text in `<a class="header" href="#id">` as
  mdbook does for Markdown headings, with `#pareto a.header { color: inherit }`; that also put the
  section outline in the sidebar (the user: "great"). WORDING (c7460561b1d4, be37f4feed67; the
  user): Kishu's merge paragraph is three (the BLAKE3 accounting with the range check, the
  arithmetic over the extension, the Poseidon option and the consequence), "Kishu's merge is
  Akita's", the projection zero-knowledge sentence says what the projection reveals and the
  draft-certificates remark is its own paragraph, the naming sentence links the breed's Wikipedia
  article, "the merge prover does 2.9 to 3.3 times less work", the reference to an earlier version
  of the page is gone, and the Pasta-requirement list has "relation, limbs" and "relation,
  fingerprint" as separate entries. The user asked where the WHIR zero-knowledge sentence's 30.9 and
  37.5 kbytes come from: they are the plain WHIR baseline of Plonky3's zk_overhead benchmark run on
  2026-10-15 (entry above; work/plonky3-zk-overhead.log), at 100 bits under the capacity bound with
  16 bits of grinding over KoalaBear's quintic extension, well below the page's floors; the sentence
  serves only the additive 73 kbytes. Artifact v167. STATE: main at this entry, unpushed from
  8d7efa746446 (the user pushes).
- 14:19 UTC, addendum: CITATIONS AND REFERENCES (bc3d34d1afa9; the user: References a level higher;
  "there are plain text citations such as (ePrint 2026/2583) that should be reference citations";
  "the zero-knowledge note's section references can be made into links (when in the book)"):
  References is an h2; every plain-text citation on the page is a bracketed key in the style of the
  trust section's, linked to its entry (`<li id="ref-key">`), and the existing keys are linked too
  (38 links, checked against the ids); twelve entries added from the local PDFs and the ePrint/arXiv
  metadata pages (OS26 LaBinius, DP24 FRI-Binius, Ska26 the small-field survey, BGK+26 BitZ, AGK+26
  Zinc+, CFW26 Zook, BRW26 Flock, Jeu26, HLS18, DFW20, Kar16, ZIP-2005), with "[DP24, §1.3]" for a
  section of a paper. References to the note's sections are
  `<span class="noteref" data-section="5.9">§5.9</span>` in the template; write_book_files turns
  them into links to working-notes/zk-fiat-shamir-with-aborts.html at the ids mdbook gives the
  note's headings (mdbook_id reproduces mdbook's rule, checked against the built ids; ten links, one
  to the chapter itself, which replaced the page's only direct link into the note, dead on the
  standalone); the standalone shows them as text. work/cite-prose.py did the rewrite. Checked: every
  link's target exists in the built book, a click lands on "5.3 A worked example". WORDING
  (bc3d34d1afa9, fe1c51616939; the user): "The rule counts the first three (native and the two
  relation variants)"; the binary-groups paragraph says the 80,000 word multiplications per Pasta
  gate are the recovery circuit's cost in that family and that the family would suit an application
  that is a Boolean circuit in its own right, such as Flock's hash batches (the user: "what boolean
  application?"). Artifact v168. STATE: main at this entry, unpushed from 8d7efa746446 (the user
  pushes); about 52 commits.
- 14:29 UTC, addendum: SUBSECTIONS (a0509a1f89ca; the user: "the Zero knowledge section should be
  split into subsections", "in particular, the three things referred to by 'Three things set it.'
  should be subsections", "paragraph anchors might be needed in some cases, but only where it
  doesn't make more sense as a subsection"). Zero knowledge (h3) has h4s Akita's mask, Pedersen-IPA,
  WHIR and FRI, the F2 family, Kishu (with h5s The sampler, The width of the mask, The transaction's
  shape) and BitZ; "rejection sampling" in its first paragraph is a noteref to the note's §2;
  "explained below" links to the width subsection. Kishu has h4s Digits and constraints, Pasta
  multiplication by two routes, The merge, Costs at rank 17, The recovery circuit, Zero knowledge
  and status, LaBinius; Transaction prover has The application in each arithmetization, The masking
  fold, Results. The Pasta-as-a-requirement list links each approach to its section (Pedersen-IPA,
  Akita, WHIR, the limb hybrid, the two routes, BitZ, the application costs, the F2 family, the
  binary groups; the user: the list "should itself link to the detailed explanations for each
  approach"), and the Transaction prover's emulation sentence refers to that list (the user). The
  standalone styles h4 and h5; the book drops those rules and gives the headings header links
  (write_book_files handles h2 to h5). Checked: every in-page link on both pages has a target, 57
  headings with header links in the book, no KaTeX errors. Artifact v169. STATE: main at this entry,
  unpushed from 8d7efa746446 (the user pushes).
- 15:14 UTC, addendum: TACHYON NODES OFF PASTA: BIT-LEVEL GATES PRICED AS BITS (4f44829a56dc; the
  user, on "the remaining gates are taken as Pallas multiplications, an overstatement where a gate
  only checks a bit": "Isn't that potentially quite a large error?"; yes). A node's gates beyond its
  permutations and window selections were all priced as Pallas multiplications (1,100 Goldilocks
  gates, 510 Kishu digits, 120,000 AND gates each), yet 55 to 64 percent of every step is that
  remainder and most of it is bit-level: the scalars' bit checks (3 a window), the digest canonicity
  comparison, the amount's range check and comparison, the step's glue. Now TACHYON_STEPS carries
  the openings at ζ (0, 2, 0, 2, 6, 4, 0 for SpendBind, SpendAction, OutputBind, OutputAction,
  ActionMerge, FeeFuse, Rerandomize); tachyon_node_cost prices the window additions (2 gates each)
  and the openings (2 gates each, from the action merge's 17 for six) as multiplications and the
  rest as bit operations, one gate, AND gate or committed bit each (BIT_GATE_OFF_PASTA;
  BIT_CHECK_PIOP (1, 2, 0) in Kishu's PIOP); `bits_as_mults=True` gives the old pricing for the
  prose's bound (claim tachyon_bits_as_mults_more_steps). Results: a node is 6 to 13 Goldilocks
  steps of rank 17 (was 27 to 36; the bound 27 to 36 stays in the prose) and 5 to 11 Boolean steps
  (was 23 to 30); two tachyactions: Goldilocks 5.30 s in 41 steps (was 19.5 in 151), the F2 family
  5.48 s in 35 (was 20.2 in 129), Kishu 0.193 s (was 0.385; with zk 0.484, was 0.780), BitZ 0.160 s
  at rank 20 (was 0.214 at 22); sixteen: Goldilocks 29.8 s (was 132), Kishu 0.580 (was 1.56), BitZ
  0.303 (was 0.454); the Karney-rate zk optima 91 to 260 (were 110 to 300). Pedersen-IPA and Akita
  with Pasta claims are native and unchanged, so the headline Tachyon comparison stands. The prose
  now says the post-quantum families are costed as a post-quantum variant of Tachyon in a new
  shielded pool, whose hashes follow the page's policy, and that the recovery circuit recovers notes
  of the existing pool, so its nullifier stays Poseidon over Pasta (the user; it is inside
  RECOVERY_MULTS, so it always was). The Poseidon permutations per step, for the record: Spend Bind
  the two nullifier derivations (epochs e and e + 1), Output Bind the note commitment and the
  padding tachygram, Spend Action the proof authorizing key, the randomizer and the action digest,
  Output Action the randomizer and the digest, Fee Fuse the fee blind, the fee digest, the change
  commitment and a fourth not named in the statements note. Artifact v170. STATE: main at this
  entry, unpushed from 8d7efa746446 (the user pushes).
- 15:23 UTC, addendum: the width subsection's sensitivity sentence quotes Karney's rate alone
  (70ae607fdfc8): after the Tachyon change the 100 ns range coincided with Karney's (91 to 260), so
  the 100 ns optimum figures are no longer defined (the fast rate itself stays, for the sampler
  subsection's 2.19 s). The user asked whether "48 keeps nine slices … within 2.8 percent … and
  within 6.5 percent at Karney's" still holds: it does; the claim alpha_page_near_optimum passed and
  `--figures` shows the worst cases are still the path shapes (2 paths at the page's sampler, 1 path
  at Karney's), the Tachyon shapes being within 2 percent at the page's sampler and 6.4 at Karney's
  (16 tachyactions). Artifact v171. STATE: main at this entry, unpushed from 8d7efa746446 (the user
  pushes).
- 22:32 UTC, addendum: THE FEE FUSE STEP, READ OFF TACHYON'S CODE (448d89928af4; the user: "please
  check the fee fuse step"). `FeeFuse::witness` (crates/tachyon/src/stamp/proof/stamp.rs at
  73031f7a57bd) runs three sponges: `feemax_blind` inside `Note::cv_feemax` (gadgets/note.rs),
  `fee_digest`, and the change note's `commitment`; Ragu's circuit sponge (ragu_primitives
  poseidon/mod.rs) permutes only when four absorbed elements are followed by a fifth or by a
  squeeze, so each tagged hash of at most four elements is one permutation, and a nullifier group
  (two absorbed, four squeezed) is one too. The step's multiplications are two: `R_BASE.mul_digest`
  of the derived blind (255 bits, canonical) and `FEE_V_BASE.mul_amount` of the 51-bit slack onto
  the blind point; the maximum-money term is a constant point. So TACHYON_STEPS["FeeFuse"] is (1934,
  3, 102, 4), not (1934, 4, 187, 4), and keep/tachyon-statements.md's cost table row is corrected
  with a note on the sponge. The other steps' counts match the code (SpendBind two nullifier groups
  and two multiplications, SpendAction three sponges and one, OutputBind two and two, OutputAction
  two and one). Results: a node is 6 to 8 Goldilocks steps of rank 17 (the bound 27 to 39), 5 to 7
  Boolean; two tachyactions 4.53 s over Goldilocks in 35 steps (was 5.30 in 41), the F2 family 4.69
  s in 30 (was 5.48 in 35); sixteen over Goldilocks 29.0 s; the Karney-rate zk optima 64 to 260.
  Artifact v172. STATE: main at this entry; everything through f9e33597131b was pushed by the user
  at about 15:20 UTC; 448d89928af4 and this entry are unpushed.
- 22:42 UTC, addendum: the Rank section's "Mostly the field choice trades" sentence is "The more
  significant trade is the field choice: a smaller field buys fewer bytes and less prover commitment
  work at the cost of more atoms absorbed per merge" (cf4a779bf244; the user: odd wording). Artifact
  v173. STATE: main at this entry; 448d89928af4 and after are unpushed.
- 22:49 UTC, addendum: the book's table headings are in `--fg` (a6c312843122; the user: low-contrast
  in rust, navy and ayu, nearly invisible in coal, since `--muted` maps to mdbook's `--icons`);
  checked in the four themes with work/firefox-tables-th.py; the standalone is unchanged, artifact
  v174. STATE: main at this entry; 448d89928af4 and after are unpushed.
- 22:53 UTC, addendum: the frontier table's accent bar on each row's first cell now runs through the
  header too (64545eeeb7d9; the user: the header's left edge was a lighter colour; "that's better").
  Artifact v175. STATE: main at this entry; 448d89928af4 and after are unpushed.

## 2026-11-20 23:20 UTC: the mask sampler measured

- THE SAMPLER'S RATE IS MEASURED (ae3ec50ead3f; the user: "sampler first. I'll plug in to mains").
  scripts/sampler-bench.c, plain C with no dependencies: ChaCha20 (RFC 8439, scalar) or, with a
  fourth argument `aes`, AES-128-CTR through CommonCrypto (macOS; the M4's AES instructions); two
  53-bit uniforms a Box–Muller pair in doubles; Sheppard's correction σ' = σ − 1/(24σ); the scaling;
  the tail check |x| ≤ 14σ; rounding with rint; a coordinate within |x|·2^-50 of a half-integer
  counted as undecided (the fold would refine it; one in 2^27 observed, none in most runs, against
  the page's bound of 2^-25). On one core of the M4 Max on mains, medians of three runs of 32 × 2^22
  coordinates at σ = 2^22.9: AES-CTR 7.1 ns a coordinate (randomness 1.5), ChaCha20 14.0 ns
  (randomness 7.7). A run that straddled a switch to battery gave 11.9 ns for AES and was discarded
  (the user: invalid). Keystream alone (work/rng-bench.c): AES-128-CTR 0.37 ns per 8 bytes (21
  GB/s), AES-256 0.50, scalar ChaCha20 7.2 (1.1 GB/s), so hardware AES is about twenty times cheaper
  than unvectorised ChaCha20 (the user: "thought so"); a first version of that benchmark reported
  126 GB/s for ChaCha20 because the compiler dropped the unused words of each block. The page takes
  AES-CTR: MASK_SAMPLE_NS = 7.1, MASK_SAMPLE_WORD_MULTS = 21 (was 60 for the assumed 20 ns), with
  MASK_SAMPLE_RNG_NS, MASK_SAMPLE_CHACHA_NS and MASK_SAMPLE_CHACHA_RNG_NS as figures beside it;
  REGENERATING.md has the procedure. Results: the recovery with zk 1.44 s a note (was 1.54; the fold
  0.231 s, of which the sampling 0.0566, was 0.336 and 0.162); four recovery inputs 0.971 s a note;
  two tachyactions with zk 0.432 s; the zk note's §5.4 attempt 0.261 s and fold 0.335 s (were 0.316
  and 0.405), the sampling 0.13 times the commitment (was 0.36; "about a third" dropped from the
  sentence); the optimum width for the recovery circuit 91 (was 76), the page's optima 45 to 130,
  the recovery band 27 to 360, 48 within 2.5 percent at the page's sampler. HLS18's 7.7 to 13 ns on
  a 2014 Haswell is quoted beside the measurement. Artifact v176. STATE: main at this entry;
  everything through b4ab849bd3a8 pushed; ae3ec50ead3f and this entry unpushed. PENDING: the user's
  review of the soundness note; the 2026-11-14 open modelling questions; the Pasta-claims recovery
  row's BLAKE3 figure; the hash-based rows' PIOP verifiers in their merges; the readability pass
  over the 40-to-59-word sentences; classifying the Tachyon nodes' remaining gates from Ragu's
  synthesis analysis, if the counting adapter can tell a bit check from a multiplication.
- 23:31 UTC, addendum: the Pasta-claims recovery row's BLAKE3 figure, pending since 2026-11-14, is
  on the page (1523b1f43e4c): tx_recovery_q64_blake3_s = 387 s at rank 17 under the default trees,
  beside the 142 s with Poseidon, from best_for("pasta_q64", "recovery", "blake3", hashes="blake3").
  Artifact v177. STATE: main at this entry; ae3ec50ead3f and after unpushed.
- 23:39 UTC, addendum: THE READABILITY PASS (11494abfd5e4; the user: "3 first, then your suggested
  order"): of the 84 sentences of 40 to 59 words in the prose, 55 that joined a claim to a
  consequence or a qualification were split at the joint by exact fragment edits
  (work/split-sentences.py; one fragment had to carry the limb-hybrid link); the 35 left and the 6
  of 60 or more are enumerations of parallel values or cases, kept whole. The claims' markers wrap
  the split sentences as before and every check passes. Artifact v178. STATE: main at this entry;
  everything through f426b3f71d94 pushed.
- 00:02 UTC, addendum: THE HASH-BASED MERGES VERIFY THEIR PIOPs (3e241918bce0).
  f2_piop_verifier_mults(log_bits) = 4 × (2 log N + 3 log2(BLAKE3_ANDS)) field multiplications an
  input (the zerocheck, the lincheck and a sum-check per base matrix of one compression's R1CS, in
  place of the native verifier's own evaluation of the small matrices, which a circuit should
  delegate to a committed evaluation that ARC accumulates); bitz_piop_verifier_mults adds the GKR's
  n(n+1)/2 rounds; a round is four multiplications (a degree-three univariate at the challenge and
  the eq factor); the Boolean merge multiplies by KARATSUBA_ANDS[chal] (f2_merge takes the design's
  challenge field now), BitZ's hybrid merge commits 128-bit products. At rate 1/8: the F2 family 350
  multiplications an input, 1.5 million AND gates, 5.7 percent of the merge (claim
  f2_piop_verifier_small, under a fifth at every rate); BitZ 1,700 products, 424 thousand bits, 1.4
  percent (claim bitz_piop_verifier_small, under two percent; the page had said "a few thousand
  constraints that are not counted"). The F2 merges are 17 to 77 million AND gates (were 14 to 74),
  two tachyactions 5.07 s (was 4.69); the F2 prover is least at rate 1/4 alone, 1/8 within a tenth
  (claim f2_prover_least_rate_4 replaces f2_prover_least_rates_4_8 and its two markers). TOOM–COOK
  FOR THE BINARY-FIELD MULTIPLICATIONS (the user: "Did we check Toom–Cook?", then "check whether
  Toom-k for larger k (8, 16) is worthwhile"): not adopted. A first count assumed Toom-k's 2k − 1
  pointwise products have n/k bits and gave 1,875 (Toom-3) and 1,029 (Toom-3 and 4) AND gates at 128
  bits against Karatsuba's 2,187; that is wrong in characteristic 2, where the evaluation points
  beyond 0, 1 and ∞ are polynomials x^d + … (Bodrato, WAIFI 2007) and evaluating a k-piece operand
  at one lengthens the piece by d(k − 1) bits, so for Toom-4 at 128 bits the pieces are 32 bits but
  the products at x and x + 1 are 35-bit and at x² and x² + 1 are 38-bit. Counting that, Toom-k for
  any k up to 16 gives no gain at 128 or 256 bits, where Karatsuba's halving is exact (2,187 and
  6,075 against 6,561 by the model's constant at 256, a 7 percent gain only there), and at 192 bits
  4,185 against the model's 4,374 (4 percent); larger k only lengthens the pieces more. Under a
  bit-level Karatsuba recursion a 35-bit product costs as much as a 64-bit one; with schoolbook on
  the extra bits it is about 444 AND gates and Toom-4 at 128 bits about 2,943, still above
  Karatsuba. The constants stay. Artifact v179. STATE: main at this entry; everything through
  f426b3f71d94 pushed. NEXT (the user): pause ragu-pcs for FROST analysis. PENDING: the user's
  review of the soundness note; the 2026-11-14 open modelling questions (the Pasta-claims rows'
  claim-field sum-check, witness generation, the aggregator's opening and compression, phone
  parallelism); classifying the Tachyon nodes' remaining gates from Ragu's synthesis analysis.
- 00:06 UTC, addendum: TOOM-3 AT 192 BITS after all (d8f091d5c4dc; the user: "it's worth accounting
  for Toom-3 being slightly better at 192-bit"): CLMUL_ANDS (was KARATSUBA_ANDS) prices a 192-bit
  (and 191-bit) carry-less product at 3 × 729 + 2 × (729 + 2 × 2 × 64 + 4) = 4,165 AND gates,
  Toom-3's five products (three of 64 bits at 0, 1 and ∞, two of 66 bits at x and x + 1) against the
  three-limb Karatsuba's six, 4,374; 128 and 256 bits stay Karatsuba. The F2 recursion rows' merges
  fall a little (the 192-bit design 87 million witness bits at rate 1/8, was 89; the 191-bit 133,
  was 137), two tachyactions 5.05 s. The PIOP commit is 3e241918bce0 after the Pasta note's
  refreshed figures were folded in. Artifact v180. STATE: main at this entry; everything through
  f426b3f71d94 pushed; the five commits after it unpushed.

## 2026-11-21 05:10 UTC: the hardware wallet's part of the recovery statement as applications

Context: ZIP 2005's Option A makes `SoK^qsk` on the hardware wallet that holds `qsk`, and the
host's Recovery Statement proves the rest. Whether the device can prove its part at all was
analysed on 2026-11-21 (the device statement as a Kishu leaf; an MPC-in-the-head proof of the
preimage; a hash-based signature on the device with its verifier in the host's proof), and the
verifier route looked feasible from the model's figures, so the page now prices it.

Three applications joined the transaction measure (`hash_app_cost`, `hash_app_piop`,
`HASH_UNITS`, `HASH_PIOPS` in the model; the option list, the application subsection and
three references in the template):

- `qk`: the device's own statement, one BLAKE3 compression for `H^qk(qsk) = qk`, the linking
  commitment left out for now. 14,900 gates in a prime field, 8,192 AND gates, 15,072 bits or
  digits.
- `leansphincs_blake2s` and `leansphincs_keccak`: a leanSPHINCS verifier, for a device that
  signs SigHash with post-quantum Ethereum's stateless hash-based signature (EthLib's
  Cryptography/Sphincs module; EIP-8288; the draft EIP of ethereum/EIPs#12672, 2026-11-17). The
  counts are sphincs.art's layered two-level WOTS forest key of lifetime 2^30 (checkout at
  8157875, `python scripts/scheme.py --json`: height 26 as layers 10 + 8 + 8, WOTS+C with 64
  chains of 4 positions and target sum 128, 8 forest coordinates): 462 BLAKE2s compressions or
  408 Keccak-f permutations, plus the 6,332-byte signature as input bits. Ethereum's provisional
  set, FORS of 24 trees of height 10 in place of the forest, is 515 permutations and 7,740
  bytes; every parameter in that draft is marked provisional, and the hash is Keccak-256 there
  ("the only primitive every client already implements") while sphincs.art keeps a
  Keccak / BLAKE2s / SHA-256 toggle.

Hash costs in the arithmetizations: a Keccak-f[1600] permutation is 24 rounds of theta's 3,200
XOR bits and chi's 1,600 ANDs and 1,600 XORs, 153,600 committed bits or prime-field gates and
as many product terms, since XOR is not free there; in a Boolean circuit 38,400 ANDs. A BLAKE2s
compression is ten rounds of BLAKE3's G, 21,312 bits or gates (11,072 terms), 10,752 ANDs.

Figures (one M4 core, zero knowledge, Kishu's least row): the BLAKE2s verifier 9.90M digits,
1.38 s at rank 21; the Keccak verifier 62.7M digits, 6.39 s at rank 21, 6.3 times the digits
(3.2 in a Boolean circuit), against 1.44 s for the recovery circuit; the device's statement
alone 0.109 s at rank 15, of which the merge is 48 percent and the masking fold 47 percent,
the circuit itself a few percent. The mask-width sweep leaves `qk` out (its optimum is no
transaction's; the transaction-sized applications' optima are 32 to 130 at the page's
sampler). Claims: `leansphincs_keccak_dearer` (five to eight times), `qk_merge_and_fold`
(over nine tenths).

Two things the `qk` figure shows, not yet in the model: the merge is the host's work, not the
device's, so the device's own share is the step and the fold; and the fold is priced at the
whole accumulator, K × 2^rank = 196k coordinates at rank 15 for a 15k-digit leaf. A mask sized
to the leaf's occupied digits would cut the fold about thirteenfold, if the handoff can mask
only what the host learns. And zero knowledge need not come from the fold at all: the page
masks at the handoff because Ragu's Pedersen-IPA design does, but a leaf this small can be a
hiding commitment with a direct zero-knowledge proof of its relation, whose verifier the host
proves, and the fold's cost is gone. The model prices neither yet. Also open: the linking
commitment's two compressions in `qk`, and a `qk` row for an MPC-in-the-head proof with native
verification.

## 2026-11-21 05:44 UTC: the wallet's own share of the device statement, with the host proving the handoff

The `qk` figure of the previous entry charges the user the handoff fold, 47 percent of the
transaction, most of it the merge NARK that proves the fold. That merge need not be the
wallet's: the zero-knowledge note's §4.2 lists the handoff merge's witness (the hiding
commitment, the mask's commitment, the challenge, the claims, the obligation transcripts) as
simulatable, so the host can derive the challenge, prove the fold's merge and the obligations
(the note's §5.8 deferral) and verify the leaf's sum-checks in its own merge. The one addition:
the wallet's constraint and Booleanity sum-checks must be zero-knowledge, since the host sees
their transcripts where the user's own merges consumed them before; Libra-style masking
polynomials, ℓ (d + 1) committed elements each (120 here). The revealed evaluation claims
are blinded by the hiding padding. The wallet keeps what touches the secret: the leaf's
commitment with the padding at the masked rank, the sum-checks, the mask sampled and committed
in idle time, and z = y + cs with the rejection test.

Pricing (figures `qk_device_*`, claim `qk_device_share_small`): the padding is computational,
5,000 uniform bits (`HIDING_PADDING_BITS`), on the assumption that Aρ is pseudorandom when
knapsack-LWE is hard at the masked matrix's 1,385 rows at q64: by the Micciancio–Mol duality
that is LWE of dimension bits − rows with binary error at the 64-bit modulus, and the primal
uSVP estimate at block 484 (δ = 1.0035) needs about 3,300 dimensions, so 5,000 bits is a
margin of a third; to be confirmed with the lattice estimator. The note's leftover-hash padding
would be 1,385 × 64 + 256 ≈ 89k bits, six times the statement. So the wallet commits 27,800
digits: 0.603 ms online on one M4 core (the commitment at the masked rank and the Booleanity
rate, the constraint PIOP, the response), 0.836 ms idle (1.28 attempts of sampling and
committing the mask), against the 154M word multiplications (51 ms) the measure charges the
user's handoff. The response z is 22 bits a coordinate at σ = 48 · 20 · √27,800, 76 kbytes.
Device rates are assumptions scaled from sphincs.art's hardware-wallet benchmark (a Nano S+
hashes BLAKE2s about 500 times below a laptop core; 64-bit modular multiplication fares worse
on a 32-bit core): 10^7 word multiplications a second for an MCU-class device, 3 × 10^6 for a
secure element, so 0.18 s and 0.60 s; the transfer of z at the Nano S+'s measured 21 kbytes a
second is 3.6 s, 1.3 s with the benchmark's pipelined transport, and is the cost that does not
move. A leaf-sized mask is sound (the theorem is per vector, the unoccupied coordinates are
public zeros, Ay keeps its entropy) and is what these figures use; it mattered little under the
statistical padding, which dominated the leaf.

Open: the lattice estimator on the padding; whether the host's zk-layer merge needs more than
its 18 extra elements for the three-way fold (leaf, mask, its other child); the linking
commitment; an MPC-in-the-head row with native verification.

## 2026-11-21 13:07 UTC: the hardware wallets page

A book chapter, `hardware-wallets.md` beside the notes and included from
`book/src/hardware-wallets.md` (top level in SUMMARY.md), with its figures filled by the model
like the notes' (`PROSE_FILES`). It records the device split, the two shapes of the wallet's
proof with the page's figures, why a Kishu-style proof cannot be small enough for an animated
QR channel, and how the signature of knowledge is argued. New figures: `qk_z_floor_kbytes`
(the leaf alone, no padding or masking elements: 40 kbytes), `qk_min_rank` (14),
`qk_succinct_proof_kbytes` (68 kbytes: one circuit at rank 14, the opening at the planner's
floor), `leansphincs_pruned_sig_bytes` (4,276), `leansphincs_ethereum_bytes` (7,740),
`sok_second_preimage_pct` (63) and `sok_loss_factor` (3.2); claims `qk_qr_channel_too_big`
and `sok_loss_small`. The opening and decider extrapolations are floored at the planner's
smallest geometry (43a0268b973a): the decider's line, fitted at 2^27 bits, went negative at a
one-compression leaf.

The signature-of-knowledge section: a proof of knowledge of a preimage would be replayed, and
the unforgeability reduction must simulate signatures, so simulation extractability with the
message as label is what is needed (Chase–Lysyanskaya 2006). Binding the message into the
instance before the first challenge is proved classically (Faust–Kohlweiss–Marson–Venturi 2012
for sigma protocols; Dao–Grubbs 2023, Faonio–Fiore–Kohlweiss–Russo–Zajac 2023 and
Kohlweiss–Pancholi–Takahashi 2023 for sum-check and PIOP SNARKs), but in the QROM only sigma
protocols and the knowledge soundness of Fiat–Shamir IOPs are settled, the multi-round bound of
Don–Fehr–Majenz 2020 is exponential in the rounds, and the SE proofs rewind. The route that is
available: H^qk maps 256 bits to 256 bits, a random qsk has a second preimage with probability
1 − 1/e, and the reduction to collision resistance holds a preimage, signs honestly and extracts
one from the forgery, which by witness indistinguishability differs from its own with
probability about a half; loss about 3.2; needs only zero knowledge and knowledge soundness
with auxiliary input (the two-witness argument of Katz–Wang 2003 with the hash's
non-injectivity as the second key).

Corrections from the user: a wallet does not necessarily export ak (a single-signer wallet
derives and exports it; with FROST it is the DKG's output), which the page now says; the
use_qsk = false path is not considered, since use_qsk = true is the one whose costs a hardware
wallet optimizes; and the tag byte for qk's derivation, proposed in chat, is withdrawn: H^qk is
already domain-separated, so a signature route would define its own derivation of qk from the
public key under another context when the scheme is known, and the Recovery Statement takes it
as another arm of its tagged union, with keys derived before then being preimage-route keys.

## 2026-11-21 14:45 UTC: the Boolean row's fold counted, the carry-less multiplication measured, k-ary merges

The user noticed that the Boolean-over-Akita row did exceptionally well on the leanSPHINCS
verifiers (0.44 s on the Keccak one against Kishu's 4.68) and asked for the best of both
worlds for Kishu. Most of that win was an accounting gap: the row's prover took the measured
commit and open times per bit, the open time standing in for the fold's sum-checks, and had no
accumulation_prover of its own, so it never paid the fold's sum-checks over the K groups that
the lattice rows pay (accumulation_sumchecks, 11 field multiplications per accumulator digit per
merge, which for Kishu at rank 22 is 554M of the 708M word multiplications a merge costs,
against 141M of merge commitments and 14M of merge PIOP). Fixed (c87382c62218): the per-bit cost is
the commit alone (9.7 word multiplications) plus Flock's PIOP, and the accumulation prover
adds the fold's sum-checks over the six groups at the binary field's multiplication cost.

That cost was measured, since the user suspected CLMULS overestimated it with wide carry-less
instructions. scripts/clmul-bench.c times a GF(2^128) multiplication by PMULL (Karatsuba and a
three-step reduction modulo the GCM polynomial, six PMULLs) against a scalar Goldilocks
multiplication, in independent chains, on one M4 Max core on mains. The first version let the
compiler keep the chains in memory and bounce the Karatsuba cross term through general
registers (four fmov and two scalar eor per multiply); formed in the vector unit with the
chains unrolled, it is 0.94 ns with sixteen chains (1.04 with eight), the scalar Goldilocks
0.52 ns. At the page's word multiplication of 0.33 ns that is 2.8 against the table's 4, so
CLMUL_WORD_MULTS = 0.7 scales every width's count to the measurement (GF128_MEASURED_NS);
REGENERATING.md has the procedure. The F2 family's figures moved by a few percent.

After both: the Keccak verifier 0.77 s on the Boolean row against Kishu's 4.68 (6×, the bit
count's 4× and a cheaper commit per bit), BLAKE2s 0.39 against 0.77 (2×), the recovery circuit
80 s against 0.79, one Merkle path 0.19 against 0.062. So the merge is no longer where the
Boolean row wins; the unit count is. The best of both worlds for Kishu is therefore Akita's
binary group kind as a second group kind inside a Kishu step for XOR-heavy wires, with Flock's
PIOP over GF(2^128) for them and Kishu's over F_q for the integer relations, the merge hybrid,
crossings by salted digests unless the binary groups' bits also carry F_q claims (to check in
akita#285's specs/binary-p64-root.md). XOR cannot be made free inside the F_q PIOP: the
integer-sum-with-committed-carries parity loses to the product form for two-way XOR (a committed
digit is 33.5 word multiplications against 9.8 per product term) and to the shared column
parities for Keccak's theta. The gain is for XOR-heavy verifiers; the recovery circuit's hashes
are about 13 percent of its digits.

k-ary merges, the user's suggestion for the merge-side cost, look worth modelling. Kishu's
accumulation prover per step is dominated by the fold's sum-checks, which run over the folded
accumulator's K × 2^rank digits whatever the number of children, while a k-ary tree has
(steps − 1)/(k − 1) merges instead of steps − 1. With the merge circuit taken as half fixed and
half per child, and the extra children's linear combinations at one word multiplication per
digit, the merge-side cost per step at rank 22 falls from 708M to about 300M at k = 4 and 180M
at k = 8, so the transaction prover roughly halves at k = 4 (the recovery circuit from 0.79 s
toward 0.4) and gains a further quarter at 8. Open: Akita's fold with k children (the
pre-decomposition norm grows about k-fold, a slice at most), the merge circuit's per-child share
(the children's Booleanity and PIOP verifiers may be more than half), and that it is a design
change to Ragu's merge step. Not in the model; a merge-arity parameter would price it.

## 2026-11-21 14:55 UTC: the leanSPHINCS verifier at the pruned key

The user chose the pruned key as the simplest change for the leanSPHINCS verifier under Kishu.
The page's two verifier applications now price sphincs.art's pruned key of lifetime 2^30 (one
tree of height 26, kept subtree of height 12): 262 Keccak-f permutations or 298 BLAKE2s
compressions a verification, a 4,276-byte signature, 16,384 grinding digests per signature
on the signer (2.8 s with Keccak on a Nano S+ at the benchmark's 5,800 a second, 0.50 s with
BLAKE2s at 32,600), and 126,900 proved signatures, one per recovery transaction. Kishu with
zero knowledge: BLAKE2s 1.09 s at rank 20 (was 1.38 at the layered key's 462 compressions),
Keccak 4.39 s (was 6.39 at 408); 6.39M and 40.3M digits. The layered key's and Ethereum's
counts stay as comparison figures (`LEANSPHINCS_LAYERED_*`, `LEANSPHINCS_ETHEREUM_*`;
`LEDGER_HASH_PER_S` holds the benchmark's rates). The option labels carry the counts as figures.

Considered and dropped: fusing Keccak's chi, and theta's D, into degree-3 constraints would cut
a permutation's digits by about 30 percent (6,400 to 4,480 bits a round), but the user's
experience from Halo 2 is that the complexity of higher-degree constraints does not pay, which
is why Halo 2's recursion was never fully implemented; the saving would only be worth having
if a degree-2 proof system could express it, and it cannot without the intermediate bit.

## 2026-11-21 15:25 UTC: a future spend protocol without Pasta, in progress

STATE: the model carries UNCOMMITTED edits for two new transaction applications; the template
has not been edited for them yet, so `python pareto-model.py` will report their figures as
unused until the paragraph and options below exist. Everything before this entry is committed
(eb885484e6d0 is the last commit; four commits after a49be05e2e2a are unpushed).

The user's sketch, to price for two inputs and two outputs: a spend protocol with no Pasta
arithmetic. A note commitment is a BLAKE3 hash of the note's four fields (128 bytes, two
compressions); a nullifier one BLAKE3 compression over the key and rho; the payment key one
BLAKE3 compression over the authorizing key; amounts range-checked (51 bits) and summed in the
PCD headers, so no value commitments and no binding signature; the Merkle path hashed under the
page's policy as the path application is. Spend authorization per input, usually the same for
all: a Sprout-like preimage check (the payment key's hash alone), or a leanSPHINCS signature
with BLAKE2s (the pruned key, 298 compressions, 4,276 bytes as input bits) over a transaction
digest of 8 BLAKE3 compressions, verified in the circuit with the public key as a witness,
since the zero-knowledge fold hides it and no re-randomized signature is needed.

In the model (done): constants FUTURE_INPUTS/OUTPUTS = 2, FUTURE_NOTE_COMPRESSIONS = 2,
FUTURE_NULLIFIER_COMPRESSIONS = 1, FUTURE_KEY_COMPRESSIONS = 1, FUTURE_SIGHASH_COMPRESSIONS = 8,
FUTURE_AMOUNT_BYTES = 7, FUTURE_AUTHS; `future_cost(field, hp, auth)` and `future_piop(auth)`
after `hash_app_piop`; APPLICATIONS, PIOP_WORK and APPLICATION_MULTS entries `future_preimage`
and `future_leansphincs`; both in PAGE_APPLICATIONS; in define_figures after the leanSPHINCS
grinding figures: figs future_spend_blake3 (4), future_sighash_blake3 (8), and per application
app_{app}_kishu (digits), tx_{app}_kishu_s, tx_{app}_kishu_zk_s, tx_{app}_kishu_zk_rank,
tx_{app}_bitz_zk_s, tx_{app}_bits_akita_s, tx_{app}_flock_s, tx_{app}_goldilocks_s (Poseidon
policy), and the claim future_preimage_quarter (the preimage transaction under a quarter of the
signature one in Kishu with zk). By hand, Kishu digits: preimage 2 × (497k path + 4 × 15,072
+ 56) + 2 × (2 × 15,072 + 56) ≈ 1.18M; leanSPHINCS adds 2 × 6.39M + 8 × 15,072 ≈ 13.9M.

To finish: (1) template option lines after the leanSPHINCS ones, values `future_preimage` and
`future_leansphincs`, labels "a future protocol without Pasta: 2 inputs by BLAKE3 preimage, 2
outputs" and "... 2 inputs by leanSPHINCS (BLAKE2s), 2 outputs"; (2) a paragraph in the
application subsection after the wallet-share paragraph, stating the assumptions above and
carrying every figure named here plus `<!--claim:future_preimage_quarter:000000-->`; (3) a
mention in the Transaction prover measure's sentence (the one listing the applications);
(4) `ruff format`, `python pareto-model.py --fill`, the default run, `nix develop --command
scripts/build-book.sh`, then commit model + template ("pareto: a future spend protocol without
Pasta as applications"), republish pareto.html to the artifact, and a notes entry with the
figures. The alpha-sweep claim (alpha_page_near_optimum) covers every page application but
`qk`; if the new ones break its three percent, exclude them as `qk` is excluded, with a reason.

## 2026-11-21 17:01 UTC: Zoodles named and rebuilt on Tachyon's architecture; the BLAKE3 AND counts split

The user named the Pasta-free sketch Zoodles, after the pasta-free noodle, and the model's
keys are `zoodles_*` (bc26c38fbcb1 priced the first cut: two inputs by preimage or leanSPHINCS,
two outputs, a Merkle path in each spend; 1.18M Kishu digits, 0.398 s with zero knowledge at
rank 19 against 14.1M and 1.77 s).

The BLAKE3 to BLAKE2s ratio (the user: "should be roughly 7/10"): 0.71 in digits and 0.70 in
prime-field gates, but 0.76 in AND gates, because BLAKE3_ANDS was 8,192 and BLAKE2S_ANDS
carried 512 finalisation XORs. Flock's paper (§4.1) lays a batch out as a stack of
per-instance blocks of 2^m0 committed bits, and a BLAKE3 compression's 6,944 carries (31 per
32-bit addition) and 896 input bits fit a block of 2^13, which is where 8,192 came from; the
paper's 82.1k compressions a second is at that layout, and the 1.5 × 2^14 Keccak batches are
three permutations packed per block of 2^17. Commit c1d85d59a7b7: `BLAKE3_ANDS_PADDED` = 8,192
where the count is Flock's witness or hypercube (the per-bit rate from the measured batches,
the base matrix's 13 sum-check rounds, the F2 merges' hashes, BitZ's HASH_BITS, the
Boolean-over-Akita merge's transcript hashing); `BLAKE3_ANDS` = 7 × 8 × 4 × 32 = 7,168 for the
applications, where the 2^22 step does the padding; `BLAKE2S_ANDS` = 10,240. Figures moved:
a path 240,000 AND gates (was 270,000), the device statement 7,170 (8,190), the Keccak to
BLAKE2s Boolean ratio 3.3 (3.1); the Boolean rows' seconds did not, since their applications
fill the same number of 2^22-gate steps. Not done: counting a compression's input bits in the
Boolean unit (hash_app_cost leaves them free there), and Flock's block padding on the
applications (4.5 percent for BLAKE3, about one for BLAKE2s at three per 2^15, 8.5 for Keccak
at three per 2^17).

Tachyon's membership technique, from the source at 73031f7a57bd (stamp/proof/spendable.rs,
evidence.rs): no Merkle path over note commitments in a spend. The spendable header is
(cm, epoch, anchor); SpendableInit opens the creation stamp's tachygram-set polynomial at cm
and enforces zero and folds the anchor (a Poseidon hash chain over the stamps' bridge hashes);
SpendableLift advances over NoteUnspent segments that open each epoch's sets at the nullifier
and enforce nonzero. The evidence tree is a quaternary Poseidon Merkle tree over sealed
buckets for the sync service (EvidenceTreeDescend walks four levels a step), not something a
spend proves. The technique needs only a binding polynomial commitment opened at a
circuit-chosen point, Schwartz–Zippel at ζ, and a hash chain, so it ports to Akita or Kishu
unchanged; the instantiation does not: the set polynomials are Pedersen vector commitments
under Ragu's host generators and the bridge hash a Pedersen hash onto Pallas. The page's
Tachyon rows keep the value commitments and rk on Pallas too, so they are Tachyon's circuits
in a post-quantum proof system, not a post-quantum protocol.

The user: a post-quantum Tachyon with the set commitments as the PCS's own and BLAKE3 for
the plain hashes, plus the dynamic fee, is what Zoodles is; the simpler Merkle-path version
stays as a note that it still beats Tachyon on the transaction prover. Commit 613210547aea:
Zoodles is Tachyon's tree without the rerandomization (12 nodes for two spends and two
outputs), priced per node as BLAKE3 compressions, roots or products of set polynomials,
openings at the challenge and bits (ZOODLES_NODES): a spend's bind step derives two epoch
nullifiers (2 compressions) and range-checks the epoch (20 bits, Tachyon's EPOCH_MAX + 1 =
2^32/4096) and the amount (51); its action step derives the payment key (1) and roots the
nullifiers (2 roots, 1 opening); an output's bind step hashes cm and pad (4) and its action
step roots them; a merge multiplies the sets (1 product, 3 openings) and sums the amounts (64
bits); the fee step hashes the change note (2), range-checks slack, fee and change, and roots
the change commitment (1 root, 2 openings). A tachygram is an element of a 256-bit extension
of the claim field (Pasta itself; quadratic over a 128-bit field or Kishu's E; quartic over
Goldilocks), so a root is 1, 3 or 9 claim-field multiplications (claim_mult_cost: a gate, a
CLMUL_ANDS[128] product, or E_MULT_DIGITS), and an opening one more claim: CLAIM_BYTES
absorbed by the merge above plus CLAIM_GATES multiplications, 4,410 Kishu digits. The
leanSPHINCS variant adds the verifier to each spend's action step and the 8-compression digest
to the fee step. The lineage runs in the background and is not counted, as Tachyon's is not.
The Merkle variants (`zoodles_merkle_preimage`, `zoodles_merkle_leansphincs`, the second at
the user's request for regularity) open the note in the spend, derive one nullifier and the
payment key, prove the path under the policy, and have the fee step too. The packing rule that
gave Tachyon's rerandomization its own step was giving Zoodles' fee step one as well, which
doubled the hash-based rows' Zoodles figures (two steps of 2^22 gates for one circuit); now
only the trees in OWN_LAST_STEP (DATA.own_last_step, the page's txStepsFor mirrors it) have a
last node of their own. Q64_DIGITS, E_MULT_DIGITS, the Poseidon-q64 constants, RANGE_CHECK_*,
absorb_digits/absorb_piop and CLMUL_ANDS moved before the applications, which price with them.

Figures, transaction prover on one core, two inputs and two outputs; Tachyon's four
tachyactions beside:

| family | Zoodles, preimage | Zoodles, leanSPHINCS | Merkle, preimage | Merkle, leanSPHINCS | Tachyon |
|---|---|---|---|---|---|
| Kishu digits | 313,000 | 13.2M | 1.21M | 14.1M | 1.22M |
| Kishu zk | 0.223 s (rank 19) | 1.77 s (21) | 0.398 s (19) | 1.77 s | 0.531 s |
| Kishu | 0.0593 s | 1.06 s | 0.149 s | | 0.265 s |
| BitZ zk | 0.0770 s | 0.254 s | 0.0903 s | | 0.180 s |
| Boolean over Akita | 0.193 s | 0.387 s | 0.193 s | | 10.2 s |
| Flock | 0.169 s | 0.338 s | 0.169 s | | 8.97 s |
| Akita Goldilocks, Poseidon tree | 1.03 s | 52.0 s | 0.905 s | | 8.02 s |
| Pedersen-IPA, Poseidon | | | 44.3 s | | 6.33 s |

Zoodles by preimage is 42 percent of Tachyon with zero knowledge in Kishu, the Merkle variant
75; claims zoodles_preimage_beats_tachyon and zoodles_merkle_beats_tachyon (Kishu with and
without zk, BitZ zk), zoodles_merkle_paths_most, zoodles_preimage_quarter. The Pasta-native
rows reverse the order (a path's hashes cost a prime field more than the curve), and Flock
pays 53 times more on Tachyon than on Zoodles (the Pallas multiplications in a Boolean
circuit). The α sweep now includes the Zoodles applications; the page's 48 stays within its
bound. Artifact version 191. The page's self-check (DATA.tx_checks against txWork) is empty
in headless Chrome (--dump-dom); next time pass a scratch --user-data-dir and
--disable-features=MediaRouter --disable-background-networking, since Chrome's startup
discovery raised the OS's local-network prompt for the terminal.

Assumptions to revisit: the set polynomials over a 64-bit field need the quartic extension
(or four polynomials) for 256-bit tachygrams, and ζ in that extension; an opening priced as
one more claim ignores that a committed online vector per step adds a group to the fold; the
Boolean families' claim field taken as F_{2^128}; the lineage's per-epoch cost (unspent
segments, bucket openings) is the real price of dropping the path and is not modelled;
Zoodles' sighash binding for the preimage route is the signature-of-knowledge argument of the
hardware-wallets chapter.

STATE: main at this entry's commit; eight commits after a49be05e2e2a unpushed (c87382c62218,
71fa0255222c, c6cbbf343b11, eb885484e6d0, 845248cb29db, bc26c38fbcb1, c1d85d59a7b7, 613210547aea,
and this one). PENDING: as before (the soundness note's review, the 2026-11-14 modelling questions,
the Tachyon gate classification, k-ary merges, Kishu with binary groups, the lattice estimator on
the 5,000-bit padding, the host's zk-layer merge for the three-way fold, the linking commitment in
qk, an MPCitH row), plus the Zoodles assumptions above and the Boolean unit's input bits and block
padding.

## 2026-11-21 17:50 UTC: the lineage step as an application; the frontier collapse checked; leanSPHINCS pruning

The user asked for the wallet's witness update as an application (eb48d54261c3, `zoodles_epoch`):
one note's lineage advanced one epoch of 4,096 blocks (3.6 days at 75 s), Tachyon's UnspentLift
read from stamp/proof/pool.rs and qr.rs. The step takes the epoch's bucket proof as its right
input (a bucket: one quadratic-residue profile's share of the epoch's tachygrams, at most 2^13
members, Tachyon's online slot, built once per epoch for everyone), tests the nullifier's
profile at QrProfile::MAX_DEPTH = 32 positions (a squaring and a selection each), opens the
bucket's contents at the nullifier and enforces nonzero (a private point: the merge above
evaluates the point's tensor, 2 × 13 multiplications), appends the member to the elapsed
sequence (two openings and a root), range-checks the epoch and derives the epoch's nullifier
(one compression). The bind, lift and fuse steps that close a segment run once per spend and
are left out. The step's own circuit is 40,200 Kishu digits; the bucket's 8,192 tachygrams are
2.10 million bits or digits, folded element by element by every lattice and hash-based row
(zoodles_bucket_units; Pasta's unit carries the step's gates alone, since Pedersen-IPA folds the
builder's commitment, which understates Akita's Pasta-claims rows). Figures: Kishu 0.262 s a
note an epoch at rank 20 without zk (the lineage never leaves the wallet), BitZ 0.107, Flock
0.169, Akita over Goldilocks 0.259, Pedersen-IPA 3.56 s; 12 percent of the Kishu figure is
committing the bucket's digits, the builder's work. Consequences in the text: the lineage's
accumulator stays at the bucket's rank and the spend inherits it (Zoodles by preimage with zk
at rank 20: 0.351 s against 0.223 at 19) unless the buckets are sized to the spend's rank; a
sorted Merkle tree over an epoch of 2^24 tachygrams would make the exclusion proof 24
compressions, 362,000 digits, under a fifth of the bucket's, with no profile revealed to the
server (claims zoodles_epoch_bucket_most, zoodles_sorted_tree_cheaper). Set polynomials suit
Pedersen, where a commitment folds in one multiplication, not digits.

The frontier collapse is not broken (the user: F2 recursive points with small proofs drop out
when "within each family separately" is unticked). work/frontier-probe.py reproduces the
page's rule (a dominator has bytes, second and third measures at most the point's, Pasta
support at least, and not all equal) over the page's selection. In the user's state (second
measure the transaction prover on the Merkle-path Zoodles by preimage, third the accumulation
prover, floor 128, zk, conventional hashes, default families) 5 of the 34 F2 recursive rows are
on their own frontier and 1 on the class frontier; the other 4 are dominated by Kishu rows
(69,285 B at rank 21, accumulation prover 4.15e8, transaction 1.83e9) against the best F2
recursive proof of 77,376 B at rate 1/64 (4.19e9, 4.48e9). Kishu's smallest proof is smaller
than every F2 recursive proof; the impression came from comparing with BitZ (510 kB) and Flock
ARC (125 kB), which survive on other measures. The table's Frontier column says "family" for
such rows.

leanSPHINCS pruning, from formal/sphincs/README.md and Scheme/Pruning.lean (the user is a
SPHINCS co-designer and asked for the construction): d = 1, height h = log2(lifetime) − 4 (26
at 2^30), WOTS+C leaves (64 chains × 4 positions, target sum 128) each signing a two-level WOTS
forest of T = 8 trees (or FORS); one digest hash gives h index bits + 26T forest bits;
signature 16 + 352T + 1028d + 16h = 4,276 B. Keygen builds only a subtree of height b at a
seed-chosen position and fills the h − b spine siblings with surrogates, seed-derived digests
with nothing beneath: 226·2^b + 2(h − b) hashes. Signing walks R0, R0 + δ, … (δ odd, both from
H(seed, m)) until the index lands in the kept subtree: 2^(h−b) digests expected. The verifier
is unchanged and cannot tell a pruned key from a full one (the slides' privacy property).
Lifetimes at 127 bits, h = 26: full 1.38e9, b = 20: 26.0M, b = 14: 480,100, b = 12: 126,900,
b = 8: 8,830, i.e. 20.6 to 34.5 signatures per leaf: 14 bits of grinding buy about 1.5× the
load per leaf. Against a plain tree of height b (the README's rule 21.45·2^h in the cover
model at the proved shares, an extrapolation below h = 20): matching 126,900 needs about 0.8
more levels, 1.7× keygen once, against 16,384 digests per signature, 224 bytes and 14 verifier
hashes (0.3M Kishu digits, 5 percent). The user's points: the leaves are seed-derived, so a
full root computed at keygen lets the signer regenerate any subtree later and choose or widen
its landing region at will (the surrogates exist only to avoid the full keygen on a device);
and the device need only produce the leaf hashes (226 per leaf, secret-dependent), the host
building and storing the tree and serving paths. Then no grind is needed, the lifetime is the
full key's, and the device's cost is keygen: 226·2^h hashes at the Nano S+ rates (BLAKE2s
32.6k/s, Keccak 5.8k/s): h = 12: 28 s / 2.7 min; h = 16: 7.6 min / 43 min; h = 18: 30 min /
2.9 h; h = 20: 2 h / 11.5 h; the leaf export 16·2^h bytes (16 MB at h = 20, 13 min at 21 kB/s).
Open: the pruned theorems assume surrogates; with real unused subtrees in their place the
forger gains only zero-load instances, to be checked. Also noted (the user): the Merkle paths
matter far less than the signature: per spend 33 BLAKE3 compressions against 298 BLAKE2s, 9×
in count and 12.8× in digits; in time the two paths add 0.18 s and the two signatures 1.55 s
to the Kishu zk transaction; a BLAKE3-based leanSPHINCS would still be 9× the path.

STATE: main at this entry's commit; eleven commits after a49be05e2e2a unpushed (through eb48d54261c3
and this one). Artifact version 192. PENDING: as the previous entry, plus: the lineage's
rank coupling with the spend (bucket size as a parameter), the sorted-tree exclusion proof as
an alternative lineage, the bind/lift/fuse steps per spend, the Boolean unit's input bits and
block padding; the hardware-wallets chapter could take the host-assisted keygen point.

## 2026-11-21 18:06 UTC: the security assumption as the second dominance requirement

The frontier check above led the user to the real gap: a lattice row could dominate a
hash-based one although it rests on an extra assumption. Now (the commit before this one) the
dominance test is Pareto dominance on five axes, bytes, the two chosen measures, Pasta support
(more is better), and the assumption level (less is better: 0 a random oracle alone, the
hash-based families; 1 Module-SIS with a random oracle, Akita's and Kishu's rows and
Pedersen-IPA in its own class; 2 the Boolean-over-Akita row, whose security ledger is open, so
it can dominate nothing, the user's ruling), a dominator being at least as good on all five and
better on one. The old rule required the strict improvement on one of the three costs; the
user asked that the two requirements behave as separate axes, so the strictness now runs over
all five (`ASSUMPTION_LEVEL`, `p["assumption"]`, `pareto()`, the page's `frontierAmong`; the
section "Pasta and the assumption as requirements" says so; the lede's "Akita dominates" the
WHIR-type families became "beats", since it no longer dominates them). In the page's default
state the frontier table has 57 overall rows and 8 family-only rows; the model's own printout
is unchanged (its measures are bytes, prover and atoms, where no hash-based row was dominated
by a lattice row). Artifact version 193. The commit's sentence on the ranking was reworded
at the user's request for its mixed commas.

STATE: main at this entry's commit; thirteen commits after a49be05e2e2a unpushed.

## 2026-11-21 18:18 UTC: the changes needed as the third dominance requirement; Oxford commas

The user: "parameters only" is another dominance axis. Now (the commit before this one) the
dominance test runs on six axes: bytes, the two chosen measures, Pasta support (more is
better), the assumption level, and CHANGE_LEVEL (none 0, code 1, design 2; less is better),
a dominator at least as good on all six and better on one. With the changes as an axis the
best parameter-only configurations are on the class frontier by the rule itself, so the union
of the class's frontier with its parameter-only frontier, and the table's "parameter-only"
label, are gone: the Frontier column says "overall" or "family". The requirements section
(id `requirements`, was `pasta`, the user having caught a link whose anchor still said Pasta)
describes all three requirements; the lede names them. In the page's default state the
frontier table has 58 overall rows (57 with the assumption axis alone) and 8 family rows; the
model's own printout rose to 9 Pedersen-IPA, 210 post-quantum and 234 zero-knowledge frontier
points. The user asked for Oxford commas in lists (the commit message's "Pasta support, and the
assumption"); the earlier commits' lists and this file's were fixed by fixups folded in with an
autosquash rebase from c1d85d59a7b7, and the model's and page's rule comments reworded to shorter
sentences. Artifact version 194.

STATE: main at this entry's commit; fifteen commits after a49be05e2e2a unpushed.

## 2026-11-21 18:52 UTC: the transaction prover on both measures

The user asked to choose two transaction applications at once (the commit before this one):
the transaction prover is never greyed out on the other side, so both measures may be it, each
with its own application list (`#txapp2`, `#txapp3`; the third's options are a copy of the
second's made by the script). A point carries `transaction_second` and `transaction_third`,
the measure keys the sides read (`measureKey`); the axis titles name the application
(`txShort`, the option text cut at a colon or parenthesis); the hover and the table's
Transaction column show the sides that have the measure; the header is forced to nine when
either side's application is a Tachyon transaction or the recovery circuit; the swap button
exchanges the applications with the measures. The lists: one at full width when one side has
the measure, both side by side (eyebrows "Transaction prover, second" and ", third") when both,
and with neither the second's list alone under "Transaction prover: the transaction proves",
the hidden third following its value. A `[hidden] { display: none !important }` rule was
needed: the groups' `display: flex` beat the attribute, so both lists showed at first (the
user). The user's stale book build had shown TypeErrors and no plot; a reload fixed it, and
headless Chrome and Firefox (work/firefox-errors.py, work/firefox-txapps.py, which drives the
three states) show no errors. The user: "it's now possible to see which schemes favour
particular transaction types". Artifact version 196.

STATE: main at this entry's commit; everything through 1388a24e6456 was pushed by the user; the
two commits after it are unpushed.

## 2026-11-21 19:33 UTC: prose revisions around the frontier and the measures

A round of wording changes at the user's requests, after the two application lists landed
(a7993f221d2e), squashed into one commit at the user's request:

- The lede's paragraph on a point's coordinates, the settings, the two frontiers and the
  unticked families moved under the plot, headed "The frontier plot" (id `frontiers`, so the
  Frontier control still links there). Its "frontier" link, which had low contrast against the
  lede's grey, went with the move, and the lede now says only what the page costs.
- The "Frontiers" heading went. The frontier's definition, the six-axis test naming the three
  requirements, follows that paragraph directly, in place of the stale sentence that the
  frontier was taken on bytes and the two measures alone.
- The requirements section is "Pasta and the scheme assumption" (id `requirements`). The
  changes requirement has its own section in place of the redundant "Parameter changes
  against design changes" paragraph, which kept its table and per-family sentences.
- The seven measures are listed once each, with semicolons; the transaction prover had
  appeared twice. The defaults have a sentence of their own.
- The changes axis's example sentence ends at "for example".
- The open security ledger "is treated as making a stronger assumption".
- The Tachyon rows are described as Tachyon's own circuits, a pre-quantum protocol proven in a
  post-quantum proof system: not a deployment, which Zoodles is, but the same application for
  comparing the proof systems. The measure's paragraph, the Tachyon section and the model's
  comment say so; the comment was rewrapped.
- A link in the lede, should one return, takes the ink colour with an accent underline (its own
  commit, after the squash), since the link colour read poorly against the lede's grey.

Artifact version 204.

STATE: main at this entry's commit; everything through 2f83321b106a was pushed by the user; the two
commits after it are unpushed.

## 2026-11-21 19:47 UTC: the masked accumulator and the memory measure

The zero-knowledge section's "Not modelled: the masked accumulator itself, about 14 Mbytes
against 1.6 Mbytes" read as if the ordinary accumulator were unmodelled too (the user). The
accumulator memory measure counts the ordinary accumulator at the handoff's norm bound, 21 bits
a digit; the two figures in that sentence are the zero-knowledge note's digit vector and its
masked slices packed at 3 bits a base-8 digit, so the sentence now says what the measure counts
and that both figures are in digit slices (the commit before this one). Artifact version 206.

STATE: main at this entry's commit; everything through dde4643c1618 was pushed by the user; the two
commits after it are unpushed.

## 2026-11-21 19:56 UTC: the statements of what is not modelled

The user asked for every statement that something is unmodelled to be checked (the commit before
this one). Checked on the page: the Boolean row's fold sentence and its "Not modelled" list, the
planner's 2^14 groups, the merges above the zero-knowledge layer, the masked accumulator (fixed
earlier), the F2 zk mask's commitment, the mask-width sweep's omissions, the linking
commitment in qk, the Zoodles lineage, the Tachyon bit-priced gates and per-note steps, and the
estimator's dimensions for free; in the notes files, the planner's two statements. Three were
wrong:

- The Boolean-over-Akita row's merge left out the Flock PIOP verifier "as for the F2 family",
  but the F2 family's merge has counted it since 3e241918bce0. The merge now counts the two inputs'
  verifiers at a fixed point of its own size (bits_akita_merge_parts): 1.5M of 4.1M AND gates
  (was 2.7M), 6.9 times fewer than the F2 ARC merge at rate 1/8 (the "a ninth" claim is now a
  figure with a smaller-than claim); the row's prover 5e7, decider 5.34 ms, proof 85 kbytes,
  and the Zoodles figures 0.289/0.578 s. The merge paragraph's parts (transcript 2.7 kbytes,
  hashing 0.35M, fold 0.27M, sum-check 2.1M, verifier 1.5M) are generated figures with a claim
  that the sum-check multiplications dominate.
- The Zoodles paragraph said the lineage's steps were not counted, although `zoodles_epoch`
  prices one epoch; the sentence and the model's comment now say they are not in the
  transaction and point to it.
- BitZ's model comment said its PIOP and GKR verifiers were a few thousand constraints not
  counted; its hybrid merge commits their products (bitz_point), so the comment says that.

Also: the Tachyon section's per-note sentence points to the Zoodles lineage step as their
counterpart; two sentences describing the Boolean row's fold as a change describe the present.
Artifact version 207.

STATE: main at this entry's commit; everything through dde4643c1618 was pushed by the user; the four
commits after it are unpushed.

## 2026-11-21 21:01 UTC: why zero knowledge is dear in Kishu; the stage groups; Akita's groups; the Neo paper

Nothing committed in this stretch beyond the notes; it is analysis towards a model change.

**Zero knowledge in Kishu.** The user: the masking fold was inherited from Ragu's Pedersen version,
where zero knowledge is nearly free; for Kishu it is most of the cost, so it deserves optimizing
(the conclusion reached for the hardware wallet applies generally). At rank 19, Zoodles by
preimage is 0.062 s plain (step 0.009, merge 0.051) and 0.223 s with zk: step 0.017 and merge
0.069 under the masked matrix's 2.45× rows, and the fold 0.136 = sampling 0.028 + the mask's
commitment 0.066 + the fold's merge 0.041 (work/zk-parts-probe.py). Why: hiding in lattice
accumulation means masking the witness (the aggregator must receive a foldable witness; Ulrich's
"the mask is witness-size"), the mask runs over the whole accumulator, K = 6 groups of 2^rank,
and each mask coordinate is a 27-bit sample committed at the masked rank (49 wm against 24 for a
bit), so one attempt costs about seven times committing the step. Levers: the mask's length (see
the stage groups), §5.8 deferral of the fold's merge to the aggregator (0.041 s), §5.9's separate
matrix for the 2.45× (0.026 s here), block masking for the bound.

**The masked accumulator's memory.** Could be the zk rows' accumulator memory; the note masks a
fresh small-digit witness (‖s‖₂ ≤ 2^13, N = 2^22 digits), as a one-step transaction has, so the
masked response is 9 slices × 3 bits = 27 bits a coordinate against the measure's 21 at the
handoff bound: 1.3× the measure (10.6 against 8.3 Mbytes for Kishu at rank 19); the note's "14
against 1.6 Mbytes" compares to the fresh digits at 3 bits. Neo's Π_DEC (below) re-decomposes the
folded witness into k binary pieces after every fold, the same small-digit convention. The first
level's extra auxiliary digits need the planner run at the masked rows (the catalog pipeline).

**The stage groups.** K = STAGES + 1 = 6: the fuse's five stage polynomials, committed
separately because a challenge is drawn between them, plus one batch of every step circuit's
witness (Akita opens a batch at the cost of one). In Ragu the trace r(X) = a(X) + … + f(X) splits
by wire position; a stage holds its values at the a and d wires of its reserved gates (two a
gate, `stage_gates`), zero elsewhere, and bonding circuits enforce the non-overlap; so a stage's
zeros are structural and public. Sizes from Ragu 8109a41cc6b5 (`values()` of each native stage), for
the Standard profile (2 online polynomials, 6 online queries, 39 unified wires, 4 binders, 23
fixed and 48 rx polynomials, 28 fixed and 53 internal circuits with the walk's 25 steps, 103
claims in 15 fold groups of 7, sponge width 5): at header 9, preamble 2 × (3·9 + 12 + 1 + 39) =
158, query 53 + 1 + 2·(48 + 5) + 12 = 172, eval 2·(48 + 4) + 6 + 6 + 2·3 = 122, inner error 15 × 6
= 90, outer error 14 + 15 + 8 + 5 = 42: 584 values in all (about 1,100 at header 96); only the
preamble depends on the header. The model charges the five stage groups as dense 2^rank vectors
in the mask (K·2^rank) and in the fold's sum-checks (accumulation_sumchecks over K·2^rank); the
planner's bytes already treat them as small. Correcting both at rank 19: the mask's sampling and
commitment 0.094 → ~0.016 s, the fold's sum-checks in every merge 0.023 → ~0.004 s; Zoodles by
preimage ~0.11 s with zk and ~0.04 s without, and every lattice row's accumulation prover moves.
The user asked that Akita's grouped opening admit unequal group lengths: the paper says "every
group uses the opening method prescribed for the fold's absolute level, though the groups'
dimensions and points may differ" (work/akita.txt line 3182), its planning policy sets per-group
size limits, and the opening profile follows "the shapes of separately committed objects"; its
density options are the source kinds, dense, one-hot and binary, which do not matter here: a
stage is a short dense source of its support's length. The lattice fuse's stages, an estimate,
carry the same kinds of values.

**Neo and SuperNeo (keep/2026-242.pdf, ePrint 2026/242, cited by Akita [82, 83]).** Lattice
folding for CCS with Ajtai commitments: norm-preserving embeddings of field vectors into ring
vectors (Neo along coefficient slots; SuperNeo packed, a transform making a ring product simulate
a field inner product), pay-per-bit commitment cost (a bit costs the added rotations where it is
nonzero), a field-native sum-check over F_{q^2}, Π_RLC then Π_DEC, which splits the folded
witness base b = 2 into k pieces, each committed; parameters at Goldilocks (d = 54, Φ = X^54 +
X^27 + 1, κ = 18, k = 14, B = 2^14, 129 bits), Almost Goldilocks (d = 64, κ = 15, k = 13) and
M61. No zero knowledge. Akita cites it for pay-per-bit and takes SuperNeo's strong/weak
reduction interfaces for its extraction (akita.txt 7034–7065); Akita handles the ring's partial
splitting itself (its §1599–1622), so Neo's remark on fully splitting rings is not an issue for
Akita's X^64 + 1 as far as the paper goes. Under pay-per-bit a mask coordinate costs like 27 bits
against 1 for a witness bit, worse than the model's 49 against 24; Akita's NTT-style commitment,
as the model prices it, is value-independent.

NEXT: implement the stage-support correction (STAGE_VALUES from the formulas above; the mask and
the fold's sum-checks over 2^rank plus the stages' supports in the variant's digits; the memory
measure likewise), then the §5.8 deferral as Kishu's zero-knowledge route and the masked
accumulator at 27 bits a coordinate as the zk rows' memory, with the text rewritten; then re-read
the zero-knowledge figures and claims. Probes: work/zk-parts-probe.py, work/frontier-probe.py;
the Neo text at work/2026-242.txt.

STATE: main at this entry's commit; everything through dde4643c1618 was pushed by the user; the five
commits after it are unpushed.

## 2026-11-21 23:54 UTC: the accumulator's length, the leaf handoff, the digest, peak fuse memory, the width

Nine commits after 385528c39bd3, ed01f37998fb to 737e69012e42, all on main.

- **The Akita paper has a reference key**, [DBK+26] (ed01f37998fb).
- **The stage groups are priced at their support** (fc896ed51e0a). A stage holds its values at the
  wires of its reserved gates and is zero elsewhere, so what is committed and folded is its
  support: 584 values at header 9 (STAGE_VALUES; preamble 2 × (3·9 + 12 + 1 + 39), query 172,
  eval 122, inner error 90, outer error 42, from Ragu 8109a41cc6b5), a claim-field element each (two
  coefficients over Goldilocks, 128 bits in Kishu and the binary groups). Akita's grouped opening
  admits groups of different dimensions ([DBK+26], §5).
- **The batch group is circuits × 2^rank** (aa2e515d6577). The user asked why Pedersen's accumulator
  memory was so high (it is the measured uncompressed proof, 96 polynomials of 2^13), which
  exposed that the batch group was 2^rank in the mask, the sum-checks and the memory but
  circuits × 2^rank in the opening and the merge's one image. The user ruled for circuits ×
  2^rank (accumulator_coefficients). So the accumulation prover, the fold and the memory are
  nearly flat in rank until one circuit holds the merge (rank 21 for Kishu) and double per rank
  beyond. Kishu's recovery 0.399 s plain, 0.743 s zk, both at rank 21 with five merges; Pasta
  claims 26.8 s at rank 17 with Poseidon, 1,980 s under BLAKE3; Zoodles by preimage 0.186 s zk.
- **The device statement masks its leaf alone** (d6f1616951fb; the user: the wallet proves one
  circuit). LEAF_HANDOFF = {qk}, a row's fold_leaf over 2^rank digits, DATA.leaf_handoff in the
  page's txWork; qk 0.113 s at rank 16, 56% the host's merge, 38% the fold.
- **The Zoodles signature's digest** (2b62fcec50d6; the user's design). The preimage check needs no
  digest, being proved inside the spend step that the tree binds. A signature's message must
  bind the effecting data: each spend's two nullifiers, each output's commitment, the change
  commitment, the fee, and the epoch, 235 bytes or 4 compressions, not 8. The prover passes it as
  a PCD header, each spend verifies its signature over it, and the fee step recomputes it from
  the tachygrams as a witness, re-rooted against its children's set products (8
  multiplications). The paddings need not be in it (the user: the digest is never visible outside
  the step). The figures barely moved.
- **Peak fuse memory** is the eighth measure (b619b23f52af; the user's definition): two accumulators
  with the output over one, the second-round sum-check table (half the digits as claim-field
  elements, the first round streamed), the mask at 27 bits a coordinate under zk; other rows
  two accumulators. Kishu rank 21: 36 Mbytes zk, 29 plain; Pasta claims rank 17: 238; Pedersen
  rank 13: 50. Radios, hover, table (16 columns), pruning, an axes section.
- **The width stays 48** (dd91f267fb63). The user asked to re-optimize α. With the accumulator at
  the merge's size the optima spread from 13 (recovery with four inputs) to 91 (Zoodles by preimage,
  whose fold is most of its cost); 48 is the minimax of the widths with nine slices: the worst
  application 2.7% off its least, against 4.3% at 32 and 8.3% at 24 (claim alpha_page_minimax); at
  Karney's rate 20%. Akita's estimator at the other bounds (work/pasta-rank-alphas.log): 40.2 → 317
  Pasta rows / 1,257 at q64; 40.6 → 323 / 1,282; 41.2 → 333 / 1,320; 41.6 → 340 / 1,346; 42.2 → 349
  / 1,385, within 1% of the (log β)² rule throughout.
- Copy-edits in the Zoodles paragraphs (1f28a3f041d6) and the chapter's correction (737e69012e42):
  the pruned key's grind is the wallet's, since it is keyed and the key would reveal the kept leaves
  (the user); a full tree with the host building and storing it has no grind.
- Explained on the way: the printout's Kishu rows at 17 and 21 only (its frontier is bytes,
  prover and atoms; ranks 18 to 20 chop the same 2^21 digits); the peak estimate and the
  in-place fold.

NEXT, from the user's remarks:

- Does Zoodles need a 9-element header? The header could be the recovery circuit's size, with
  Zoodles fitted in it.
- The lineage should not use set polynomials over digits ("no need to use polynomials here"),
  so re-price zoodles_epoch as the sorted Merkle-tree exclusion proof, two neighbours and their
  paths, with smaller epochs than 2^24 tachygrams (the user's intuition). The trade-off is steps
  per note against tree height.
- The frontier page's hardware-wallet paragraphs belong in the hardware-wallets chapter, which
  exists (the user, on being reminded of it).

Still open: the §5.8 deferral as Kishu's zero-knowledge route; MASK_LOG_N = 22 is the note's N,
so a per-row N would shave the rank factor for small accumulators; and the older list.

STATE: main at this entry's commit; everything through dde4643c1618 was pushed by the user; the 15
commits after it, this one included, are unpushed. Artifact version 208; the book builds.

## 2026-11-22 00:26 UTC: the hardware-wallet paragraphs move to the chapter

The frontier page's two hardware-wallet paragraphs (the device statement and the leanSPHINCS
verifier in detail, the host proving the handoff, the device's share and the transfer) are in
the hardware-wallets chapter, which already had nearly all of it (the user: the material should
move there). The page keeps one paragraph: the two applications' costs in each arithmetization
and a link to the chapter. The claims qk_merge_and_fold, qk_device_share_small and
leansphincs_keccak_dearer sit in the chapter's sentences now, with the Boolean ratio and the
zero-knowledge timings. The `noteref` span takes `data-note` (NOTE_CHAPTERS: zk,
hardware-wallets), so the page links any note's chapter in the book and shows text standalone.
In the chapter the QR-code section is §2.1.1 under the Kishu leaf, since it applies to that
route alone, and the signature is §2.2 (the user).

STATE: main at this entry's commit; everything through dde4643c1618 was pushed by the user; the 17
commits after it, this one included, are unpushed. Artifact version 209.

## 2026-11-22 01:36 UTC: the lineage as a sorted tree, the masked bound per row, the §5.8 deferral

Four commits, in the order the user chose: the lineage first, then the deferral, with a digest
correction and the per-row bound between.

- **The lineage is a sorted Merkle tree** (9fd0791872e1). The user agreed that set polynomials are
  the wrong tool over digits, so `zoodles_epoch` is the exclusion proof from a sorted tree over the
  epoch's tachygrams: the builder hashes consecutive pairs into the leaves, and the proof is one
  leaf (the nullifier's two neighbours) with its path, plus the nullifier derivation, two 256-bit
  comparisons and the epoch range check. The tree holds 2^20 tachygrams an epoch (the user's choice;
  256 a block at Tachyon's 4,096-block epoch), 22 hashes, 332,000 Kishu digits, under a sixth of the
  bucket's 2.10M, which stays as the comparison. Kishu 0.052 s a note an epoch at rank 19, the
  zero-knowledge spend's own rank (claim zoodles_lineage_rank_is_spends), so the rank coupling is
  gone; Goldilocks 0.050, BitZ 0.077, Flock 0.169, Pedersen 6.33 s.
  `tree_path_cost(field, hp, levels)` scales the 32-level path by (levels + 1)/33.
- **The digest without re-rooting** (cabbd7721b38; the user caught the stale sentence). The fee step
  hashes the nullifiers and commitments its children's headers carry, as the Merkle variant's
  did; ZOODLES_SIGHASH_ROOTS went. Built from a saved copy of the model so that it could be a
  commit of its own.
- **The masked bound at each row's own N** (cd8c4bb82309). `masked_log_beta`, `mask_rank` and
  `ajtai_per_coefficient` take `log_n`; the Akita rows pass their accumulator in digits, Kishu
  its bits, the width table and the device leaf their rows'. The factor ranges 2.4 to 3.1 over
  the lattice rows (figures mask_rank_min/max); Kishu's accumulator is just under 2^22 bits, so
  its masked rate fell from 49.3 to 48.4 word multiplications a digit and the recovery from
  0.743 to 0.733 s. The note's figures keep MASK_LOG_N = 22.
- **The §5.8 deferral** (37eaff27e39a). The user's handoff merge is the challenge derivation (the
  mask's K images and its claim evaluations absorbed), the commitment identity on the images, and
  the claims' fold, in whole step circuits of the rank at the masked rate (handoff_merge_cost,
  handoff_merge_digits); the decomposition and the range and norm proofs are the aggregator's
  first fold's, already in the zk-layer merge. The saving is where the merge spanned several
  circuits: qk 0.111 → 0.079 s (fold 13%, the host's merge 78%), Zoodles by preimage 0.184 →
  0.154 s, two tachyactions 0.310 → 0.290. Where one circuit held the merge the handoff still
  fills a whole circuit, so the recovery stays 0.733 s: the padding to the rank's step is the
  floor. The wallet's online share is under a tenth of its fold (was a twentieth). The width
  sweep moved: optima 13 to 130 at the page's sampler, 48 still the minimax (2.8%; 6.4% at 32,
  11% at 24).
- **Discussed, not modelled:** leanSPHINCS's verifier hashes split 184 forest / 64 chains / 17
  leaf / 26 path / 6 other of 298; the WOTS forest beats FORS (184 against about 271 under the
  same call format); levers are a forest sized to the real lifetime (the Lean lifetime proof is
  parameterized), or a stateful one-time leaf with indices partitioned by member (about 110
  compressions; state loss on restore is the hazard); Jive gains nothing with BLAKE2s, a few
  permutations with Keccak, and in Kishu Poseidon costs about what BLAKE3 does per call. The
  pruned key's grind is keyed and stays on the wallet.

NEXT: Zoodles' header (does it need 9 elements; the recovery circuit's is six or seven), with a
node-by-node inventory first; the handoff merge's padding (a smaller rank for the handoff step
would need a second matrix); the older list.

STATE: main at this entry's commit; everything through 08d9937cc144 was pushed by the user; the 5
commits after it, this one included, are unpushed.

## 2026-11-22 10:49 UTC: the Boolean step size, the accumulation matrix as the catalog has it, Ragu at ef7668fb6bbf

A morning of design discussion with one commit of changes (15a137ee81aa); the rest is recorded here
for the work to come.

- **The Boolean step size.** The user: a fixed step of 2^22 AND gates fails to optimize the
  step overhead. Why it is fixed: the 𝔽₂ family's and the binary-groups row's configurations
  are their merge circuits (17 to 77M ANDs), and the step was priced afterwards as 2^22 ANDs at
  the merge's per-bit rate. For the Ragu-architecture families the step and the merge's
  circuits share one rank, so the rank is one parameter for both; for the Boolean families the
  step's witness and the merge's witness are separate commitments, so their sizes are
  independent (what the user was missing). Constraints on a Boolean step: a power of two of bits
  (FRI-Binius's code), a power-of-two number of Flock blocks, the optimizer prices any size, and
  the merge sees the step only through its proof (query count and tree height, logarithmic).
  Plan: a per-row step log size swept 2^20 to 2^28 for the 𝔽₂ family and the binary groups,
  priced by `f2_prover(bits, …)` at each size, labels carrying the step, the merge unchanged.
  "Rank" stays Ragu's name (the trait's doc: the log of the coefficient vector's size; it is
  not a matrix rank) and "Module-SIS rank" stays as is (the user). Ragu's `Reach.rank` in its
  fuse randomizer is a third sense, a linear map's rank.
- **Rows by family.** The 𝔽₂ family has none (hashing); the binary groups' research root
  (branch specs binary-source-groups.md): a q24 profile, binary ring root of degree 648 at
  module rank 3 (4 at the larger geometry), about 24-bit modulus, so 1,944 or 2,592 scalar rows,
  ~47 kbits a column, certificate not issued; Kishu 567 scalar rows at q64 (the fold ledger's
  bound, not the bits' own), ~1,355 masked.
- **The accumulation matrix as Akita's catalog has it** (not yet in the model; the user asked
  for rounding to whole ring rows, and this is what it uncovered). The shipped fp128 schedule's
  root group: inner (A, accumulation) matrix rank 1 at ring degree 1,024, ℓ∞ route, coefficient
  bound 27,380,416,308 ≈ 2^34.7, width 4,096 ring elements; outer matrix rank 1 at degree 64,
  ℓ∞ bound 7; opening by subring coefficient packing, challenge subring dimension 64. The
  re-plans (estimates/replan-*.tsv policy strings): L0 dA=512 sec=Linf, later levels dA=64. The
  model prices the accumulation matrix as the Euclidean estimator's scalar rows (143/284/567)
  as fractional ring rows at degree 64: rows/64 + 3 multiplications a digit. The catalog's shape
  gives rank + log2(d)/2 = 5.5 (d 512) or 6 (d 1024) a digit for every modulus, against the
  model's 5.2 Pasta / 7.4 fp128 / 11.9 q64: the 64-bit variants and Kishu are overpriced about
  2×. The mask: a masked coordinate is ≤ 14σ ≈ 2^26.7, inside the shipped root's 2^34.7 bound,
  so if the re-plans' bounds are similar the masked witness needs no extra rows and the rows
  term, most of Kishu's zero-knowledge cost, vanishes. TO DO: re-price the accumulation matrix
  from the catalog's (rank, degree) per variant, certify the masked bound with the ℓ∞
  estimator (the re-plans' ranks and bounds still to read; the full schedules are in the 147
  worktree's artifacts), round to whole ring rows; keep the Euclidean route in the note.
- **Euclidean against ℓ∞** (explained to the user): same attack and cost model; a solution is
  an ℓ2 ball against a box; the ℓ∞ estimator (fixed β and ζ, LGSA profile) takes the
  probability that a reduced vector's coordinates all fall in the box; for digit witnesses the
  box is the digit size where the ball carries √N, so the ℓ∞ route certifies far fewer rows.
- **Ragu at ef7668fb6bbf** (tachyon-zcash/ragu origin/main, 271 commits past 8109a41cc6b5; the user
  fetched and added a worktree of the checkout at it, beside it). Step 1 done (15a137ee81aa): the
  note's §1.1 and open points 1 and 3 describe the fuse randomizers (two fold randomizers and a
  batch mask a side, uniform, folded as claims of their own; rerandomization fuses twice with the
  public bootstrap; the IPA unblinded by design; bootstrap linkability; hiding argued per value
  with a rank test, unaudited by its book's own word); the page's Pedersen zk paragraph; the
  Tachyon tree's last two nodes are the rerandomization fuses, each its own step
  (OWN_LAST_STEPS, DATA.own_last_steps; `zoodles_nodes` drops two). The user's stance, written
  into open point 1: the study does not adopt Ragu's argument; its route is §4.3's one-fold
  statement under hiding commitments with a simulator, DL first. The user's two problems with
  pricing by Ragu's approach: not known to be zk; it penalizes the pq schemes against
  Pedersen-IPA, whose zk is priced free, which the catalog finding above may largely answer.
  Facts gathered for steps 2 and 3: the new `values()` formulas (preamble per child HEADER + 1
  + StepBindingLen + 39 wires + mesh claims + 2 × nested online polys + Present<Native,2>;
  query: InternalCircuitIndex::num + 1 + 3 + 2 randomizers + 2 × (RxIndex::num + 4) + Present
  <Nested,2> + PhaseCoordinatesLen<Nested,3>; eval: 2 × (RxIndex::num + 4) + 11 + online Fp
  queries + 2 × (NUM_BINDERS − 1) + Present<Nested,2>; inner error: groups × error terms + 1;
  outer error: N − 1 + N + 6 + sponge 5); the pinned circuits at the tests' header 195:
  Hashes1 1,787, Hashes2 1,873, Collapse 1,603, ComputeV 1,981, BindChallenges 2,031 to 2,047
  (four), BindBeta 1,888, BindEndoscalar 970, EndoscalingStep 2,004 (last 1,567); nested
  EndoscalingStep 2,023 (last 712), Collapse 1,714, ComputeV 1,588, Loading 601; the sizes
  come from `Proof::encoded_len()` and `CompressedProof::encoded_len::<R>()` (wire/format.rs),
  and the user's branch encoded-len-probe has a probe test to rebase. Steps 2 to 4 remain:
  stage counts at header 9 from a probe test in the worktree, the proof size and the fuse's
  commitment count (96 + the six randomizers), then the fuse's time measured on mains.

NEXT, in order: the catalog re-pricing of the accumulation matrix with the ℓ∞ check (it decides
the page's main comparison); Ragu steps 2 to 4; the Boolean step-size knob; Zoodles' header
size; the handoff step's padding.

STATE: main at this entry's commit; everything through 46c1d8bdfd3d was pushed by the user; the 2
commits after it, this one included, are unpushed. Artifact version 210 (before 15a137ee81aa).

## 2026-11-23 04:39 UTC: the accumulation matrix on Akita's ℓ∞ route, the mask per row, the hiding padding checked, the 147-bit default

Four commits after 9e29be56484f: 8035755 (the width table and its script), 23d23c496d35 (the
re-pricing), 2da65583c936 (the padding check), and 37e9684597a2 (the 147-bit default). The user's
thoughts note was checked against the model in chat, before and after.

- **The accumulation matrix is priced as Akita's catalog shapes it** (23d23c496d35). A module of
  `rank` rows over a ring of degree 512 or 1,024, the catalog's accumulation degrees, at rank +
  log2(d)/2 field multiplications a digit. The rank and degree are the cheapest that Akita's ℓ∞
  estimator certifies at the floor for the row's bound and its accumulator's width
  (`accumulation_matrix`, `LINF_WIDTHS`). The table, `estimates/linf-accumulation-widths.tsv`, is
  extracted by `scripts/linf-accumulation-widths.py` from the estimator's own tables: the 64-bit and
  128-bit moduli's production tables at 128 and 147 and their CSVs at 150, Pallas's CSVs, and the
  Goldilocks CSVs, checked to coincide with the 64-bit modulus's to a tenth of a percent. The
  estimator evaluates only the catalog's own cells, so a bound is rounded up to the ladder. The
  bounds are the note's extraction argument's on the coefficient ℓ∞ norm. Without the mask the bound
  is a fold's output, two children at the challenge's weight plus the step's digits, times the slack
  2 · 2‖c‖₁ · 2: 2^14.6 for base-8 digits, 2^12.6 for Kishu's bits. With the mask it is the slack
  times 14σ, with σ = α‖c‖₁‖s‖₂ at the row's own ‖s‖₂ = DIGIT_MAX √N. Before, the rows were the
  Euclidean estimator's scalar rows at the ℓ2 bound 2^27 spread over degree 64, rows/64 + 3 a digit,
  times the (log β)² rule under the mask and the planner's rank growth at 147. Now every unmasked
  row is rank 1, 5.5 multiplications a digit at degree 512 or 6.0 at 1,024 (the widest
  64-bit-modulus accumulators); the mask costs a factor of 1.0 to 1.33 on the rate, 14/11 for Kishu
  (rank 2 at 1,024 against rank 1 at 512), where the Euclidean route charged 2.4 to 3.1. Per digit
  in word multiplications, plain and masked: Pasta modulus 167/410 → 176/176; 128-bit 60/146 →
  44/48; 64-bit Pasta claims 23.7/58 → 11.0/14.0; Goldilocks 17.8/44 → 8.2/10.5; Kishu per bit
  23.7/48.4 → 11.0/14.0. The 147-bit floor's rank-growth factor now scales the verifier's
  inner-image share only.
- **Figures that moved.** Kishu's recovery 0.399 → 0.283 s plain and 0.733 → 0.370 s with
  zero knowledge, the same at both floors since the matrices coincide; Zoodles by preimage
  0.154 → 0.0824 s zk; four tachyactions 0.481 → 0.241 s; qk 0.0790 → 0.0456 s; leanSPHINCS
  with BLAKE2s 0.561 → 0.297 s; the 64-bit variants' provers halve and the Pasta modulus's
  rise 5 percent; Kishu against BitZ's merge prover 2.9–3.3 → 4.7–5.3; the 𝔽₂ family's least
  prover is 0.81 of Akita over Goldilocks's with BLAKE3 at the 147-bit default (was a third
  at 128 before the re-pricing). Claims reworded: blake3_prover_ratios,
  f2_prover_fraction_of_gold_blake3.
- **The floor.** Of the 186 lattice rows shown at both floors, 10 take a larger matrix at 147
  than at 128, all BLAKE3 rows (the widest accumulators); Kishu's rows keep theirs at 128,
  147, and 150; at 150 the unmasked matrix of the Pasta-claims rows with 64-bit commitments
  would move from degree 512 to 1,024 (the 150-bit tables are in the TSV for this). So the
  accumulation matrix agrees with the compression maps about where the floor's cost begins,
  which the margin section now says with claims. The 147 explanation stands: the rank-one
  compression maps certify at 147.3 bits, block size 556.
- **The mask per row.** σ, the coordinate width (25 to 32 bits across the rows; the note's
  27 at its N = 2^22), the slices (9 to 11), and the peak memory's mask term follow each row's
  accumulator, with Kishu's digits as bits. The width sweep changed character: Kishu's masked
  matrix is rank 2 at degree 1,024 from α = 4 to 1,024, so the measure's optimum is the
  grid's top for every application at every sampler rate, and 48 is 9.1 percent off it (25 at
  Karney's rate). The page keeps 48 (nine slices to about α = 300, where the attempts are
  1.04; a tenth slice from about 360); what a wider mask costs is outside the measure: the
  coordinate bits (25 at 48, 29 at 1,024), the tenth slice, and the public merges' rate, which
  does not move. The user may widen within nine slices; the width paragraph and its claims
  (alpha_optimum_at_grid_top, alpha_page_excess) say this.
- **The hiding padding checked** (2da65583c936). Aρ pseudorandom is knapsack-LWE, which is LWE of
  dimension bits − rows with rows samples and binary secret and error by Micciancio and Mol's
  change of coordinates, with no loss (the note's new §5.10 writes the argument down, with the
  two heuristics shared with Akita's own estimates: the module structure treated as
  unstructured, and the uniform binary error centred). The pinned lattice estimator under
  ADPS16 quantum (`scripts/knapsack-lwe-check.py`, about an hour under Sage): the dual hybrid
  attack is the cheapest, about a hundred bits below the primal attacks, so the earlier
  primal-only estimate of 3,300 dimensions overstated the margin; at 5,000 bits it is 159
  bits at the device's 1,024 rows, 140 at the note's Euclidean 1,385, and 107 at 2,048. The
  padding is sized per floor as the least on the sweep's grid (250 bits, 50 where the floors
  are crossed) whose cheapest attack reaches the floor, so the 147-bit hedge covers it (the
  user): 4,400 bits (128.3) at 128 and 4,800 (148.9) at 147, `HIDING_PADDING_BITS` by floor.
  The dispute over the dual attack's analysis (Ducas and Pulles 2023) is noted; keeping the
  estimator's figure is the conservative choice. The statistical padding is 66 thousand bits
  at 1,024 rows, 4.4 times the statement, still an order of magnitude dearer.
- **The 147-bit floor is the default** (37e9684597a2; the user). `DEFAULT_FLOOR` is the figure
  helpers' default; Pedersen-IPA and the binary groups, at 128 alone, are pinned explicitly
  where quoted, and under the default hash policy Pedersen-IPA was not shown anyway. The
  cost-model table carries both floors' block sizes, 484 and 556, with the bits under each
  model computed from the exponents (classical 162, paranoid 115 at 147). The page's own ARC
  comparisons take their openings at the default floor; the proof-size note's stay at 128.
- **Thoughts note.** Checked against the model before and after (see the chat): the figures
  it quotes hold, with the corrections given there, the proof at 74 kbytes at the 147-bit
  default being the one that moved.

A modelling inconsistency to decide (raised in chat, not changed): the accumulator memory
measure stores digits at 21 bits, from the Euclidean ledger's ℓ2 bound of about 2^19 taken as
a per-entry bound and the entries growing 40× a level, while the mask's σ takes the masked
vector as small digits (‖s‖₂ = DIGIT_MAX √N) and the fold's sum-checks are a decomposition's.
If every fuse decomposes and recombines, the stored entries are a few hundred at most, about 9
bits, and the memory measures fall by over half; if not, the masked vector's entries are not
small digits and σ is six bits larger. The two should be made consistent one way or the other.

NEXT: the Zoodles lineage priced both ways side by side (the user's decision: Tachyon's
bucket route with a capacity chosen for digits and the evidence proof folded as Tachyon folds
it, beside the sorted tree; the lift's shape from Tachyon's proof-tree chapter: QR profile
tests, the bucket opened at the value, the elapsed product; a per-application folded public
vector priced at the fold rate); Ragu steps 2 to 4 at ef7668fb6bbf; the Boolean step-size knob;
Zoodles' header size; the handoff step's padding; the ledger decision above.

STATE: main at this entry's commit; everything through 46c1d8bdfd3d was pushed by the user; the
commits after it, this one included, are unpushed. Artifact version 212; the book builds.

## 2026-11-23 12:41 UTC: the book published, updates by pull request, the note on the ℓ∞ route, the sidebar

- **Published.** zcash/pqzcash is public. PR #1 (branch publish-book, merged by the user)
  removed the README's private-repository caveat, enabled the book workflow's deploy job on
  pushes to main, and trimmed the workflows' checkout comments to the remaining reason for the
  full fetch. The first runs of all three workflows passed. The deploy job is skipped on pull
  requests by its own condition, and the deploy action creates `gh-pages` itself, so the user
  set that branch as the Pages source afterwards; the book is live at zcash.github.io/pqzcash.
- **Updates go through pull requests from now on** (the user): a branch, the user's push,
  `gh pr create`, as a draft when asked, and the user's merge. Local main lags the remote until
  the user pulls.
- **PR #2, draft, branch note-page-consistency** (f1b75575b730). The zero-knowledge note and the
  page share the scheme: the masking fold with α = 48 and weight-20 challenges in degree 512,
  the one-fold statement, the §5.8 deferral. The matrix sizing differs by design, the note's
  own Euclidean analysis beside the page's ℓ∞ route in its §5.5. Two paragraphs still quoted
  the page's former results: §5.6 the sweep's least at 64 to 130 with 48 within three percent,
  now the ℓ∞ route's widest-is-least with 48 within nine percent, the Euclidean trade-off kept
  as the note's own; §5.9 the two-matrix saving of 1.7 to 1.9, now beside the ℓ∞ route's 1.0
  to 1.33. The page's lede says "proof bytes".
- **This branch.** The ragu-commitments chapter links the study's files by relative paths,
  which work in an editor and on GitHub's view of the source; `book/preprocessor-repo-links.py`
  rewrites links that leave `book/src` into GitHub URLs for the rendered book, `blob/main` for
  a file and `tree/main` for a directory.
- **The sidebar.** mdbook's head script hides the sidebar on every page load when the
  viewport is under 1,080 CSS pixels, zoom counted, so a click in the sidebar of a narrow
  window closes it. A theme override of `index.hbs` with a lower threshold would change that,
  a copy of the 0.5.4 template to maintain; the user's decision is pending.
- **The thoughts note**, re-reviewed at the 147-bit default (chat): its figures hold; 7.3
  Mbytes with zero knowledge is the masked accumulator as slices (6.8 stored compactly); its
  Fiat–Shamir-with-aborts link, labelled 2012, points to the 2009 paper; "13 percent more on
  each step and merge" holds on the same configuration (recovery 13, Zoodles 15); a Kishu step
  of 2^19 to 2^21 bits is a quarter to the whole of Ragu's 2^13 Pallas coefficients, not more.

NEXT, each on its own branch: the pages' references to "the note", which are unclear, made
links to the chapter and its section (the user); the Zoodles lineage both ways; Ragu steps 2
to 4; the Boolean step-size knob; Zoodles' header size; the handoff step's padding; the ledger
decision; and the user's calls on the mask's width and the sidebar's threshold.

STATE: branch repo-links-and-notes at this entry's commit, on main a672d131e4e3, which the user
pushed; PR #1 merged, PR #2 a draft; artifact version 212; the book builds.

## 2026-11-23 13:35 UTC: PRs #2 and #3 merged, the branch protection, the Akita checkout script, the patches as series

- **PRs #2 and #3 merged** (the user). #3, the repo-links-and-notes branch, was rebased onto
  main first, since the branch rule requires an up-to-date branch. The zcash remote's fetch
  URL is HTTPS now, so this shell can fetch the public repository; the user asks to be asked
  before each fetch, to keep track of the state.
- **Branch protection**, a ruleset on the default branch: no deletion or force-push, a pull
  request required with no approvals, the three aggregate checks required (`Post-Quantum
  Zcash book CI`, `Lean CI`, `Workflow CI`, each from the GitHub Actions app), and branches
  must be up to date with main before merging.
- **The Akita checkout is scripted** (bb15f3344175). `scripts/akita-checkout.sh` clones the pinned
  revision, initialises the lattice-estimator submodule, and applies the patches with `git am`:
  the Pasta-widths series in the clone on the branch `pasta-widths`, that and the 147-bit
  policy in the worktree on `pasta-widths-147`, from which the 147-bit pipeline resumes at the
  table regeneration. Tested offline with the local clone as the mirror: both checkouts came
  out identical to the patches' commits, and a second run leaves them alone. The patches are
  per-repository series under `scripts/patches/akita/` and `scripts/patches/ragu/` in
  `git format-patch` form (the user's rule: ordered patches use the `0001-` convention, and
  patches for different repositories go in different subdirectories). The 147-bit patch became
  the delta over the Pasta-widths patch, derived from the worktree's commit 2478c43f24ce (the 32
  files it changes outside the generated tables, checked identical), plus the policy's rename in
  the shipped width tables so that the crates build before the regeneration. The regenerated
  tables stay out of the patch: their diff is 8.3 Mbytes, mostly `policy_audit.csv`, and the
  pipeline regenerates them.
- **The proof-size note** (e64344a7658c) names the patch, the scripts under `scripts/`, and
  `estimates/` instead of paths under the scratch directory (the user: make it reproducible).
  The model's comments still name the scratch logs of the BitZ runs, which are developer-facing,
  and `estimates/summary.txt` is a generated log.
- **Cross-references are links** (52eb295af5c1, d204ed505b04, 336ac58a67de). The repo-links
  preprocessor resolves an included note's links from the note's own directory and maps a target
  that is a chapter to the chapter (`pareto-template.html` stands for the frontier chapter,
  `REGENERATING.md` for the regenerating one), so a note writes its links as neighbours
  (`scripts/x.py`, `zk-fiat-shamir-with-aborts.md#…`) that work on GitHub and in the book alike, and
  a link to a file that does not exist fails the build. The regenerating chapter and the two notes
  link every tracked file they name (`work/link-files.py`); bare section numbers link their
  headings, a section of another paper staying bare (`work/section-links.py`); the zero-knowledge
  note is "the zk note" after a first mention in each document, with a link on every reference,
  noteref spans in the frontier page and links in the notes (the user: abbreviate so that every
  reference reads "in the zk note"; `work/note-refs.py`); the zk note links the frontier page's
  sections, the proof-size note, the hardware-wallets chapter, and its open points; the
  hardware-wallets note's two book-relative links are note-relative. A reference to another page
  gives the page's title as the link text (the user: not its filename), and the preprocessor sends a
  link whose text is a code span to the file on GitHub, a title to the chapter. The proof-size
  note's bare "§5.5", which it has no section for, is read as the zk note's §5.5; the user checked
  the §5.5 links. The rendered chapters' 555 links were checked by `work/check-links.py` (GitHub
  paths tracked, pages and ids present).
- **References give authors' first names in full** (ba1da2f9c5e0; the user's rule, for the reason
  that initials can hide diversity in gender and culture), taken from the papers' own pages
  where the lists had initials: Zinc+, Akita, BitZ, Flock, Zook, the small-field SoK, and the
  leanSPHINCS EIP, cited by its number 8504 now (`work/ref-names.py`).

- **The regeneration notes are a book chapter**, "Regenerating the Study's Numbers" at
  `book/src/proof-systems/regenerating.md`, moved there from `ragu-pcs/REGENERATING.md`, which
  is a stub with an include pointing at the chapter (the user's choice); the Ragu commitments
  chapter links it. The chapter's paths stay relative to `ragu-pcs/`, as its first paragraph
  says.

NEXT: the queue as before: the Zoodles lineage both ways; Ragu steps 2 to 4; the Boolean
step-size knob; Zoodles' header size; the handoff step's padding; the ledger decision; and the
user's calls on the mask's width and the sidebar's threshold. Low priority, for completeness
(the user, after the question whether Pasta was re-planned): a native Pasta profile for Akita,
the proof-size note's §7, two to three days of which the challenge families for a fully
splitting prime are the uncertain part. It would refine the two Pallas-modulus rows' bytes by
a few percent (the re-plan at Pallas widths saved under two percent a row) and leave their
prover, which the 255-bit arithmetic sets at 15 times fp128's, so it does not change where
those rows stand; the 64-bit-commitment row already gives native Pasta claims at a twelfth of
their prover.

STATE: branch akita-checkout-script at this entry's commit, on 94d1383a7118, the tip of #3 before
its merge; to be rebased onto main after a fetch, then pushed by the user and opened as a
draft PR; the book builds and its links check.

## 2026-11-23 20:24 UTC: the book by scheme, a Zoodles page, the soundness notes split, the citations linked

PR #4 (branch akita-checkout-script) is open; this branch is stacked on it.

- **Sections** (8bb28ea39406, c53d607e467f, d05e0113acee): 1.3 Kishu with the zero-knowledge note
  and Kishu's soundness statements under it, 1.4 Other Schemes with the Pasta proof-size note and
  the Pasta-claims variant's statement, 2 Zoodles, 3 Hardware Wallets and the Recovery Statement
  (its page's title); "Working Notes" is gone and its two addresses redirect. Both new sections have
  pages, since a page-less section renders in mdbook's draft colour, which sits near the sidebar's
  background in every theme (1.6:1 on the rust theme); the colour is now derived from the sidebar's
  text for any future draft.
- **The soundness note is two pages** (b7e741f896a1; the user's request): `kishu-soundness.md` and
  `pasta-q64-soundness.md`, the statements unchanged, Lemma L on both with a note that it is the
  same.
- **The Kishu page** (9cf14d8af3d5) says what Kishu is made of and carries the acknowledgement
  paragraph in the user's exact words (the designers of Akita and BitZ; Quang Dao, Albert
  Garreta, Tal Derei; Ulrich Haböck's suggestions).
- **Zoodles** (d05e0113acee, a89d697f261d): `ragu-pcs/zoodles.md`, a prose file with figure markers,
  from the user's thoughts.md text expanded section by section, with the Tachyon team's
  acknowledgement; marked in progress. The user corrected the tree sentence: Kishu's step holds as
  many spends and outputs as fit in the same step as the fee, which is what `tx_steps` packs
  (first-fit decreasing); Tachyon as built gives each circuit a step at rank 13 (all 39 circuits
  under 2,048 gates), so the packing is the design's, and the packed step's interface is an open
  point on the page. Figures `tx_zoodles_*_kishu_zk_steps`.
- **A marker never starts a line** (5c348faa7fbf). CommonMark starts an HTML block at a line
  beginning with `<!--`, inside a paragraph too, and renders the rest literally: the zero-knowledge
  note's §5.8 paragraph began with its claim marker, which is why the user saw `[§3](…)` and
  `[§5.4](…)` as text. The marker follows the first word now; the model fails on any note line that
  begins with a marker; `work/rewrap-markers.py` refills a hard-wrapped note with markers glued to
  the word before.
- **The zero-knowledge note cites every paper it names** (ebb17f93e9bb; the user: all the papers
  need to be referenced/linked): links to anchored References entries, five entries added
  (Dilithium's specification, Hülsing–Lange–Smeets, Jeudy, Karney, Du–Fan–Wei), and §5.2 gives the
  147-bit target first (block size 556, log₂ δ 0.00454, against 484 and 0.00502).
- **Preprocessor** (cd0dab3bec62): an included note's `../book/src/…` link is written relative to
  the chapter, so the Zoodles page links the Kishu page.
- **Answered in chat.** Akita's committed digits are balanced base 8 catalog-wide (every
  proof-optimized preset has `log_basis = 3`; the compression levels use binary digits), so the
  zk note's sentence holds for every variant. The sampling attempts cannot share the mask or its
  commitment (a mask derived from a rejected attempt is correlated with the secret through the
  test), but masks are independent of the secret, so a stock of them can be drawn and committed
  in idle time and consumed once each, which is what §5.8 relies on.

Decided (the user): the online/offline split of the prover is shown as a MEASURE, "transaction
prover (online)", the total less the fold's offline share (the mask sampling and commitments of
the expected attempts; for the leaf handoff the leaf's), plottable against the transaction prover
for the same application; Flock's zero-knowledge mask split is wanted, WHIR's only if cheap.

NEXT: the online measure, on its own branch; then the queue as before: the Zoodles lineage both
ways; Ragu steps 2 to 4; the Boolean step-size knob; Zoodles' header size; the handoff step's
padding; the ledger decision; the user's calls on the mask's width and the sidebar's threshold;
and, low priority, the native Pasta profile.

STATE: branch book-reorganization at this entry's commit, stacked on akita-checkout-script (PR #4,
open), pushed by the user up to the commit before this one; the book builds, 655 links check.

## 2026-11-23 21:57 UTC: the epoch-set page; compression, the bucketed table, the QR profile

- **PR #5**, book-reorganization against main, is a draft, opened after #4 merged and the branch
  was rebased; the two commits of this entry follow its pushed tip 1b8cf9cc8e7d.
- **The epoch-set page** (29335567fa5c; `ragu-pcs/zoodles-epoch-set.md`, 2.1 under Zoodles; the
  user: a page of its own, not weight on the Zoodles page): the sorted tree against set
  polynomials and the bucketed table of zcash/zcash#4062, whose "to be continued" probability
  analysis is done: the capacity K from the Poisson tail of a bucket's load under a union bound
  over the buckets (`bucket_capacity`, figures `bucket_*`, claim `bucket_table_dearer`); the
  tags variant, two-choice placement, filters; the attacker a table has. The table I gave in
  chat had K a few too high, a constant slipped in a scratch script; the page's figures are the
  model's. The user has the permissions to unarchive zcash/zcash and means to transfer its
  design issues out of it later; archived repositories refuse transfers.
- **Compression of tachygrams** (chat): a 128-bit image survives a single-target roadblock on
  the Grover-depth reading, since the mempool exposes a value before it is final, but not the
  multi-target membership search at 2^128 / N over every commitment ever created; an
  exclusion-only compressed set would split the one structure that serves both checks, which
  the user wants to keep. So full width everywhere, and the recommendation stands to drop set
  polynomials from the transaction tree for hashed lists when the lineage task redoes the
  Zoodles row's inventory.
- **"Quadratic-residue profile"** (Tachyon's primitives/qr.rs at 73031f7a57bd): the bucket routing
  is a binary trie whose split at depth j is whether x + R_0 + j is a square in F_p, R_0 a
  prover-chosen random discriminant threaded through the network, at most 32 deep; a side is
  proved by a square root y² = c(x + s), one squaring and a selection, and a whole class by an
  interpolant u with u² − c(X + s) = q·h against the class's set polynomial q. The profile's bits
  are the Legendre PRF of the tachygram at consecutive inputs.
- **Hashing an epoch's tree** (chat): about 2^20 compressions of 64 bytes, 67 Mbytes, tens of
  milliseconds a core with BLAKE3's lane batching and a quarter of a second scalar, plus a sort
  of 2^20 values; BLAKE3's own tree mode would give 1 KiB leaves and a 31-compression inclusion
  proof against the custom tree's 21, at the same native speed, so the custom tree is right.

NEXT: the online measure, "transaction prover (online)", the user's choice (a): the total less
the fold's offline share, Flock's mask split wanted, WHIR's only if cheap; then the queue as
before.

STATE: branch book-reorganization at this entry's commit, two commits beyond PR #5's pushed tip
1b8cf9cc8e7d; the book builds, 682 links check.

## 2026-11-23 23:20 UTC: Spend Authorization under Zoodles, CAPSS, ZIP 2005's qk derivation in all three protocols

PR #5 (book-reorganization, a draft) carries this entry's work; its pushed tip is 14bf95416009, and
the commits after it are the section, the derivation and binding, CAPSS, and this one.

- **Spend Authorization** (the user's reorganization: most of the hardware-wallets
  chapter was about the two authorization methods, which are not recovery-specific). Section
  2.2 has a page that motivates the two methods (the preimage is ZIP 2005's and much the
  cheaper for a signer with no key separation or no bandwidth or memory constraint; leanSPHINCS
  reaches a wider range of devices and may be compatible with Ethereum's choice) and defines
  quantum recovery for Ironwood and Tachyon alike, and under it Hash Preimage (with the
  signature-of-knowledge argument), leanSPHINCS, CAPSS, Recovery from Ironwood, Recovery from
  Tachyon, and Hardware Wallets (the device split, the Kishu leaf and the QR channel, the
  signature on the device). The figures and claims moved with their sentences, the old chapter
  address redirects, and the frontier page refers to the section (`NOTE_CHAPTERS`
  "spend-authorization").
- **Recovery from Tachyon.** Tachyon's owner field is $\mathsf{pk} = \mathsf{Com}(\mathsf{ak},
  \mathsf{nk})$ (its book, revisit.html#payment-key), so its recovery witness is viewing-key
  material: no counterpart of ZIP 2005's $\mathsf{qsk}$, hence no threshold-held recovery secret
  for a FROST group and viewing keys that spend after the break. The user calls it a regression
  and easily fixable: the proof-authorizing key $(\mathsf{ak}, \mathsf{nk}, \mathsf{qk})$ with
  $\mathsf{qk} = \mathsf{H^{qk}}(\mathsf{qsk})$. The migration transaction is a recovery spend
  of a Tachyon note plus a Zoodles output, queued as an application; the frontier page's
  sentence that Tachyon's circuits in a post-quantum proof system are not a useful deployment is
  to be revised. Tachyon's book sketches the post-quantum upgrade and leaves it there; Zoodles
  is that upgrade. The book's URL is tachyon.z.cash/book/revisit.html.
- **ZIP 2005's qk derivation in all three protocols** (the user: it is $\mathsf{H^{qk}}$ that is the
  same, not the keys). The preimage method's image is derived from its preimage by the ZIP's
  $\mathsf{H^{qk}}$, whose personalization names no pool on purpose (any domain separation between
  the protocols affects how $\mathsf{qsk}$ is obtained, not the derivation; a footnote on the page),
  so a native Zoodles spend, an Ironwood recovery on the $\mathsf{use\_qsk}$ path, and a Tachyon
  recovery make the same check with keys of their own. What binds a Zoodles note to its action
  without Tachyon's randomizer (the user's question from the book's
  #pq-rerand): every published value is derived in the step that opens the note, the lineage's
  attestation arrives as a header the step checks, and the tree and the digest carry the rest.
- **CAPSS** (the user: worth analysing as a third option). ePrint 2025/061 read from
  keep/2025-061.pdf; its Tables 2, 3, and 6 typed as `CAPSS_*`. Anemoi is set aside for the
  FreeLunch attacks (CRYPTO 2024, keep/crypto-2024.pdf) and Campa–Roy's Gröbner-basis
  cryptanalysis (ePrint 2025/814, keep/2025-814.pdf), the Poseidon instances read; the
  framework takes any permutation cheap in the proof system at hand (the user), so a Poseidon
  instance over Kishu's field is estimated at the model's rates: a verifier of about 10.1
  million digits by the call counts or 6.4 million by the paper's constraint estimate, against
  leanSPHINCS's 6.39 million; signing about 40,000 permutations, 1.1 s at the MCU rate; about
  20 kbytes. Not adopted: the method for a prime-field proof system; a row would be a day's
  work.

NEXT: the Zoodles statements page (the user: a page giving the Zoodles statements, in the
style of Tachyon's proof-statement section); the online measure; the Tachyon → Zoodles
application; the queue as before.

STATE: branch book-reorganization at this entry's commit, five commits beyond PR #5's pushed
tip 14bf95416009; the book builds, 771 links check.

## 2026-11-24 01:28 UTC: review of the Spend Authorization and Zoodles pages; the commit messages at 72 columns

PR #5 (book-reorganization, a draft) was reviewed page by page; its history was rewritten, so the
next push is a force-push (`git push --force-with-lease zcash book-reorganization`).

- **Commit messages.** Every message in the PR is rewrapped at 72 columns with its long sentences
  split, and subjects over 72 characters are shortened (`work/pr5-new-messages.txt`,
  `work/amend-messages.py`: one empty `amend!` commit per message, folded by one autosquash
  rebase; the tree is unchanged). The user: "it's typical to wrap commit comments to about 72
  characters". Keep to it in this repository.
- **Wording on the Spend Authorization pages** (folded into the commits that introduced the
  prose): "authorization method" in each page's opening; the CAPSS page says up front that
  Zoodles does not adopt it; the preimage page's bullet on Tachyon links the key-structure
  section; every bracketed citation on the six pages links to an anchored References entry
  (`work/auth-cites.py`), and ZIP 2005 is cited at its first mention, with entries added to the
  preimage and leanSPHINCS pages; long sentences split across the section page and the CAPSS,
  recovery, and hardware-wallet pages (the ones of forty words and more; a few of 30 to 39
  remain, and the checker's 70-word flags on the hardware-wallets page are sentences that begin
  with a math span, which it does not split).
- **The Zoodles page.** The packing paragraph counts in actions, an action a spend or an output
  (the model's figure: the average of a spend and an output with its merge); the two-by-two
  transaction is four actions in one step at rank 19 against the twelve steps of Tachyon's tree
  before it rerandomizes; the packing is its own paragraph. Amounts are range-checked to
  [0, MAX_MONEY], as Tachyon's output statement checks them. Long sentences split and the page
  rewrapped. The spend-authorization section is one paragraph, since it repeated the section's
  pages; the leanSPHINCS page gained "The message" with the digest's contents and the fee step's
  check (the figures moved with the text). The bullets link the section and the epoch-set page.
  A **Pool accounting** section (the user's design): a transaction with Ironwood or Tachyon
  recovery spends reveals the total it spends from each of those pools and its Zoodles balance,
  so that consensus keeps the pools' balances and rejects a transaction ZIP 209 forbids; the
  headers carry the sums; the whole transaction is one Kishu proof, since Halo 2 and Ragu proofs
  will have to be disabled before Q-day; the two recovery pages refer to it, and the page has a
  References list (ZIP 209, ZIP 2005). Blocks are 25 seconds since NU7, so an epoch of 4,096
  blocks is 1.2 days (`ZOODLES_BLOCK_SECONDS`; the frontier page's sentence too).
- **Tachyon's pk with qk** (the user's question whether `Com(ak, nk, qk)` still fits one hash):
  Tachyon's sponge absorbs four field elements a permutation and `pk` takes three, so `qk` fits
  as the fourth if it enters as one Pallas element, reduced modulo p, since a 256-bit output is
  not one; the recovery proof pays a 256-bit range check for the reduction. Said on the Tachyon
  page. (Two limbs would cost a second permutation, which in Kishu is a Pallas Poseidon
  permutation by limbs or fingerprint, far dearer than the range check.)
- **The book.** The Raleway fonts the stylesheet names were missing (the user saw the failed
  downloads); they are now under `book/src/fonts/` with their OFL, as the ironwood book ships
  them. `\tilde` in Kishu's soundness note rendered as strikethrough (mdbook-katex passes a
  literal `~`); `\widetilde` now. 819 links check, 0 bad; the build warns of nothing.

Answered in chat (to record):

- **Actions and Faerie gold.** Tachyon and Zoodles do not bundle a spend with an output as Orchard
  does; an action is one spend or one output (Spend Action, Output Action). Orchard bundled them
  for a unique ρ from the spend's nullifier; Tachyon has no canonical note position and pushes
  Faerie-gold detection to the recipient's wallet, which computes a received note's nullifier at
  a fixed reference epoch and rejects a collision with a note it holds (revisit.md, "Faerie-gold
  via the wallet" and "Note Spendability"; keys.rs, note.rs, nullifier.rs say the same). Zoodles
  inherits that, since its nullifiers have the same shape.
- **SmallWood with BLAKE3** (the user: CAPSS is SmallWood plus arithmetic hashes; does SmallWood
  make sense for BLAKE3?). It would make ZIP 2005's SoK^qsk a standalone hash-only proof of a
  BLAKE3 preimage, usable with existing preimage-route keys and under hash assumptions alone, but
  the statement becomes ~15k bit constraints instead of a few hundred field constraints, so the
  proof is tens of kbytes (over a QR channel's budget), signing is seconds and a few Mbytes on
  an MCU (no secure element), and the verifier in Kishu is thousands of BLAKE3 Merkle-path
  compressions plus the PIOP checks, dearer than leanSPHINCS's ~300. In Kishu an arithmetic
  hash buys nothing either (Poseidon over q64 ≈ 17.7k digits a permutation against BLAKE3's
  15.1k a compression). Not a third method for Zoodles; at most a hash-only alternative to the
  Kishu leaf for the Ironwood SoK^qsk with existing keys. Not priced.

FINDING, to decide: the model's Zoodles spend action step counts one BLAKE3 compression, "the
payment key is the hash of the authorizing key". With the preimage method as the pages now
describe it, qk committed in pk and qk = H^qk(qsk) proved, the step derives H^qk and opens pk:
two compressions, so a preimage spend is ~15k digits more (65k, not 50k), and the leanSPHINCS
variant's pk commits the signature's public key (one compression plus the verifier). The actions
per step would be 1 / 6 / 25 at ranks 17 / 19 / 21 (was 28 at 21). `ZOODLES_NODES` would need
the authorization method as a parameter.

QUEUED by the user this session: (1) leanSPHINCS with BLAKE3 as an application beside BLAKE2s and
Keccak (the user: if Ethereum goes with Keccak there is no point in BLAKE2s; expected ~7/10 of
the BLAKE2s cost, the same 298 calls); (2) a section 1.3.1 "Kishu's Arithmetization" with a
rough cost model and the differences from Ragu, after everything else in flight.

NEXT: the Zoodles statements page (the user's earlier request), the leanSPHINCS-with-BLAKE3
application, the SpendAction compression decision, Kishu's Arithmetization, then the online
measure, the Tachyon → Zoodles application, and the queue as before.

STATE: branch book-reorganization at this entry's commit, 27 commits beyond main, history
rewritten since PR #5's pushed tip 14bf95416009; the book builds, 819 links check.

## 2026-11-24 02:23 UTC: leanSPHINCS with BLAKE3, Kishu's Arithmetization, pool accounting as a bundle

Still PR #5 (book-reorganization, a draft, history rewritten; the push is a force-push).

- **leanSPHINCS with BLAKE3** (the user: if Ethereum goes with Keccak there is no point in BLAKE2s,
  so the choice is Keccak or BLAKE3). `LEANSPHINCS_VERIFY` has the three hashes in increasing
  order of cost, BLAKE3 at the same 298 calls as BLAKE2s (same block and output sizes), and the
  applications follow: `leansphincs_{blake3,blake2s,keccak}`, and the Zoodles transactions, with
  and without Merkle paths, as `zoodles_leansphincs_{hash}` and `zoodles_merkle_leansphincs_{hash}`
  (`ZOODLES_AUTHS` lists them; `leansphincs_hash(auth)` picks the hash). The pages quote the BLAKE3
  variant: the verifier 4.53M digits, 71% of BLAKE2s's (claim `leansphincs_blake3_cheaper`), 0.234 s
  zk at rank 21; the Zoodles BLAKE3 signature transaction 9.42M digits, 0.363 s zk at rank 21 in 5
  steps, a spend 4.58M digits; the preimage transaction stays under a quarter of it (claim holds at
  0.0824 against 0.363/4). The device's BLAKE3 grind is unmeasured in Wam26's benchmark; the pages
  say it should be no slower than BLAKE2s (seven rounds to ten).
- **Kishu's Arithmetization** (`kishu-arithmetization.md`, section 1.3.1 under Kishu, a PROSE_FILE;
  `NOTE_CHAPTERS["kishu-arithmetization"]`, and `data-section` may now be a heading id with its
  `#`). The frontier page's Kishu section lost its paragraphs on digits and constraints, the two
  routes, the merge, and the recovery circuit to it, keeping a summary, the costs at rank 17, and
  the status; the page adds a unit-cost table and the differences from Ragu, read from Ragu's own
  arithmetization chapter (four wires a gate, a_i b_i = c_i and c_i d_i = 0, 4n linear constraints,
  one structured trace polynomial of degree < 4n, a revdot identity; a rank-r step is 2^r
  coefficients = 2^(r-2) gates). The Kishu page lists its three subpages; the Zoodles page points at
  the cost model from its packing paragraph.
- **Pool accounting** is stated for the Zoodles bundle (e.g. in a ZIP 248 transaction [ZIP-248]
  cited): it reveals the Ironwood and Tachyon spend totals and the Zoodles balance; the fee check
  is ZIP 248's per-asset balance, not the bundle's, so the "three sum to the fee" sentence went.
  The Zoodles opening is the user's: a post-quantum shielded protocol based on Tachyon with its own
  pool, Kishu as its proof system, a follow-on to Tachyon.
- **The Ragu commitments chapter** names the frontier's measures as they are (proof bytes plus two
  of eight; the frontier on bytes, the two measures, and three requirements) and Kishu among the
  candidates.
- The book builds, 823 links check; the headless Firefox checks are in `work/firefox-*-kishu.log`.

NEXT: the Zoodles statements page; the SpendAction compression decision (the model counts one
BLAKE3 compression where the preimage method needs H^qk and the pk opening); the online measure;
the Tachyon → Zoodles application; the queue as before.

STATE: branch book-reorganization at this entry's commit, 31 commits beyond main; the book builds,
823 links check.

Later in the same session:

- **Kishu's Arithmetization opens at the PCD level** (the user: cart before the horse; describe it
  as it appears to circuit writers, assuming no familiarity with BitZ or Akita; "merge" and
  "accumulation" are too low-level there): a section "Kishu as a Proof-Carrying-Data scheme" on
  nodes, headers, the witness as bits, constraints as polynomial relations among words with integer
  semantics below q/2, the unit costs, what is free; then "What Kishu is made of" defines Akita and
  BitZ and places accumulation beneath the node interface. Terms: a NODE is a vertex of the PCD
  graph (a Tachyon circuit), a STEP the accumulation scheme's unit, which packs several nodes.
  Ragu's book calls the application circuit "a PCD step" and Tachyon's book names its circuits
  steps, so their "step" is our node; in Ragu the two coincide, one circuit a step.
- **Faerie gold is open for Zoodles** (the user, correcting the chat answer above): Tachyon's
  wallet-side detection does not survive a roadblock, since a sender can send two notes with the
  same ψ and the wallet cannot tell the payment from the roadblock, so spendability cannot be
  established at receipt; this is why Sprout, Sapling, and Orchard derive ρ uniquely (the Zerocash
  authors had suggested the wallet check and the user argued it did not work). Tachyon has no
  incoming viewing keys, so note secrecy might be assumed against everyone but the sender, but the
  spendability definition would still have to allow all but one note from a sender to be rejected.
  Zoodles needs a unique ρ per output; the statements page is to settle how (Orchard's pairing of
  a spend with each output, or another per-transaction unique value). A Status bullet says so.
- **use_qsk**: the priced recovery circuit takes either value (ZIP 2005's cost section: three
  BLAKE2b compressions multiplexed between the two paths); the Ironwood recovery and
  hardware-wallet pages said the false path was not considered, which was about their device
  analysis only, and now say so.

After the push (ced08c736e9b): the SpendAction compression question is settled by the user: a
Zoodles spend proves knowledge of (nk, qk) opening pk = H(nk, qk) AND knowledge of qsk with qk =
H^qk(qsk), two BLAKE3 compressions; the model's preimage variant now counts both
(`zoodles_node_cost`, `zoodles_node_piop`, the Merkle variant likewise), so a preimage spend is
65,533 digits, the two-by-two transaction 343,000, and 25 actions fit at rank 21 (was 28); the zk
time is 0.0825 s, unchanged in effect. The signature variant opens the payment key once. Tachyon's
pk is a Poseidon commitment over Pallas, which the Tachyon recovery spend in Kishu must open by
limbs or fingerprint; said on the Recovery from Tachyon page. Linked citations now keep their
brackets on every note (`[\[KEY\]](#ref-key)`). The hardware wallet is orthogonal to the pool a
spend is from.

The user is not sure the hash that produces pk is needed; Zoodles mirrors Tachyon as closely as
possible with the minimal change for the same quantum recoverability, and this may be optimized
later. A Status bullet on the Zoodles page records it.

Two design questions from the user, for the statements page:

- **Orchard-style actions.** Given two tachygrams per Tachyon action anyway, why not actions of a
  spend and an output, either a dummy, as Orchard's? Tachyon's book (revisit.md, "two
  tachygrams"): a spend publishes its current and next epoch's nullifiers for the race at the
  epoch boundary, and an output publishes a dummy tachygram beside its commitment so that every
  action carries two and the spend/output split does not leak; it does not consider the pairing.
  A paired action would publish three tachygrams (two nullifiers and a commitment), also uniform:
  one fewer per spend–output pair, no padding tachygram, and a unique ρ for every output from the
  action's spend nullifier, which answers Faerie gold as Orchard does. Against it: a dummy spend
  needs the spendability proof to be skippable, as Orchard's value-0 rule does; unbalanced
  transactions pay three tachygrams an action where Tachyon pays two; and the node's circuit
  doubles, which matters for Ragu's rank-13 steps and not for Kishu's packing.
- **ak and nk.** Why separate keys? The user cannot recall why Orchard did not use ak as nk;
  Sapling wanted a proof authorizing key (ak, nsk), and Orchard may have kept the shape by inertia.
  For Zoodles the constraint is that the nullifier key must stay hidden from senders, who know
  the address and ψ, or a sender could watch for the note's spend; that is what the hash
  producing pk does, so the hash is needed unless the address carries nk in the clear.

The user's follow-up: Zoodles could have the chain qsk -> qk -> pk and use qk as the nullifier key,
dropping nk; the two compressions stay (H^qk and the pk hash), the host holds qk for scanning and
cannot spend, and a sender sees only pk. The Status bullet on the key chain says so.

On ak and nk in Orchard, the user sees three plausible reasons they were not unified: (a) it did
not occur to the designers; (b) key hygiene, since using a public key as a PRF key is a little
janky (Sapling uses a point representation as one, but not one that is also a public key, other
than to separate it from nsk); (c) no significant circuit saving. The user rules out (c), since
Commit^ivk is Sinsemilla and pays for the extra input bits; (a) or (b) remain. For Zoodles (b) does
not apply to qk as the nullifier key: qk is a hash output, not a public key in the discrete-log
sense, and ZIP 2005 already uses it as a PRF key, in H^rivk_ext_qk.
(The user: the rivk precedent is for the hygiene point only; Zoodles has no rivk, "and good
riddance".)

TODO (the user): work out the details of key derivation for leanSPHINCS: how the signature's key
pair is derived from the wallet's seed or quantum spending key, how its public key is committed in
the Zoodles payment key and in a recovery arm, and what a FROST group does with it.

The user pulled the Tachyon and Ragu checkouts (2026-11-24): Tachyon main is d1f5ffb0ca64
(2026-11-23), 15 commits past the 73031f7a57bd the study read, among them "feat: use real proofs"
(267a566be8a2: the mock `ragu` dependency replaced by `ragu_pcd` with the accelerated prover; the
`relations` module gone, steps checking polynomial identities inline; FixedBase reads 254 bits),
"hold rcm nonzero wherever a note commitment is derived" (a36788b0d65f, #324), the QR and pool
refactors, and a parameters appendix in the book. Ragu main is 7914b3b86037, 315 commits past
8109a41cc6b5. So keep/tachyon-statements.md and the measured gate counts (TACHYON_STEPS) describe
the old revision; re-read the step circuits before the Zoodles statements page, and re-measure the
counts when Ragu steps 2–4 come up. Every tachyon.z.cash link the pages cite resolves (payment-key,
pq, pq-rerand, team, the Ragu chapter).

Kishu's Arithmetization was reworked with the user sentence by sentence (the definition is the
part a misreading would poison, so it got the time): "Kishu as a Proof-Carrying-Data scheme"
(nodes, headers, the node/step distinction); "The arithmetization" (q a fixed prime, 2^64 − 59 for
the modelled parameters; column vectors, ⟨x, y⟩ = xᵀy by the `\innerprod` macro in
book/macros.txt with a −0.8mu kern; matrices r × c take F_q^c to F_q^r; a circuit with m
constraints, the public inputs padded with zeros to the instance vector v ∈ F_q^m, the witness
w ∈ {0,1}^N; per constraint j, sparse A_j, B_j ∈ F_q^{t_j × N} and a row vector c_j ∈ F_q^{1×N};
⟨A_j w, B_j w⟩ + c_j w = v_j in F_q; a prose gloss; the constant term wlog through an input fixed
to 1; booleanity enforced for the whole witness at once); "Relation to R1CS" (a generalization with
several products a constraint, boolean constraints implicit), "Relation to CCS" (STW23's
definition, read row by row at degree two; z = (w, 1, x) against bits and the right-hand side;
degree two here), "Relation to Ragu" (Bootle et al.'s constraint system over Pallas with a fourth
wire; bits, F_q, free constraint shape; instance values in both); "Writing circuits" (the costs,
words, integer semantics, other prime fields expensive but not prohibitively so, gadget costs,
steps, zero knowledge, no lookups). Lowercase "boolean" as an adjective; "Booleanity" left as the
study spells it. The user: some redundancy remains, left for now.

The user's observation (2026-11-24): most optimization techniques for bignum arithmetic on native
limbs apply in Kishu's arithmetization too. Assessment: yes, since a limb is a word below q/2 with
free range checks, so lazy carry propagation, redundant (non-canonical) limb representations,
Karatsuba, and quotient-witness reductions (Barrett, Montgomery, Solinas-style for Pasta's primes)
all translate; but the cost structure differs from a CPU's: a product term is 9.8 word
multiplications where a committed bit is about 11, so the committed intermediate bits (carries,
quotients, products' outputs) dominate, and the techniques worth most are those that cut committed
bits, not multiplications. The limb route is schoolbook over 29-bit limbs with 34-bit carries, 17
constraints of up to nine products; the fingerprint route avoids limbs altogether.

## 2026-11-24 17:37 UTC: the arithmetization page reviewed sentence by sentence; relations to CCS, UCS, Ragu

PR #5 (book-reorganization, draft): the user force-pushed through 715f07a10075; the commits after it
are this session's review of `kishu-arithmetization.md` with the user, each sentence settled in chat
before it was written (the user: a misconception at the definition sends the reader down wrong
paths; reading is repeatedly asking "do I already understand this?"; an explicit sum is a math
smell; the same notation should mean the same thing; ask whether each unit can be set down).

- **The arithmetization**, as it stands: q a fixed prime (2^64 − 59 modelled); ⟨x, y⟩ = xᵀy for
  column vectors (`\innerprod` macro in book/macros.txt, −0.8mu kern); matrices r × c take a
  column vector in F_q^c to F_q^r; a circuit with m constraints, the public inputs padded with
  zeros to v ∈ F_q^m, a witness w ∈ {0,1}^N; per constraint index j, sparse A_j, B_j ∈
  F_q^{t_j × N} and a row vector c_j ∈ F_q^{1×N}; the equality in F_q ⟨A_j w, B_j w⟩ + c_j w = v_j;
  a prose gloss; the constant term wlog through an input fixed to 1 and a bit constrained to it;
  booleanity enforced for the whole witness at once.
- **Relations**: to R1CS (a generalization with several products a constraint; boolean constraints
  implicit); to CCS [STW23] (keep/2023-552.pdf: Σ c_i ∘_{j∈S_i} M_j z = 0 over z = (w, 1, x), read
  row by row at degree two; varying t_j = zero-row padding; z against bits and the right-hand side;
  degree two here); to Universal Constraint Systems [AGK+26] (Zinc+'s, over polynomial rings;
  over the integers Zinc's [GWHD25], CCS on bounded integers with lifted moduli, keep/2025-316.pdf;
  proved by projection to a random prime field, which is what makes them universal; BitZ [BGK+26]
  proves integer polynomial constraints the same way; Albert Garreta is an author of all three;
  Kishu keeps the shape and the bits but evaluates in F_q, its fingerprint route being Zinc's
  method and its limb route a range argument); to Ragu (Bootle et al.'s constraint system
  [BCC+16] over Pallas with a fourth wire; bits, F_q, free constraint shape; instance values in
  both). The closing "Differences from Ragu" refers back for the arithmetization's own.
- **Writing circuits**: what the writer pays (per bit, per product, a little per nonzero
  coefficient; degree two by the model's choice); words of ℓ < 64 canonical bits, bit vectors and
  F_q elements (non-canonically) represented directly, range checks free; integer semantics
  whenever both sides lie in a range no larger than q ([0, u] + [0, v] safe for u + v < q), not a
  q/2 bound; a word multiplication one product term; arithmetic in another prime field a relation
  with a committed quotient, expensive but not prohibitively so, since R1CS pays mostly for the
  boolean constraints that Kishu's bits do not need; gadget costs; steps; zero knowledge asks
  nothing of the writer (the binding clause was removed: binding is soundness, not zk); no lookups.
- "Kishu is an arithmetization in BitZ's style", not BitZ's (frontier page lede too); "What
  Kishu is made of" in one-sentence and short paragraphs. Lowercase "boolean" as an adjective;
  "Booleanity" left as the study spells it (a sweep would touch claims; ask before doing it).
- Ragu's published book has the arithmetization chapter at protocol/construction/, not the
  checkout's protocol/local/; the page links the former. Tachyon main d1f5ffb0ca64 (real proofs) and
  Ragu main 7914b3b86037 are pulled; keep/tachyon-statements.md and TACHYON_STEPS predate them.
- The user's bignum observation and its assessment are in the entry above.

NEXT: the Zoodles statements page (unique ρ for Faerie gold; Orchard-style actions; the key chain
qsk → qk → pk with qk as nullifier key; leanSPHINCS key derivation; the preimage spend's two
compressions, already in the model); re-read Tachyon's step circuits at d1f5ffb0ca64 first; then the
online measure, the Tachyon → Zoodles application, and the queue as before. The user: some
redundancy remains on the arithmetization page, left for now; KaTeX kerning elsewhere deferred.

STATE: branch book-reorganization at this entry's commit, pushed through 715f07a10075; the book
builds, 822 links check.

NEXT, first (the user, 2026-11-24): investigate whether one bit per digit is the optimal choice for
Kishu, or whether the commitment cost improves by keeping closer to Akita, whose digits are
balanced base-8 digits of a few bits (the paper's "Committing through small digits",
work/akita.txt). The questions: what the Booleanity check would become for digits of several bits
(a range check per digit, higher degree or a decomposition), how the digit count, the constraint
terms, and the Ajtai rate per digit trade off, and what the hash-heavy circuits lose if XOR stops
being one term over bits.

## 2026-11-25 05:49 UTC: every other XOR, tribits, the shared step; PR #5 merged

PR #5 was merged at 8a18caa5a8fd (merge commit d4ce262c31ae). The branch `circuit-improvements`
carries the next PR, five commits on top of main, with the book built and 823 links checking:

- **Every other XOR word committed** (4a034d12535a). A value needs committing only where it is a
  factor; an XOR output consumed by an adder stays the expressions x + y − 2xy, and of each
  chain of two XORs the second's word is committed and certified against both XORs' inputs at
  two products a bit. BLAKE3 11,216 digits (15,072), 11,120 terms (7,904); BLAKE2s 15,968;
  BLAKE2b in halves 38,272; Keccak-f 92,160 (153,600). The three-addend carries are two bits.
  The Sinsemilla chunk commits the 52 subset products within each half of its ten bits; the
  961 cross products are terms of the two coordinate constraints, with field-constant
  coefficients. Prover work on BLAKE3 −14% plain, −20% zk. The frontier page's lede says which
  commit of the model its figures come from (`<!--model-commit-->`, filled at generation).
- **Tribits for integer-word data** (2231d86e388a). Bits where the circuit needs bits as factors
  (the hashes); tribits, Akita's balanced base-8 digits, for limbs, quotients, carries, claim-field
  values, amounts, hash inputs, with a dibit or a bit for the remainder if needed; the digit bound 4
  for Kishu (the matrix stays rank 1 unmasked, rank 2 masked; tribits reach degree 1,024 at floor
  147 and 2^25). The range check with Akita's paired predicate is b/2 products a digit (b even): one
  a bit (the Booleanity charge), two a dibit, four a tribit; the products beyond one a digit are a
  fourth PIOP count (piop_sum pads; piop_range_word_mults). A Pasta multiplication 374 digits by
  limbs (1,088), 170 by fingerprint (510); an F_q value 22 digits. Recovery 6.1M digits by limbs
  (17M). Poseidon over F_q now commits 54% of BLAKE3's digits per absorbed byte and its merge is
  cheaper per 64 bytes. The device statement's vector is priced at its exact ℓ2 norm with mask
  elements in the widest digits that keep the matrix at the sweep's 1,024 rows: balanced dibits (33
  a value) at floor 147, tribits at 128; 19,700 digits, response 54 kbytes (50 at 128). BitZ keeps
  bits (RANGE_CHECK_BITS, BITZ_CLAIM_MULT_BITS).
- **The dibit identities** (the user's): x ⊕ y = x + y + 2xy mod 4; x² mod 4 = x₀; (x² − x) mod 4
  = 2x₁. In F_q each "mod 4" is a committed quotient digit (the −2xy form keeps it a dibit),
  AND = xy − 2c′ follows, AND is not a Z₄ polynomial (mixed second difference 2), XOR has no
  degree-two form mod 8 (checked by enumeration). A dibit XOR's quotient is pinned only by
  committing the reduced result, so dibits cannot leave every other XOR uncommitted; dibits
  "almost everywhere" with bits around the rotation by 7 is 212 digits a G against 196 for bits.
- **The arithmetization page** (67672ab246b0): the witness is small integers in three alphabets
  fixed per position; Writing circuits says which width a value takes and what the range check
  costs; the per-value comparison with a Pedersen coefficient (85 tribits, 935 word multiplications
  against 5,600) and "Kishu is not specialized to Pasta", from the PR review.
- **Review comments and the QR channel** (2b7629250dd8): the soundness note's obligations (B2 the
  range check, B4 the fingerprint route's random primes, the limb route circuit-level, Lemma B3
  to be redone for tribits); the Tachyon page's opening as suggested; the QR section now takes
  Keystone's firmware rate (200-byte fragments at 5 fps, 1 kbyte/s): 54 s lossless for the
  response, two to three times with losses; 14 s at 800 bytes a fragment, 5.2 s at the
  version-40 ceiling, reliability depending on the screen, the light and the camera; the device
  holds the mask with the response written over it, beside a 2.9-kbyte witness.
- **The shared step** (ffa2a4c7ee47): a Kishu step is the least circuits that hold the merge, the
  step's transcript digits (about 220k at rank 18: twenty BLAKE3 compressions) and one circuit
  for the application (STEP_HEADROOM 1.0), the application's nodes filling the slack too. The
  application's digits are charged exactly (unit_cost); the fold's sum-checks and the mask run
  over the whole step, which now includes the application's digits and the step's transcript
  (before: the merge's circuits alone, an undercount). A per-application slot search was tried
  and reverted: it made the per-step axes inconsistent (a rank-17 row's transaction used a
  34-circuit slot while its bytes and memory were at 12). Keccak zk 0.917 s (1.03), BLAKE3
  leanSPHINCS 0.173 (0.183); recovery zk 0.220 (0.205), Zoodles preimage zk 0.0506 (0.0418).

Findings to weigh (the user asked for such notes): BitZ's rows are priced per committed bit,
so they take the every-other saving without paying the extra products; the merge's transcript
words' own digits are not counted, only their canonicity checks and hashing; Tachyon's
bit-level gates stay bits (its comparisons would be tribits); a fingerprint row at a low rank
has no capacity for an application with multiplications (its transaction is left blank); the
Akita Goldilocks variant with Poseidon beats Kishu's BLAKE3 variant on the device statement
(83.7M against 86.3M word multiplications, plain), as it did before today (109M), the merge
being nearly the whole transaction; the step's transcript hashing is a fixed ~220k digits a
step. The mask width: the measure's optimum is the grid's top at every sampler rate; nine
slices now stop at α ≈ 54 at the recovery's accumulator, ten reach 256; at the page's sampler
α = 48 is within 9.9% of the least, 64 within 7.1%, 128 within 3.1% (Karney's sampler does not
matter, the user). The user asks whether a fixed α is sufficient at all: a per-row width needs
the slices' cost priced (the aggregator's first fold, the response's bytes, the peak memory).

NEXT: the user's decision on α and on a per-row width; then the queue: the online transaction
measure beside the transaction prover; the Zoodles statements page (unique ρ for Faerie gold;
Orchard-style actions; the key chain qsk → qk → pk; leanSPHINCS key derivation); the Tachyon →
Zoodles application; a diff view between model versions on the page (the user: a window on the
old version is hard to keep track of); a lightweight structural check or type system for
constraint programs so that values cannot be left without their intended constraints under
optimizations such as these, with "locally equivalent on all inputs" statements short of full
verification (the user, 2026-11-24); Tachyon's comparisons as tribits; the merge's transcript
words' digits.

STATE: branch circuit-improvements at this entry's commit, five commits past main d4ce262c31ae,
unpushed; the book builds, 823 links check.

Addendum (the user's question): the two optimizations' gains alone and together, under the
current accounting, against a variant of the model with neither (bits, every XOR word
committed, Keccak at 100 lanes a round, the Sinsemilla chunk's 1,013 products committed), on
Kishu's best transaction for each application:

| application | zk | neither | every other XOR | tribits | both | both, no arithmetic hashes |
|---|---|---|---|---|---|---|
| recovery | no | 0.215 s | 0.211 s (−1.7%) | 0.133 s (−38.1%) | 0.132 s (−38.6%) | 0.136 s (−36.6%) |
| recovery | yes | 0.386 s | 0.378 s (−2.1%) | 0.222 s (−42.6%) | 0.220 s (−43.0%) | 0.231 s (−40.2%) |
| Zoodles preimage | no | 0.0434 s | 0.0373 s (−14.1%) | 0.0274 s (−36.8%) | 0.0272 s (−37.2%) | 0.0334 s (−23.1%) |
| Zoodles preimage | yes | 0.100 s | 0.0809 s (−19.4%) | 0.0509 s (−49.2%) | 0.0506 s (−49.5%) | 0.0666 s (−33.6%) |
| leanSPHINCS BLAKE3 | yes | 0.264 s | 0.212 s (−19.7%) | 0.209 s (−20.8%) | 0.173 s (−34.5%) | 0.212 s (−19.8%) |
| leanSPHINCS Keccak | yes | 1.25 s | 0.940 s (−25.0%) | 1.15 s (−7.9%) | 0.917 s (−26.8%) | 0.933 s (−25.5%) |
| Tachyon, 4 tachyactions | yes | 0.301 s | 0.242 s (−19.6%) | 0.144 s (−52.2%) | 0.143 s (−52.3%) | 0.190 s (−36.9%) |
| device statement | yes | 0.0474 s | 0.0407 s (−14.2%) | 0.0266 s (−43.9%) | 0.0266 s (−43.9%) | 0.0364 s (−23.3%) |

The gains are not additive on the small applications because tribits change which variant
wins: with tribits the Poseidon-over-F_q merge (276 × 22 digits a permutation) is far cheaper
than the BLAKE3 one, so Kishu's best row hashes its merge with Poseidon, and the XOR trick's
saving on the merge's transcript hashing no longer applies to the chosen row; what remains of it
is the application's own hashing, a few percent of a merge-dominated transaction. Where the
application's hashing dominates (the leanSPHINCS verifiers) the two multiply. The last column
keeps the page's default policy, BLAKE3 alone: there the XOR trick's merge saving stays in the
chosen row, and the gap to the column before it is what Poseidon over F_q buys the merge.

## 2026-11-25 08:27 UTC: PR #6 merged, PR #7 hard-wraps the prose; what is parked

PR #6 (circuit-improvements, seven commits) was merged as 22eb745d63ce. PR #7 (`hard-wrap`, draft,
06a020005b84) hard-wraps every note and chapter and the frontier template at 100 columns, with
`scripts/wrap-prose.py` (`--write` refills, `--check` fails the build on a prose line it would
have shortened; build-book.sh runs the check first). The filler keeps figure and claim markers,
noteref spans, inline math, inline code and HTML tags whole, and glues comments and tags to the
word before them so that none starts a line. Every rendered page was identical to the build
before, ignoring whitespace (a scratch comparison stripped all whitespace and the search index's
hash); a first version lost the bullets of lists that were already within the width, and a noteref
span wrapped across lines escaped the model's link conversion, both fixed before the commit.

Parked, to take up after #7 merges (rebased onto the wrapped text):

- The accumulation prover paragraph of the frontier page (local branch `accumulation-paragraph`,
  one WIP commit): the measure includes the merge's constraint PIOP; Kishu's range check is the
  Booleanity sum-check on bits and three products more a tribit in the merge's PIOP; the stage
  values are digits; and the measure is within a tenth of flat from rank 15 to 19, rising with the
  application's circuit from there, with the accumulator doubling each rank from the rank where
  one circuit holds the merge (claim kishu_accumulation_flat_then_doubles; the zk BLAKE3 limb
  rows: 99.8M word multiplications at rank 15, 105M at 19, 129M at 20, 152M at 21, 245M at 22).
- The zk note's comparison of the masking fold with "an ordinary user proof of two to four dozen
  rank-13 steps over Pasta, 36.4 to 72.8 s" (figures zk_note_proof24_s/48_s from pasta_sis at rank
  13) is stale as a description of a transaction: restate it against the page's Tachyon
  transactions (two to sixteen tachyactions) and their Pedersen rows.
- The mask width α: the measure's least is at the grid's top at every sampler rate; at the page's
  sampler α = 48 is within 9.9% of it, 64 within 7.1%, 128 within 3.1%, 256 within 1.3%; nine
  slices a coordinate stop at about 54 at the recovery's accumulator and ten reach 256. The user:
  Karney's sampler does not matter, the nine-slice limit was for the old parameters, and whether
  a fixed α is sufficient at all is to be revisited: a per-row width needs the slices' cost priced
  (the aggregator's first fold over the slices, the response's bytes, the peak memory).
- The queue as before: the online transaction measure beside the transaction prover; the Zoodles
  statements page; a diff view between model versions on the page; a structural check or type
  system for constraint programs; Tachyon's comparisons as tribits; the merge's transcript
  words' digits; BitZ's per-bit pricing, which takes the every-other saving without paying the
  extra products.

STATE: `hard-wrap` pushed and open as PR #7; this notes entry is on the local branch
`notes-2026-11-25` from it, unpushed; `accumulation-paragraph` local, one WIP commit on main.

Addendum (11:52 UTC): PR #7 was merged as f6be1c25e5d6 with a second commit (31fa3be614cc) that pins
the frontier page's three cdnjs scripts (Plotly, KaTeX, and its auto-render) with the SHA-512
integrity hashes cdnjs publishes and `crossorigin="anonymous"`, after a code-scanning warning. The
accumulation prover paragraph is no longer parked: it is rebased onto the wrapped text, its claim
holds and carries its hash, and the book builds with 823 links checking. It sits with this notes
entry on the local branch `accumulation-paragraph`, two commits on the merged `hard-wrap` tip,
unpushed and without a PR. The other parked items stand.

## 2026-11-26 09:02 UTC: migrations, whole counts, BitZ on one true thread, BEEP rows, the frontier to a tolerance

PR #7 merged as f6be1c25e5d6. PR #8 (branch `accumulation-paragraph`, draft) carries the
accumulation prover paragraph and, since, five more commits, with the book built and 831 links
checking:

- **Whole counts** (dc169d1f075f). `ceil_div` rounds up the compressions of a merge's whole
  transcript, the range-checked words, Ligerito's queries, and a Kishu step's capacity on the
  fingerprint route (a float capacity had made a packed tree's step count `1.0`). A share of a
  larger transcript stays a quotient. With whole compressions the cost of one more circuit is lumpy,
  so `circuit_slope` takes it over a block's worth of circuits between two powers of two and asserts
  it positive; the fixed-point guards and the two per-claim figures use it. An audit of every
  division in the model found no other count that should be whole.
- **Migrations** (dd0cf7b3f064). What a post-quantum system proves for the older pools is a
  migration: 1 or 4 recovery spends from Tachyon or from Ironwood and one Zoodles output, in
  Zoodles' tree (`tachyon_zoodles{1,4}`, `ironwood_zoodles{1,4}`). The user: the page's Tachyon
  transactions are there to compare with Ragu and are not what Kishu would prove. With Kishu and
  zero knowledge, one core: 0.113 and 0.226 s for Tachyon, 0.221 and 0.513 s for Ironwood. The zk
  note's comparison with "two to four dozen rank-13 steps" is replaced by these. Assumptions for the
  user to rule on: Poseidon over Pallas off Pasta at four Pallas multiplications an S-box (three for
  the fifth power, one to reduce the linear layer's output); four permutations a Tachyon recovery
  spend; one epoch's nullifier derived and excluded, the other epochs' needing a lineage that is not
  priced.
- **BitZ on one true thread** (5033944). The benchmark's `--threads 1` sizes only its main pool;
  the library's Merkle trees (from 8 Mbytes), encoder (from 64 Mbytes), combine step and lincheck
  fold hop onto a second pool of every core unless `RAYON_NUM_THREADS` is set. Every earlier
  "one-thread" time had multi-core Merkle hashing in it, and probably the paper's Table 10 too. The
  rows also took the opening alone, at the paper's machine's speed. They are now priced from this
  machine's measurements, commitment and opening, 2^22 to 2^29 bits (`BITZ_MEASURED`, by
  `scripts/bitz-st-sweep.sh`); a row outside the measured sizes is not priced (the user: no
  extrapolation). BitZ's transaction figures about double (recovery 0.309 s, was 0.167).
- **BEEP rows** (6ff01c3850bc). The session with Ulrich Haböck, str4d, and Joseph Johnston asked why
  BitZ's proofs are so large. The rows were in the unique-decoding regime, the only profile the
  proof of concept certifies at 128 bits, where a query is worth under a bit and rates below 1/8
  make the proof larger. Under the Johnson bound squaring the rate halves a level's queries
  (Ulrich's rule, which the measurements follow exactly), but in a 128-bit field that profile
  stops at 118.7 bits (level-0 binding), 86 to 97 (folding), and 95 to 100 (the outer round's
  out-of-domain bound, which the code ground for 28 to 33 bits). BEEP (ePrint 2026/2930, Bloemen
  and Garreta) meets them: m samples before each fold, a folding error of (δn+1)/|F|, or 2/|F|
  with affine challenges (127 bits; the user: fine in practice, 120 and below would need
  grinding). Rows derived from it: the Johnson profile measured at a 128-bit target under a
  diagnostic switch (`scripts/patches/bitz/`), rates 1/2 to 1/64, plus five samples at each of
  thirteen folds. At the 128-bit floor alone (the user: the 147-bit floor is a hedge against
  lattice attacks), and ranked with the strongest assumption (the user: level 2). Smallest row
  with ARC: 190 kbytes at rate 1/64, against 423 under unique decoding.
- **The frontier to a tolerance** (7bc9bd889574). Epsilon-dominance (Laumanns, Thiele, Deb, and
  Zitzler, 2002), 2% by default with exact and 5% selectable (the user's choices). A grid of cells
  was tried first and dropped: two configurations within the tolerance of each other both stayed
  when a cell boundary fell between them, and the choice of a cell's representative needed a
  metric that correlated measures could sway. The user's construction has neither problem: take
  the configurations in increasing order of the product of their measures, and keep one unless a
  kept one is no more than the tolerance worse on every measure and no worse on the requirements.
  Exact ties stay across families and collapse within one. The default table goes from 62 rows to
  31.

Generosities found and fixed, as the user asked to be told: BitZ's commit left out; BitZ's times
from a faster machine; multi-core hashing in one-thread times. Still open from before: BitZ's
per-bit pricing takes the every-other-XOR saving without paying the extra products.

Tooling gap: `scripts/wrap-prose.py` refills only single-line `<p>` and `<li>` elements of the
template, so a paragraph that a fill lengthens stays long and unflagged (the user: occasional long
lines are no worry; a scratch script rejoins them meanwhile).

NEXT, in the user's order: BEEP for the other hash-based families (Flock through Ulrich's optimizer,
whose error terms take the regime; WHIR and Plonky3 as derived adjustments to measured rows), at the
128-bit floor and assumption level 2 as for BitZ; immediately after that, BitZ's PIOP pricing, which
the user calls important: its rows are charged per committed bit, so they took the every-other-XOR
saving without paying for the product terms it adds; then the frontier page, which the user finds
far too long: it should keep what is needed to understand the plot, the table, and how things are
measured, and say plainly that the table follows the controls beside the plot. Then the older queue:
the mask width α, the online transaction measure, the Zoodles statements page, a model-diff view, a
structural check for constraint programs, Tachyon's comparisons as tribits, the merge's transcript
words' digits.

Addendum: the binary-field family under BEEP (c9be6be8c2e9). Its rows were already at the Johnson
bound, so BEEP buys the field: FRI-Binius's own 128-bit one at the 128-bit floor, through a fourth
extension of the optimizer (`beep_samples`), with a list of 2^8 and five samples a fold. Against
the 192-bit design at that floor: 7 to 8 percent fewer bytes, 11 to 25 percent less merge prover.
The user: the smaller field is a nice simplification.

WHIR next, then Plonky3 by its factors over WHIR. WHIR's rows are at the proven Johnson bound
over a 256-bit field or Goldilocks's cubic extension, so again the gain is the field: the
quadratic extension at the 128-bit floor. The reference implementation at 128 bits over
Goldilocks2 grinds without end, as BitZ's Johnson profile did: its proof of work is the
security level less the least of its error terms, and its proximity-gap term is far below 128 in
a 128-bit field (`src/protocols/whir/config.rs`). The diagnostic patch to write: take that term
as BEEP's affine fold, the field's bits less one, in the three places it is computed; the
sum-check and combination terms, the field less the list's and the count's logarithms, stay and
cost about ten to sixteen bits of grinding. Then a sweep over Goldilocks2 at rates 1/2 to 1/64
and 2^17 to 2^20, as `estimates/whir-sweep-grind.tsv` has for the other fields, plus BEEP's
samples added in the model.

Why no row goes beyond the Johnson bound, though BEEP needs only list decodability (the user's
question): beyond that bound list decodability is a property of the particular code and field. Over
binary fields there are counterexamples (ePrint 2026/2424). For Reed–Solomon codes in large
characteristic, on any evaluation domain, Dao, Kominers, and Thaler (ePrint 2026/2056,
keep/2026-2056.pdf) prove list-decoding and correlated-agreement bounds up to capacity, formally
verified in ArkLib; from the abstract, the first step past Johnson has a list of O(n/η²) and an
error of O(n²/(qη⁴)), and the reported savings in deployed systems are 4.6 to 11 percent. The page
says this briefly. To expand, possibly as its own section, when the paper is read in detail: a row
for the prime-field WHIR variants with a larger proximity parameter. Also found in the sweep of
regime statements, for the user's ruling: the zero-knowledge overhead of the WHIR-type rows was
measured under the capacity bound (Plonky3's HVZK-WHIR benchmark), so its mask spot checks are
probably about half what the Johnson bound needs.

To do after BitZ's product terms (the user, 2026-11-26): a security floor chosen independently for
the lattice-based and the hash-based families; Pedersen-IPA's fixed, at about 126 bits strictly
speaking, and documented as such; possibly finer control of the cost model for lattice attacks.

Queued by the user on 2026-11-26, beyond the items above:

- **A "paranoid" cost model for lattices**, selectable. The user: there has been much speculation
  recently about AI making huge advances in attacks against structured public-key cryptography
  problems, and all bases should be covered. The trust section already quotes a paranoid model's
  bits beside the classical and quantum ones (`CORE_SVP_EXPONENTS`); the request is to offer it as
  a cost model that the rows are sized under. It belongs with the independent security floors
  for the lattice-based and hash-based families.
- **Circuit optimization for the schemes other than Kishu**, thorough enough that the comparison
  is fair to them, and a page, perhaps "Optimizations for other schemes", saying which
  optimizations each is assumed to have. Kishu's own are on the Kishu's Arithmetization page.
- **The hash-based families section in BLAKE3 figures**, matching the default, with the Hashes
  section saying what allowing Poseidon changes. It is the other way round now.

BitZ's accounting, applied in the commit after this entry's. The earlier note that BitZ "takes the
every-other-XOR saving without paying the extra products" had the direction wrong. In BitZ's own
arithmetization bit logic is linear: XOR over GF(2) costs nothing and is not committed, and AND is
the integer identity 2z = x + y − (x XOR y) with one committed bit (the paper's Lemma 2.5). The
paper's hybrid SNARK proves hashing over the binary field and arithmetic over the integers, and its
Table 14 measures it end to end at 1.2 to 1.5 times the PCS prover alone (mean 1.36), where the
model charges 2.6 times on the application's bits and nothing on the merge's. So BitZ is overcharged
on two counts: its hashes at Kishu's digit counts (BLAKE3 11,216 where a Boolean circuit has 7,168
AND gates; Keccak-f 92,160 against 38,400), and its PIOP share. The change: BitZ's bit logic is
counted in AND gates, as the Boolean families' is; a Pasta multiplication stays 510 bits; and a PIOP
share of 0.36 is charged on every committed bit, the merge's included, which had paid none. The net
effect is small and upward, since a BitZ transaction is mostly merge: the recovery circuit 0.317 s
(0.309), four tachyactions 0.705 s (0.571), the rank-13 merge prover 6.3e8 (4.6e8). Several figures
labelled as Kishu's digits had been reading BitZ's counts, which stopped being Kishu's when tribits
came in; they now read Kishu's own (a Zoodles preimage transaction 249,000 digits, not 259,000).
Considered and set aside: leaving a round of Keccak's chi uncommitted in BitZ. Committing the 320
column parities of a round's AND bits bounds the next round's constraints at 100 parity terms each
(4 when the round is committed, 4,624 and 270,400 with two and three hidden ANDs an input), but the
integer witness, which BitZ's grand-product GKR runs over, grows 13 to 38 times for 20 to 40 percent
fewer committed bits. Nothing of it transfers to Kishu, whose constraints are over F_q, where a
parity is not free.

STATE: branch accumulation-paragraph at this entry's commit, six commits past the pushed tip
deea75257a46, unpushed; PR #8's description predates them.

## 2026-11-26 13:14 UTC: state at the end of the session

PR #8 (branch `accumulation-paragraph`, draft) now carries everything since PR #7: the
accumulation prover paragraph, whole counts, the migrations, BitZ re-measured, the rows derived
from BEEP for BitZ, the binary-field family, and WHIR with the limb hybrid and Plonky3, the
frontier's tolerance, the regime statements, Kishu's digit figures from Kishu's own counts, and
BitZ's corrected accounting. The user asked for all of it in the one PR.

STATE: the branch was pushed, then rebased onto main at the merge of PR #7 after a fetch, and the
notes' cited hashes corrected again; so the local branch is ahead of the pushed one by a rewrite
and needs a force-push with lease. The book builds at the tip and 851 links check. NOT YET DONE,
asked by the user: check that each of the branch's commits builds on its own (export each with
`git archive` and run `scripts/build-book.sh` in it). Then update PR #8's description, which
still describes the first two commits only.

Things learnt this session that the next should not relearn:

- Read formulas from the rendered page of a PDF, not from extracted text: "2^8" came out as "28"
  and "2^9 rows" as "29 rows". Two of the copies under `work/` named as PDFs are saved
  browser-challenge pages; the real ones are under `keep/`.
- A benchmark's "one thread" needs checking in its source. BitZ's library hops onto a second
  thread pool from 8 Mbytes of data.
- The notes cite commits by hash, and every rewrite of the branch stales them. Correct them once,
  just before a push, with `work/fix-note-hashes.py`, in the order of the notes commits, each
  citing only commits before it.
- "Priced" is ambiguous where a bound or a regime is meant: name the quantity (query counts, a
  proximity parameter).
- `scripts/wrap-prose.py` does not refill a multi-line `<p>` of the template;
  `work/rejoin-long-p.py` rejoins the ones a fill has lengthened. The user is not worried by an
  occasional long line.

QUEUE, in the user's order:

1. Independent security floors for the lattice-based and the hash-based families, with
   Pedersen-IPA fixed at about 126 bits and documented, and a selectable "paranoid" cost model for
   lattices.
2. Circuit optimization for the schemes other than Kishu, thorough enough to be fair to them, and
   a page on the optimizations each is assumed to have.
3. The frontier page's prose: far shorter, keeping what explains the plot, the table, and the
   measures; saying plainly that the table follows the controls and lists only frontier rows; the
   hash-based families section in BLAKE3 figures, with the Hashes section on what Poseidon
   changes.
4. Dao, Kominers, and Thaler's bounds beyond the Johnson bound, read in detail, for the
   prime-field WHIR rows; possibly its own section.
5. For the user's ruling: the zero-knowledge overhead of the WHIR-type rows was measured under the
   capacity bound; the three assumptions in the Tachyon recovery spend.
6. The older queue: the mask width α, the online transaction measure, the Zoodles statements
   page, a model-diff view, a structural check for constraint programs, Tachyon's comparisons as
   tribits, the merge's transcript words' digits.

## 2026-11-26 15:36 UTC: BLAKE AND counts from Flock's circuit, guards for the binary-field and BitZ sections

Each of the branch's commits was exported and built on its own: all pass. The optimizer's BEEP
condition is written `field_bits < lambda_bits`, with a comment on the one-bit allowance: the
affine fold's error 2/|F| gives a field of λ bits λ − 1 bits, which the user accepts at 128.

**The BLAKE AND counts were low, and Flock's block was half its size** (4911d9caf9a9). The user
asked whether BitZ's claim line was right. It was, except that it borrowed Kishu's entry in
`CLAIM_BYTES`, but the count it multiplies by was not. The model took four additions a G function. G
has four addition statements, two of them of three words, so six additions of two words. Flock's own
BLAKE3 circuit (`r1cs_hashes/blake3.rs` in its prover crate, vendored by the BitZ proof of concept)
says so: 7 × 8 × 6 additions of 31 carries, 10,416 AND gates, in a block of 2^14 bits of which
15,409 are used (the carries, the b and d words of each G committed to keep the matrices sparse, the
inputs and outputs). The 2^13 of 2026-11-21 was an inference: the paper gives the block for Keccak
and not for BLAKE3, and the "(2^13)" in its Table 3 is the batch size of the best throughput.
Effects: the binary-field family's and BitZ's merges are twice the bits; at rank 13 and rate 1/8
their proofs are 12 and 10 percent larger and their merge provers 79 and 75 percent dearer; a BitZ
recovery transaction 59 percent. BitZ's recursion row at the default floor now has a merge beyond
the measured 2^29 bits and so no row (the user: not deployable anyway; compare at 128 bits, which
the page now does). Kishu's digit counts already had the three-word additions (`blake2or3_bits`),
except BLAKE2s, by one percent.

Optimizations considered for the count, none applied: a carry-save first stage for the three-word
additions saves one AND a word (about one percent); a Merkle node's constant chaining value saves
about one percent in the first round; dropping the committed b and d words leaves 11,825 bits,
still a block of 2^14, at denser matrices; five compressions in a block of 2^16 would then be 0.8
of a block each, unmeasured. FOR THE USER'S RULING: an application's BLAKE3 compression in a
Boolean circuit is counted at its 10,416 AND gates, 0.64 of the block that Flock's measured rate
is per bit of; Flock's own layout would be 15,409.

**Guards** (the same commit; the user: check for unguarded statements about the binary-field
family and BitZ). Three guarded statements failed and are reworded with figures. The numbers the
two sections stated bare are now figures or claims. Left bare, because the model does not hold
the data: the unique-decoding proof-size minimum at rate 1/8 and the 1.6 times of a multi-core
commitment (both from diagnostic runs), the Johnson profile's three bounds (118.7, 86 to 97, 95
to 100 bits), and the optimizer's check against the reference WHIR implementation. NOT YET SWEPT:
the two families' zero-knowledge subsections, the ARC-against-recursion subsection apart from
BitZ's paragraph, the transaction sections, and the notes outside the frontier page.

**The model-diff view, as the user specified it** (for later): any two commit ids can be given,
and the plot is drawn with an arrow joining the two positions of each point that is plotted for
both commits. A toggle selects "before" or "after", and the points of the one not selected are
dimmed.

STATE: branch accumulation-paragraph, rewritten since the last push (the optimizer comment folded
into the binary-field BEEP commit) and three commits longer; it needs a force-push with lease.
PR #8's description does not mention the corrected counts.

## 2026-11-26 16:55 UTC: BLAKE2 and BLAKE3 told apart, data outputs, the transcript as a keyed chain

Four commits after the previous entry's, at the user's prompting on names (the original BLAKE's G
function differs, so shared names say `BLAKE2OR3_`):

- **BLAKE2's eight chaining words.** BLAKE3's finalisation XORs two state words, an expression in
  a degree-two constraint, so a chained compression commits four output words. BLAKE2's XORs the
  old chaining word in too, a chain of two XORs, so all eight are committed, at two terms a bit.
  The model had used BLAKE3's four for both: BLAKE2b's digits in Kishu +0.7%, BLAKE2s's +0.8%.
- **A BLAKE3 output that is data commits all eight words**: a Merkle node's and a hash call's are
  message words of the next compression, addends in seven rounds, and a transcript's last is a
  challenge. `BLAKE3_BITS` (11,344) is that count and `BLAKE3_CHAINED_BITS` (11,216) the chained
  one; the constraints are the same. Digit counts of compressions and of applications under a
  million digits are given exactly (the user: do not round digit counts).
- **BLAKE3 as specified, and the transcript as a keyed chain.** BLAKE3 has chunks of 1,024 bytes
  and a binary tree of parents, one a chunk: 6.25% more compressions than the blocks, and more
  through the fixed point, since a dearer merge needs more circuits (Akita's rank-14 circuits went
  from 1,740 to 4,948 with the parents counted). The user's design removes it: a Merkle–Damgård
  chain at the application level, each link a keyed BLAKE3 call on one block with the previous
  output as its key, so one compression a block. An intermediate design, chunk-sized segments
  each opened by the previous hash, kept 3.2%. Hashes of data (the Zoodles transaction digest, a
  bucket's entries) are one BLAKE3 call with its parents. Not modelled, for the design: nothing
  marks the chain's last call, so a transcript's format or a final marker must tell a
  block-aligned prefix apart; and the key is public, which should be checked against BLAKE3's
  security analysis.

Left as approximations: a Zoodles node's several compressions are all counted as data outputs
(128 digits too many for each chained one); a Merkle parent's constant chaining value would save
about four carry bits a node.

STATE: branch accumulation-paragraph, five commits past the pushed e9b19c5dd615 with this entry's,
all local. PR #8's description does not mention them.

## 2026-11-26 18:16 UTC: a 192-bit option, started (branch security-192)

PR #8 merged (main 772d9cf6d209). The user wants a 192-bit security option on the frontier page, to
show that raising security to 192 bits is not cheap for post-quantum proof systems (a public post
had called raising security by 64 bits "relatively cheap"). Most hash-based schemes are expected
to drop out or become impractical, and showing that is the purpose. Where a scheme comes out
"totally impractical", do not model it in detail: say why.

The user's rulings (2026-11-26):

- **The level is NIST Level 3, with all its flaws, to be as generous to the argument as
  possible.** For the lattice rows that is the core-SVP level of the Level 3 lattice standards
  (ML-KEM-768 and ML-DSA-65: block size about 624, 182 classical and 165 quantum core-SVP bits),
  not 192 bits in the page's quantum unit.
- **192-bit security is not 2^-192 soundness.** Match the curve of success probability against
  cost of brute force on AES-192: work T succeeds with probability T/2^192. For a Fiat–Shamir
  proof that is a query-phase error of 2^-(192 - g) with g bits of grinding. For a Merkle tree's
  binding it is a 384-bit digest, since a collision search of work T succeeds with T^2/2^n.
- **The hash at this level is SHA3-384.** BLAKE3 cannot give 192 bits: a 384-bit output from its
  XOF still has 256-bit bottlenecks inside.
- **The lattice rows are derived first**, scaled from the 147-bit plan and labelled as derived; a
  re-plan with Akita's planner may replace them later. Akita's rank-one compression maps certify
  at 147.3 bits, so this level needs two maps or rank-two maps.
- **A Zoodles transaction authorized by SLH-DSA at the 192-bit level**, as a transaction type,
  marked as for illustration only: the signature's cost compounds with the proof system's.

First observations, before any modelling: a Merkle node under SHA3-384 is one Keccak
permutation, 38,400 AND gates against BLAKE3's 10,416, and 92,160 of Kishu's digits against
11,344; Flock's Keccak block is 2^16 bits against 2^14; openings grow by 192/128; digests are 48
bytes. BitZ's proof of concept is fixed to a 128-bit field and cannot reach the level.
Pedersen-IPA over Pasta has about 126 bits. Kishu's sum-checks run in a 128-bit extension, which
is short of the level too.

Further rulings on the level, the same day:

- **Its label** on the page: "165 quantum bits (ADPS16 core-SVP) / 192 classical bits,
  illustrative". The level's key in the model is 165.
- **The hash-based rows take 165 bits as their soundness level**, as they take 147 at that
  floor, so that they compare with the lattice rows. Their Merkle trees hash with SHA3-384.
- **The transcript's hash at the level is a choice on the page, BLAKE3 or SHA3-384** (the user,
  after first ruling for BLAKE3 alone and reversing it once). No attack on a 256-bit transcript
  hash is known at the level: trying many first messages against one challenge costs as much
  work as trying many challenges. But the security proofs for Fiat–Shamir over a chained or
  sponge hash lose a term of about T^2/2^c for work T and a state of c bits, which at 256 bits
  exceeds the level's T/2^192 beyond 2^64 work. So the level is provable with SHA3-384 and not
  with BLAKE3. The user: whether quantum attacks on hashes bear on it is a controversy not to be
  resolved here. The options are named by their hashes, in the model and on the page.
- **An extrapolation first, then a re-plan overnight** with Akita's planner; the re-plan is not
  urgent.

Done so far on branch security-192: the level's constants; Akita's five variants' rows derived
(the accumulation-width table by `scripts/derive-linf-widths.py`, whose rule predicts the
estimator's 147- and 150-bit widths from lower floors to a median error under 0.1 in log2 of the
width; the opening's bytes, slope, and rank growth on the line through 128 and 147; images at
twice the bytes for two compression maps; claims in a challenge field of 192 bits or more); the
option in the page's floor control. At rank 16 with zero knowledge, Akita over Goldilocks takes
108 circuits against 57 at 147 bits and 2.0 times the accumulation prover. With SHA3-384
transcripts its merge converges only at rank 17, in 344 to 1,208 circuits.

TO DO for the level: Kishu's rows (its claims in a cubic extension, its mask and padding at the
level); the binary-field family with SHA3-384 trees (Flock's Keccak block is 2^16 bits) in its
256-bit design; WHIR over Pasta with SHA3-384 trees, and why the Goldilocks variants and BitZ drop
out; the Zoodles transaction authorized by SLH-DSA at the 192-bit level, for illustration; the
page's section on the level, with its gaps; the re-plan's pipeline at the level's block size.

Progress on the level, later the same day. The transcript's hash became a choice on the page,
"Transcript hash at floor 165", BLAKE3 or SHA3-384, as two hash policies (`level3_blake3`,
`level3_sha3`) looked up by name in `TRANSCRIPT_HASH`; the option groups were rearranged into two
stacked columns. Kishu's rows are in, its claims in the cubic extension. The user was pleasantly
surprised that Kishu stays feasible and asked whether a mistake hid a cost; the three shortcuts
found were then modelled:

- **Sum-checks at the level's claim field**: scaled by the field products of a multiplication
  (three for one where the 128-bit field's claims move to its quadratic extension, six for three
  for the 64-bit profiles'). This is the large one.
- **The opening's challenge-field elements** at the level's width: 687 of them in the
  non-terminal levels, solved from the planner's three re-pricings of the shipped schedule.
- **The fold challenge's weight**: 25 for 2^165 challenges in degree 512, where the catalog's 20
  gives 2^138; 0.64 bits on the certified bound, so little changes.

Where Kishu stands at rank 17 with zero knowledge, against its 147-bit row (1.3 million digits in
13 circuits): with BLAKE3 transcripts 1.9 million digits in 18 circuits, the accumulation prover
+156% and the proof +16%; with SHA3-384 transcripts 10 million digits in 92 circuits and 17 times
the accumulation prover. Akita over Goldilocks at rank 16: 108 circuits against 57, 3.2 times the
accumulation prover, +18% bytes; with SHA3-384 transcripts its merge converges at rank 17 alone.
The hash-based families have no row: WHIR over Pasta would need 38,525 circuits at rank 16 against
5,011, and the binary-field family's merge would be 323 million bits against 68 million.

What the level's rows still leave out, each of which would make them dearer: the opening's own
compressed images at twice their bytes (not separable in the re-pricing); the decider's work at
the larger claim field; and the application's own constraint PIOP at the cubic extension's rate.
Two further points make the level cheaper than a strict 192 bits: it is 165 bits in the page's
unit; and a Keccak permutation's prime-field gate count is not derived, but taken as Kishu's
92,160 digits.

TO DO: the Zoodles transaction authorized by SLH-DSA at the 192-bit level, for illustration; the
re-plan's pipeline at block size 623 (overnight, not urgent); a look at the page in a browser at
the level, which only the user has done so far, for the controls.

Later still, 2026-11-26. The Zoodles transaction authorized by SLH-DSA-SHAKE-192s is in, for
illustration only, with a page under Spend Authorization, "SLH-DSA at NIST Level 3": 3,070
expected Keccak permutations and a signature of 16,224 bytes, against 9,006 and 35,664 for 192f,
whose 22 hypertree layers each cost the verifier a WOTS+ public key (the user asked for that
comparison as the reason for 192s). The transaction is 566 million of Kishu's digits, 16.5 s on
one core at the default floor with zero knowledge. It is excepted by name from the two statements
about every transaction-sized application.

QUEUED by the user, for later: **the Kishu page overstates the projection Booleanity check.** The
variants with zero knowledge do not use it, so it is not the main thing that makes Kishu
efficient; Kishu with zero knowledge still beats everything else handily. The user's impression is
that the key thing is using Akita's F_q for the constraints. The page should say so.

TO DO on this branch: the re-plan's pipeline at block size 623, for overnight.

## 2026-11-27: the level's compression chain, with the user

Worked through interactively. Akita's compression is a fixed chain of two rank-one maps: for the
128-bit modulus, 8 KiB to 2,048 bits at ring dimension 16, then to 1,024 bits at dimension 8. The
paper's Appendix G gives them 147.34 and 153.17 quantum bits, so both fall short of 165, not the
first alone (the user's point). "Rank" is the module rank, the output's ring elements. A map's
security depends on its output's bits (rank times ring dimension times modulus bits) and its
input's width, whatever the modulus: the estimator's 147-bit table has identical widths for equal
output bits, and its single-instance example (`sis_estimator_once`, which reproduces both of the
paper's figures) gives 171.72 bits for a 2,304-bit output at any of the three moduli.

What the level needs: a first output of 2,304 bits for the 65,536-bit input, and a last output
whose input is narrow enough. Splitting a map into two half-width rank-one maps does not help,
since each half keeps its output size. A power-of-two rank-one ladder cannot do it either, at any
number of stages: some intermediate output must be between sizes, so some map has rank above one
over a smaller ring (or a ring of another shape, or another modulus). The user's conclusions: the
finer-output cost is paid by every option; chains whose outputs are whole coefficients only
(128-bit, or 64-bit for the 64-bit profile); and the nested chain

    65,536 -> 2,304 -> 1,152 -> 1,024 -> 960 bits   (171.72, 170.66, 173.58, 165.36 bits)

whose first two maps give 144 bytes, first three the shipped 128 bytes, and all four 120 bytes
(whole coefficients at 64 bits only). One map alone would leave 288 bytes, which costs at every
merge, where the image is hashed and folded; a further map costs once, in the opening. Per merge
at the level, from the model's functions with the image's size overridden: two maps against three
is +0.7% of Kishu's accumulation prover at rank 17 (+1.0% with SHA3-384 transcripts) and +2.2% of
Akita over Goldilocks's at rank 16; three against four is 0.02% for Kishu and 1.1% for Goldilocks,
and the fourth map only just reaches the level. The model takes three maps, so the level's image
is 128 bytes as at the other floors, where it had been taken at twice that. The third map's
witness in the opening is not counted. `scripts/compression-chain.sh` prints the figures.

Found on the way, NOT FIXED: the transaction measure is not monotone in the merge's size. A step
takes the fewest circuits that hold its merge, and what is left is the application's room, so a
merge that tips into one more circuit leaves far more room and fewer steps: the leanSPHINCS
transaction at the level was 0.499 s with a 256-byte image and 0.584 s with a 144-byte one. A
prover could take the extra circuit by choice; the model does not consider it.

Later on 2026-11-27, on the transaction measure. The user, of "a step takes the fewest circuits
that hold its merge": clearly not optimal. Tried: Kishu rows with one to three spare circuits a
step, each a whole circuit of room for the application, the transaction measure taking the least
over them as it does over the ranks. The recovery transaction with zero knowledge went from 0.221
s to 0.188 s at rank 19 for 21, and about a hundred figures moved. Not committed: the change is
kept as a patch outside the tree. Two things stand in its way.

- One guarded statement fails with it: that the mask width's least is at the top of its grid for
  every application at every sampler rate. With a free sampler two applications' least is at a
  width of about 609 (the leanSPHINCS verifier with Keccak, and 64 paths).
- The user's larger point: the measure's rule, the least work over a family's rows for each
  application separately, may overstate what a deployment gets. A proof-carrying-data scheme is
  instantiated at one rank and one step shape, chosen for a guessed mix of transactions, and the
  mix will change (recovery transactions a higher share at first). Changing the parameters in a
  network upgrade is possible, and may well happen, but is awkward. Spare circuits add one more
  quantity that the rule would tune per application.

TO DECIDE with the user: a measure at one fixed configuration for a mix of transactions, beside
or in place of the per-application least; whether a step's shape could be chosen from a small
menu; and then whether spare circuits come in as a parameter of that fixed configuration.

## 2026-11-27, later: Kishu's step as one witness of a chosen length (work in progress)

With the user, who had always been a little confused by Kishu's "circuits": it was path dependence
from Ragu. A Kishu step's constraints are a sum-check over the whole table, which ends in one
evaluation claim, so the step need not be slices of 2^rank digits with a claim each. Aim, in the
user's words: radical simplification, adding complexity back only where it is really needed, and
no regression in efficiency. Staging stays, as the route to permutation and lookup arguments.

Committed first, on its own: a step's own transcript and the fingerprint route's column sums were
sized for one circuit of 2^rank digits and are sized for the whole step (an undercount, 0.1% to 3%
of Kishu's transaction figures).

The work-in-progress commit after it changes the model and part of the frontier page:

- **A Kishu row is a step length**, (1 + k/8) × 2^r digits, where the application's room is at
  least a sixteenth of the step. It has one claim. In the shared functions that is one circuit of
  2^(log2 length) digits, so a row's `rank` is the logarithm of its length, not a whole number;
  `rank_text` writes it as "1.5 × 2^21". The rank filter is to ignore Kishu's rows. No upper limit
  on the application's share: one at 15/16 had excluded the best rows for large transactions.
- **A bare leaf has its own length** (`KISHU_LEAF_DIGITS`, 2^15). That was the one place the
  slicing helped: the hardware wallet's mask covered one small circuit, not the step.
- **A transaction's first step holds no merge** (the user: the leaf optimization), so a
  transaction that fits one step has no merge at all, and a longer one has one fewer than its
  steps. `pack_nodes` gives the leaf the merge's digits as extra room.
- **A merge's sum-checks run over the digits in use** (the user: the prover can skip its zeros).
  The mask still covers the whole step, since it has to hide which application was used; the
  user's point. Its sampling and commitments are offline, 15 ns a digit, the same for every
  application at a length; its online part, the handoff's merge, is 2 ms at any length.
- The page's script mirrors the measure (`packNodes`, `txPacking`, `txWork`).

Effect on Kishu's least transaction time against the corrected baseline, seconds on one core with
zero knowledge: recovery 0.222 to 0.116; four recoveries 0.514 to 0.409; Zoodles by preimage 0.051
to 0.021; by leanSPHINCS 0.300 to 0.206; the migration of one Tachyon input 0.115 to 0.049.
Without zero knowledge Zoodles by preimage is 0.027 to 0.002.

What the user's questions showed on the way. Each application's best step length differs, from
about 2^20 digits for an ordinary transaction to 2^22 to 2^23 for recoveries, and a deployment
fixes one. At a fixed length, with the mask in the cost and sum-checks over the whole step, no
length is within 50% for every application. With the mask's offline part separated and zeros
skipped, the online cost is nearly flat to the right of an application's least, so a long fixed
step (2^23 or 2^24) costs offline mask work, 0.13 to 0.25 s a transaction, and little online; a
short one costs many merges. The lineage step can be parameterized separately, and the hardware
wallet's statement is already a leaf (the user).

NOT DONE, in order:

1. The model does not pass its own check. `kishu_zk_optimum` asserts on the first application;
   after it come the figures and claims that quote a Kishu rank, circuit count, or step count.
2. The prose: the frontier page from its zero-knowledge section on (the claims on the recovery
   transaction's steps and ranks, the mask-width sweep, the level's Kishu paragraph, the
   transaction sections), and the notes: Kishu's arithmetization (its "A step is one or more
   circuits" and its table), Zoodles (actions a step, steps and ranks), the leanSPHINCS, SLH-DSA,
   hardware-wallets, and recovery pages, and the Pasta proof-size note's Kishu figures.
3. Then: a measure at one fixed step length for a mix of transactions, with the online and
   offline parts separate; and the same simplification for Akita's rows, where the user thinks it
   may apply too (their step circuits are Ragu's gate polynomials, so check what the gate
   identity needs first).

Unchecked assumptions in this: that nothing in Akita's fold or the zero-knowledge layer needs a
claim per slice; that a prover skipping its own zeros leaves the sum-check sound and reveals
nothing; that a leaf with no merge is a complete first step. The masked response's computation
over the padded length, online, is not modelled.

## 2026-11-27, later still: getting the step-length model past its own check

PR #9 holds everything up to the undercount fix (its head f3526a9f6df9; the description covers the
compression chain, the SLH-DSA page, and the undercount). The step-length work is local, in
work-in-progress commits that a later entry records as squashed into one.

Done since the WIP commit:

- The mask-width sweep leaves out a row whose mask, at the widest widths on the longest steps,
  would outgrow the fixed zk-layer merge (`kishu_zk_costs` returns None there).
- Every quoted Kishu rank in the prose reads "a step of N digits" ("in a step of" where it had
  "at rank"), by one pattern over the frontier page and five notes. Rewritten by hand: the
  frontier page's rank, accumulation-prover, Kishu-costs, zero-knowledge (Kishu), and level
  paragraphs; Kishu's arithmetization (the definition of a step, its table); Zoodles (actions a
  step, at 2^21, 2^22, 2^23 digits); the Pasta proof-size note's example, now a step of 2^21.
- `python pareto-model.py --fill` has been run: all figures are defined and filled.

SIX CLAIMS STILL FAIL. Each needs its true statement found and its sentence rewritten:

1. `zoodles_lineage_rank_is_spends`: the spend at the lineage step's best length is no longer
   within a tenth of its own least. The lineage step's best is now a long step (1.625 × 2^22
   without zero knowledge) and the spend's a short one (2^20). The user: the lineage step can be
   parameterized separately, so the sentence should probably say that and drop the comparison.
2. `alpha_optimum_at_grid_top` and 3. `alpha_page_excess`: the mask width's least is not at the
   grid's top for every application now, and the page's width is within 19% of the least, not 10%.
4. `kishu_matrix_same_at_150` and 5. `matrix_moves_150_q64_plain`: with longer accumulators more
   accumulation matrices move between floors (154 rows from 128 to 147 bits, 144 of them Kishu's,
   where it was 18 and 8; 26 at 150, where it was 2).
6. `kishu_migration_zk_overhead`: zero knowledge now adds more than the whole of a migration's
   prover without it, since without it a transaction that fits one step has no merge.

A debug run that prints the values behind these six was started in the background when the
context ran low; its output is the first thing to read. It edits `pareto-model.py` temporarily
and restores it when it ends, so check `git diff --stat` shows no stray `DBG` prints before
editing or committing that file.

Then, still to do, in order: the six claims; sentences that the pattern left reading oddly (look
at each "a step of … digits" in context, and the mask-width table's column, which is still headed
as a rank); the hand-check of the page in a browser, since the script's measure changed; the
online and offline measures separated, at one fixed step length for a transaction mix; the same
simplification for Akita's rows; the level's re-plan with Akita's planner, which is no longer
blocked on the compression chain's shape (three maps, sizes known), only on implementing it.

The debug run's values, for the six claims:

- Lineage: the lineage step's best length is 1.625 × 2^22 digits and the spend's 2^20; the spend
  at the lineage's length costs 5.1 times its own least. So the two should not share a length.
- Mask width, where the least is below the grid's top of 1,024: at the page's sampler, the three
  applications that verify leanSPHINCS with Keccak (widths 609 to 861); with a free sampler also
  four recoveries, the four-input Ironwood migration, and 64 paths (304 to 861). The page's width
  is within 19% of the least at the page's sampler (27% and 26% at the two measured samplers, 14%
  with a free one).
- Matrices at 150 bits: beside the two Pasta-claims rows with 64-bit commitments (ranks 16 and
  17, unmasked), Kishu's unmasked rows from a step of about 2^23.5 digits move from degree 512 to
  1,024 at rank 1; their masked matrices stay at rank 2, degree 1,024.
- Migrations: zero knowledge adds 126% to 214% of the prover without it.

## 2026-11-27, 04:10 UTC: the step-length model passes its check

The six failing claims, and a seventh that showed once they passed, are replaced by the statements
that hold. The model's check, the book build, and the link check pass.

- **The lineage step's length is set apart from the spend's** (`zoodles_lineage_own_length`, in
  place of `zoodles_lineage_rank_is_spends`). The page gives the spend's own best step, 2^20
  digits, and what the lineage's length would cost it, 5.1 times its least. Not modelled: what a
  spend's merge pays to take in an accumulator of another length.
- **The mask width** (`alpha_optimum_above_page`, in place of `alpha_optimum_at_grid_top`): the
  least is at a width of 300 or more for every application at every sampler rate, and at the
  grid's top for the recovery circuit. `alpha_page_excess` says within a quarter; the figure in
  the sentence is 19 percent. Why some optima sit below the top is NOT understood: at the top
  width the best row is a shorter step than at the optimum, though the longer step has a row
  there. The differences are small (0.2% and 2.5% for the two applications probed). Worth a look
  before the mask-width paragraph is next edited.
- **Matrices at 150 bits** (`kishu_masked_matrix_same_at_150`, `matrix_moves_150_unmasked`): the
  26 that move are unmasked, from degree 512 to 1,024; 24 are Kishu's rows without zero knowledge
  from a step of 1.375 × 2^23 digits. Kishu's masked matrices do not move.
- **Migrations** (`kishu_migration_zk_overhead`): zero knowledge adds more than the whole prover
  without it, and the smallest migration without it is one step with no merge.
- **The device's share** (`qk_device_share_small`): the wallet's online work is 10 percent of the
  handoff fold, a figure now, with the claim at under a fifth. It had been under a tenth; the fold
  shrank when the bare leaf got its own length.

The mask-width table's last column is headed "Step, digits".

The step-length work is one commit past PR #9's head, squashed from its work-in-progress commits
at the user's word, with these notes in a commit after it; neither is pushed. Still to do: the
sentences that the "a step of N digits" pattern left reading oddly, and the user's look at the
page in a browser.

## 2026-11-27, 04:40 UTC: the level's re-plan is ready to run

The Akita patch for the three-map chain and the pipeline for the level are written:
`scripts/patches/akita/0003-*` and `scripts/akita-165-pipeline.sh`, with the worktree
`work/akita-src-165` (branch `level3-165`) added to `scripts/akita-checkout.sh`. The pipeline has
NOT been run. It regenerates the width tables at 165 bits (the infinity table took about an hour
at 147), re-sizes the nine compression cells and fails if one does not cover its map, rebuilds,
commits in the worktree, and runs the re-plan.

The chain in Akita's terms, by rank and ring dimension, since its rings are the power-of-two
cyclotomics and the fold embeds every row through that tower:

    modulus   map 1        map 2        map 3
    128-bit   rank 9, d=2  rank 9, d=1  rank 1, d=8
    64-bit    rank 9, d=4  rank 9, d=2  rank 1, d=16
    32-bit    rank 9, d=8  rank 9, d=4  rank 1, d=32

Considered and set aside, with the user: rank-one maps over a ring of dimension 18 (the 27th
cyclotomic, X^18 + X^9 + 1). Its norm behaviour is tolerable (expansion factor 3 where X^n + 1
has 2; a product of two elements bounded by 1 is bounded by 27 where dimension 18 would give 18),
but it is not in the tower, and dimension 9 has no cyclotomic. The maps' digits are in {0, -1}
(the image's coefficients in negated binary), certified at coefficient bound 1; the [-4, 3] set
is the commitment witnesses'. Not traced: whether an extractor for the folded relation recovers
the maps' digits at bound 1.

The patch is for planning only. A map of rank r has r relation rows and r quotient rows, counted
in the parameters and the planner; the rows of one map share a family identity; the dispatch
table has no arm for dimensions 1, 2, and 4; the prover and the verifier are not adapted. A smoke
run on the 147-bit tables, the chain alone changed, planned `fp128_dense` with proofs 0.0% to
1.4% larger than the 147-bit plan's.

TO FIX LATER in the patch (the user asked for the note): tests of `akita-params` that fail on the
level's branch. The dispatch arms for the compression ladder (the test expects the table's arms
to be the ladder's dimensions, and the small ones have no arm); the witness tail's pinned length
(4,880, now 5,008); and three that pin table contents, two rank boundaries and the artifact
digest, of which the two rank boundaries already failed on the 147-bit branch. Re-pin them after
the tables are regenerated. The other crates' tests have not been run.

After the run: `python scripts/akita-150-page-inputs.py work/akita-165-out/replan` should print
the model's inputs, and the level's rows can then be planned and not derived; the width table
that `scripts/derive-linf-widths.py` extrapolates can be checked against the estimator's own.

## 2026-11-27, 11:10 UTC: the level's plan ran, and its openings are planned

The pipeline ran overnight without a failed step: the infinity table took 3 h 42 min (about an
hour at 147 bits), the nine compression cells all cover their maps (15% to 27% of input width to
spare), and the planner found a schedule for every key it has at 147 bits. The worktree's state
is committed there as 66eb9dd5fbb5.

What the run showed against the model's extrapolations:

- **The opening's bytes.** Summed over the group counts, against the 147-bit plan: the 128-bit
  field +1.2% planned where the line through 128 and 147 gave +10.5%; Pasta claims with 64-bit
  commitments +2.0% against +7.5%; SIS at Pasta's modulus +2.2% against +9.1%; Pasta +1.4%
  against +10.8%; Goldilocks +6.3% against +5.5%. Single cells scatter, since a plan is a
  discrete choice. A guess at why the line was a poor predictor, NOT checked: the 147-bit plan
  ran with its rank-one compression maps at their limit, and the three-map chain has slack.
- **The accumulation widths.** The derivation's error against the estimator's own table at the
  level: a median of +0.004 in log2 of the width for the 64-bit modulus and +0.014 for the
  128-bit one, 5th to 95th percentiles about -0.12 to +0.48; it gave no width in 75 and 28 cells
  where the estimator certifies a small one.
- **The rank growth**, for the catalog's own moduli: 121 to 159, a factor of 1.31, where the line
  gave 1.47.

In the model now: `AKITA_165_PLANNED` and the level's slopes from the plan; the level's width
table from the regenerated tables for the 64-bit and 128-bit moduli (a new file under
`estimates/`), Pallas's still derived; the own-moduli rank sum computed. The page's level
figures for Kishu and for Akita over Goldilocks did not move, since both read Goldilocks's
opening, where plan and line agree. Still derived at the level: Pallas's widths; the 64-bit and
Pallas mappings' rank growth (each needs the estimator's CSV table at 165 bits, hours of
running); and everything the planner cannot see (the wider claim field, the widened
challenge-field elements, the sum-check factor, the fold challenge's weight).

The user, on reading the result: ze was wrong that the level is completely impractical for
lattices; ze would still argue that 147 bits is sufficient, but it is a more complicated
trade-off than ze had credited. New text calls it "the 165-bit level", not "illustrative". The
SLH-DSA pages' "for illustration only" wording stays (the user). TO DECIDE with the user: the
older wording on the frontier page, which still frames the level as an illustration that 192
bits is not cheap (the section's heading and first paragraph, the floor control's label, two
comments in the page's script).

The model's comment on the security floor was rewritten in short sentences at the user's
request; ze finds the file's header prose hard to follow in general, so the same treatment is
owed to the other long comment blocks when they are next touched.

## 2026-11-27, 12:20 UTC: the 165-bit level's section, and rank as a measure of length

The level's section on the frontier page is rewritten after the user's new heading and opening
("The 165-bit level", shown for the lattice-based schemes only, unreviewed, ranked with the
strongest assumption; the floor control's label ends "182 classical bits, unreviewed ⚠️"). The
SLH-DSA pages keep "for illustration only" (the user).

Two requirements were wrong for a 165-bit level and are corrected, each with a claim:

- **The claim field.** Not "192 bits or more", and not 165 either (the user's question): a
  sum-check's error is a small multiple of its variables over the field's size. Kishu's claim
  reduction is at most (4m+1)/|E| with m at most 31 (kishu-soundness.md, Theorem B), so about 172
  bits are needed; the cubic extension gives about 2^-185. NOT DONE: the errors of Akita's own
  fold sum-checks at the level, which the page says are taken to be of the same form. If one of
  them batches very many claims by powers of a challenge, the cubic extension's margin, 20 bits,
  could be used up.
- **The transcript's hash.** A proof at the level needs a state of 330 bits; BLAKE3's 256 give a
  proof up to 2^91 work (the model had 2^64, the figure for a 192-bit level).

The user, on presentation: rank makes sense only as a logarithmic measure of step length, and
that conclusion is general, not Kishu's alone. A step length is written in binary scientific
notation, a mantissa in [1, 2) times a power of two (`step_text`; `step_label` for Kishu's
rows). The level's section gives Akita's steps that way. STILL TO DO: Akita's rows in the model
are still a rank and a circuit count, and the rest of the page's Akita prose still quotes ranks
and circuits; this is the queued simplification of Akita's rows, and the user regards its
conclusion as already settled. A fragile claim went with it: that Akita's merge with SHA3-384
converges at no rank below the grid's highest.

"Illustrative" remains in code comments (the model, the page's script, three scripts), unseen
by readers.

## 2026-11-27, 17:00 UTC: what a floor means, and the level's inputs checked

A long review pass with the user, after the level's section was rewritten. All of it is committed
on `security-192`, none of it pushed, and PR #9's description does not cover it.

**Naming and presentation** (the user's rulings):

- "Step rank" for the logarithm of a step's length, `step_rank` in code; "module rank" for a
  matrix's or a map's, `MODULE_RANK_…` in code. A third sense stays "rank": the zk note's rank nd,
  a count of field elements (its 143 and 340). `MASK_RANK` is a factor on that one.
- A step length in the prose is math, a mantissa in [1, 2) times a power of two (`tex_step`).
- A figure and its unit are joined by a no-break space, U+00A0, written as an escape in code.
  `scripts/nbsp-units.py --write` puts them in, and the book build runs its `--check`.
- A figure marker never sits inside a math span. The model now fails on one (`marker_in_math`);
  three had slipped in and rendered literally.
- Dibits stay (the user: cheap to implement; ze had only hoped for a conceptual simplification).
  They are used for a word's remainder and for the wallet's mask elements at 147 bits.

**What a floor covers.** A proof's soundness has two parts. The lattice assumption binds the
commitment, and the floor sizes that. The chance that a challenge lets a false claim pass is a
count over the challenge's field or set, multiplied by the attacker's hash queries; no lattice
estimate enters it. Akita holds that second part to 128 bits by a proof of work before each
challenge whose error would exceed 2^-128 (`TRANSCRIPT_SECURITY_BITS` in its akita-params), and
the patches for 147 and 165 bits LEAVE THAT AT 128. The user's reading, which the page now
states where the floor is defined: the 147-bit floor is 128 bits with the lattice part held to a
more conservative cost model, not 147 bits throughout. Kishu's own claim reduction, at about
2^-121 an attempt in its 128-bit field, needs no proof of work for 7 bits, since an attempt
costs more than 2^7 operations (the user). Grover-type search is left out of this (the user:
Grover is infeasible for this search space and number of targets).

**What the Level 3 standards do for the same part** (read from the Kyber and Dilithium round-3
specifications and FIPS 203 and 204): ML-KEM-768's bound has a term 4 q δ with decryption
failure δ = 2^-164.8, so 162.8 bits, and its authors say that this term need not decrease with
the security parameter, only stay under 2^-128 with margin. ML-DSA-65's challenge space has 225
bits; its commitment hash is 384 bits for 192 bits of collision strength. So 162.8 bits is an
upper bound on what the level's transcript needs to match ML-KEM-768, and hashes at the level
are sized at twice the level, which is the page's case for SHA3-384.

**The level's inputs, checked one by one.** Three had been read off another floor's data:

- The claim field: not "192 bits or more", and not 165 either. The error is (4m+1)/|E| for
  Kishu's claim reduction, so about 172 bits are needed for 165; the cubic extension gives 2^-185.
- The transcript hash's bound was computed for a 192-bit level (2^64 work); at 165 bits a
  256-bit state gives a proof up to 2^91 work.
- The wallet's hiding padding at the level was sized from a sweep at 1,024 rows, but the
  wallet's matrix there has 2,048 rows at every digit width. Swept at 2,048 rows it is 768
  bytes (165.9 quantum bits; 767 bytes is the least; the user chose 768). No plotted row used it.
- The opening's challenge-field elements were the 128-bit schedule's 687; the level's plan has
  976. With them widened Kishu's proof is 18% larger than at 147 bits and Akita over
  Goldilocks's 20%.
- Kishu's Booleanity check by projection (error 2^-136) had rows at the level; removed there.

A claim, `level3_sources`, now checks where each input comes from.

**Costs, simulated in the model, not benchmarked** (probes under work/):

- The lattice floor alone, 147 to 165 with the three-map chain and the 128-bit claim field
  kept: no change to a Kishu prover with zero knowledge or to the mask's preparation, +4.8% a
  digit without zero knowledge, +6% proof bytes, +4% verifier. The masked matrix is already
  module rank 2 at degree 1,024 at 147 bits, which the 165-bit tables still certify.
- The claim field alone, 128 to 192 bits at the 147-bit floor: recovery +9.8%, Zoodles by
  leanSPHINCS +18%, Zoodles by preimage +38%. With the sum-checks at 1.5 times (base times
  extension) in place of twice: +4.9%, +13%, +35%; with no sum-check penalty: 0, +7%, +32%.
  What remains is the merge, a third larger in every case, since each transcript element is
  three 64-bit values where it was two. Toom-3 in the circuit changes nothing visible.
- Grinding as the other lever, measured with Akita's planner in the 147-bit worktree: raising
  the transcript target from 128 to 140 bits costs at most 0.6 kbytes of nonces; 144 and 147
  fail on Akita's cap of 25 bits a proof of work. So grinding reaches about 140 bits, and
  anything above needs the larger field, which overshoots to about 185.
- NOT costed at either floor: the opening's prover; computing the compression maps; applying
  the fold challenge.

So for Kishu the two levels differ mostly by the claim field, and the lattice floor is the
cheap part. The chain allows a floor of 170 bits (its weakest map has 170.66), as the shipped
chain allows 147; the page states the level as 165 and notes that it could be re-planned at 170.

**TO DISCUSS with the user, not decided:** the page's controls. The lattice floor and the
transcript level are separate choices with very different costs, and the level bundles them.
The user wants to think about it: separate controls for the lattice-based and hash-based
families' security were already intended, and the design has to fit with that.

Also added: tables in the hardware-wallets note of the padding at each floor with the handoff
it gives, and of the pruned leanSPHINCS key by kept-subtree height. Its lifetimes are the table
of proved lifetimes in the local sphincs.art checkout (8157875); key generation is in BLAKE2s
compressions from that checkout's cost script (`scripts/leansphincs-keygen.py`), 7% more than the
226 * 2^b + 2 (h - b) hash calls, since a one-time leaf's hash is several compressions; and a
grinding attempt is one compression with every hash, by the source (the user had suspected so).
Upstream's main has since moved (its BLAKE2s verifier at height 26 is 299 compressions where the
pinned checkout proves 298); the page's figures are the pinned checkout's.

## 2026-11-27, 19:30 UTC: one authorization for each spending key

The user: the signing cost is for each distinct spending key in a transaction, not for each
input note, since zero-knowledge PCD lets one signature (or preimage check) authorize every
input with that key without revealing that they share one. It applies to every two-input
transaction. The design the user sketched, which the pages now describe: the authorization is a
PCD node of its own, proving {(K, M, σ) : σ is a leanSPHINCS signature under K of the digest M}
or {(qsk, qk) : qk = H^qk(qsk)}, and a higher layer lets steps reuse a child node, so the proof
is a DAG ([CT10], Definition 3: a directed acyclic multi-graph; keep/CT10.pdf), not a tree.
Tachyon (d1f5ffb0ca64) does not have it: one signature an action, outside the proof, under a
randomized key.

In the model: `ZOODLES_SIGNING_KEYS = 1` and a `SpendAuth` node. Kishu with zero knowledge:
Zoodles by leanSPHINCS 0.206 s to 0.110 s, in one step where it took two; with Merkle paths
0.227 s to 0.131 s; by SLH-DSA 16.1 s to 8.20 s; by preimage 0.0210 s to 0.0209 s.

Two security points from the user, on the Spend Authorization page and NOT costed:

- An intermediate accumulator carries the authorization, which is an optimization for some uses
  of PCD and a hazard if it leaks. Zoodles ties the proof's transcript to the transaction's
  digest, as already planned for the hardware wallet's leaf, so every authorization is a
  signature of knowledge. Kishu has not the context to prevent it in general; it can only offer
  the signature of knowledge as a facility.
- With several signers, an authorization node's header says which inputs it signs for, and the
  transaction's root node checks that every input is covered by some authorization node.

The frontier page's sentence that the SLH-DSA transaction's two spends are "each authorized by"
a signature became "authorized by one signature", since the fact changed.

## 2026-11-27, 21:00 UTC: state at the end of the session

Branch `security-192`, tree clean, thirty commits LOCAL past the pushed head (PR #9's
head is 3a47d3f2ec61). PR #9's description covers none of them and still calls the level
"illustrative"; rewrite it once the user pushes. The book builds and its links check at the tip,
except that the last commit (a heading) was not built.

Since the entry on one authorization for each spending key:

- The Spend Authorization page has subsections "Choice of methods" and "Signing multiple inputs
  at once", the second with the user's sentence that the coverage check and the reuse of a node
  are not costed "because the cost is likely to be negligible".
- Kishu's arithmetization has zero-based alphabets (the user: Akita's balanced alphabets were an
  implementation detail leaking in). A subsection, "Committing the witness using Akita", shows
  that the shift w = w' + o leaves a constraint of the same form, with c'_j = c_j + (A_j o)^T B_j
  + (B_j o)^T A_j and a constant that is a multiple of the constant bit. Kishu's soundness note
  still states Lemma B3 over the balanced digits; it could point to that subsection.
- Spelling: "analyse" keeps its s in Oxford spelling; the -ize endings do not extend to it.

OPEN, in the order they came up:

1. **The page's controls** (to discuss with the user, who wants to think about it). The lattice
   floor and the transcript level are separate choices: for Kishu the lattice floor from 147 to
   165 bits costs 6% of proof and nothing in a zero-knowledge prover, and the claim field from
   128 to 192 bits costs 5% to 38% of a transaction. The level bundles them. Separate controls
   for lattice-based and hash-based security were already intended, and the design has to fit.
2. **The level's transcript target**: 165 as the user ruled, or what ML-KEM-768's own
   decryption-failure term supports, 162.8 bits, which its authors say need not follow the level.
   Either needs the cubic claim field, which gives about 185.
3. **A re-plan at 170 bits**, which the three-map chain allows; noted on the page, not done.
4. **Akita's own sum-check errors at the level**, taken to be of the same form as Kishu's.
5. **The preimage authorization as a signature of knowledge**: tying the transcript to the
   transaction's digest is taken as free and is not in the model.
6. **Akita's rows are still a rank and a circuit count**; only the level's section presents
   their steps as lengths. The user regards the conclusion (step rank is only a logarithmic
   measure of length) as settled for every family.
7. From before: sentences that the "a step of N digits" pattern left odd; the user's look at
   the page in a browser; a fixed-step-length measure with online and offline parts separate;
   the Kishu page's overstatement of the projection Booleanity check; the commit-comparison view.

Unpushed work in other checkouts: the Akita worktree `work/akita-src-165` (branch `level3-165`)
holds the level's plan at 66eb9dd5fbb5, and the branch `level3-165-first-draft` in that clone is a
superseded draft for the user to delete. The Akita test fixes owed are in the entry of 04:40.
Probes from today are under `work/` (`field-probe.py`, `field-variants-probe.py`,
`lattice165-probe.py`, `transcript-target-sweep.sh`, `pad-probe.py`).

## 2026-11-28, 01:00 UTC: mixed alphabets, packing, a static cap, and Sapling recovery

Since the end-of-session entry, on `security-192` (local, unpushed): "the 165-bit level" in
comments, claims, and scripts (7457867); the range check's cost by digit width explained on the
arithmetization page (106e3386b174); a static cap for the recovery circuit's Merkle path
(699e40626304). The branch `sapling-recovery` is stacked on `security-192` for the Sapling work
below, which the user wants as a separate PR.

**The range check with mixed alphabets was never worked out.** Theorem B covers bits only. A
draft, `work/mixed-alphabet-range-check.md` (untracked, rendered beside it), has the mechanism:

- Commit every digit balanced about -1/2 (a bit in {-1, 0}), so that the range image
  S = w(w+1) is one formula at every position and only the polynomial applied to it varies:
  T for a bit, T(T-2) for a dibit, T(T-2)(T-6)(T-12) for a tribit.
- Bits need no Stage 1: S = 0 is a quadratic claim, batched into the constraint sum-check with
  the binding of Akita's virtual range image. The wide digits get Akita's Stage 1 with
  selectors. Cost: one product a digit, plus one for a dibit and three for a tribit, as the
  model counts.
- Sort the witness by alphabet (free: positions are column indices). The selectors are then
  interval indicators with arbitrary thresholds, whose multilinear extensions cost O(n).
- The user: only the merge of the next step needs a step's thresholds, as private inputs bound
  to the circuit's description like the matrices; nothing circuit-specific is folded. A step's
  threshold is the sum of its parts' counts.
- NOT YET on any page, and Theorem B is not restated. OWED: the arithmetization page says the
  bit case is Akita's, which overstates (Akita's bases start at 4).

**Two bits for one product.** A draft, `work/paired-booleanity.md`, in Dao and Thaler's notation
with F for the base field and E for the extension (the user's preference). Packing the two
halves of a subfield-valued table along a fixed basis is their "simple constraint packing"
(ePrint 2024/1038, section 5; possibly folklore; keep/2024-1038.pdf). The part not found in
2024/1038, 2024/1046, or 2026/762: with the same quadratic constraint on both halves, the
packed form is a binary quadratic form and factors, (x - s y)(x + s y), for s^2 not in F. The
user will ask Quang Dao and Justin Thaler whether it is known. Its section 6 is WRONG as it
stands: it leaves out the multiplication by the eq weight. Counted with weights against
Akita's kernel, the factoring saves a sixth of the later rounds' products at best.

**Measured in Akita** (branch `packed-range-check` in the 147-bit worktree, commit 47f0bb52b3ab: a
harness `benches/stage1_range.rs`; logs under work/). Stage 1 alone, one thread, the 64-bit
preset: basis 4 takes 2.15 ns a digit at 2^24 (2.78 at 2^20); basis 8 takes 4.81 ns at 2^24,
5.70 at 2^22, 9.08 at 2^20. Akita already runs four small-value rounds from class tables and
materializes a sixteenth of the table, so packing and factoring could save perhaps 5% to 10%
of Stage 1; not built. A FINDING FOR THE MODEL: it charges a tribit's Stage 1 at 9.8 ns (three
products at the Booleanity rate), about twice Akita's rate on large tables, and has no
threshold (Akita's class-table path needs 262,144 live tribits). Stage 1 is 21% of the
recovery transaction by the model.

**The static cap** (the user and Jack Grigg, Zcon3, first for Sprout): the frozen tree's nodes
at some depth are a table selected by the position's top bits, compared as four 64-bit limbs;
sound when every cap limb is in [59, q), else the tree is rehashed under another BLAKE3
personalization (the user: no fallback). Best depth 14 for Kishu, 36% of the path, 1.6% of the
transaction. OWED: the frontier's rows do not use the cap (the user asked why not; no good
reason); the tree's depth should be what the frozen set needs, not 32, and that saving belongs
to the rehash, not the cap.

**Tree sizes**, from a zebrad at height 3,579,090 (not fully synced): Sapling 74.0 million
commitments (2^26.1), Orchard 50.5 million (2^25.6).

**Sapling recovery, to add as a transaction type like Ironwood's** (the user's statement): a
reduced Sapling Spend statement; the tree rehashed, shallower, with a cap; no value commitment
integrity; otherwise the same, with a public RedJubjub signature and a revealed nullifier for
each spent note and the total spent value; leaf cm_u and positions unchanged. It is not
quantum-recoverable; it is for use before Q-day. A page "Recovery from Sapling". My count for
Kishu, which the user accepted: about 147 table selections with a Jubjub addition each (65 of
9 bits for the Pedersen commitment's 582 bits; 26 each of 10 bits for rcm, nsk, and alpha; 4
for the position), about 4,300 multiplications in Jubjub's base field (3,300 of them the
variable-base [ivk] g_d), two BLAKE2s compressions, and the path. Every family emulates that
field, Pasta included.

## 2026-11-28, 11:30 UTC: PR #9 merged; what its last stretch found

PR #9 merged (main 7cdeaf746940). The branch `migration-and-cleanups` starts from it. This entry
records what the entry of 01:00 does not have.

**The range check, as the arithmetization page now has it.** No selectors. The balanced
alphabets are nested, so a narrower digit passes a wider digit's check. Positions are ordered
tribits, bits, dibits, with thresholds θ1 and θ2 (not t, which clashed with t_j). Akita's
basis-8 sum-check runs unchanged over the first 2^j positions and its basis-4 one over the
last 2^k; bits may share either block, and their zero range image costs the block's check
nothing. One term in the constraint sum-check is the bits' Booleanity and binds both range
images, with the equality points extended by zeros and by ones. The blocks differ in their top
index bit unless j = n or k = n (the user's way of seeing it); the tribits must lie outside
the dibit block, and a circuit that cannot arrange that splits some longer digits into shorter
ones (the user's sentence). Errors are Akita's: 6j/|E| and 4k/|E|. STILL OWED: Theorem B
restated for a mixed witness.

**The 165-bit level's claim field.** Akita's planner gives each challenge its own loss factor
(akita-params, transcript_grinding/plan.rs). The largest is the ring-switch challenge's,
2d - 1 for an inner ring of dimension d: 4,095 at d = 2,048, the largest in the level's plan
for the 64-bit modulus (the dA of the planned catalog's policies; 1,024 for the 128-bit one).
So the level needs at least 177 bits, not 172, and the cubic extension leaves 15 bits. Powers
batches are small (at most 8 claims), so the worry recorded earlier does not arise. The other
factors are from the planner's formulas; the plan's own list was not printed.

**Akita's 64-bit field is 2^64 - 59, never Goldilocks.** Akita's fold needs short challenge
differences to be invertible, which its paper gets from a ring that barely splits
(q ≡ 5 mod 8, Lyubashevsky–Seiler); modulo Goldilocks the ring splits completely. The paper's
Table 16 has the verifier at 3.9 ms for p64 and 4.2 ms for p128. The row's label is "Akita,
64-bit field". STILL TO DO: the estimator patch and the tracked estimates still carry a
Goldilocks modulus (the user: leave the patches for now); the model's key for the variant is
still the string "goldilocks", which also names the arithmetization that the 64-bit Akita
rows share with WHIR over Goldilocks and Plonky3. A stash on `security-192` renames the
variant's key to fp64 and passes the model's checks; the user wants the two meanings sorted
out properly ("a general hazard of using strings rather than typesafe enums").

**The page was hiding rows.** The step-rank control matched a row's step rank to a ticked box
exactly, so Kishu's rows between doublings were never shown, and nothing at step rank 25. A
box now covers [2^r, 2^(r+1)), and the model fails if a row has no box. The model's
self-check of transaction figures could not see this, since it compares values row by row.

**The text's Kishu figures are at the page's default hashes** (BLAKE3; `kishu_best` no longer
takes the better of the two transcript variants). **The recovery path** is in a tree of 27
levels (the user's assumption for each pool at the freeze; a node at height 3,619,230 has
about 1.4 million Ironwood commitments, 50.5 million Orchard, 74.0 million Sapling), with the
static cap in every arithmetization's rows: 14 levels for Kishu, 9 or 14 over Pasta. Kishu's
recovery transaction with zero knowledge is 0.119 s. The rehash keys each node by its
position; the tree's hash still has to be collision-resistant (the user). Arity above two
does not help with BLAKE3 (a compression is two children); it would with Poseidon.

**Also in #9:** labels without "Pasta claims" for Kishu and BitZ; every lattice row's
description names its claim field; floor labels name their unit only; step counts in the
hover text and the table; the SLH-DSA entries without "(for illustration only)".

NEXT, in the user's order: the key naming and whether to use enumerations; an online
transaction-prover measure (the total less the mask's sampling and commitments); Sapling
recovery as a transaction type (a reduced Spend statement: no value commitment integrity; the
tree rehashed with a cap; a public RedJubjub signature and a revealed nullifier for each
note, and the total value); Akita's fields (Goldilocks out of the patch; rows for 2^32 - 99);
the page's controls.

## 2026-11-28, 21:30 UTC: the naming survey, and the names made consistent with it

Branch `naming-consistency` (renamed from `migration-and-cleanups`; the migration transactions
are a later branch). Local, unpushed. The user changed the plan when the cleanup turned out far
larger than expected: this branch makes the book and the model use one vocabulary.

**The vocabulary** is on a new page of the book, 1.6, "Names for the Structures of a Proof
System" (`book/src/proof-systems/naming-survey.md`), in the form of CompElliptic's naming
survey. It states the user's model of the roles and what papers and libraries call each. The
terms, with the user's rulings:

- **native ring** or **native field**: what an arithmetization's constraints are over. Not
  "base field": in Zcash's specifications a curve's base field is the field its equation is
  over, and "the native field is the base field of Pallas" relates two different things. Uses
  of "base field" are right or wrong by context.
- **non-native** for arithmetic outside it.
- **message space** and **commitment space** for a commitment scheme's two ends; the
  commitment space is the output (the user: the codomain, so not "commitment domain"; not
  "commitment group", since a code's words are not group elements in a way that matters).
  **Commitment ring**, with its **modulus**, when it is a ring; a lattice scheme's messages and
  commitments are both over it. **Commitment alphabet** for the ring elements that may appear
  in a message, whose members are **digits**. A code's alphabet is on the commitment space's
  side and is a different thing.
- **checking field** (the user's choice, a coinage) for the field in which the polynomial
  identities are checked. The native ring maps into it by a ring homomorphism into an arbitrary
  field: the identity, an inclusion into an extension, a reduction modulo each of a set of
  random primes (Zinc's projection; BitZ; Kishu's fingerprint route), or a composite. So the
  native ring need not be a field. Rejected: extension field (names no role), challenge field
  (names where challenges are drawn from), opening and evaluation field, claim field, secure
  and soundness field, internal ring (a ring object in a category; the model's first term).
- **challenge space** for what a challenge is drawn from ("challenge set" can be read as the
  challenges of one run, or as a set of bad challenges).
- **evaluation claim** for a point and a value, and **claimed evaluation** for the value. A
  bare **claim** is what a statement makes. "Claim field" had TWO meanings on the pages, the
  native field and the checking field, which is what had confused the user.

**The model's keys are enumerations** (5d653745ab46 and three commits after): Family,
LatticeVariant, Arithmetization, CostUnit, HashUnit, PastaArithmetic, WhirField, Modulus,
RankMapping, HashPolicy, TranscriptHash, ApplicationHash, KishuMulRoute, HashVariant. Plain
enumerations, so a table indexed by the wrong kind of key fails. Where two kinds met there is
now a named mapping. An agent did the conversion and two rename passes, each checked by me: the
model passes without a fill, and a script shows the page's data equal to a saved baseline under
the substitution of names (`work/rename-check.py`, `work/rename2-check.py`).

**Families are named by one pattern** (ce9f83b8f600; the user's names): the scheme, "over" its
native field, the commitments in parentheses where they are over something else, and "with ARC" or
"with recursion". Keys: ragu_pedersen, akita_fp128, akita_fp64, akita_pasta_q64, akita_pasta_sis,
akita_pasta, kishu_fp64_blake3, kishu_fp64_poseidon, flock_akita_q128, whir_pasta_arc,
whir_gold_arc, whir_pasta_gold_arc, plonky3_gold_arc, flock_arc, bitz_arc, and six `_rec`. Labels
write a field as 𝔽_{2⁶⁴ − 59} and Pasta's as "Pasta 𝔽_qℙ" (the user's notation). Kishu keeps a
family for each transcript hash, where every other family has the hash as a row setting, because it
is useful to see which points are which (the user; a comment in the source says so). akita_pasta_sis
and akita_pasta are two estimates of one scheme, both kept.

**fp names a native field and q a commitment modulus** (9803fb39ed9b), as Akita's presets and tables
do. The lattice variant is fp64; the arithmetization and cost unit shared with the rows over
Goldilocks are field64, and the 128-bit ones field128; Kishu's arithmetizations are kishu_limbs
and kishu_fingerprint; q64 in a figure's name is now only a modulus.

**Done on the pages:** "claim field" and "challenge field" replaced by native field or checking
field as each sentence meant (4afa95216850, 509e20bc16dc); a row's description says "a 128-bit
checking field".

**STILL TO DO on this branch**, in rough order:

1. The sweep of bare "claim" (about 190 uses) to evaluation claim and claimed evaluation. Three
   decisions are the user's: what to call a linear form's value proved in a sum-check ("linear
   claim"?); whether the model's guarded statements, which the tooling calls claims, are
   renamed; and the titles and prose that say "Pasta claims" or "Pasta-claims variant" (the
   families' labels are done, the prose and one page title are not).
2. "Base field" to "native field" where it means that (about 12 of 27 uses, mostly on the Pasta
   proof-size page); "challenge set" to "challenge space" (13 uses); a check of "alphabet".
3. The `CLAIM_…` identifiers in the model, once the prose term is settled.
4. Literal figure names that still carry old family words (tx_recovery_pedersen_*, whir13_*),
   and app_recovery_goldilocks_* and its two siblings, which name field64 and now sit beside
   field128 names. Comments and guarded statements' texts that still say Goldilocks for Akita's
   64-bit variant. Twelve comment lines say F_q where the native field is meant.
5. Labels show their underscores literally; they reach the page through innerHTML and Plotly's
   trace names, which would render subscripts.
6. The page's script keeps its own copies of the family keys in four tables and two
   comparisons, unchecked against the data's families.
7. A `--check` option for the model that writes nothing (the user's request). The plain run
   already rewrites no tracked file, but writes the page's generated files.

**Things the agent found in the model that look wrong, NOT changed and not yet checked:**
Kishu reads three variants' tables (its own for claims, pasta_q64's for commitment cost and
digits, fp64's for opening bytes and the decider), so one length uses 22 digits a coefficient
where the commitments use 85; RECOVERY_BITS for committed bits is never read, so BitZ's
recovery circuit is counted as a Boolean circuit; the verifier time takes fp128's measurement
times four for any variant but two; ZOODLES_ROOT_MULTS defaults to 3 silently for three
arithmetizations; two hashes' gates are priced at their bit counts; CAPSS's estimates use the
fp64 constants for Goldilocks, which is numerically harmless.

**For the migration branch, after this one:** transactions for Sapling, Orchard, Sprout (which
is post-quantum as it stands, being hashes only), and transparent P2PKH (zcash/zips#1302), each
with a tree of 27 levels and a cap. The user accepted my statements for Sapling, Orchard, and
Sprout. Counts of SHA-256 (15,592 digits, 22,712 terms) and RIPEMD-160 (13,962 and 8,517) in
Kishu's arithmetization are drafted in `work/migration-hash-counts.md`, unreviewed. Also queued:
an online transaction-prover measure; Akita's fields (Goldilocks out of the estimator patch,
rows for 2^32 - 99); the page's controls; Theorem B for a mixed witness.

**Since, on the same branch** (PR #10, a draft): item 5 above is done, with the labels'
subscripts as `<sub>` and `<sup>` tags and their double-struck letters named in one font. The
plot's hover text is laid out with fixed line breaks, and a click on a point pins its text.
Lessons from that: Plotly's 3D click event is raised inside its drawing loop, so a handler
defers what it does; a layout update in 3D carries the live camera or the view snaps back;
headless Firefox has WebGL, and a page's load can be held open by a slow local image so that
its screenshot is taken after a scripted test.

**To check (the user):** how efficient Kishu is over the field of 2^32 - 99 elements, beside
the rows for Akita over that field that are already queued.

**Queued (the user):** in a recovery transaction where the same sk, or the same (qsk, ak, nk),
is used for several inputs, the authorization up to and including ivk can be shared between
them.

**To look into (the user, on reading `peak_fuse_bytes`):** whether a fuse's peak memory can be
reduced by combining the fold's first and second sum-check rounds. The model has the first
round streaming over the packed digits, and then holds the second round's table: half the
accumulator's digits as checking-field elements. If the prover binds two variables in one pass
over the packed digits, the first table it holds is a quarter of the digits. What to check: the
cost of that pass (a round polynomial in two variables, or the two rounds' polynomials from one
stream with the first challenge not yet known), and whether Akita's small-value rounds, which
already run from class tables, give this for free.

**Other state.** A stash on `security-192` renames the old goldilocks key by hand; the
enumerations supersede it, and it is the user's to drop. Drafts under `work/`: the families'
table by role (`families-table.md`), the pairing write-up (`paired-booleanity.md`, for Quang
Dao and Justin Thaler), and the mixed-alphabet draft that the arithmetization page superseded.
The Akita clone has `packed-range-check` with the Stage 1 timing harness. A rule learnt today:
a commit goes in a tool call of its own, after the result of the edit and build before it has
been read; twice a commit sent beside a failed edit went through with the old text.

## 2026-11-29, 17:50 UTC: the terms swept, Kishu's pages split, and the range check restated

Branch `naming-consistency`, PR #10 (a draft). Everything below is committed; the user reviews
and merges.

**The naming sweep, finished for "claim".**

- The model's checked statements are **guards**: `guard(name, text, holds)` and
  `<!--guard:NAME:HASH-->`. A bare "claim" is a statement's.
- "Pasta claims" named an Akita variant by its checking field. It is called by its family:
  **Akita over Pasta with commitments over F_{2^64 - 59}**. Not "64-bit commitments" (the
  user): the field is what messages and commitments are over, not a commitment's size. A
  sidebar title takes plain text only (mdbook drops tags and shows `~` and `^` literally), so
  the page's entry there says "Commitments Modulo 2⁶⁴ − 59".
- Bare "claim" became **evaluation claim**, **claimed evaluation**, or **linear claim** by what
  each sentence meant, 105 uses. Left as "claim": a security claim, a false claim, proximity
  claims, claim reduction, and a sum-check's claims.
- NOT done: "base field" where it means the native field; "challenge set"; the model's
  `CLAIM_…` identifiers; leftover figure names; a check of the page script's family tables;
  a `--check` flag.

**Kishu's pages are three** (the user's split): *Kishu's Arithmetization* (the definition and
its relations to R1CS, CCS, UCS, and Ragu), *What Kishu Is Made Of* (the schemes, committing
the witness using Akita, the range check, digits and constraints, the merge, the cost table),
and *Writing Kishu Circuits* (digit widths, integer arithmetic, hashes, arithmetic in a larger
field, the recovery circuit, their costs). The last says at its head that nothing on it is part
of Kishu as a proof system: the limb and fingerprint routes are a circuit writer's techniques.
A Pasta value's limbs are of 29 bits; the "eight 32-bit limbs recomposed by the verifier" was
the earlier spike's mechanism and is gone from the pages (the spike's own notes keep it).

**The arithmetization, as now defined** (the user's rulings):

- The instance is of field elements, with the constant one first, v_0 = 1, as Ragu's is.
- A circuit orders its N positions by width: **dibits, then bits, then tribits**, with
  thresholds θ1 and θ2 that are part of its definition. N need not be a power of two.
- The first digit has value one, w_0 = 1, whatever its width (the constraint at index 0).
- A bit and a dibit are **committed as they are**, in {0,1} and {0,...,3}, and a tribit
  balanced, in {-4,...,3}. So every committed value is in a tribit's alphabet, which is as
  secure as a witness of tribits: the range check confines a tribit no further, so security
  already has to hold for every such vector (the user's argument). The offset is 4 at a tribit
  and 0 elsewhere. The constant left by the substitution, s_j, is absorbed through the constant
  digit, whose committed value is 1 or -3.
- Why this order: tribits are at the padded end, where a witness grows.

**The range check, restated on committed values.** The alphabets are nested as sets, so
R_2(T) = T(T - 1), R_4(T) = R_2(T) R_2(T - 2), R_8(T) = R_4(T) R_4(T + 4). With the bit image
a = w'(w' - 1): R_4 = a(a - 4w' + 6), and R_8 = M(M - 16a - 32w' + 72) with M = a(a + 4w' + 2),
which is two multiplications beyond the image and keeps a as a factor, so bits sharing a block
are still free. (A grouping by balanced pairs, u(u + 4S + 12) with S = a + 2w', also takes two
but loses the factor a: as a polynomial in the tables it is a different summand.) The dibit
block is the first 2^k positions and the tribit block the last 2^ℓ of the padded length. A
block's sum-check ends needing w' at its point as well as a; a second, linear term in the
constraint sum-check binds it.

**Model changes.**

- A tribit's range check is charged **3.25 products** where it was 4: one for the image, and
  2.25 for the block's sum-check (6 evaluation points of 3 multiplications against the measured
  product's 4 of 2). TO REFINE against a measurement: Akita's basis-8 Stage 1 alone is 4.8 ns a
  digit at 2^24 and 9.1 at 2^20, against 7.4 ns for 2.25 products, so small tribit blocks may be
  underpriced. Effects: the recovery transaction -14% plain and -5.0% with zero knowledge
  (0.119 s to 0.113 s); Poseidon in the merge -11%, so BLAKE3 is the dearer by 37%.
- `tx_parts` gives a transaction's parts, of which `tx_work` is the sum. Two paragraphs had
  shares that did not sum to their totals, from a whole step's prover and accumulation prover,
  an accounting from before a step became one witness: the recovery paragraph's "steps" (the
  fold is the larger part, 0.0613 s of 0.113 s, not the smaller) and the device statement's
  merge share (91.9%, not 99%). A guard written from the same stale quantity as its sentence
  certifies nothing: both guards had passed.
- The Booleanity projection is framed as an optimization where zero knowledge is not needed.
  It is not always cheaper: for a Tachyon transaction of two tachyactions the projection row
  is 170 ms and the sum-check row 71 ms, since the projection's verifier, in each merge, scans
  3.1 million coefficients. Of the 73 ms that zero knowledge adds to a recovery transaction,
  about 8 ms is the sum-check in place of the projection; the rest is the mask.

**The transcript chain.** Its last block must be shorter than 64 bytes (an empty block after a
transcript of whole blocks), so that the last call is domain-separated from the others by the
compression function's length input; that rules out length extension, since an output on a
short block is never a chaining value (the user; the BLAKE3 paper's §2.2). The first call's
key is fixed and can be a 32-byte domain separator. The page gives no example string, at the
user's wish, until the protocol is defined.

**No canonicity check on a transcript word** (the user's argument). The merge had checked each
prover-supplied word hashed by BLAKE3 to be below q, at 22 digits. Soundness needs only that
the hashed bits determine one field element, which the linear form of the bits gives. A second
representation of a value is a second query for the same message: no grinding advantage, and
behind a proof of work it needs its own nonce. Canonicity matters where equal field values are
taken to mean equal bit strings, as in the static cap. The check as the model had it was also
unsound (one relation on two 64-bit values modulo q admits a wrap). Effects: BLAKE3 in the
merge -2.3% (dearer than Poseidon by 35%); a step of 2^21 digits holds 11 Zoodles actions where
it held 10. TO CHECK before the migration branch builds on it: that the static cap's condition,
cap limbs in [59, q), suffices for its comparison of 64-bit limbs, which has the same shape.

**α stays at 48** (the user). Each doubling adds a bit to a masked coordinate: the wallet's
response goes 54.6, 57.0, 59.5 kbytes at 48, 96, 192. What bounds α is that the model's masked
bounds are looked up in the estimator's certified ladder, which ends just above what 48 needs
(the model stops at 96 with "beyond the estimator's ladder"); moving it means a pipeline run.

**Open, for the user:**

1. The soundness page's Lemma B3 and the limb terms in Theorems B and B′ describe the spike's
   reading of a Pasta value through linear claims. With arithmetic in a larger field a circuit
   technique, they are not Kishu's obligations. Theorem B for a witness of mixed widths is
   still to write, now on committed values.
2. Whether the Booleanity projection can be made zero-knowledge at all. It reveals integer
   inner products, which a field mask cannot hide; not examined against the draft.
3. The nonzero's rate (2 or 4 word multiplications) is derived, not measured, and a word counts
   as one entry on the assumption of a layout with a word's bits in a row, which has not been
   reconciled with ordering the witness by width.
4. The model prices each digit at its own width's rate and has no notion of the range check's
   blocks.

Scratch under `work/`: the scripts that made each pass (the sweeps, the two page splits), the
probes `alpha-probe.py`, `zk-share-probe.py`, and `qk-merge-probe.py`, which run the model in
a namespace and rewrite the page's generated files as a side effect, and the headless-Firefox
test page for the plot.

## 2026-11-29, 20:50 UTC: doodads, and what is open on dibits

Branch `naming-consistency`, PR #10 (a draft). The user pushed at 24ea50e83125; four commits are
local past it (tip b1c42038b6cd), tree clean. The PR's description is still the one from the first
third of the branch; rewrite it after the next push (the live text equalled the posted copy at
19:27 UTC).

**Committed since the last entry.**

- The table's merge column and the hover text name each family's unit (`MERGE_UNIT` in the
  model): digits for Kishu, ANDs for the three Flock families (a recursive row's "witness bits"
  are its AND gates), bits for BitZ, gates otherwise.
- The table's width limits were on columns 9 and 10, the text columns before three numeric ones
  were added; they are on 13 and 14.
- **Doodads** (the user's name): a unit of about ten word multiplications. The rule of thumb, in
  the user's form: **a digit costs one doodad for each of its bits plus one for the digit, or
  six for the digit with zero knowledge; a product term costs 5/3**, which covers its
  coefficients. With the term at 5/3 the rule is within 2.5% of the model's cost for every
  transaction circuit (it was 7% to 35% low with the term at one, by how much of a circuit is
  hashing). The guard `digit_cost_rule` holds each digit width, a BLAKE3 compression, and a
  Keccak permutation to within a twentieth. "Writing Kishu Circuits" states costs by the rule
  only.

**TO DO, the user's instruction: use doodads in place of digits wherever digits were a proxy
for cost, with every whole circuit's doodads rounded to an integer** (the 5/3 itself stays a
fraction). Not started. What it needs:

- The model does not track a circuit's bits of information. A circuit's doodads are (total
  bits of its committed values) + (its digits, or six times them with zero knowledge) + 5/3 of
  its product terms. Total bits = digits + dibits + 2 tribits. The PIOP tuples carry only the
  range check's surplus products, dibits + 2.25 tribits. The clean way: a fifth part of a PIOP
  tuple for a word's bits beyond one a digit, beside `word_range_products`; `piop_word_mults`
  and `piop_range_word_mults` then have to take the fourth part by index, not `sum(rest)`.
- Step lengths and capacities stay in digits, since a step holds digits.
- Candidates to restate: a BLAKE3, BLAKE2b, or Keccak compression; a Poseidon permutation; a
  Pasta multiplication by each route; a Sinsemilla chunk; the recovery circuit; the two cost
  tables; the "Differences from Ragu" list. My suggestion was to leave the frontier table's
  merge column in digits, as a size; the user has not ruled on that.

**The distribution of widths** (probe `work/digit-widths-probe.py`, by differencing model
runs): the applications are bimodal. Recovery is 85% to 88% tribits; Tachyon 54% to 70%; the
hash circuits (Merkle path, leanSPHINCS, preimage, Zoodles) 98% to 100% bits. **Dibits: zero to
four in any application.** They arise only as a word's two-bit remainder, and no word in the
model has one. A two-bit carry of a three-addend addition could be a dibit (112 in a BLAKE3
compression, a third of a percent).

**OPEN: the user wants to get rid of dibits, and the wallet is in the way.** The hardware
wallet's device vector holds its sum-check mask elements as dibits at the 147-bit floor, 33 a
value, chosen as the widest digits that keep its masked matrix at 1,024 rows, judged by the
vector's exact ℓ2 norm with a dibit's magnitude taken as 2, which is the BALANCED alphabet. The
Kishu pages now commit dibits unbalanced, in {0,...,3}, magnitude 3. Tried: with the magnitude
corrected to 3 (and 32 dibits a value), the model no longer finds dibits admissible at 147 and
falls back to bits, 64 a value: the device's vector goes from 19,840 to 23,312 digits, its
response from 54.6 to 61.2 kbytes, its QR transfer from 55 to 61 s, and the guard
`device_element_widths` fails. That change is NOT committed; it is saved as
`work/wallet-unbalanced-dibits.patch`, and the tree is as at b1c42038b6cd. So as committed, the
wallet's figures are computed under the old convention while the Kishu pages state the new
one. The user asked whether there is a workaround for the wallet circuit alone, even an ugly
one; to answer next.

**Removing dibits: the conclusions so far** (2026-11-29, after the entry above; nothing here is
on a page or in the model yet).

*The workaround for the wallet.* Hold the wallet's sum-check mask elements in TRIBIT positions,
and have the honest wallet use only the values -2 to 1 in them. A tribit is committed balanced,
in {-4,...,3}, which contains the balanced dibit's {-2,...,1}. So a balanced dibit needs no
width of its own: it is a tribit position that an honest prover keeps small. The wallet's
vector then has the norm the model already assumes (magnitude 2 for those digits, 33 a value),
and its committed figures stand: 19,840 digits, 1,024 rows, a response of 54.6 kbytes.

*Why that should be sound, and its effect on the wallet's zero-knowledge argument.*

- Those digits are the wallet's own mask, randomness that it chooses. Soundness needs only
  that the committed digits determine a field element, which any tribits do. A wallet that
  used the full alphabet would have chosen a different mask and gained nothing.
- The norm that the commitment's security rests on is checked on the masked response z, not
  on the witness. A wallet whose witness was larger than it claimed would produce a response
  that fails that check, or would have to be rejected more often.
- Zero knowledge is the wallet's own interest. The rejection sampling gives the right
  distribution when the witness is as small as the mask's width was chosen for, and an honest
  wallet's is. So the small alphabet is a promise that the honest prover keeps for its own
  benefit, not a constraint that anyone enforces.
- The general point: sizing a matrix by a vector's exact ℓ2 norm was always a statement about
  the honest witness, and a range check was never what delivered it. This is the mirror image
  of the argument for committing narrow digits unbalanced: there, a narrow digit may sit
  anywhere inside the wide alphabet, since security has to cover the whole box; here, an
  honest prover may use less than the whole box, since nothing requires it to fill it. A
  width is only the degree of a range check.
- TO VERIFY before relying on it: that the zk note (its sections 3 and 4.2) places the norm
  obligation on the response alone, with nothing that bounds the witness's digits by their
  declared alphabet; and that the hiding padding's sweep, which fixed 1,024 rows, does not
  depend on the mask elements' declared width. Not re-read against this use.

*Its cost.* Each such digit is range-checked as a tribit, 3.25 products where a dibit took 2:
the mask elements times 33 digits times 1.25 products more of the wallet's online work.
Expected to be a percent or two of 0.22 ms; not run.

*What dropping dibits from Kishu then changes.*

- Two widths, bits and tribits: one threshold in a circuit's definition, and one block in the
  range check, with tribits at the padded end as now.
- The constant digit is the first bit, committed as 1; the shift's constant s_j is absorbed by
  adding it to that entry, and the "1 or -3" case goes.
- The range check loses R_4, its sum-check, the second values s_4 and t_4, the condition that
  keeps tribits out of the dibit block, and the paragraph on what a compiler does when it
  fails.
- The rule of thumb loses a case: a bit is 2 doodads and a tribit 4 (7 and 9 with zero
  knowledge).
- A word's two-bit remainder becomes two bits. No word in the model has one, so no
  transaction figure moves. The two-bit carries that could have been dibits stay bits, which
  is what the model already has.
- In the model: `RANGE_PRODUCTS`, `word_digits` and `word_range_products` (the remainder
  rule), the wallet's `element_widths` and its guard `device_element_widths`, whose text says
  "balanced dibits at the 147-bit floor".
- On the pages: the three Kishu pages, the hardware-wallets page (which says "balanced
  dibits"), and the soundness page's statement of the range check for a mixed witness, still
  to write, which becomes a statement for two widths.

*Why not simply use bits in the wallet.* Tried: with dibits committed unbalanced the model
falls back to bits, 64 a value, and the response grows from 54.6 to 61.2 kbytes, 12% more on a
QR link that is already the constraint. The tribit-position workaround avoids that.

**Other findings of the session, not yet acted on.**

- The frontier table shows hash-based families in both the stand-alone page and the book's
  build (27 rows by default, 14 with the lattice families off); the user's report of their not
  showing was not reproduced.
- `work/rule-fit-probe.py` compares the rule with the model for every application.
- The global shell-quoting memory would gain a rule, one here-document to a command; it was
  not written, because that file is a link into another repository. The user has not said.

## 2026-11-29, 23:02 UTC: two widths, the wallet at a tail bound, and doodads on the circuits page

Branch `naming-consistency`, PR #10 (a draft). The user pushed at 24ea50e83125; everything since is
local, tip d2c77378fa94 before this entry, tree clean. The user is reviewing the dibit removal, so
nothing below it is rewritten: every change is a new commit. The PR's description is still to
rewrite after the next push.

**Dibits are gone, and tribits are first** (the user's rulings). A witness has two widths,
tribits at [0, θ) and bits at [θ, N), one threshold. The first digit is a tribit of value one,
so w'_0 = -3 always and the shift's constant is absorbed by adding -s_j/3 to the first entry.
The range check has one block, the first 2^ℓ positions with 2^ℓ ≥ θ, and two claims; the
block depends on the number of tribits alone, not on the padded length. A circuit whose only
tribit is the constant digit has no tribit claim, since constraint 0 fixes that digit. A
word's two-bit remainder is two bits: one word in the Zoodles spend had one (37,300 to 37,301
digits), nothing else moved. The rule of thumb is 2 and 4 doodads, 7 and 9 with zero
knowledge. The soundness page's statement for a witness of both widths is still unwritten.

**The wallet's vector, as a specialization of the zk protocol** (the user's framing). The
secret vector is s = (w, ρ, g): the circuit's witness (the leaf's bits), the hiding padding,
and the digits of the sum-check masking coefficients. The last two are the zero-knowledge
layer's own randomness. No claim of the range check covers g's digits: the Booleanity weight
is an interval, so a position outside it and outside the block is simply under no claim.
Soundness needs only that the committed digits determine each coefficient, which binding
gives, by the norm check on the response; the zk note's sections 3 and 4.2 put every range
and norm obligation on the response's digits, never on s. So g's digit set is the zk layer's
choice, not a width of Kishu.

- The sum-check rounds are counted over the whole vector, mask digits included: 15 at the
  147-bit floor, 120 coefficients, where the model had 14 and 112 (a generosity, fixed).
- The mask's width is set for a bound on the honest vector's norm. The leaf's bits stay at
  their worst case. The padding and the coefficients are taken at a bound that their squared
  norm exceeds with probability at most 2^-128: a Chernoff bound from the exact distribution
  of a coefficient's squared digits (a digit DP over the representatives of least absolute
  value), computed in the model. The wallet checks the bound; the failure is a term of the
  statistical error, like the note's 14σ cut. It is NOT a resampling step with a real failure
  rate: that would condition the padding and the masks on a norm event, and a test on the
  actual ‖cs‖ would bias the published challenge by the secret.
- The base is the one of least response among those keeping 1,024 rows: base 5 at both
  floors, 28 digits a coefficient, because its norm brings a coordinate from 22 bits to 21.
  At 147: 19,504 digits, 51.2 kbytes (it was 54.6 with balanced dibits and the miscounted
  rounds). Base 8 would be 51.7 kbytes and base 7 52.0, both at 22 bits. `--figures` lists
  every base tried at each floor (`DEVICE_VECTOR_CANDIDATES`).

**Doodads on "Writing Kishu Circuits".** The model has `doodads(digits, piop, zk)`: a
circuit's tribits are read off its range-check products (only tribits have any), so no fifth
PIOP part was needed. The page gives doodads wherever digits stood for cost, and keeps digits
where they say how much of a step is filled. The costs table has doodad columns, sorted by
doodads under a guard. A BLAKE3 compression is 41,221 doodads (97,941 with zero knowledge);
the recovery circuit 12.3 or 25.9 million by the fingerprint or limb route.

**Curve operations, PROVISIONAL** (the user's request): tables for incomplete and complete
addition and for fixed-base (full-width, short) and variable-base scalar multiplication, in
doodads by both routes, linked to the Halo 2 book. Counts from the recovery-circuit estimate:
3 and 15 field multiplications an addition, 21 a bit of a variable-base multiplication, a
three-bit window's selection as four committed product bits with the point's coordinates
committed. Every addition inside a scalar multiplication is complete; no Zoodles circuit uses
incomplete additions (the user). A guard holds the counts to within a twentieth of
`RECOVERY_MULTS`.

**Found and not yet acted on.**

- The recovery circuit in Kishu's digits charges `RECOVERY_MULTS` multiplications and nothing
  for its fixed-base windows' selections: 425 windows at 174 digits, about 74,000 digits, 2.5%
  of the fingerprint-route circuit. A generosity; the user has been told.
- `device_vector` passes the default challenge weight to `masked_log_beta_inf_l2` at every
  floor, where the response's width uses the floor's own. It matters only at the 165-bit
  level; not checked.
- About forty sites in Kishu's code name `LatticeVariant.PASTA_Q64` where they mean the 64-bit
  commitment modulus (the user asked why). The fix: key what depends only on the modulus by
  `Modulus.Q64`, and give `KISHU` its own entries in the tables it shares. Not done; the user
  has not said to.
- A general Kishu step's mask is sized for DIGIT_MAX √N, every digit at magnitude 4. With the
  threshold in the circuit's definition the worst case is exactly 16θ + (N - θ), so a step of
  hashes, nearly all bits, could take a mask up to two bits narrower. The user's idea, asked
  as whether the wallet's approach helps zero knowledge in general; not modelled.
- Two bits in one tribit with a degree-two XOR: none exists. A quadratic that vanishes on the
  graph of XOR over an encoding {t_0, ..., t_3} forces the encoding to be an affine image of
  {0, a², b², (a + b)²}, with (Z - X - Y)² = 4XY, and the least such set, {0, 1, 4, 9}, needs
  ten consecutive values.

Scratch under `work/`: the scripts of each pass (`drop-dibits-*.py`, `wallet-*.py`,
`doodad*.py`, `curve-operations.py`), and their logs.

## 2026-11-29, 23:52 UTC: selections costed limb by limb, and wide fixed-base windows

Branch `naming-consistency`, tip 080961b73998 before this entry, tree clean, all local past the
user's push at 24ea50e83125.

**Selecting a fixed point was mis-costed, and is corrected.** A coordinate of a curve point is
a 255-bit value, which one constraint in the 64-bit field cannot pin. The model had a
Sinsemilla chunk's coordinates as one constraint each (961 terms), and charged the recovery
circuit nothing for its fixed-base windows' selections. `selection(window_bits)` now costs a
selection limb by limb: the subset products within each half of the bits committed, the two
coordinates committed, and 18 limb constraints, each with a term for every nonempty subset of
the smaller half times a linear form in the other half's subsets, and a nonzero for every
subset of all the bits. A Sinsemilla chunk is `selection(10)`: 222 digits, 610 terms, 18,612
nonzeros, 5,151 doodads (it was 4,074).

**Large linear combinations are counted precisely** (the user: the 5/3 is a heuristic). A PIOP
tuple has six parts; the last two are the terms and nonzeros of constraints with very large
combinations, at one doodad a term and a fifth a nonzero. Both cost-model descriptions say so.

**Fixed-base windows are wide in Kishu, and evenly divided** (the user's intuition, confirmed:
1.5% and 3.1% cheaper than equal windows with a short last one). The model chooses the number
of windows by cost with zero knowledge, for each scalar length and route: a full-width scalar
in 26 windows by the fingerprint route (21 of 10 bits, 5 of 9) and 23 by the limb route. The
recovery circuit in Kishu takes them: 10,075 or 9,850 field multiplications where the
estimate has 14,500 at three-bit windows, which the other arithmetizations keep. The circuit
is 2.2 or 4.2 million digits (it was 2.9 and 5.9), and the zero-knowledge recovery transaction
0.0918 s (it was 0.113), in a step of 1.5 x 2^21 digits. `--figures` lists the candidates.

**The circuits page**: the costs table comes before the sections that derive it, sorted by
doodads without zero knowledge, with rows for a multiplication in the 64-bit field, BLAKE2s,
and Keccak-f[1600]; "Conventional hashes" (with SHA-3) and "Poseidon" are sections; the curve
tables say "zk" and "Field muls", short multiplication first.

**Open.** The other arithmetizations' recovery circuit keeps three-bit windows; whether they
would gain from wider ones belongs with the queued page on their assumed optimizations. The
fingerprint route's selections are costed limb by limb, as the limb route's are; under the
fingerprint route a coordinate could be an expression reduced modulo each random prime, with
no limb constraints, which is not modelled. The items listed in the previous entry stand.

## 2026-11-30, 03:43 UTC: the work divided into three pull requests; the wallet on devices

**Three stacked pull requests, all drafts**, where there was one. No commit was rewritten:
only branch names moved.

- PR #10, branch `naming-consistency`, 23 commits to a0a14cfd3094: the naming survey, the model's
  keys as enumerations, the families renamed, guards, the "claim" sweep. Based on main.
- PR #11, branch `kishu-arithmetization`, 22 commits to 24ea50e83125: Kishu's pages split in three,
  the arithmetization redefined, the range check restated, and the model changes with them.
  Based on #10's branch.
- PR #12, branch `kishu-costs`, the rest: doodads, two widths, selections and wide windows,
  the wallet. Based on #11's branch. Work continues here.

They merge in that order. Three late naming edits (the Proof Systems page's link to the
vocabulary, the native ring's definition) are in #12 by date though they are #10's by subject;
moving them would have changed the hashes that these notes cite. A local branch `naming-terms`
at a0a14cfd3094 is a leftover of the split.

**Since the last entry, all in #12.**

- The Boolean circuits of the Flock rows and BitZ take wide fixed-base windows too, by the
  same method, capped at 14 bits because a count of AND gates does not see the XORs that
  assemble a coordinate from a large table. The recovery circuit is 1.14 billion AND gates
  (it was 1.73) and 5.8 million in BitZ (it was 8.0). The arithmetizations over prime fields
  keep three-bit windows, and the page says that they are not optimized.
- "Selecting a fixed point" is a section of the circuits page, with its cost by table size and
  a qualitative comparison with Halo 2's lookups: a lookup's cost is flat in the table's size,
  a selection's grows with it, and every selection pays for its whole table. The recovery
  circuit's 160 Sinsemilla chunks pay 589,824 doodads for one table, 5.9% of the circuit, the
  only table used many times; so a lookup argument would gain little, and is not modelled.
  Pasta arithmetic in Kishu is cheaper than under Ragu's commitments, only not to the extent
  that bit operations are (the user's correction).
- A doodad is about 3.5 ns on one core.
- A failed check of the wallet's norm bound is reported as a likely implementation error, not
  resampled (the user).

**The wallet's memory, and devices** (the hardware wallets page). The model counts what the
wallet holds, as an estimate: the mask 51 kbytes, the witness 3, two commitments 16.4, working
buffers 24.6, and the sum-checks' tables 786 in a prover with memory to spare. A device with
less streams the sum-checks' first rounds, a pass over the vector each. One that cannot hold
the mask keeps a seed and expands it three times: to commit, for the rejection test, and to
write the response out. The page takes memory before any device time.

- Keystone 3 Pro: MH1903, 1 MiB of SRAM (the user), 200 kbytes ASSUMED free; the mask held,
  3 rounds streamed, 0.081 s online; transfer by QR code, 51 s.
- Trezor Safe 3, 5, and 7: an STM32U5 with a Cortex-M33, costed at the secure element's rate
  scaled by the clocks, 160 MHz over 63, 7.6 million word multiplications a second; 200 kbytes
  assumed; 0.11 s online. The exact parts and their memory are not confirmed.
- Ledger Nano Gen5 or S+: the ST33K1M5, the chip that the benchmark measured, with 64 KiB of
  user RAM shared with the operating system. The wallet's least need is 44 kbytes, with the
  mask from a seed and every round but the last streamed, 1.2 s. Likely ruled out; its route
  is the hash-based signature.

The CAPSS page claimed that a device could sign with CAPSS where it could not make a Kishu
leaf. Its signer's trees are 131 kbytes at the page's own count, more than the leaf's least,
and the page now says so. That count of leaves is not checked against the CAPSS paper.

**Open, added here.**

- The transaction a wallet user would make, the host's recovery statement with the wallet's
  leaf folded in, is not an application of the model. The leaf needs a merge of about 1.2
  million digits, which does not fit beside the recovery circuit in its step. The user chose
  the memory count first; this is next.
- The zk note's batch of precomputed candidate masks is not in the memory count: four seeds
  and four commitments would take the Ledger's least need to about 60 kbytes.
- The earlier entries' open items stand.

## 2026-11-30, 05:19 UTC: the stack merged; a follow-up for notes under one key

PRs #10, #11, and #12 are merged. The entry above was written before the merge and was not in
it, so it arrives with this follow-up, branch `shared-ivk`.

**Several notes under one incoming viewing key** (the user's idea). The authorization up to
ivk is proved once, by a node that passes ivk in its header to the notes' nodes, so the link
costs nothing. The key's part of the recovery circuit: four of the seven BLAKE2b compressions
(the key derivations and the internal rivk), the BLAKE3 compression of the quantum key,
Commit^ivk's 51 chunks, and two fixed-base multiplications, [ask] G and [rivk] R; four of the
six reductions. A note's part is the rest. In Kishu the key's part is 20% of the circuit.
`recovery_key_units(field)` gives it in every arithmetization; for the prime fields its share
of the bit logic is from the estimate's Pasta gate counts. The page has `recovery_shared2` and
`recovery_shared4` as applications, and `ironwood_zoodles4` takes its inputs to be under one
key. Four notes: Kishu with zero knowledge 0.316 to 0.272 s, Flock 351 to 314 s, BitZ no
change, which is NOT explained (perhaps the same number of steps; to check). Notes to one
diversified address also share [ivk] g_d, not counted.

**A lesson.** A first version registered the applications only for the length of a measure
and removed them. `best_for` appends each measure to `tx_checks`, which the page's self-check
replays in the browser, so the page's data named an application it did not have, and the plot
did not render. The model's check passed: nothing runs the page's script. That is the case for
the queued structural check.

## 2026-11-30, 05:30 UTC: a recovery transaction that takes in a wallet's leaf

Branch `wallet-handoff`, on top of `shared-ivk` (PR #14).

The application `recovery_wallet` (the set `WALLET_HANDOFF`, DATA.wallet_handoff) is the
transaction that a hardware wallet's user makes: the host's Recovery Statement with the
wallet's leaf folded in. The circuit's units are the recovery circuit's, whoever proves each
part. The handoff adds a step of its own, holding only the merge that takes in the wallet's
leaf with the circuit's accumulator, and the handoff's fold beside the host's own. The added
step is not charged the fingerprint route's per-step work. The page's script has the same
three changes as the model, since its self-check replays the measure.

In Kishu with zero knowledge it is 0.141 s in 2 steps of 1.5 x 2^21 digits, 54% more than the
recovery transaction alone (0.0918 s). The merge is 0.0468 s, since its sum-checks run over
the recovery circuit's digits, and the handoff's fold 0.0025 s. My guess beforehand was about
0.12 s, the sum of the recovery transaction and the device statement's merge; the merge of a
large accumulator costs more than the merge of a bare leaf.

Tried first and rejected: the merge in the circuit's first step. That lengthens the step that
the mask covers (1.125 x 2^22 digits) and comes to 0.166 s.

The handoff's fold is `fold_leaf`, over a whole step's digits, as the device statement's is.
The wallet's own vector is 19,504 digits, far shorter, so the figure is an upper estimate; a
fold sized for the wallet's vector is not modelled.

## 2026-12-01, 01:31 UTC: the 3D plot, wheel handling and axis titles drawn by the page

Branch `plot-view-controls`, from main at the merge of PR #15: three commits, all in
`pareto-template.html`. The first is the orthographic wheel handler, cherry-picked from the
branch `kishu-q32`, where it was written and where the notes entry describing it is; that
branch still holds its own copy of the commit, to be dropped when it is rebased.

**The wheel handler serves both projections** (`listenForWheel`). Scaling the scene about its
centre is the same picture under perspective as moving the camera, so the zoom's state is the
scene's scale under both, and the projection toggle carries it. Constants are `WHEEL_*`,
`ZOOM_*`, `ROLL_*`.

- The eye is put at one distance at every render (`eyeAtDistance`, `EYE_DISTANCE`):
  1 / tan(pi / 8), where the perspective projection shows what the orthographic one does at
  the scene's middle, times 1.05 (`EYE_BACK`, the user's by eye). Nothing else moves the eye
  nearer or farther now.
- The scene is first drawn at 0.85 of the plot's height (`FIRST_SCALE`); the zoom limits and
  the text sizes are relative to that.
- **Plotly's drag mode.** Left to its default, Plotly picks the drag from the camera given at
  each render: the turntable if the camera's up is within about 2.6 degrees of vertical, the
  ORBIT otherwise, which the user dislikes intensely. Under the turntable it animates a
  tilted camera upright over half a second at every render, but writes the corrected camera
  back only above that threshold; so a view rolled a little swayed at each render. The page
  asks for the turntable by name and draws upright, unless the reader chose the orbit from
  the mode bar, which is kept, with no notch.

**The axis titles are the page's own** (`placeAxisTitles`, `axisEdges`, `styleAxisText`,
`requestAxisText`). Plotly (gl-axes3d) moves an axis's text off the axis's middle along the
other two scene axes, by a pad indexed by the axis moved ALONG, so three pads are shared by
three texts, and the move is in the scene, not on the screen. What was tried, in order:

- a larger pad: overlaps where the pad's axis points at the viewer;
- pads corrected from the projection matrices: right at most angles, but two texts sharing a
  pad cannot both be right, and under the orthographic projection a move in depth shows
  nothing;
- lines added above a title: Plotly's text is an outline traced from ink (vectorize-text;
  tags b, i, sub, sup, br only; no colour), so an empty or space-only line is ignored, and a
  first line needs a visible mark. It worked with a full stop but flickered as lines came
  and went;
- titles as elements over the plot: what is committed. Plotly's image export omits them.

A title sits at its axis's middle on the screen, 35 pixels (`TITLE_GAP`) beyond the tick
labels' anchor, at right angles to the axis, pointing at the axis's vanishing point under
perspective, with hysteresis on its reading direction. The tick labels are still Plotly's,
their pads corrected so that none is farther out than meant. Text grows with the square root
of the zoom. One case is left: an axis seen nearly end on is far shorter than its title (the
user: fine).

**Reading Plotly's state.** `scene.glplot.axes.lastCubeProps` (which edge each axis is drawn
on, and which way its text moves) and `scene.glplot.cameraParams` (model, view, projection)
are those of the frame last drawn. `scene.getCamera()` recomputes the view matrix in place.
So the restyle runs in an animation frame, after Plotly's own, once a frame.

**Testing.** Headless Firefox through selenium, a script that sets the camera, reads the
page's state, and saves a screenshot to look at. It caught stale matrices and showed which
line-padding variants moved a title. Tried by the user in Firefox, Chrome, and Safari, with a
trackpad and a mouse. Safari prompts to save a local page opened by a `file:` address (cause
not found; the files are ordinary); serving the built book with `python -m http.server`
works. Safari has a slight lag when rotating, left as it is.

**A working habit** (the user): a change to be judged in a browser ends the turn, since a
message sent while a turn runs arrives late and cannot be matched to a build.

## 2026-12-01, 03:00 UTC: Tachyon at its current revision; statements to write

Branch `tachyon-current`, from main at the merge of PR #18.

**The task** (the user): every circuit the model prices is to have its statement in the book,
the migration transactions' first. For Tachyon, link the Tachyon book's page and the source at
the exact commit used, and use Tachyon's current main,
b482fbf32fb9e3329754674460647dd921561fcc (2026-11-30), with statements AND model both there.
Scope for now: the six Tachyon statements that the unpublished statements file already has
(Output Bind, Output Action, Spend Bind, Spend Action, Action Merge, Fee Fuse), brought up to
date; no statements for Tachyon's per-note lineage steps. Queued after the existing types:
TransactionMerge and its Zoodles equivalent.

**Done, two commits.**

- Tachyon's steps re-measured. Tachyon now proves with Ragu itself, pinned at 7914b3b86037, where
  the old revision ran a mock. The count goes through a `counting` feature that a tracked patch
  adds to `ragu_pcd` (in the worktree `ragu-tachyon-pin`, branch `tachyon-pin-counting`), and
  the tracked tool `scripts/tachyon-gates`, copied into the Tachyon checkout. SpendAction 1,872
  gates and OutputAction 1,569, a Poseidon permutation more each; the others within 4%.
  CORRECTION: a window's point addition is three gates, where the model had two; that was
  wrong at the old revision too.
- The steps' fixed-base multiplications optimized for Kishu, Flock, and BitZ, by the user's
  rule: a circuit adapted to another proof system may be optimized again for it so long as it
  proves the same statement. Additions stay incomplete, as in Tachyon (the user: fair, since
  Tachyon's circuits are there to compare proof systems on a fixed circuit). Four tachyactions
  at the 147-bit floor: Flock 17.4 s to 7.07 s, Kishu with zero knowledge 0.121 s to 0.114 s.

**What changed in Tachyon's tree.** The stamp header is split in two: `Actions` (proven
actions at one anchor, no fee) and `Transaction` (the same with optional fee leaves, possibly
empty, with a bridge hash of its tachygram set). New steps: TransactionMerge, ActionLift and
TransactionLift (re-anchoring across an AnchorSpan), FeeSeed (no actions, zero fee), and
TransactionUnmerge (division of set polynomials). A simple transaction uses none of them:
its tree is still 3s + 3o + 2 nodes. Proving no longer rerandomizes; the publisher does, by
two fuses. The code documents each header's "Injectivity" and each step's "Soundness", which
is the source for the statements.

**For the statements, read and not yet written.** Changes against the old file: the action
digest absorbs the tachygram pair as its sum and product, so the pair is unordered; blinds
are 254 free bits and the randomizer alpha is the 254-bit decomposition of a digest; rcm is
held nonzero where a commitment is derived; the fee step derives its blind by a digest of
(pk, psi, rcm) and commits the maximum fee through a slack of MAX_MONEY minus it.

**The migration statements' review status** (checked in the transcript): Sapling, Orchard,
and Sprout were reviewed by the user, as tables of components and costs, not as formal
statements. The transparent P2PKH one was NOT reviewed. All need review again once written
in the specification's style.

**Ragu's fuse re-benchmarked** (the user's request), at 7914b3b86037, one worker, on mains, two
runs: accelerated backend 1.106 s and 1.100 s, reference 1.160 s and 1.127 s. Udon's AArch64
assembly is on by default there (`ragu_pcd`'s `asm` feature), where at 8109a41cc6b5 it had to be
asked for. The model has 1.46 s, at 8109a41cc6b5 without assembly. NOT applied: the model divides
the time by a fuse's 96 commitments, counted at 8109a41cc6b5, and Ragu's internals have changed
(27 native endoscaling steps where there were 25; profiles), so the count, the proof size,
and the gate budget are to be re-derived at 7914b3b86037 first, and all updated together.

## 2026-12-01, 03:46 UTC: Ragu re-pinned; where the times come from

Branch `tachyon-current`, continuing the entry above.

**Ragu's facts are read at 7914b3b86037**, the revision Tachyon pins (`RAGU_REVISION`; Tachyon's
is `TACHYON_REVISION`). What moved:

- The fuse: 1.10 s on one core, with Udon's AArch64 assembly, which is on by default there
  (1.46 s before, at 8109a41cc6b5 without it). A fuse is 98 commitments (96).
- The compressed proof: 7,268 bytes of payload, 7,296 with the envelope. It no longer carries
  its headers or the six online openings; the instance is 104 points and 17 scalars, with 48
  native and 45 nested rx polynomials (43 nested before). Ragu's own test pins that length
  (`encoded_length_is_a_function_of_profile_and_rank`), and the frontier model asserts that
  the size model reproduces it. The page still adds 64 bytes a header element to every row.
- The internal circuits' gates, from `crates/ragu_pcd/tests/internal.rs`. An endoscaling
  step is 437 gates a point over 256 (native) or 275 (nested), now measured from the last,
  shorter step, where it was derived.
- The Pedersen rows: the recovery transaction 6.72 to 5.06 minutes; four tachyactions 8.44
  to 5.91 s; Tachyon against Halo 2 per action 2.8 to 4.1 times (3.6 to 5.4).

NOT re-read: the sizes of Ragu's stages (`STAGE_VALUES`), on which the lattice rows'
accumulators are modelled. Ragu's tests pin new stage sizes that look different (a preamble
of 339 gates). Changing them moves every lattice row, so it needs its own look.

**For the next re-pin** (the user: make future updates easier, and add guards or figures for
unguarded prose wherever spotted). The two revisions are constants that the prose cites
through figures; `check_revision_links` fails the run if a link or a full revision in the
tracked text differs from them. About 25 of Ragu's numbers that the prose stated by hand are
figures. The regeneration chapter lists the steps after a Ragu change.

**Where the times come from** (the user: for comparability the other proof systems should be
assembly-optimized, or the page should say when they are not). The frontier table has a
"Time basis" column, from `TIME_BASIS` in the model: measured (BitZ), calibrated (Ragu with
Pedersen, the binary-field family, Boolean circuits over Akita), or modelled (Akita, Kishu,
WHIR, Plonky3). A section of that name gives each family's source and its optimization. The
lattice rows assume none: the model's rate is about that of plain scalar code. The user's
points: doodads already mark the Kishu pages' costs as not measured; making multiplications
the default unit would not help, since a modelled value would still be compared with a
measured one. STILL TO DO: measure the lattice commitment's inner loop with vector
instructions at the 64-bit modulus (a benchmark; tell the user first), and find out how the
Booleanity sum-check's figure and Akita's decider time were obtained.

**The private artifact** of the frontier page is now a pointer to the book's chapter (the
user's request).

**Statements** are to be written once and transcluded into both a Statements section and the
page of their protocol (the user).

## 2026-12-01, 07:57 UTC: Akita measured for the lattice rates; the recosting half done

PR #19 (a draft, branch `tachyon-current`) is open. This entry's work is on the branch
`measured-lattice-rates`, from it. The user's order for what follows: a measured rate for the
lattice commitment, Ragu's stage sizes at the new revision, the six Tachyon statements, the
migration statements, then TransactionMerge and a Zoodles equivalent.

**STATE AT THE END OF THE SESSION: the model is mid-edit and does NOT pass its check.** The
measured commitment rate is in `pareto-model.py`, uncommitted, and three guards fail (below).
The three Akita patches and these notes are committed. Finish the recosting before anything
else.

**Three measurements of Akita's code**, all one thread on mains, as tracked patches under
`scripts/patches/akita/`: 0004 and 0005 apply to the 147-bit worktree (there on the branch
`packed-range-check`), 0006 to the clone at 60b82bc30f4f.

1. The commitment at the modulus 2^64 - 59 (0006; Akita's `ntt_matvec` benchmark with a group
   added). Per digit committed, for digits of up to 8 bits, by (ring degree, module rank):
   (512, 1) 1.87 ns; (1,024, 1) 2.05; (512, 2) 2.42; (1,024, 2) 2.61. The model's count,
   (rank + log2(degree) / 2) x 2 word multiplications, gave 3.67 to 4.67 ns, so it was about
   twice too dear. The shape fits: 0.89 word multiplications for each unit of the
   transform's part and 1.55 a rank. 16-bit digits cost 11% to 23% more.
2. Narrow digits do not help: 1-bit, 3-bit, and 8-bit digits take the same time to 1%, and
   Akita's kernel for pre-decomposed digit planes is about 30% slower than the exact 16-bit
   kernel at this modulus. The number of small primes is set by the product's size.
3. The whole range check (Stage 1) by digit base (0005). Nanoseconds a digit at 2^20, 2^22,
   2^24 digits: base 4: 2.31, 2.28, 2.22; base 8: 9.05, 5.81, 4.73; base 16: 21.8, 20.6,
   21.3; base 32: 54.0, 52.9, 51.6; base 64: 105.8, 106.0, 106.4. Bases 4 and 8 have a path
   of four rounds from tables with the table built at a sixteenth; the wider bases get two
   table rounds, a quarter-size table, and whole product stages.

**A discarded run.** The first commitment run was 1.6 times slower; the user said the machine
was not on mains. `pmset -g batt` reported AC power before both runs, so it does not detect
whatever was wrong. Take the user's word as the check, and compare with a known figure.

**Digits stay three bits wide** (the question was whether wider digits pay, since the
commitment is flat in the width). Per bit of a value digit, with commitment, bit image, range
check, and under zero knowledge the mask: base 8 is 3.3 to 4.7 ns plain and 9.0 to 10.4 with
zero knowledge; base 16 is 6.6 and 10.9; base 64 is 18.5 and 21. The Akita paper's section
2.3 and its book's `how/optimizations.md` describe the range tree; the paper's footnote 10
says "For prover efficiency, we choose b = 8". A range check whose cost per digit does not
grow with the alphabet, a lookup argument, would change this; the user NOTED it as new
protocol work, not for now. TO WRITE (the user): a brief argument for tribits on the
arithmetization page, and a detailed one on "What Kishu is made of", with the measurements
as figures.

**The bit check is already free**, and stays so at any base: Akita's range image is the bit
image plus twice the digit, w(w + 1) = w(w - 1) + 2w, so Akita's tree can run on a table
that the constraint sum-check already binds, and the bits' Booleanity rides on the one
product every digit pays. With a base above 8, bits that share the wide block are no longer
skipped by the product stages (they zero only the first leaf).

**The mask's commitment** got DEARER by the measurement: its coordinates are 25 to 32 bits,
priced as two passes of the 16-bit kernel, and Kishu's masked matrix is rank 2 at degree
1,024. A digit of the recovery step, in word multiplications: its own commitment 5.6 plain
and 7.8 under the masked matrix (14.0 by the old count); the mask's share 51.8 (45.6). The
recovery transaction with zero knowledge is 0.0925 s (0.0918), and without 0.0286 s
(0.0336). Expected to be recoverable (the user: plausible): a kernel taking a 32-bit input
in one pass should cost about 1.4 to 1.9 times a narrow pass, by the step from 8 to 16 bits,
against 2.2 to 2.5 for two passes; Akita has no such kernel. The model keeps two passes,
and the page is to say that one pass is expected to cost less, as an extrapolation.

**The doodad rule** changes one constant, in the user's wording: a digit costs "its bits plus
a half, plus an extra five with zero knowledge". The doodad stays about 10.3 word
multiplications and a product term 5/3. A plain commitment is 0.55 of a doodad and zero
knowledge's extra 5.3; the user: fine as it is, what matters is the ratio of the two.

**What is left of the recosting**, in order:

1. `doodads()`: half a doodad a digit, or five and a half with zero knowledge; the rule's
   unit as (commitment + product) / 1.5; the guard `digit_cost_rule`'s text and test; then
   every place the pages state the rule or a digit's cost (2 and 4, 7 and 9, become 1.5 and
   3.5, 6.5 and 8.5).
2. The guard `mask_cost_factor`: compute the factors from the measured rates; Kishu's is 1.39
   where the text has 14/11.
3. The guard `f2_prover_more_than_gold_blake3`: the binary-field family's least prover is
   now 2.0 times Akita's over its 64-bit field with BLAKE3 (1.4); restate.
4. The prose that explains the commitment's rate as a count (the frontier page's "Prover
   commitment work", the made-of page's commitment section, the arithmetization page).
5. `TIME_BASIS`: Kishu and Akita's two variants at the 64-bit modulus become calibrated for
   their commitments; the section's table to match.
6. The range check's measurements as constants, with a guard that the model's 2.25 products
   for a tribit lie within the measured base-8 range, which closes "to refine".
7. The regeneration chapter and `scripts/akita-checkout.sh` for patches 0004 to 0006.
8. Percentages for the commit message from the figures saved before the change.

**Also found:** a comment in the model calls 23.7 word multiplications a digit "Akita's own"
rate; it is the model's earlier estimate. To correct.

## 2026-12-02, 09:32 UTC: the measured rate applied; doodads apart from the mask; windows chosen by the row

Branch `measured-lattice-rates`, from `tachyon-current` (PR #19, a draft). Seven commits past the
notes commit of the entry above; the tree is clean. The model passes, and the page's self-check
agrees with it in a headless browser. The branch has no pull request yet.

**The recosting is finished.** The eight steps of the entry above are done, over three commits.

- The commitment at the 64-bit modulus is Akita's measured rate, in place of the count. No
  lattice parameter changed: every row keeps its matrix, and only the cost attached to a
  (degree, rank) shape moved. The mask's factor on the commitment rate is computed from the
  rates in force: 1.39 for Kishu's rows from degree 512, 1.27 for its longest steps, which are
  at degree 1,024 without the mask, and up to 1.54 elsewhere.
- CORRECTION to the entry above: 16-bit digits cost 9% to 20% more than narrow ones, not 11%
  to 23%.
- The time basis of Kishu and of Akita at the 64-bit modulus is "calibrated".
- Akita's range check by digit base is in the model (`AKITA_STAGE1_NS`). The made-of page has
  a section "Why tribits", and the arithmetization page a paragraph that points to it. In a
  step that pays for the mask a tribit is the cheapest holder of a value bit at every table
  size measured; without the mask bases 4 and 8 are close. The user: the costs with zero
  knowledge are the ones that matter, so dropping dibits stands.
- The regeneration chapter and `scripts/akita-checkout.sh` cover patches 0004 to 0006.

**The doodad rule, as it ended** (the user's, after three rounds). The unit is a quarter of a
committed bit's cost, a little under four word multiplications, about 1.3 ns:

- a digit costs 3 for each of its bits, plus 1: a bit 4, a tribit 10;
- with zero knowledge a digit costs a half more, in any step (the masked matrix's rate);
- the mask costs 14 for each digit of the length of the step that is handed off, once for a
  transaction (`mask_doodads`);
- a product term costs 4.5; where coefficients are counted, a term 2.5 and a coefficient a
  half.

Every constant is within 3% of the model, and the guard holds each to a twentieth. What
decided the unit was that the counted term and coefficient came out at 2.54 and 0.52.

**Why the mask is apart.** The earlier rule charged zero knowledge to every digit of a circuit
("plus six"). That is right only for a transaction of one step whose length follows the
circuit. In general the masked matrix's rate falls on every digit of every step, and the fold
is paid once, over the handed-off accumulator, which is one step long whatever the step holds.
The share of the mask that falls on a circuit's digit is 14 divided by the number of steps
where the step length is tuned to the transaction, and nothing where a deployment fixes it.
An inner step pays the Booleanity sum-check either way, since the projection's verifier would
scan 3.1 million coefficients in the next merge. The costs tables' zero-knowledge columns are
labelled "less the mask".

**A Kishu row chooses its windows with its step length** (the user's product argument: for
each step length the cheapest sizing that fits, then the best over lengths, loses nothing; a
global choice made first can). Each application with fixed-base multiplications is sized at a
ladder of prices for a digit (`DIGIT_PRICES`, `ALTERNATIVES`), and a row takes the sizing of
least transaction work (`tx_choice`; the page's `txChoice`). Six of fourteen applications take
wider windows with zero knowledge at their best row, gaining up to 4.3%; the single recovery
transaction keeps the circuit's own windows. The ladder gives the convex hull of the trade and
can miss a choice strictly inside it. Only Kishu has the choice: the Boolean circuits and BitZ
are counted in one unit that is both size and work, and the prime-field families keep the
circuits' three-bit windows. The page says that a deployment would fix the step size and
likely the window size for a mix, and that the choice for each transaction stands in for that
(the user's wording).

**Corrected on the way.** Three hand-written leftovers that no figure covered: the proof-size
note's "2 word multiplications each"; the zk note's "1.0 to 1.33, 14/11 for Kishu"; and the
frontier page's "at least half a circuit" for a Kishu step's room, where the model's rule is
a sixteenth of the step. The hashes control is greyed at the 165-bit level, which has no rows
under an arithmetic hash because Poseidon's instances are at 128 bits.

**Open, in no order.**

1. The last step's sum-checks. The merge that verifies the fold has the last step's sum-check
   transcripts in its trace, which the aggregator receives, and a sum-check's messages are
   sums over the unmasked witness. The zk note's §3.1 has the remedy, masking coefficients in
   the committed vector, and the model carries them for the hardware wallet's leaf only. The
   cost is negligible; the description of a general step is incomplete. Inner steps do not
   need them.
2. The static cap of the recovery circuit's Merkle path is the next choice with two
   currencies (table entries against path hashes) that is still made once.
3. Reducing the cost of zero knowledge (the user wants to return to it). Of the recovery
   transaction's extra 0.064 s, sampling is 45%, the masks' commitments 40%, the dearer step
   13%. Candidates: precomputed masks (the zk note's §5.8; moves work off the critical path
   and adds some); a wider mask, if the estimator's ladder allows, since the page's α is 23%
   above the least; a one-pass product for a mask's coordinate; a faster sampler; the
   projection made zero-knowledge; a shorter mask by folding before masking, which is close
   to the zk note's §5.9 and not settled by it.
4. The estimator patch and the tracked estimates still carry a Goldilocks modulus, though
   Akita's 64-bit field is 2^64 - 59. Removing it should change no figure, since the model
   reads the 64-bit modulus's table.
5. A merge has not been expressed in doodads. With it, a transaction by the rule is its
   circuits, a merge for each step, and the mask; a guard could hold that sum to the model's
   transaction.
6. A diagram of leaves, steps, nodes, merges, and the fold (the user's request).

**Then, in the user's order:** Ragu's stage sizes at the new revision; the six Tachyon
statements; the migration statements; TransactionMerge and a Zoodles equivalent.

## 2026-12-02, 22:35 UTC: vocabulary, the book's presentation, and a tribit charged once

PRs #19 (Tachyon and Ragu at their current revisions) and #20 (the measured commitment rate,
the doodad rule, windows chosen by the row) are merged. This entry's work is on the branch
`book-improvements`, from main: pushed once at its eighth commit, with more commits since, and
no pull request yet (the user's wish). The repository has ONE remote now, `origin`.

**A tribit's range check is charged once** (a correction to what #20 merged). The model
charged a tribit one product for its bit image and 2.25 for the block, 3.25 in all. Those
together are the whole of Akita's range check at base 8, product stages and leaf, which
measures 4.73 to 9.05 ns a digit; the guard had compared the block's 2.25 alone with that
whole. Now a tribit's whole check is 2.25 products, 7.3 ns, and its bit image is not charged
again (the user: the 7.3 ns is fine so long as the Booleanity check is not charged twice).
The recovery transaction with zero knowledge is 0.0860 s (0.0922), and without 0.0219 s
(0.0283). THE DOODAD RULE: a bit 4, a tribit 7 (one for the commitment, three or six for the
range check); half more with zero knowledge; the mask 14 a digit of the handed-off step's
length; a term 4.5, or 2.5 and a half a coefficient where they are counted. The comparison of
digit bases had counted the leaf twice above base 2: without the mask base 4 is cheapest at
every table size, and with it a tribit still is. BLAKE3 now costs 62% more than Poseidon in
the merge (29%); its own cost did not move. It stays the default (the user): an arithmetic
hash is more exposed to cryptanalysis, and BLAKE3's cost is deployable.

**Vocabulary settled on this branch.**

- **Slice** for the frontier page's size-unit sense of "circuit": in a scheme whose steps
  have a fixed size, a circuit larger than a step is compiled into several committed
  witnesses of that size, each with an evaluation claim. Ragu calls each a circuit. A circuit
  is "divided" over slices, never "split" (split accumulation). Kishu has no slices, and its
  pages do not use the word (the user: a Kishu user should not need it). Node, step, and
  slice are defined apart, not as things that nest: a node is a vertex of the
  proof-carrying-data graph, which is a DIRECTED ACYCLIC GRAPH and not a tree; a step is a
  step of the accumulation scheme.
- **Step circuit** for what a Kishu step's nodes and merge are compiled into; the threshold
  between tribits and bits is the compiled step circuit's. A transaction's first step is
  "the first step", not "a leaf".
- **Digit plane** (Akita's term) for the base-8 digit positions of a mask's coordinates,
  which the zk note called slices. The survey has a section "Terms specific to Akita".
- Kishu HAS an arithmetization and is not one: it expresses circuits in an arithmetization in
  the style of BitZ, and commits witness values over Akita.
- STILL TO DO: "row" for a configuration of the frontier table is undefined, and the user
  prefers "configuration" (about 245 uses on the frontier page; not every "row" is one). The
  model's identifiers still say circuits, slices (of a mask), rows, and leaf; a baseline for
  an identifier pass was saved before the vocabulary changes and is now out of date, so take
  a new one. The other pages' size-unit "circuits" (the proof-size note has most).

**The book's presentation.** A figure of a Kishu transaction's nodes, steps, merges, and fold
on the made-of page, drawn by `scripts/structure-figure.py` (`--write` rewrites it in place;
plain checks it). Links whose text is their target's title are set in the headings' typeface
by the link preprocessor. The sidebar is in that typeface, with its spacing and weights
adjusted. `scripts/check-contrast.py` holds every theme to WCAG's contrast at the end of the
build, and the stylesheet overrides mdBook's colours where they fell short. Tables' titles
and lines are restyled. The badge reads DRAFT, on seven sections. The circuits page has a
table of the costs that follow a step's length (the mask and the fingerprint route's column
sums), and the two multiplication routes as subsections.

**Found and not yet done.**

1. A MERGE IN DOODADS. The model's merge is very regular: about 21 million doodads of its
   own at any step length, plus 5.7 for each digit in use in the step it merges. For four
   tachyactions the merges are over half the transaction. Proposed to the user and not
   answered: add those two constants to the rule, and guard that the rule's parts sum to the
   model's transaction.
2. The fingerprint route's cost for a step is about three times its column sums alone, since
   the model also charges three more transcripts and the extra instances' rounds. The
   circuits page's table has the column sums only.
3. Without zero knowledge the rule overstates a step that proves Booleanity by the
   projection, by about a quarter. The page does not say that the rule is for the sum-check.
4. Whether the model's merge is priced for two real inputs. It is Ragu's two-input fuse, but
   its description verifies "the child's" constraint proof, singular. In a user's chain one
   input is the bootstrap proof; in public aggregation both are real. Not traced.
5. A merge of accumulators of two step lengths is still not modelled, which bears on public
   aggregation.
6. The made-of page's "Digits and constraints" paragraph is too long; a three-paragraph draft
   was shown to the user and not applied. Its assumption that a word's bits lie in a row has
   not been reconciled with ordering the witness by width.
7. From the entry above, still open: the last step's sum-checks need masking coefficients;
   the recovery path's static cap is chosen once; the Goldilocks modulus in the estimator
   patch; ways to cut zero knowledge's cost.

**A new consideration** (the user, on an advisory of December 2026 from the NSA, "Immediate
Actions to Push Toward Post-Quantum"): the migration work matters more. The advisory's suite
is ML-KEM-1024, ML-DSA-87, and SHA-384 or SHA-512, with hash-based signatures for firmware
only. Two candidates follow for the study, neither costed: a spend authorized by ML-DSA and
verified in a Kishu circuit, since that is what hardware will sign with; and SHA-512 as a
priced hash. The book should also say why a proof's floor may be lower than a key
agreement's.

**Then, in the user's order:** the migration statements (Sapling, Orchard, Sprout, and the
transparent one, which is unreviewed), each written once and transcluded; Ragu's stage sizes
at the new revision; the six Tachyon statements; TransactionMerge and a Zoodles equivalent.

## 2026-12-03, 06:18 UTC: configurations, the merge taken apart, and shapes of steps

Branch `book-improvements`, from main, with no pull request yet (the user's wish). The model
passes, the book builds, and the frontier page's self-check agrees with the model.

**Vocabulary.**

- "Row" is "configuration" wherever it meant one: a family at one setting of what the family
  leaves open. The frontier page's lede defines it, and the naming survey has "family" and
  "configuration". A matrix's, a file's, and a table's rows keep the word.
- "Merge" is defined in the survey as two things: the succinct part of the verifier of each
  step taken in, and the accumulation verifier of Bünz, Chiesa, Mishra, and Spooner. It is
  the study's word. Ragu's book says "accumulation verifier"; Ragu's code says "merging" for
  an application's step, and Tachyon has `TransactionMerge`. Not to be renamed (the user).
- A "word" is a group of digits of at most 64 bits taken with the weights that assemble them
  into one value. It is one entry of a linear combination whatever the digits' order: the
  prover multiplies once for the word and spreads the result in one pass, which is not
  charged. A word of 64 bits is used only where wrapping does no harm.
- STILL TO DO: the model's identifiers that say circuits, slices (of a mask), and leaf, with
  a new baseline; the other pages' size-unit "circuits".

**The merge taken apart.** Of Kishu's merge under BLAKE3, by digits, the succinct verifier
of the step taken in is about two thirds with that step's commitment images, and the
accumulation verifier a third, nearly all of it the fold's sum-check transcript. Three
things were wrong in the costing and are corrected for Kishu:

1. A chain's first merge takes in a first step. One claim is owed, so there is no fold. It
   was charged a whole merge. It now costs 40% to 42% of one, and the step that holds it
   has the fold's digits as room.
2. The merge was described as verifying two inputs, with one succinct verifier priced.
3. The circuits page's table of a step's costs had no merge. It has the model's own costs
   for both kinds of merge, the mask, and the fingerprint route, at each power-of-two step
   length and one and a half times it (the user: exact figures in a table to interpolate,
   not rounded constants).

Kishu's multi-step transactions fall by 12% to 29% at the 147-bit floor; the single recovery
transaction, which is one step, does not move. NOT DONE: the other post-quantum families,
whose merges are charged in full (the user wants them done, and Ragu left alone, since its
two-input fuse is deliberate); a merge that takes in two steps, which is charged one
succinct verifier (only the wallet handoff has one).

**Why a merge is needed with one input, and when it is not** (the user's questions). A
step's proof leaves a claim about its commitment unopened. One such claim can be carried on
as the accumulator. A second forces a fold, or else what is handed on grows with the steps.
So a chain of s steps has s - 1 succinct verifications and s - 2 folds. A branch can run
two steps before anything must be folded, and an input to a merge can carry two claims.

**Shapes of steps, simulated** (probes, not in the model). Overhead beyond the circuits,
Kishu with zero knowledge at 147 bits:

- A chain and a tree cost nearly the same, since every step but the last is verified once
  whatever the shape. The best chain is nearly always two long steps, which has no fold.
- A comb whose tines are two steps (the user's shape), or a tree of folds over two-step
  leaves, has one fold for three steps. It beats the chain from eight recovery inputs up, by
  6% to 24%, and that holds whether a fold of four claims costs 6% or 31% more for each
  claim beyond two. The model packs chains only.
- Handing over every step's proof unfolded, with one fold outside any circuit, is cheapest
  for the user up to eight inputs, at about 3.3 to 3.9 kbytes of proof a step. It moves the
  succinct verifiers to whoever next needs a compact object, the aggregator, which then
  spends two to six times what the user saves. The user: whoever does that may be less
  cost-constrained. Two steps handed over unfolded is the case with no cost to anyone, and
  is what the corrected chain already does. A larger bound needs an aggregator measure on
  the frontier page, which it lacks.

**Akita's fold for several inputs.** Akita is a commitment scheme and not a folding scheme
(its paper says so). Its opening of a batch keeps the groups separate: each has its own
folded response, and the next witness is their concatenation. So the number of inputs does
not raise the norm; the number of blocks a response combines does. To bring n inputs back
to one step's length takes about n times the response's digit depth in blocks. With zero
knowledge the masked bound, 2^33.5 at 2^21 digits, is far above that at any fan-in tried.
Without it the matrix moves from degree 512 to 1,024 for steps up to 2^23 digits. TO CHECK:
the same count gives 2^16.6 for a fold of two, where the model's unmasked bound is 2^14.7,
which would raise the commitment's cost without zero knowledge by about 9% at those steps.

Measured (`scripts/akita-group-batch.sh`, patch 0007, `estimates/akita-group-batch.tsv`):
for 1, 2, 4, and 8 equal groups of 2^20 over the 64-bit field, proving takes 233, 335, 468,
and 787 ms and verifying 3.1, 4.3, 6.0, and 9.5 ms on one core, a fixed part and about a
third of a single opening for each further group. The proof grows 5% from one group to
eight. The model does not read the file.

**Also changed.** The 165-bit level has a column in the table of cost models (block size
623, just under ML-DSA's level 3 at 638; a guard holds the calibration sentence). One
quantum algorithm is cited as exploiting module structure, at no threat to these block
sizes. Efficient list decoding is named as what knowledge soundness needs. "Digits and
constraints" is three paragraphs. The build checks the structure figure against its script.
The figure has two first steps feeding one merge.

**Decided or asked for, not done.**

1. THE LEVEL TO 170 BITS, block size 642, which conservatively meets ML-DSA's level 3 (the
   user). It needs the planner's pipeline rerun under a 170-bit policy, which the user
   starts, and the derived parts after it.
2. Check which of Kishu's and BitZ's ideas apply to the Flock schemes (the user).
3. A transaction that sends WITHIN the Ironwood pool under a post-quantum proof, with the
   migration transactions (the user was asked for it). It is the Ironwood migration's
   inputs with an Ironwood note commitment as the output. The user thinks Zoodles strictly
   better.
4. Price a merge of two steps, and let the model pack a comb.
5. The first-merge correction for the other post-quantum families.
6. The Dao–Kominers–Thaler bounds with BEEP: not blocked on knowledge soundness, since that
   paper has efficient decoders beyond the Johnson bound in characteristic above the degree
   bound. Rudra and Wootters (2013) is not subsumed by it as mathematics, and is superseded
   for proof systems. Not read past each paper's introduction.
7. The model could run the page's own script under Node for the transaction measure, in
   place of two copies and a self-check (the user's offer).
8. Sentences that speak of step counts or of the merges' share, where no figure or guard
   carries them, have not been swept since the costing changed.
9. From earlier entries, still open: the last step's sum-checks need masking coefficients;
   the recovery path's static cap is chosen once; the Goldilocks modulus in the estimator
   patch; ways to cut zero knowledge's cost; a merge of accumulators of two step lengths.

**Then, in the user's order:** the migration statements (Sapling, Orchard, Sprout, and the
transparent one, which is unreviewed), each written once and transcluded, with the send
within Ironwood; Ragu's stage sizes at the new revision; the six Tachyon statements;
TransactionMerge and a Zoodles equivalent.

## 2026-12-03, 13:15 UTC: the third level at 170 bits

Branch `level-170`, from main after #22 merged. One change: the frontier page's third level
is 170 quantum bits, block size 642, just above the 638 of ML-DSA-65's SIS instance, where it
was 165 bits at block size 623, just under it (the user: to meet NIST's Level 3
conservatively). The entry above lists what led to it.

**What came from the planner's run** (`scripts/akita-170-pipeline.sh`, four hours and
twenty-three minutes, nearly all of it the ℓ∞ width tables): the planned openings and
slopes; the compression cells, which now cover their maps with 1% to 11% of width to spare;
39 instances moving up a module rank; and the accumulation-width table for the 64-bit and
128-bit moduli. Against 165 bits the plan's proofs grow by 0% to 1.3%.

**The zero-knowledge layer.** The fold challenge's weight is 26. The masked matrix is
unchanged up to 1.875 × 2^24 digits and a module rank larger from 2^25 to 1.5 × 2^25.

**The wallet's padding** at the level is 780 bytes (the user: a little margin, and a round
200 bits for the primal attack, for two bytes over the least, 778).

**Still as at 165 bits.** The Pallas modulus's accumulation-width table is extrapolated from
147 bits; the estimator's run for it took five and a half hours at 147. The third compression
map's witness is not counted in the opening. Nothing at the level is measured.

**The three-map chain allows 170 bits and no more**: its weakest map certifies at 170.66. A
higher level would need a new chain. The fourth map, to 120 bytes, was sized for 165 bits
and does not reach 170.

A slip to avoid: a baseline of the model's figures was taken after the tables it reads had
been renamed, with its errors discarded, and came out empty. Take the baseline first, keep
the errors, and check that the file has lines before relying on it.

## 2026-12-03, 15:57 UTC: a hash that matches the 170-bit floor, half done

Branch `level-hashes`, stacked on `level-170` (PR #23, a draft: the third security floor at
170 bits, with two later commits that name it a floor and make the model's `FLOORS` all three).
Two stages of three are committed here. The model passes, the book builds, and the frontier
page's self-check agrees with the model.

**What the change is** (the user's design). The page's hashes control gets a third option,
"conventional hashes matching selected level only", which is to be the default. At the two
lower floors it is BLAKE3 as before. At the 170-bit floor it requires a hash whose digest and
state match the floor, for the transcript and for the application alike: BLAKE2b-384, or
SHA3-384 if a checkbox "SHA3-384 as 192-bit hash" is ticked. That checkbox replaces the
BLAKE3 or SHA3-384 toggle for the transcript; it is greyed unless the 170-bit floor is
selected, and off by default. "Conventional hashes only" keeps BLAKE3 throughout, at every
floor.

**Why BLAKE2b.** A tree's binding and a provable transcript at the 170-bit floor need 340
bits of digest and state. BLAKE2b has 512 bits of chaining value, and in Kishu a
compression is 3.4 times a BLAKE3 one, where a Keccak permutation is 12.6 times. KT256 would
be half of Keccak's. The reason is this study's own and not an advisory's suite (the user: we
make our own cryptographic choices), so SHA-384 is not offered.

**Done, stage 1** (commit "BLAKE2b-384 as a hash for the 170-bit floor's transcripts"): a
third policy at that floor, `LEVEL3_BLAKE2B`, whose transcript is hashed by BLAKE2b as
specified, one compression for each 128 bytes. The keyed Merkle–Damgård chain is BLAKE3's
arrangement alone. BLAKE2b's count in gates over a prime field is an estimate scaled from
BLAKE3's.

**Done, stage 2** (commit "applications under the 170-bit floor's own hash"): under a policy
whose hash matches the floor (`LEVEL3_MATCHING`), the hashes that this study chose are that
hash (`STUDY_HASH`): the rehashed commitment tree and its static cap, everything in Zoodles,
the migrations' trees, and the hash that stands in for Tachyon's Poseidon. Inherited hashes
stay: ZIP 2005's quantum key hash, Ironwood's seven BLAKE2b calls and Sinsemilla, the
device's statement, and a signature scheme's own. Trees stay binary.

Each hashed message has a layout (`MESSAGES`), so its calls are counted at the hash's block.
The user's rulings: a digest is 32 bytes under BLAKE3 and 48 under a 384-bit hash; a key is
32 bytes at every floor, a note's randomness included; a note's rho is 32 bytes, quantum
Faerie gold attacks being outside the threat model; an epoch nullifier's epoch is outside
the message under BLAKE3 and inside it under a 384-bit hash. So a note's commitment, the
payment key, the value, rho, and the randomness, is 104 bytes and two BLAKE3 compressions,
and 120 bytes and one BLAKE2b call. The static cap's entries are six limbs at 48 bytes, and
its depth is chosen for each hash (`kishu_cap_levels`). A tachygram is 384 bits under such a
policy. Applications, Kishu's constraint work, and the window sizings are keyed by the
policy that the application is costed under (`STATEMENT_POLICIES`), in the model and in the
page's data. Under BLAKE3 every figure equals the baseline.

**TO DO, stage 3: the page.**

1. The hashes control: the third option, as the default, with the Poseidon option disabled
   at the 170-bit floor in place of the whole control being greyed.
2. The checkbox in place of the transcript toggle, and the script's filter: under
   "matching" at 170 bits show the BLAKE2b policy's configurations, or the SHA3-384 one's
   with the box ticked; under "conventional only" the BLAKE3 one's.
3. THE PROSE CONSIDERS TWO OPTIONS EVERYWHERE (the user): 147 bits with BLAKE3, and 170 bits
   with BLAKE2b-384. Other comparisons are made against those two. The section on the
   170-bit floor compares BLAKE3 and SHA3-384 transcripts and needs rewriting around that,
   with its figures and guards (`level3_sha3_384_*`, `sigtx_*_level3_*`).
4. The made-of page's paragraph on the transcript's chain: it is BLAKE3's, and at the
   170-bit floor the transcript is hashed by BLAKE2b-384 or SHA3-384 as specified.
5. A page should give the message layouts and the ruling on rho. They are the first draft of
   the Zoodles statements.
6. Figures for the new policy, and a guard that BLAKE3's applications are unchanged by it.

**Known looseness, to tell the user.** The cost of folding an opening's claim in a prime
field is one gate at every floor, though the checking field at 170 bits is an extension. A
hash-based family's Merkle trees at that floor are SHA3-384 under every policy, which no
configuration uses. The model's comments still say "the level" in about fifty places, and
the names of figures and guards keep "level3".

**Open from the entries above**, unchanged: the first-merge correction for the other
post-quantum families; a merge of two steps priced, so that the model can pack a comb; the
possible two-bit shortfall in the unmasked fold bound; the identifier pass; the Pallas
modulus's width table at 170 bits, which is extrapolated; Kishu's and BitZ's ideas on the
Flock schemes; the model running the page's script under Node (the user: not now). Then the
migration statements with a send within Ironwood, Ragu's stage sizes, the six Tachyon
statements, and TransactionMerge.

## 2026-12-04, 04:47 UTC: the page and the prose for the floor's own hash

Branch `level-hashes`, stacked on `level-170`. The third stage of the entry above is done. The
model passes, the book builds, and the frontier page's self-check agrees with the model.

**The page's controls.** "Allowed changes" has three options: conventional hashes matching
the selected floor (the default), conventional hashes only (BLAKE3), and arithmetic hashes
allowed. A box, "SHA3-384 as 192-bit hash", takes the place of the transcript's toggle. It
applies only at the 170-bit floor under the matching option. Selecting that floor while the
arithmetic option is chosen moves the choice to the matching option (the user), and that
option alone is greyed there. "PCD header" and "Pedersen-IPA's fixed circuits" are in the two
stacks of controls, and "Step rank" is just above the grinding (the user).

**The family's name.** Kishu's family under conventional hashes is named for that, with the
identifier `kishu_fp64_conventional` (the user): its configurations at the 170-bit floor are
under BLAKE2b-384 or SHA3-384, and each configuration's label names its hash.

**The prose considers two options**: 147 bits with BLAKE3, and 170 bits with BLAKE2b-384. The
section on the 170-bit floor, the SLH-DSA page's table, and the hashes section compare those,
with BLAKE3 and SHA3-384 at 170 bits set against the second. Kishu's merge with zero
knowledge is 2.7 million digits at 170 bits against 1.2 million at 147, and its commitments
3.5 times as dear. The made-of page says that the keyed chain is BLAKE3's alone.

**BLAKE2b's count of prime-field gates is an estimate**, scaled from BLAKE3's, and the section
says so with its derivation. Akita's configurations at that floor rest on it: its accumulation
prover is 7.4 times the 147-bit one. The recovery circuit's own estimate of the compression is
within 1.6%, which a guard holds. Kishu's count is in digits and is not an estimate.

**A new page, "What Zoodles Hashes"**, gives each hashed message's layout and calls under the
three hashes, from the model's `MESSAGES`. The ruling on the threat model (the user): classical
attacks taking more than 2^128 work, and exponential quantum attacks such as Grover's and
Brassard, Høyer, and Tapp's, are outside it. So a note's rho stays at 32 bytes. The page is a
first draft of the Zoodles statements.

**Left as it was.** The hash-based families' paragraph still argues from SHA3-384 trees (the
user: they drop out at that floor, so their hash is moot). The paragraph on which of an
application's hashes switch has no guard. The names of figures and guards keep "level3".

**Next, in a new pull request** (the user): circuits for Bonsai and BLINCS, two other SPHINCS
variants, beside leanSPHINCS. The open list of the entry above is unchanged otherwise.

**The floors' detail has a page of its own**, "The Security Floors" (the user: the 147-bit
floor was discussed mostly under "A margin" and the 170-bit one under "Security floor", far
apart). It holds the accumulation matrix's sizing at a floor, the 147-bit floor with its
hash-based configurations, and the 170-bit floor. The frontier page's "Security floor" section
says what the control selects, with a short paragraph for each floor. After the no-break-space
pass the prose wrapper may need a second run, or the build rejects a line over the width.

**The threat-model ruling is scoped** (the user): those attacks are outside the threat model
for Faerie gold attacks, not in general. Pull request #24 is open as a draft, stacked on #23;
the user reordered its table's columns after it was posted.

**The hash-based paragraph argues from BLAKE2b-384 trees** for the families over prime
fields: WHIR over Pasta at rate 1/8 and step rank 16 would need 4.3 times the slices of the
147-bit floor, where SHA3-384 trees gave 7.9 times. The binary-field family's merge is still
costed with SHA3-384, for want of a count of BLAKE2b in Flock's blocks.

**An epoch nullifier is a PRF keyed by the nullifier key** (the user), on rho and the epoch,
however it is instantiated: BLAKE3's keyed mode at the lower floors, and the key in the
message under a 384-bit hash. The epoch is 4 bytes (the user), the width of Tachyon's index,
which uses 20 bits. Protocol design decisions, such as a field's width, are raised with the
user before they go into the model. OPEN: domain separation between Zoodles's hashed
messages, which only their lengths separate now.

**Domain separators** (the user): each of Zoodles's five hashed functions has one, given
symbolically as the superscript on its name, with no value fixed. BLAKE3 and BLAKE2b take
one at the application's level at no cost. Under SHA3-384 each message is prefixed with 4
bytes, which adds no Keccak permutation to any message (a guard); had it added one, that was
to be raised with the user.

## 2026-12-04, later: a message's last compression costed apart

Branch `sphincs-variants`, from main after #23 and #24 merged.

**A compression that ends a message and one within it cost differently**, and the model
charged every call of a multi-block message as the last (the user asked for the BLAKE2b
counts to be checked at 384 bits, and for BLAKE3's to be fixed with them). `HASH_UNITS` and
`HASH_PIOPS` give a call that ends a message; `NONFINAL_EXTRA` and `NONFINAL_PIOP` give
what a compression within one costs beyond that, and `messages_cost` and `messages_piop`
apply them. BLAKE2b-384's last compression outputs six words of eight, so it is 128 digits
less in Kishu than one within a message. BLAKE3's within a message is 128 digits less than
its last, since four words of a chaining value are not committed. BLAKE2b's count of
prime-field gates takes its finalization as a three-input XOR, two gates a bit, where it
had twice BLAKE3's output XORs: 51,072 gates at 384 bits, where it had 50,760. Kishu's
applications fall by up to 0.3%. Akita's configurations at the 170-bit floor under
BLAKE2b-384 rise by up to 5.6% in gates and prover and 0.9% in bytes. Ironwood's seven
BLAKE2b calls keep all eight output words: six are PRF outputs of 512 bits, and the
seventh's width was not looked up.

**In progress, set aside in a stash**: BLINCS as a signature authorization, at its largest
verification of 7,301 BLAKE3 compressions (the user). Decided with it: Bonsai and BLINCS
each get a page under Spend Authorization, Bonsai first, before SLH-DSA; the signed message
is the transaction digest; a scheme is not left out for a security level below the floor's;
SHA-256 and SHA-512 are to be priced in every arithmetization for Bonsai; the user will ask
for BLINCS to use WOTS+C.

**Committed since**: SHA-256 and SHA-512 priced in every arithmetization, with rows in the
circuits page's table; the study's BLAKE2b named `BLAKE2B_384` (Ironwood's calls are
BLAKE2b-512, and nothing uses BLAKE2b-256); BLINCS as a signature authorization with its
page. `LARGE_SIGNATURE_AUTHS` is the one list of signatures whose transactions two sentences
on the mask's width leave out; add Bonsai to it if its transaction is as large.

**A three-input XOR is one product** (the user asked whether SHA-2 can use tribits, which
led here). For bits x, y, w with sum S, a committed XOR bit z satisfies (S - z)(S - z - 2)
= 0, and a committed majority bit m satisfies (S - 2m)(S - 2m - 1) = 0. Each is one term
with eight coefficients, which are counted (`XOR3_PIOP`, in the wide part), where a chain
of two XORs was certified at two terms. It replaces the two-term relation in BLAKE's G
functions and BLAKE2's finalization, in Keccak's lanes after theta, and in SHA-2's Sigma
functions, schedule, and majority. An earlier form of the idea, committing the majority in
place of the XOR, does not work for BLAKE: the XOR is a factor again downstream, and the
expressions grow. Told to the user wrongly as 17% for BLAKE3 and 29% for SHA-256 by the
rule of 4.5 doodads a term; with the coefficients counted it is 9% and 19%.

**Tribits in hashes** go only where a value is an addend and nothing else: SHA-2's carries
(at most six, one tribit), and the carry of Keccak's column parity taken as a five-way sum
(the parity bit and twice a carry of at most two, one linear constraint a bit). SHA-2's
last two schedule words and last round's two state words are folded in uncommitted.
BLAKE's three-addend carries are still two bits, not one tribit: its digit count is shared
with another arithmetization, and the saving is 1%.

**Effect.** In doodads a BLAKE3 compression is 86,456 (95,416), BLAKE2s 123,088, SHA-256 139,732
(173,212 as first priced), BLAKE2b 294,336 (326,336), SHA-512 355,544 (440,264), Keccak 1,032,960
(1,198,080). Applications' constraint work in Kishu falls by between 1.5% and 20%, and no
application's digits move in Kishu. Kishu's configurations' accumulation prover falls by between
0.2% and 4.6%, and by between 2.9% and 8.2% under SHA3-384. The recovery transaction with zero
knowledge is 0.0853 s (0.0860), and its best configuration is now two steps of 1.125 x 2^21 digits
where it was one of 1.5 x 2^21: the guard on its fold and step was restated, since the fold is no
longer the larger part. The preimage transaction is 34% of the leanSPHINCS one, where a guard said
under a third.

**To do for Bonsai**: its inputs are bits, not tribits, since SHA-2's schedule XORs fifteen
of a block's sixteen message words; the table of signature authorizations takes one hash a
signature and Bonsai has two. Its verifier, tallied from Bonsai's own specification, is 441
SHA-256 and 247 SHA-512 compressions with the two fixed first blocks precomputed, 688 in
all.

**Bonsai is in** (`bonsai_cost`, `bonsai_piop`, its page before BLINCS's). Its verifier is 442
SHA-256 and 248 SHA-512 compressions with the two first blocks of the public seed, which a
circuit computes since the seed is a witness. A call's last compression outputs the words
of its truncated digest, five of SHA-256's or three of SHA-512's. The signature's bytes are
bits. Assigning a layer's 139 steps to its chains is not charged, as for leanSPHINCS. The
Zoodles transaction by Bonsai is 16.5 million digits, 0.381 s with zero knowledge at the
147-bit floor in two steps of 1.125 x 2^23 digits: 3.8 times leanSPHINCS over BLAKE3, and
a quarter of BLINCS at its largest count. It did not move the mask-width figure, so it is
not in `LARGE_SIGNATURE_AUTHS`. The citation of WOTS+C is Kudinov, Hülsing, Ronen, and Yogev,
ePrint 2022/778, with Kudinov first (the user).

## 2026-12-05: soundness under recursion

Branch `recursion-soundness`, from main after #26 merged. A new page under Zoodles, "Soundness
under Recursion" (`recursion-soundness.md`), written from a discussion with the user of
recursive proof systems in the quantum random oracle model. It has no proofs.

**What it records.** Three separate gaps: the base argument against a quantum attacker, the
recursion step's heuristic, and the depth of rewinding. Akita's theorem is in the classical
random oracle model. The zero-knowledge note said that Akita had a QROM proof, which was
wrong, and is corrected. Akita's proof is round-by-round sound in the stages that test a fixed
witness and rewinds in those that recover it (its Theorems 10.17, 10.45, and 10.46; the user
pointed to the passage). The Don–Fehr–Majenz loss for many rounds is tight in general, so a
QROM theorem must use that structure. An Ajtai commitment cannot have a straight-line
extractor: it makes no oracle query on its witness, and is a linear map that cannot be
modelled as an oracle.

**The design choices** (the user's, worked through together): two depth counters in the
headers, private and public, the private one checked and erased at the zero-knowledge fold;
published intermediate proofs, so that full nodes need depth one and only light clients rely
on the recursion; a FlyClient argument as a second line for those; a programmable predicate
as a proof that a fixed step checks, not a circuit in a step; and pinning the values that a
security argument needs, by a tag for a key (Bellare and Goldwasser), by a second commitment
of the encryption kind for a note's short secret, a header, and the inner proof's messages,
or in the random oracle model by the transcript's own hash chain.

**Corrections of mine along the way.** A trapdoor for an Ajtai matrix does not extract.
Computational unambiguity does not make plain soundness compose. A hash pins nothing as a
bare existence statement, even in the random oracle model. Each is on the page as corrected.
An ePrint number given from memory was a different paper: check every reference against its
own page.

**Open**, as the page lists: the quantum lift of Akita's round-by-round part and the error a
challenge then needs, since a quantum search gains a square; the lemma that an accepted proof
implies its hash gates' inputs were queried; the cost in Kishu of the second commitment;
whether a note's lineage can be argued from pinned values; the last condition on a
programmable predicate; and the frontier page does not show which families extract in a
straight line.

**Deferred for the foreseeable future** (the user: other work matters more). The branch
`plot-mobile` has no commits. Four reports on the plot in mobile browsers are unaddressed: the
axes' text does not follow a touch rotation, a change of drag mode resets the view, the
orthographic projection looks closer than the perspective one on a narrow screen, and the tick
labels can turn dark. The first two look like one cause, the camera not being saved or reported
after a touch drag.

## 2026-12-05, later: the IronwoodJoinSplit circuit

Branch `ironwood-transfer`, from main. PR #40, the page on soundness under recursion, is a
draft on its own branch and is not merged into this one.

**What changed around the study** (the user). The plan is in issues #27 to #39 of the
repository: three network upgrades, of which the third wants a post-quantum shielded pool
with the protocol and the proof system chosen as a pair. Urgency has risen. The emerging view
is that a first deployment needs no recursion, and that a proof of tens of seconds or about
200 kbytes is tolerable. Block capacity matters: a 2 Mbyte block at a proof of 90 kbytes
holds about 21 transactions, and at 200 kbytes about 10. Block times are 25 seconds, and a
larger block is possible. After the recursion page the user leans toward hash-based systems,
which have a proof in the quantum random oracle model where Akita has none.

**The short-term protocol** (the user): transfers within Ironwood by ZIP 2005's Recovery
Statement, as a circuit named IronwoodJoinSplit, with the shape of Sprout's JoinSplit: two
notes in with shared authentication up to ivk, two notes out. Beside it, circuits for
Sapling to Ironwood and Orchard to Ironwood that work by decrypting note ciphertexts, which
need security analysis that the user will explain.

**Modelled** (`ironwood_joinsplit`): the shared recovery of two notes, two output note
commitments (109 Sinsemilla chunks and one fixed-base multiplication each), and a balance
check charged as one range check. Decided by the user: an output's rho is an input's
nullifier; balance is in the proof with a public value in and out, so no value commitments
or binding signature; psi and rcm are witnesses; one Merkle path an input, to a shared
anchor. The user expects Kishu to be used at the 170-bit floor, since people are wary of
lattices, so those figures lead: in Kishu by the fingerprint route with zero knowledge, at
170 bits with BLAKE2b-384 it is 5.57 million digits and one step of 1.75 x 2^22 digits takes
0.224 s, with a proof of 88 kbytes; at 147 bits with BLAKE3 it is 4.84 million digits and one
step of 1.375 x 2^22 takes 0.162 s, with a proof of 75 kbytes, or 0.140 s in two steps.

**Next: the statements** (the user). A section 3 of the book will document every modelled
statement and circuit, starting with IronwoodJoinSplit. Four points were put to the user
before writing it: sharing at ivk forces both inputs to one scope, external or internal, so
whether to share at (ak, nk, rivk_ext) instead; dummy notes for fewer than two inputs or
outputs; whether rk and alpha are kept, and one or two; and what an output proves about its
address. TO CHECK when writing the circuit: that the frontier page's proof bytes for a
configuration are a full opening, as a proof with no recursion needs.

**Also wanted**: a comparison without recursion for issue #35, with single-step Kishu, a
single WHIR or FRI proof, and a Plonkish FRI whose details the user will ask Tal Derei for,
each figure marked as measured or modelled. The model has no hash-based prover time for a
whole transaction outside accumulation. Epoch, a proof system of Shielded Labs, is not public
and is a row with no evidence.

## 2026-12-05, end of session: where things stand

Branch `ironwood-transfer`, from main, not pushed. The user has asked for a draft pull request
for it: open it once the branch is on the remote.

**The IronwoodJoinSplit shares its keys up to (ak, nk, rivk_ext)**, not up to ivk (the user,
after its cost was put: about 5%). Sharing an incoming viewing key would force both inputs to
one scope, so a received note could not be spent with the wallet's own change. The circuit
commits to both incoming viewing keys once each, and each input takes one. The two
commitments hash the same message and differ only in rivk (the user), so the second costs a
fixed-base multiplication and no chunks: about 80,000 digits in Kishu by the fingerprint
route, 1.5% of the circuit, and no further BLAKE2b compression. This supersedes the figures in
the entry above. In Kishu with zero knowledge, in one step: at the 170-bit floor with
BLAKE2b-384, 5.65 million digits, a step of 1.75 x 2^22 digits, 0.225 s, and a proof of
88 kbytes; at the 147-bit floor with BLAKE3, 4.92 million digits, a step of 1.375 x 2^22,
0.163 s, and 75 kbytes.

**Still to settle before the statement is written** (put to the user, unanswered): dummy
notes for fewer than two inputs or outputs, as Sprout had; whether rk and alpha are kept, and
whether there is one rk or two; and what an output proves about its address, with whether
Ironwood's restriction on outputs' addresses applies.

**Then**: a section 3 of the book for every modelled statement and circuit, IronwoodJoinSplit
first. Its page gives the statement in ZIP 2005's notation, what changes from the Recovery
Statement, and each condition against the operations that the model charges for it, with
generated figures. Check there that the frontier page's proof bytes for a configuration are a
full opening and not a deferred one.

**Heard from the user, for the comparison without recursion**: the people working on
hash-based options also like arithmetizations in BitZ's style. The study has BitZ over
hash-based commitments as a family, and Kishu is that style over Akita. The Sapling and
Orchard circuits that decrypt note ciphertexts, and a Plonkish FRI from Tal Derei, await the
user's details.

## 2026-12-06: the IronwoodJoinSplit's statement page, and Bonsai alone

Branch `ironwood-transfer`, draft pull request #42. Its description gives the figures from
before this entry's changes.

**The statement** is on a page of its own, `statement-ironwood-joinsplit.md`, the first page of
a third section of the book, "Statements and Circuits" (`statements.md`). The user's rulings
that it follows:

- For the time being only use_qsk = false is modelled. RedDSA rests on discrete logarithms, so
  there is no rk and no alpha; knowledge of sk authorizes the spend, and SigHash is not used in
  any condition.
- Dummy notes, as Sprout had: an input of value zero needs no path.
- No restriction on an output's address. g_d is checked to be a point other than the identity.
  That an output's pk_d is a point of the curve is this study's addition, to confirm.
- Every curve operation uses complete additions, so no Sinsemilla commitment is ⊥.
- The rehashed tree has 27 levels.

The circuit in Kishu by the fingerprint route: 5,484,946 digits at the 170-bit floor with
BLAKE2b-384 and 4,749,940 at the 147-bit floor with BLAKE3; in one step with zero knowledge,
0.222 s and 88 kbytes, and 0.161 s and 75 kbytes. The page's table gives it by part, and the
model asserts that the parts sum to the whole.

**A Bonsai verifier alone** is an application (`bonsai`), with two variants that keep every
message: BLAKE2s (`bonsai_blake2`) or BLAKE3 (`bonsai_blake3`) in place of SHA-256, each with
BLAKE2b-512 in place of SHA-512. In Kishu with zero knowledge, in one step, at the 170-bit and
147-bit floors: 0.585 s and 0.493 s as specified; 0.550 s and 0.457 s with BLAKE2s; 0.468 s
and 0.400 s with BLAKE3. The wide hash dominates, and BLAKE2b saves three compressions of 248.
Their figures are generated and not yet used on a page.

**A route for hardware wallets, under discussion and not modelled** (the user): the device
generates a Bonsai key whose public key takes the place of qsk, and exports it with nk and a
dummy ak to the host, which can then prove the IronwoodJoinSplit. The device signs SigHash, and
the host proves in zero knowledge that the signature verifies, beside the IronwoodJoinSplit's
proof and without proof-carrying data. It works only for new keys: funds at an old address
after the pre-quantum protocol is disabled are recovered from sk, by use_qsk = false.
Undecided: how the public key enters the key derivations; one proof or two, and what links
two; and which hashes the variant of Bonsai has.

**Next**: a section on the Bonsai page for the verifier alone and its variants; the route for
hardware wallets once its points are decided; the comparison without recursion.

## 2026-12-06, later: no proof system assumed, the preferred Bonsai, and one step

Branch `bonsai-alone`, draft pull request #44, whose head is on the user's fork.

**No proof system has been selected** (the user). Hash-based schemes are in the running, the more so
if they can adopt ideas from Kishu. Outside a scheme's own context, a page that gives performance
gives it for the schemes that compete, now Kishu, BitZ, and Flock, and no others. The
IronwoodJoinSplit's page, the Bonsai page, and the cost paragraphs of the BLINCS, SLH-DSA,
leanSPHINCS, and Ironwood recovery pages do. BitZ and Flock have no configuration at the 170-bit
floor, so every figure there is Kishu's. For the IronwoodJoinSplit and the Bonsai verifier, Kishu's
times and sizes are quoted in one step. Left as they are: the Zoodles pages, whose first page says
that some of them assume Kishu; the hardware wallet's Kishu leaf; the CAPSS instance for Kishu; and
the Tachyon migration, for which the model has no BitZ or Flock figure.

**The preferred candidate for Bonsai has BLAKE2s and BLAKE2b-512** (the user), and the model
costs it as `bonsai`. Variants are discussed against it: `bonsai_sha2`, the specification's
SHA-256 and SHA-512; `bonsai_blake3`; and `bonsai_blake2b`, with BLAKE2b-256 as the narrow
hash. The model takes the candidate's messages and truncation to be the specification's, which
is an assumption. In Kishu in one step with zero knowledge the verifier takes 0.550 s at the
170-bit floor and 0.457 s at the 147-bit floor; SHA-2 costs 6% and 8% more, BLAKE3 15% and 13%
less, and BLAKE2b-256 50% and 61% more. BitZ proves the candidate in one step, in 0.625 s,
which it cannot with SHA-2.

**One step on the frontier page** (the user). Where a chosen measure is a transaction prover,
the dominance test has one more requirement, not plotted: 1 for a configuration that proves
that transaction in one step and 2 for any other, so that taking more steps never beats
taking one. A box keeps only the configurations that prove the chosen transactions in one
step, which is what a deployment without proof-carrying data can use. The model's own frontier
has no transaction measure and does not change.

## 2026-12-06, evening: recovering Sapling and Orchard notes, a first analysis

Branch `pool-recovery`, from `bonsai-alone`. Nothing here is proved, and the figures are
estimates from the model's unit costs, not modelled circuits. The descriptions of Sapling and
Orchard below were written from memory of the specifications, except ZIP 32's Sapling
derivation and ZIP 2005's security analysis, which were read.

**The question** (the user): can the Sapling and Orchard pools have an approximation of
quantum recoverability, on the assumption that the adversary had no attack on discrete
logarithms while notes could still be created in the pool?

**The freeze**, as these notes use the word, is the point after which no note commitment is
added to the pool's tree. Closing a pool to new deposits is not that (the user): the Orchard
pool is closed to deposits now and still allows payments to the same address, which create
notes, and a rule that the pool's value balance be nonnegative does not stop outputs either,
for Sapling or for Orchard. What the analysis uses is that every commitment in the tree, with
its ciphertext, was made under a sound proof by a party without discrete logarithms. Spends
by the old protocol must also be off before discrete logarithms can be found, since its
proofs and signatures could then be forged.

The user's requirements: balance must not
depend on an adversary not knowing their own notes; for spend authority that is only
desirable; a discrete-logarithm-breaking adversary who knows an address knows its notes.

**The mechanism** (the user's): a Merkle tree whose leaves hold a note commitment with its
note ciphertext; the statement witnesses the incoming viewing key, decrypts with it, and
checks what can be checked.

**Why it binds the note.** A key is K' = KDF([ivk'] epk, epk), and the bytes on chain then fix
the plaintext. The statement accepts only if that plaintext opens the commitment. After the
freeze each ivk' is one trial, a one-sided search. Before the freeze the circuits never
checked a ciphertext, so anything could be planted, but a planted second decryption with
another value needs a second opening of the commitment, which needed discrete logarithms. So
the commitment does the committing, and no binding property of the AEAD is needed. The
statement should not rest on the tag: key-partitioning attacks make one ciphertext verify
under several keys. The user agrees that the tag need not be checked. What is needed is that
K' to its ChaCha20 block behaves as a random function of K', which is about the ChaCha
permutation in an ideal-permutation model, since the adversary knows K'; the key schedule is
opened up, as the user put it. Only the first 52 bytes of plaintext matter, one ChaCha20
block, and the leaf can hash the rest of the ciphertext to a digest.

**Without the ciphertext**, a note whose rcm is derived from rseed is still bound, but only to
a claw-finding bound of about 2^126: the old derivations leave the address and value out of
rcm, so a(rseed') + b(g_d', v') = t has independent inputs on its two sides. ZIP 2005's lead
byte 0x03 puts the whole note in the hash and has no such split. Sapling notes from before
Canopy carry rcm in the plaintext and are bound by the ciphertext alone.

**To make it ZIP 2005's argument**, g_d must be pinned too, since for a fixed ivk' a free g_d'
changes the commitment without changing rcm'. Two ways: g_d = DiversifyHash(d) with d from
the plaintext, or epk = [esk] g_d with esk from rseed. Computing the shared secret as
[esk] pk_d without checking it against epk fails: the shared secret becomes free. For Orchard,
DiversifyHash needs of iso-Pallas only its equation's constants and the isogeny's
coefficients, if each mapped point is taken through the isogeny and added on Pallas.

**Gaps found.** Orchard's Commit^ivk is not binding with discrete logarithms, so a witnessed
ivk gives a note as many nullifiers as wanted: balance needs ZIP 2005's BindKeys from sk.
Sapling's ivk is a BLAKE2s hash of (ak, nk), so balance holds, but a holder of the full
viewing key gets ask by a discrete logarithm. ZIP 32 Sapling keys are not derived as the
protocol specification's section 4.2.2 has it: a child's ask is its parent's plus a hash
output. So Sapling's key binding is a proof of a ZIP 32 step. A check stricter than
recipients' wallets made would let a sender, before the freeze, pay with a note that recovery
rejects.

**The user's decisions.** Sapling covers notes from before Canopy. Orchard is undecided,
leaning to the ciphertext check unless an argument like Ironwood's can be made without a
further heuristic. Both ways of pinning g_d in Orchard are to be costed. Sapling's key binding
is one ZIP 32 step from the parent key.

**Estimates**, two notes in and two Ironwood notes out, in Kishu in one step: with the
ciphertext, about 6.7 million digits and 0.27 s for Sapling and 7.4 to 7.7 million and about
0.3 s for Orchard, at the 170-bit floor; without it, about the IronwoodJoinSplit's cost. The
ciphertext check is about a million digits an input, of which the shared secret's
variable-base multiplication is 910,350. Jubjub's arithmetic was priced as Pallas's.

**Tal Derei's prototype is public**: a PLONK–FRI backend for Halo 2 (zcash/halo2#1016), the
gadgets of the recovery circuit (zcash/halo2#1019), and the IronwoodJoinSplit as a recovery
circuit (zcash/orchard#605). Their descriptions give measurements on a 12-core M3 Pro: an
Ironwood Action at k = 11 in 357.5 ms with a proof of 96.9 KiB, at a rate of about 1/108 and
33 queries; and the IronwoodJoinSplit at k = 16 in 38.0 s with 2.89 GiB of memory and a proof
of 216.0 KiB, at a rate of about 1/64 and 37 queries.

**Next**: the two statements as applications in the model, with Orchard's two ways of pinning
g_d; and a Plonkish FRI family in the model from the prototype's measurements.

## 2026-12-06, evening: what the Sapling and Orchard statements need, to continue

This entry holds what the entry above leaves out and the next session needs. Nothing of it is
in the model yet. The probe that printed the unit costs is not tracked; the costs below are
the model's own, in Kishu's digits by the fingerprint route.

**Unit costs.** A field multiplication 170; a complete addition 15 multiplications; a
fixed-base multiplication 79,863; a variable-base multiplication 910,350; a Sinsemilla chunk
with its addition 2,772; a BLAKE2b compression 38,528, a BLAKE2s 16,096, a BLAKE3 11,344; the
rehashed tree's path 537,840 at the 170-bit floor and 170,337 at the 147-bit floor.

**A ChaCha20 block**, counted by hand and to be done properly: 80 quarter-rounds, each four
additions of two words and four XOR words that are all committed, since each is a factor in a
later XOR; then 16 additions of the state to the input, and the plaintext's XOR. About 21,700
digits. It needs constraint counts as BLAKE2s has, and counts for the other arithmetizations.

**The leaf** is H(cm, epk, the ciphertext's first 52 bytes, a digest of the rest), so that the
statement hashes no memo. The tree is rehashed once at the freeze, as ZIP 2005's is.

**The Sapling statement**, for each input unless marked:
- once for a key: ak = [ask] G and nk = [nsk] H; ivk = CRH^ivk(ak, nk), one BLAKE2s
  compression; one ZIP 32 step, I = PRF^expand(c_par, [0x11] || EncodeExtSKParts(the parent's
  ask, nsk, ovk, dk) || i), I_ask = ToScalar(PRF^expand(I_L, [0x13])), ask = I_ask + the
  parent's ask, and nsk likewise with [0x14]: four BLAKE2b compressions and two reductions. A
  note at an internal address needs one more step of the kind;
- the shared secret [8 ivk] epk, and K = KDF^Sapling of it with epk, one BLAKE2b compression;
- one ChaCha20 block, giving the lead byte, d, v, and rseed or rcm;
- g_d = DiversifyHash(d): one BLAKE2s compression in the circuit, since the URS fills the
  first block, then a point's decompression, three doublings, and a check against the
  identity;
- pk_d = [ivk] g_d;
- rcm = ToScalar(PRF^expand(rseed, [0x04])) where the lead byte is 0x02, and rcm from the
  plaintext where it is 0x01. Which is allowed can follow the leaf's position, since Canopy's
  activation is a position in the tree, or both can be allowed anywhere: to decide;
- the note commitment, a windowed Pedersen commitment of 582 bits, which a new circuit may
  compute as fixed-base multiplications, since its bases are fixed;
- rho = cm + [pos] J, and nf = BLAKE2s(nk || rho), which must be the pool's own nullifier, in
  the pool's own nullifier set, or a note spent before the freeze could be spent again;
- the path.

**The Orchard statement** is ZIP 2005's Recovery Statement by its sk branch, as the
IronwoodJoinSplit has it, with the old derivations: rcm = ToScalar(PRF^expand(rseed, [0x05]
|| rho)) and psi = ToBase(PRF^expand(rseed, [0x09] || rho)), a BLAKE2b compression each. The
ciphertext check adds the shared secret [ivk] epk, the KDF's BLAKE2b compression, and the
ChaCha20 block. Then g_d is pinned in one of two ways, both to be costed:
- DiversifyHash: three BLAKE2b compressions for hash_to_field, the first block of the
  expansion being a constant; two reductions of 512-bit values; two simplified SWU maps, each
  a witnessed point with a check of iso-Pallas's equation and of the sign of y against u's;
  the isogeny; and an addition. Roughly 130,000 to 170,000 digits, not built up from parts;
- epk = [esk] g_d with esk = ToScalar(PRF^expand(rseed, [0x04] || rho)): a variable-base
  multiplication and a BLAKE2b compression, about 950,000 digits, and no new gadget. It does
  not serve Sapling notes from before Canopy, whose esk is derived from nothing.

**Estimates to check against the model when it has them**, two notes in and two Ironwood notes
out, digits at the 170-bit and 147-bit floors: Orchard by the derivations alone 5.4 and 4.7
million; Orchard with the ciphertext 7.4 and 6.7 million before g_d is pinned; Sapling after
Canopy by the derivations alone 4.7 and 3.9 million; Sapling with the ciphertext and
DiversifyHash 6.7 and 6.0 million. Jubjub's arithmetic is priced as Pallas's, which is
probably high, since an Edwards addition takes fewer multiplications than 15.

**Rules for the statement.** Its checks are a subset of what recipients' wallets checked: the
commitment, the derivations, DiversifyHash, and epk = [esk] g_d for notes under ZIP 212. The
tag is not checked. Every curve operation uses complete additions.

**For the argument on paper** (the user): the same shape as ZIP 2005's informal argument for
the binding of note commitments, with decryption under a fresh key in the place of H^rcm;
the ChaCha permutation modelled directly; and the two ways of pinning g_d compared for which
gives the simpler argument. Before proving anything, more attempts to break it.

**Open.** Whether Orchard takes the ciphertext check. Which lead bytes are accepted where.
What the freeze must be in consensus terms for each pool. Whether a wallet that holds an
account's extended spending key without its parent can be served at all.

## 2026-12-06, night: a first reading of the PLONK–FRI prototype

Three public pull requests by Tal Derei were read: zcash/halo2#1016 (the backend),
zcash/halo2#1019 (the gadgets), and zcash/orchard#605 (the IronwoodJoinSplit as a circuit).
The reading was done from their diffs, mostly by delegated readers, with the points below
checked against the diffs. Row counts are derived from the code and were not measured. No
comment has been posted on any of them.

**The backend.** PLONK over the Pallas base field with no extension field; one binary Merkle
tree a round, with salted BLAKE3 leaves and 32-byte digests; batched FRI with eight-way folds
and the final polynomial in the clear; masking polynomials for zero knowledge, which the code
says is still to be argued. Its defaults have no grinding. The pinned IronwoodJoinSplit proof
has a blow-up of 2^6, 37 queries, 20 grinding bits, and three folds, and is 220,111 bytes. No
derivation of a security level is in the diffs. At the Johnson bound those parameters give
about 111 bits from the queries and 131 with the grinding counted.

**The gadgets.** A complete addition is 2 rows on 9 columns. Scalar multiplication has no
windows: about 6 rows a bit for a variable base and 4 for a fixed one. Sinsemilla is 8 rows a
chunk. BLAKE2b works on 4-bit nibbles with a 256-row XOR table, about 12,544 rows a
compression on 8 columns a lane. Range checks are one-bit running sums. Bits and nibbles
passed into the curve and BLAKE2b gadgets are the caller's to constrain.

**The circuit** is k = 16 with two BLAKE2b lanes, whose ten compressions set its height. It
follows the statement's page, including the shared hash of the two Commit^ivk. It differs in:
the tree, which is Poseidon with 32 levels, no cap, and domain tags, and which its author
calls a placeholder; a check that ak is not the identity, which ZIP 2005 has and the page does
not; a remark that a deployment must bind an output's psi and rcm to their derivations, where
the page leaves them free; a check that rho is canonical; and six range checks of values where
the page charges one. The bit that selects an input's incoming viewing key is constrained to
be a bit, by the conditional-swap gate: checked in the source at the gadgets' revision.

**Measured**, on a 12-core M3 Pro, by a reference prover that starts from a synthesized
circuit: 38.0 s, 2.89 GiB, for the IronwoodJoinSplit; 357.5 ms and 96.9 KiB for an Ironwood
Action at k = 11.

**For the model**: a Plonkish FRI family from these measurements, entered as measured at its
own parameters; and what of this study's circuit ideas carries over, which on a first look is
windows for the fixed-base multiplications, a wider XOR table or spread form for BLAKE2b, a
static cap and 27 levels for the tree, and lookups for range checks.

## 2026-12-07: the PLONK–FRI prototype measured, and entered as a family

Branch `plonk-fri`, from main.

**Measured**, on one thread of an Apple M4 Max on mains, at revision 39edbb0100f6 of
zcash/orchard#605, one proof a process: the IronwoodJoinSplit's proof takes about 134 s
(135.5, 132.8, 133.2), with a peak of about 2.9 Gbytes, a proof of 255,727 bytes, and a
verifier of 1.38 s. The prototype's reachable entry point runs the mock prover's check of the
whole circuit before it proves, about 22.5 s, so the prover's time is the difference of two
timings. On twelve threads the user time is constant and the time in the kernel is not: over
six runs it ranged from 12 s to 1,839 s and the proof's wall time from 15.7 s to 251 s, with
94% of memory free. So a wall time on many threads is one draw from a wide distribution. To
tell this from heat, read the user and system times apart.

**The estimate against it.** The circuit's counts are decoded from its pinned description: 64
advice columns, 9 lookups, 70 copy columns, degree 6, so 106 committed columns. By the model's
rates the proof's parts come to 2.1% over the pinned proof. The prover comes to 40 s of FFTs
and 16 s of hashing, where the measurement is 134 s, 2.4 times. A profile, taken off mains
and used for its shares alone, puts about 85% in the FFTs and 15% in hashing, with next to
nothing in the quotient or the openings. The backend evaluates each column coset by coset and
hashes as it goes, which is why its peak memory is small and why there is one pass of
extension and not two. So the hashing rate holds, and the rate for an FFT over a 255-bit
field is low for this code by about 2.6 times. An earlier agreement with two passes was two
errors cancelling.

**In the model**: a family, `plonk_fri_pasta`, with one measured configuration. It is one
proof with no accumulation, so it has a transaction's time for the applications that have a
circuit (the IronwoodJoinSplit alone) and none of a merge's measures. The page shows it only
where a transaction prover is a chosen measure, for such an application, and the other
measure is the decider or peak memory. It sits at the 128-bit hash-based level and under
arithmetic hashes, since its tree is Poseidon. The page's defaults are now decider work and
the transaction prover on the IronwoodJoinSplit, which every configuration has (the user).

**The prototype moves fast.** Its author has since changed the gadgets after review
(zcash/halo2#1019) and the circuit's pin, and is adding a criterion benchmark, which
zcash/orchard#607 asked for. When that exists the model should take its figures from it at a
named revision, and the patch that times the fixture's test can go. He also reports a BitZ
with BEEP prover for the same circuits, unoptimized: 88.0 KiB and 8.96 s on one thread for
the recovery circuit, over half of it in GKR product trees. His table of Johnson-bound query
bits is right arithmetically and covers the query phase alone. To ask: what is committed and
how it scales, the field and the algebraic error terms, and the proximity margin of each row.

**Extrapolating to other circuits** (the user's question): the prover and proof follow from a
circuit's rows, columns, lookups, and degree; getting those for a circuit that has not been
built means counting gadgets, and the layout is a choice. So the model carries the measured
circuit alone.

**To do when convenient** (the user): the standalone page is obsolete and not updated, so the
model's two outputs can become one.

**Next**: re-measure at the prototype's newer head or take its own benchmark; the Sapling and
Orchard recovery statements as applications; and which of this study's circuit ideas carry
over to a Plonkish layout.

## 2026-12-07, later: where things stand

Branch `plonk-fri`, from main, three commits: the family that was called "the binary groups" is
called Flock-Akita, with its section's anchor; the measured PLONK–FRI family with the page's
new defaults; and these notes. It is not pushed and has no pull request.

**Merged since the entries above**: the corrected IronwoodJoinSplit statement, in the protocol
specification's notation; and the hash-based soundness level set apart from the lattice
security floor, with Pedersen-IPA shown whenever its box is ticked and the frontier's options
on by default.

**Posted**: comments on zcash/orchard#605 (the statement's differences, and the measurements),
zcash/halo2#1016 and zcash/halo2#1019; and zcash/orchard#607, which asks for a criterion
benchmark. Their author has acted on them: the circuit has one signed net value and derives
its outputs' psi and rcm, and the gadgets are hardened.

**The model runs in 13 s**, where it took 34 s: the costs that the sweep of the mask's width
asks for are cached. A change to the page's layout alone needs one build of the book, which
runs the model, and the check in a browser.

**Open, for the page**: the list of applications in "Which measures" does not name the
IronwoodJoinSplit or the Bonsai verifiers (the user asked for it to be brought up to date);
whether the name Flock-Akita fits the family, which the user has asked; and the defaults
named in the prose have no guard against the template's.

**Open, for the two tasks**: for the recovery of Sapling and Orchard notes, the statements
are in these notes and not in the model, and nothing is proved; for this study's ideas in
other proof systems, the prototype is measured and entered, its author's BitZ with BEEP
prover is reported and not examined, and which circuit ideas carry over to a Plonkish layout
is not worked out.

## 2026-12-07, last: what the comparison with the prototype does and does not show

**Conclusions** (the user's, on the FFT rate):

- The model's rate for an FFT over a 255-bit field is not calibrated. It is a count: one
  field multiplication a butterfly, 32 word multiplications a field multiplication, at the
  page's conversion of work to time. No FFT was timed to set it. The families that it prices
  have "modelled" as their time basis for that reason.
- The prototype's measured FFT time cannot be trusted as a rate either. Its field arithmetic
  is portable code that may not be well optimized, and the FFTs were not measured on their
  own in a benchmark: their share came from a profile of one run, taken off mains.
- So the difference between the two, about 2.8 times by the figures (114 s against 40 s), is
  a difference between two numbers of which neither is reliable. It does not justify
  recalibrating the model's rate from the prototype, nor calling the prototype slow.
- What the comparison does support: the proof's size follows from the parameters, to 2.1%;
  the hashing rate, which was calibrated, is consistent with the measurement; and the
  prover's time is dominated by committing columns, not by the quotient or the openings.
- An earlier figure of "about 2.6" for the FFTs was from a different column count and was
  not regenerated. The page no longer gives a factor.

**To settle it**: an FFT over the Pasta field timed by itself, in a benchmark, with field
arithmetic that is known to be optimized; and the prototype's own criterion benchmark, which
its author is adding.

## 2026-12-07, end of session: state, and what is next

Branch `plonk-fri`, from main, not pushed, no pull request. Its commits, in order: the family
that was "the binary groups" is Flock-Akita; the measured PLONK–FRI family with the page's
new defaults, its decoder script, its measurement patch, and the regeneration steps; working
notes; the page no longer gives a factor for the FFT rate; and these notes.

**Asked and not done**:

- Bring the list of applications in "Which measures" up to date: it names neither the
  IronwoodJoinSplit, which is the default, nor the Bonsai verifiers.
- The name Flock-Akita: the family has Flock's Boolean arithmetization and sum-check over
  Akita's commitment of a binary source, as Kishu has BitZ's over Akita, and nobody has built
  it. The user asked whether the name fits and has not decided. The rename is one script, so
  another name is the same script with another string.
- Remove the generation of the standalone page, which is obsolete.
- A guard that the defaults named in the prose are the template's.

**The two tasks**:

- Recovering Sapling and Orchard notes: the analysis and the statements, condition by
  condition, are in the entries of 2026-12-06. Decided: Sapling covers notes from before
  Canopy, so every Sapling input decrypts its ciphertext; Sapling's key binding is one ZIP 32
  step; both ways of pinning g_d in Orchard are to be costed. Undecided: whether Orchard
  decrypts too. Next: the two statements as applications in the model, then pages in the
  protocol specification's notation, then more attempts to break the mechanism before any
  argument for it.
- This study's ideas in other proof systems: the prototype is entered as measured. Next:
  its figures from its author's own benchmark at a named revision when that exists; his BitZ
  with BEEP prover, of which only two tables have been seen; and which circuit ideas carry
  over to a Plonkish layout (windows for fixed-base multiplications, a wider table for
  BLAKE2b, a static cap and 27 levels for the tree, lookups for range checks), some of which
  he has taken up after review.

**How to work here**, learnt this session: a measurement is one proof a process, under
`caffeinate`, with user and system time read apart; a mixed working tree is split by
returning to the last commit and re-running one change's script, not by staging hunks; a
change to the page's layout alone needs one build and the browser check; and a command holds
one here-document.

## 2026-12-07, afternoon and evening: no proof-carrying data, Hinoki, and the book regrouped

Merged: the measured PLONK–FRI family and the changes below up to the book's regrouping, and
redirects for the pages that moved. Branch `hinoki`, from main, has Hinoki as a measured family and
these notes.

**The PLONK–FRI prototype by its own benchmark.** At revision e06b95ba2b85 of zcash/orchard#605, on
one thread: 135.7 s a proof over ten proofs, a peak footprint of 2,865 Mbytes, and a proof of 257
kbytes, the larger of two seen, since a proof's Merkle siblings depend on where its queries land.
The benchmark's own line for memory is the maximum resident size, about twice the footprint, and is
not used. The verifier's time stays from the earlier revision. The branch's later revisions replace
the recovery circuit with Hinoki's, so this prototype cannot be measured at its head.

**No proof-carrying data** (the user's rulings). An application that one step holds is priced
with no merge, in every family where the model can. The frontier page's checkbox selects a
deployment with no proof-carrying data: a transaction is one proof, with no merge to analyse, and
since no aggregator opens the commitment, the transaction prover is charged the opening proof where
its measure does not include it.

- Kishu is charged Akita's opening by the committed digit, from the one-group row of the group
  measurement: about 30 word multiplications a digit. The IronwoodJoinSplit with zero knowledge is
  then 0.214 s at the 147-bit floor and 0.283 s at the 170-bit floor.
- BitZ and the binary-field family are priced at a proof of the step's own witness. BitZ shows as
  one family, without ARC, and has configurations that exist for such a proof alone, where the
  merge is outside the measured sizes.
- The other families have no constraint PIOP outside the merge in the model, and are priced as
  before. What each would need: a sum-check for the step's constraints, and an opening prover's
  time.
- A hardware wallet's leaf handed over, or taken in, has no configuration in this setting. Taking
  in a leaf is a merge of depth one, whose circuit holds a fold's verifier, which is the thing the
  setting avoids analysing.

**Found on the way.** The model's BitZ figure for a one-step application, 572 kbytes, priced an
accumulating step: the merge circuit is in every BitZ configuration's witness, and the decider
opens three first-round trees. Like for like the model's stand-alone proof was about 144 kbytes
against Hinoki's 76.

**Kishu's proof under zero knowledge is valid before it is short** (worked out with the user).
After the masking fold the user holds a complete Fiat–Shamir-with-aborts proof: the two
commitments, the challenge, and the response, the mask plus the challenge times the witness. Anyone
holding the response can verify it, and it reveals nothing. It is not succinct: it is the whole
masked accumulator. What remains is compression, the decomposition of the response into digits,
their range proofs, and Akita's opening. That is public work on public data. The user can do it, or
a helper trusted for liveness alone, and with no proof-carrying data the verifier recomputes the
fold's challenge natively, so no circuit holds a verifier.

- A hardware wallet's handoff is the same object, a response that is not succinct, and is small
  only because its leaf is. What makes it proof-carrying data is that the host adds a witness of
  its own and folds the two. A helper adds none.
- The response is large for two reasons: a coordinate for every digit, and each coordinate at the
  Gaussian's width, which follows the Euclidean norm of the challenge times the whole witness. So a
  coordinate's bits grow by half the logarithm of the length. For the IronwoodJoinSplit's step the
  response is about 20 Mbytes at the 147-bit floor and 26 Mbytes at the 170-bit floor.
- Compression is of that response at its full width, 9 planes of 3 bits at the 147-bit floor and
  10 at the 170-bit floor. By the one measured rate that is 0.53 s and 0.75 s, where the checkbox
  charges 0.050 s and 0.057 s, on the application's digits. The user's whole time would be 0.69 s
  and 0.97 s. THE MODEL STILL CHARGES THE SMALLER FIGURE: correcting it waits on a measurement,
  below.
- Without zero knowledge there is no mask, the witness cannot be given away, and the charge on the
  raw digits is right.

**Narrowing the response** (a search over the Gaussian's width in half steps and every count of
blocks to 128, by an untracked probe; nothing of it is in the model):

- The witness can be split into blocks, each with its own commitment, mask, and challenge. A
  block's width follows its own length, so four times the blocks save a bit a coordinate. The
  blocks' responses concatenate, and their checks batch, with no accumulation. The cost is two
  commitments a block in the proof, and a partial claim a block for each evaluation claim, which
  must be hidden.
- Blocks are a better way to drop a plane than a narrower Gaussian. At the 147-bit floor a plane
  is 2.9 bits away: 60 blocks save 8.5% of the user's time for 15 kbytes of proof, where the width
  alone would have to fall to 6, at 7.5 attempts and 61% more time. A width halved saves a bit and
  multiplies the attempts; the best settings use more blocks and a wider Gaussian.
- Blocks of unequal size give a saving in proportion to the blocks spent, since the short ones
  drop a plane and the long one does not.
- The stored width allows 14 standard deviations, which the prover never reaches. Rejecting a
  response with a coordinate beyond 7 takes a bit off every coordinate, and happens to under one
  response in a thousand at the longest accumulators. It does not change the response's
  distribution's independence of the witness, since the test is on the response alone. At the
  170-bit floor that bit drops a plane by itself, and saves 8% of the user's time. The user has
  asked for it.
- A Gaussian coordinate is rarely near its bound: the top plane is nonzero in 8% of coordinates.
  If a zero digit is free in the opening, as it is in a commitment, the plane count overstates the
  work. The measured rate is from a dense polynomial and cannot say. Akita's opening is to be
  timed on a vector shaped like a masked response.

**Hinoki** (zcash/halo2#1021, Tal Derei). The name is for the optimized backend alone. How it
works, from its source:

- A circuit is compiled once into equations over Pallas. Each gate is specialized at each row; a
  copy cycle becomes one variable, so there is no permutation argument; a cell's width in bits is
  its range check. A variable is an interval of the witness's bits and stands for its integer
  reduced into Pallas. There is no quotient: a multiplication is one product in an equation.
- XOR lookups become bit equations, Sinsemilla's generator tables go through LogUp with GKR, and
  the recovery circuit's BLAKE3 paths and BLAKE2b are a second relation over the binary field on
  the same bits.
- The witness is packed 128 bits to an element of the binary field, encoded, and committed in a
  BLAKE3 Merkle tree.
- The equations are batched and proved by sum-checks over Pallas, ending in one evaluation of
  the bits' multilinear extension. BitZ's reduction splits each row weight into three digits of
  86 bits, so that a column's integer sum stays below the binary field's group order, and proves
  the sums in the exponent by product trees with GKR. Ring switching and BEEP open the result.
- It has no zero knowledge, and its documentation says that it still needs a soundness analysis.
  Its verifier is linear in the compiled relation.

**Hinoki measured**, at revision c7d0bf3c6ca8 of zcash/orchard#605, on one thread, ten proofs after
a warm-up: 0.601 s a proof with portable field arithmetic and 0.580 s with assembly; a proof of
75,828 bytes; 128 ms to verify; a peak footprint of 1.24 Gbytes. The circuit has one signed net
value, a BLAKE3 tree of 32 levels, and 8.2 million witness bits. One traced run's shares: the
opening's product trees 30%, the two sum-checks over Pallas 24%, the hashes' sum-check 20%, the
commitment 6%. It is entered as a measured family, shown only where zero knowledge is not required,
at the 128-bit hash-based level, and ranked with the configurations derived from BEEP.

**What that says about the model's BitZ.** The model gives 0.108 s for the same statement in one
proof, and the pages say that BitZ's times are probably optimistic. The model's PIOP share is a
factor from the BitZ paper's table for SHA-256 and 32-bit multiplications. It also charges 510
committed bits a Pallas multiplication, after Zinc+, where Hinoki charges none beyond the operands.
So the model overprices the witness and underprices the prover. Calibrating it needs Hinoki's
stages as rates: per witness bit for the commitment, the bit sum-check, and the product trees, and
per product for the Pallas sum-check.

**The book.** A Security Analysis section has the lattice security floors, with the section on
how much to trust the Module-SIS parameters; a draft on hash-based soundness, with its levels and
grinding; and the soundness obligation of Akita over Pasta. The Interim PQ Protocol section has a
draft on the transparent protocol, which points to the draft ZIPs for Bonsai and for key
derivation, and the shielded protocol with the IronwoodJoinSplit. The zero-knowledge section stays
on the frontier page: it is about what hiding costs, and what is argued for hiding has no page yet.

**Asked and not done**: the Zoodles passage of the frontier page as a subsection, slimmed, with
its detail moved to the Zoodles pages (deferred; its first paragraph still describes set
polynomials); the cost paragraphs of the BLINCS, SLH-DSA, leanSPHINCS, and recovery pages still
quote figures with proof-carrying data; a draft page on what is argued for zero knowledge.

**How to work here**, learnt today: commit before a restructuring starts, since changes that
rewrite the same passages cannot be separated afterwards; record the working tree as a git tree
object before splitting it into commits, and compare the index with it before the last one; and a
book page that moves needs a redirect, since its old address is in circulation.

## 2026-12-08: the opening measured, the cut at 7σ, and where split accumulation is used

Branch `hinoki`, from main, pushed with four commits past the merge of the page redirects: Hinoki
as a measured family; working notes; Akita's opening timed on bounded polynomials; and the cut of
a masked response at 7σ. This entry corrects parts of the one before it.

**A corrected reading** (the user). Split accumulation, handing over a masked response that is
not succinct, is an optimization inside one prover, or between provers on a fast local network,
such as an exchange aggregating its own outgoing transactions. It is not how a transaction
normally reaches an aggregator. Over a wide-area network a transaction is sent compressed, at
about 80 kbytes: megabytes are more exposed to a stall or to congestion, and the concern is
reliability more than bandwidth. A hardware wallet's link to its host is not fast either. The
wallet hands over a response because its leaf's response is smaller than a succinct proof would
be, and the device cannot afford to compress.

So a transaction's cost is for a succinct proof, with or without zero knowledge, and whether or
not the page's checkbox for no proof-carrying data is ticked: the user's steps and local merges,
the masking fold under zero knowledge, and the compression, which is Akita's opening, of the
masked accumulator under zero knowledge. An aggregator's merge takes in succinct proofs. The
entry before this one suggested a helper that compresses a response sent to it; that only saves
latency where the reliable upload bandwidth exceeds the response's size less the proof's, over
the user's own compression time less the helper's. With a helper that takes no time that is
about 550 Mbit/s at the 147-bit floor and 660 Mbit/s at the 170-bit floor, for the
IronwoodJoinSplit's step.

Written under the old reading, and still to correct: the frontier page's zero-knowledge section
and its masking fold, which speak of a handoff to a public aggregator and of a masked accumulator
that passes to it; the zk note's section on the user's online cost, whose deferral of the
decomposition is right for the local case and should be presented as that case; the reason
given for the hardware wallet's handoff; and the checkbox's label, since the opening is charged
in either state.

**Akita's opening, measured** (a patch for the Akita checkout, a script, and a table, all
tracked). One polynomial over the 64-bit field with bounded coefficients, on one thread, in
milliseconds to prove:

| Coefficients | One digit plane | Nine planes |
|---|---|---|
| $2^{20}$ | 118 | 195 |
| $2^{22}$ | 191 | 263 |
| $2^{23}$ | 208 | 313 |

A dense polynomial, 22 planes, takes 226 ms at $2^{20}$. The fill does not matter: a polynomial
that is 98% zeros, or one whose top plane is 92% zeros, takes the same time to within 3%. The
commitment does get cheaper with zeros. So the opening is mostly a cost that does not grow with
the polynomial, with 12 to 16 ns a coefficient and 10 to 13 ms a plane on top.

That zeros do not help is mostly inherent. The first fold replaces the witness with random
combinations of its blocks, which are dense, and every later level acts on those. Only the first
pass reads the source, and the measurement prices that pass at about 1.4 ns a digit, so skipping
the zeros of a masked response's top plane would save under 10 ms.

**What the measurement overturns.** The model charges the opening by scaling one dense
measurement by digits, which is wrong both ways. For the IronwoodJoinSplit's step at the 147-bit
floor the unmasked opening is about 0.21 s where the model charges 0.050 s, and the masked one
about 0.29 s where the entry before this one estimated 0.53 s. The user's whole time would be
about 0.45 s with zero knowledge and 0.27 s without, where the pages say 0.214 s. A digit plane is
worth about 10 ms, so the ways of narrowing a response in the entry before this one, blocks and a
narrower Gaussian, save about 2% of the user's time and not 8% to 15%.

**The cut at 7σ** (the user: a small saving is worth having where it is free once analysed). The
prover rejects a response with a coordinate beyond 7 standard deviations, where the bound was
14. The test is on the response alone. It takes a bit off every masked coordinate and off the
masked bound. The mask's expected attempts count the cut, through a helper that takes the
response's length.

**The Gaussian's width** (the user's rule): choose it, for each configuration, to minimize the
fold's cost plus the opening's cost by plane. After the cut, nine planes hold a Gaussian about
twice as wide as the page's 48, and a wider one saves attempts at no cost in planes: about 12 ms
for the IronwoodJoinSplit. It needs the opening in the model first.

**The step table** on the Kishu circuits page is where the opening goes for circuit writers (the
user). In place of its Mask column: what a transaction pays once, without zero knowledge, which
is the opening, and with it, which is the mask and the opening together. The mask's share is to
be given as a range. On the figures so far the sum is close to a line: about 170 million doodads
and 22 for each digit of the step's length with zero knowledge, and about 140 million and 3 a
digit without.

**In progress: a fuller measurement**, so that the model interpolates and never extrapolates
(the user). The patch gains bounded presets for ten planes and for the 128-bit field, the
benchmark takes any preset by name, and the script has a mode to plan the schedules and a mode
to run the benchmark. It covers one, nine, and ten planes at $2^{19}$ to $2^{26}$ coefficients,
which spans every Kishu step with a measured length on each side of every row of the step table;
the dense presets of both fields at $2^{16}$ to $2^{25}$; and nine and ten planes over the
128-bit field. These changes are in the Akita checkout and the script, not yet committed: the
tracked patch and table are those of the first measurement. When the benchmark has run, the
checkout's commit is to be amended, the patch exported again, and the table committed with it.

Not measurable: Akita over Pasta, which has no modulus profile, so those families carry no
opening. A masked response of Akita's two fields beyond $2^{26}$ coordinates is to be left
unpriced under zero knowledge, as a BitZ configuration outside its measured sizes is.

**Then**, in order: the opening in the model, by interpolation in length and planes, charged to
every transaction of Kishu and of Akita's two fields, masked under zero knowledge, with the width
chosen by the rule above; the step table's columns and the rule of thumb's clause; a passage on
the Proof Systems page on where split accumulation is used, with the bandwidth threshold as
generated figures, referred to from the zk note, the hardware wallets page, and the Akita
proof-size page, where split accumulation is introduced; and the corrections listed above.

**How to work here**: before any command that times something, say what will run and for how
long, and wait for the word, even for a rerun, since a check of the power source in the command
does not tell the machine's owner; measure wherever a measurement is possible, and interpolate
only between measured points; and one measured shape gives a point, not a line.

## 2026-12-08, later: the fuller measurement's first run stopped at $2^{26}$

The schedules are all planned: 56 cells, which are three bounded widths over the 64-bit field at
eight lengths, the two dense presets at ten, and two bounded widths over the 128-bit field at
six.

The first run of the benchmark stopped at its first cell of $2^{26}$ coefficients, after the 21
rows of one plane at $2^{19}$ to $2^{25}$. Akita's helper for a point's Lagrange weights refuses
a table of more than $2^{25}$ entries. The benchmark now calls the routine beneath that helper.
Whether the rest of Akita's prover accepts a polynomial of $2^{26}$ coefficients is not yet
known. The script now leaves a cell that fails out of the table, with a line in its log, and
goes on, so that one unsupported length does not cost the run.

If $2^{26}$ cannot be measured, the step lengths above $2^{25}$ have no measured point above
them. By the rule against extrapolating, those configurations would be left unpriced.

To do next: run the benchmark again; then amend the commit in the Akita checkout, export the
patch again, and commit it with the script and the table. The tracked patch, script, and table
are still those of the first measurement, apart from the script, which is changed in the working
tree.

## 2026-12-08, afternoon: the opening in the model, and what its schedule trades

Branch `hinoki`. This entry supersedes the two before it where they differ.

**The measurement is complete.** Akita's prover does accept a polynomial of $2^{26}$ coefficients.
The table has 72 shapes from one run: one, five, seven, nine, and ten digit planes over the 64-bit
field at $2^{19}$ to $2^{26}$ coefficients; nine and ten planes over the 128-bit field at $2^{21}$
to $2^{26}$; and the dense presets of both fields at $2^{16}$ to $2^{25}$. Two runs of the 56 shapes
that both have agree to 3%. The five-plane and seven-plane presets were added so that an opening
between one plane and nine is priced between measured points: a straight line would have been low by
up to 26 ms at short lengths, and within 6% from $2^{22}$ up.

**The entry before last was wrong that the opening is mostly a fixed cost.** That held to $2^{23}$,
which is as far as the first measurement went. At nine planes the time is 275 ms at $2^{22}$, 406 ms
at $2^{24}$, and 837 ms at $2^{26}$. A plane is not worth a flat 10 ms either: from one plane to
nine is about 10 ms a plane at $2^{22}$ and 54 ms a plane at $2^{26}$, and from nine to ten is next
to nothing.

**In the model.** Every transaction of Kishu and of Akita's 64-bit and 128-bit fields pays one
opening, in either state of the page's checkbox for no proof-carrying data, interpolated linearly in
the number of coefficients between measured lengths and linearly in planes between measured plane
counts. A Kishu step is opened at one plane, Akita's own fields at their dense presets, and under
zero knowledge the masked accumulator at the mask's planes, which for Akita's own fields has a
coordinate for each digit and so is 22 or 43 times as long as the accumulator. A configuration whose
opening is outside the measured shapes has no transaction: the longer zero-knowledge configurations
of Akita's two fields, from about $2^{26.1}$ coordinates, and three of their longest without zero
knowledge. Akita over Pasta carries no opening. A leaf that a hardware wallet hands over is not
opened by the wallet. The plane count under zero knowledge takes the floor's own challenge weight;
the stored mask width elsewhere in the model takes the catalog's weight at every floor, which
differs at the 170-bit floor alone and is not reconciled.

**What it did to the figures.** In Kishu with zero knowledge the IronwoodJoinSplit in one step is
0.459 s at the 147-bit floor and 0.540 s at the 170-bit floor, where the pages said 0.214 s and
0.283 s. A recovery transaction is 0.319 s with zero knowledge and 0.169 s without. The earlier
figures were too low, since the opening was always to be paid. Small transactions change most: a
Zoodles spend by preimage without zero knowledge goes from 1.7 ms to 121 ms.

**What it overturned.** The opening is about three quarters of a recovery transaction, with zero
knowledge and without. It follows the accumulator's length, so it sets the step's length as the mask
did: the best recovery configuration is two steps of the same length either way, and without zero
knowledge it uses the sum-check, not the projection in one step. With proof-carrying data allowed,
the IronwoodJoinSplit takes two shorter steps and is 13% cheaper than in one step, where it was 51%.
The step table on the Kishu circuits page gives what a transaction pays once, the opening and with
zero knowledge the mask, in place of the mask alone.

**Where the opening's time goes** (two traced openings). Akita's opening is a chain of folds, each
of which makes a shorter witness of wider digits, down to a terminal witness that is sent in the
clear. At nine planes and $2^{22}$ coefficients the root fold over the polynomial takes 44 ms of 279
ms, and the five levels below it the rest. Within a sum-check each round halves, as it should.
Across levels the falling length is offset by the digit base, which rises from $2^3$ to $2^6$: a row
costs about 7 ns at base $2^4$ and 50 ns at base $2^6$. So the levels cost much the same, and every
opening ends in the same last levels, which is why small openings have a floor of about 100 ms.
There is no grinding cost to speak of, and the transforms of the public matrices are a few
milliseconds.

**The planner minimizes bytes.** Its score is proof bytes times $2^{18}$ plus the folds' output
witness lengths, so a byte outweighs a whole level of the tail, and the work it counts ignores the
digit base. Planned at lower weights, at $2^{22}$ coefficients and nine planes, and timed:

| Weight | Folds | Opening | Proof |
|---|---|---|---|
| $2^{18}$, as measured in the table | 5 | 286 ms | 63.4 kbytes |
| $2^{5}$ | 4 | 247 ms | 69.8 kbytes |
| $2^{4}$ | 3 | 227 ms | 82.8 kbytes |
| $2^{2}$ | 1 | 233 ms | 271.5 kbytes |

By the product of the transaction's time and the proof's size, the first two are equal and the third
is a step past the knee, under the ceiling of 100 kbytes that the user gave. One fold is no faster
than three under zero knowledge. Capping the digit base at $2^5$ or $2^4$ saves about 6%, less than
the trace suggested: narrower digits need more of them and leave longer witnesses. At one plane the
same weights give other depths, so a variant is identified by its weight and not by a number of
folds. The prover takes a schedule planned at another weight without complaint.

**Another run is needed** (the user: skip it for now). The page should plot a Kishu configuration at
the planner's own weight and again at $2^{4}$, the schedule that saves 59 ms of the opening above,
so that the page's other axes choose between them. That needs the weight as an option of the planner
in the patch for the Akita checkout (a variable read once in the planner's score, in place of its
constant), the script planning and timing the 40 Kishu shapes at that weight, a column for the
weight in the table, and the model's configurations doubled. Planning those shapes is an hour or
two, which is why it waits. A variant's proof bytes would be the model's bytes times the measured
ratio of the variant to the default at the same shape, since the model's bytes are planned at each
floor's own policy and the measurements are at Akita's 128-bit policy. Akita's own two fields would
stay at the default.

**The lesson for the model's optimizer** (the user). Optimizing one phase's parameters apart from
the others is premature: what a phase contributes depends on the rest of the proof system, as it did
for the windows of fixed-base multiplications. For each phase or component with parameters of its
own, keep several options near the knee of its frontier, then combine the phases' frontiers, by a
sum of frontiers or by the page's dominance test, or plot the cross product where that is not
cluttered. To find a knee on a log-log plot, sweep a line at 45 degrees, which is to minimize the
product of the two measures; that is a rule of thumb, and the points either side are worth a look.
And the planner should keep more of what it computes, so that a variant does not cost a run of
hours.

**Still to correct in the prose**, written under the reading that a masked accumulator is handed to
an aggregator, or under the old charge: the checkbox's label, which says that the opening is charged
if applicable; the section on no proof-carrying data, which describes a charge by the committed
digit; the frontier page's zero-knowledge section and its masking fold; the zk note's section on the
user's online cost; the reason given for a hardware wallet's handoff; and a sentence on the Ironwood
recovery page that a key's shared part approaches its share of the circuit. Not yet written: a note
on the frontier page that some zero-knowledge configurations of Akita's two fields have no
transaction and why, and the passage on the Proof Systems page on where split accumulation is used.

**How to work here**: a command shown to the user gets run, so show a benchmark's command only when
everything that it needs exists; and after a here-document's last line a command runs whatever came
before it, so a step that must follow a script's success goes on the here-document's own line.

## 2026-12-08, evening: the prose corrected, and Hinoki at its newer revision

Branch `hinoki`, not pushed since the cut at 7σ.

**Committed since the entry above**: a family's name in the list set as markup and not as text; and
the prose corrected for where split accumulation is used. The Proof Systems page has a section of
that name, with the bandwidth above which handing a masked accumulator to a helper would beat
opening it (over 510 Mbit/s at the 147-bit floor and 630 Mbit/s at the 170-bit floor, for the
IronwoodJoinSplit in one Kishu step and a helper that takes no time). The frontier page has a
section on the opening, which says which configurations have no transaction for want of a measured
shape: 28 of the 52 zero-knowledge configurations of Akita's 64-bit and 128-bit fields, and 3
without zero knowledge. The zk note still speaks of the aggregator in about thirty places; a
paragraph in its first section says how to read them for a transaction sent over a wide-area
network, and its body is not rewritten.

**Not settled**: the measured opening's time leaves out the commitment of the opened polynomial, 45
ms at nine planes and $2^{22}$ coefficients. The model is taken to charge that already, as the
mask's commitment. That the two are the same commitment is not verified, and if they are not, a
zero-knowledge transaction is undercharged by about that.

**Hinoki moved.** Its pull request was rebuilt on a refactoring of Halo 2's interfaces for other
backends (zcash/halo2#1023, with zcash/halo2#1020 and zcash/halo2#1022 as the tracking issues of the
two backends), and the circuit's pull request has one commit more, which builds the binary relation
in Orchard, makes the anchor public in two limbs, and regenerates the pinned circuit. Measured at
that head, on one thread, ten proofs after a warm-up: 0.594 s a proof and 0.546 s with the field's
arithmetic in assembly, where the revision before gave 0.601 s and 0.580 s; 47 ms of synthesis; a
proof of 74,804 bytes; 130 ms to verify. The compiled relation has 40,719 equations, 107,720 linear
terms, 72,691 products, and 83,678 slots on 8,234,480 witness bits, and the binary relation
2,173,796 gates with 1,262,448 products on 2,200,320 bits.

**Its peak memory is the key's preparation.** The process's peak footprint is 1,776 Mbytes after the
key is prepared and the same after eleven proofs, so the proofs do not exceed it. The preparation
includes a mock prover's check of the circuit. The figure the model carries bounds the prover's peak
and does not measure it, which the page and the regeneration chapter say. It varies by run, between
1,643 and 1,776 Mbytes in three runs.

**Its stages**, medians of ten traced proofs, of 602 ms: packing the witness 41 ms; the commitment
35 ms; the product sum-check over Pallas 32 ms; the lookup reduction under 1 ms; the bit sum-check
114 ms; the binary sum-check of the hashes 128 ms; and the opening 259 ms, of which the integer
product reduction is 185 ms and BEEP 32 ms. The stages that follow the witness's bits, the bit
sum-check, the product reduction, and the commitment, are 56% of the proof, and the one that follows
the Pallas products is 5%.

**The benchmark is patched.** This revision times synthesis and proving together, and synthesis is
private to the backend. Two tracked patches time them apart and report memory at both points, one
for Halo 2 and one for Orchard, with a script that reads a traced run for the stages. The
regeneration chapter has the recipe.

**Next, for Hinoki** (the user: it must be possible to estimate its performance for other circuits).
A cost per witness bit, per product, and per bit of the binary relation, from the stages above, each
stage following mostly one of the three. One circuit cannot check such rates: the prototype's
benchmark instructions describe a replay of the Ironwood Action circuit, a much smaller one, which
has not been tried here. For a circuit that is not built, the counts would come from this study's
own accounting of bits and multiplications, which is an approximation to state on the page. The
model's BitZ charges 510 committed bits a Pallas multiplication, where Hinoki's products sit in bits
that are mostly their operands.

**Also open**: the run for the faster opening schedule, in the entry above; and the working draft
that describes Hinoki for its author, which was written from the revision before this one and does
not have the single opening of the witness, the lookups by indexed tables, or the anchor's limbs.

## 2026-12-08, night: what is paid once in the rule, the Booleanity projection, and Hinoki's rates

Branch `hinoki`, not pushed since the cut at 7σ. Three commits since the entry above.

**The doodad rule charges what a transaction pays once** (the user: the rule charged the mask
alone, and has to serve with proof-carrying data and without). Fitted to the step table: without
zero knowledge about 100 million doodads at a step of $2^{21}$ digits and 36 million more for each
doubling; with zero knowledge 19 doodads for each digit of the step's length, 14 of them the mask,
plus about 170 million at $2^{21}$ digits and 19 million more for each doubling. The plain opening
follows the step's rank and not its length, and no smooth rule fits it better than about a tenth,
since the planner's schedule changes depth at some lengths. The rule also states the merges: about 8
million for a first step's, and about 20 million and 5.7 for each digit in use for any other. A
guard holds the rule to the table. The phrase "the step that it hands off" is gone from the rule: it
meant a handed-off accumulator, under the old reading.

**The Booleanity projection** is what the projection form of the Booleanity check is now called on
every page, to keep it apart from other uses of "projection" (the user). It has a section of its own
on the cost model's page, and the rule of thumb leaves it out. The reason is that it cannot be used
with zero knowledge. Two arguments tried on the way were wrong, and the user caught both. Its merge
is dearer by an amount that hardly moves with the step, about 130 million word multiplications, so
that is no argument against it at long steps. And it does win without zero knowledge for a large
transaction: priced in the model, a recovery transaction of two inputs is 5.4% dearer by it, one of
four inputs 4.5% cheaper, and one of 32 inputs 13% cheaper. At the crossover it pays no merge: it
takes one longer step where the sum-check form takes two. A masked form, by rejection sampling over
the projection's coordinates, is the natural route to zero knowledge and has not been examined.

**Hinoki's rates** (the user: its performance must be estimable for other circuits). The prototype's
archived benchmark was replayed at the earlier revision that it names: an Action circuit of 4.16
million witness bits and 44,613 products with no binary relation, and an earlier recovery circuit. A
tracked script does it, and every proof's digest is the published one. The model takes rates from
the measured IronwoodJoinSplit alone: about 41 ns a witness bit, 0.44 μs a product over Pallas, 59
ns a gate of the binary relation and 16 ns a bit of it, and 67 ms for the commitment and BEEP. Those
give the Action circuit's proof 2.4% low and the earlier recovery circuit's 1.4% high. What the
replay showed that one circuit could not: the commitment and BEEP follow the codeword, which is
$2^{28}$ bits in all three circuits, the Action circuit's at a lower rate; the product trees of the
opening take 22.4 to 22.9 ns a witness bit in all three; and what a proof takes beyond its timed
stages follows the binary relation's bits. The binary sum-check's rate is the weak one, a fifth
apart between the revisions. The limits are on the frontier page under "Estimating another circuit".

**Counting other circuits, begun.** The prototype's compiler is general: it compiles any Halo 2
circuit from static synthesis and prints the relation's counts, with no witness and no proof. A
counting test in a clone of the prototype's branch compiles the Action circuit at the measured
revision to exactly the archived fixture's counts, so the refactoring between the revisions did not
change what is compiled. What is missing is the other applications as Halo 2 circuits. The plan:
compile each gadget at two multiplicities and take the difference (fixed-base and variable-base
scalar multiplication, the two additions, a Sinsemilla chunk, a Poseidon permutation, a range check;
and for the binary relation a BLAKE2b and a BLAKE3 compression); check the sums against the compiled
Action circuit and IronwoodJoinSplit; then count each application by this study's inventory of
gadgets. The counting test is not yet a tracked patch.

**Decided** (the user): estimated Hinoki configurations are to be plotted, ranked with the strongest
assumption as the configurations derived from BEEP are, and only the estimated ones; the measured
configuration keeps its rank. It is likely, and not decided, that every circuit of the interim
protocol will be about the IronwoodJoinSplit's size, so that one opening profile serves.

**How to work here**: a derived figure that lands near a priced one can still be wrong about why, so
price the transaction in the model before quoting a break-even; and a count of checked links that
does not move when links are added means that the checker is not reading the page.

## 2026-12-09: cheaper additions, Hinoki's profiles, and a census of its circuits

Branch `hinoki`, not pushed since the cut at 7σ. Four commits since the entry above.

**The additions.** The model made every curve addition of the recovery circuits complete, and the
IronwoodJoinSplit's statement required it, which the user called an overspecification. What is
required is that no curve operation's soundness rest on discrete logarithms. Two changes follow.

- Inside a scalar multiplication the additions are incomplete, but for a fixed-base
  multiplication's last window and a variable-base multiplication's last four bits. The scalar's
  range rules out the exceptional cases there with no assumption, which the Ironwood formalization
  proves for the Orchard circuit (the user). A variable-base bit takes 6 field multiplications, by
  the optimization of Eisenträger, Lauter, and Montgomery for $2P + Q$, where it took 21.
- Sinsemilla's additions, which do rest on discrete logarithms in the specification, are incomplete
  additions with a check that the operands' x-coordinates differ. A chunk takes 7 field
  multiplications where it took 15 (the user agrees, and found nothing better for Kishu). The
  argument for the identity is by induction on the chain and rests on the check alone: that the
  table's points are not the identity does not give it, since with discrete logarithms a sum that
  meets the identity is a subset-sum problem (the user's correction).

For the IronwoodJoinSplit in Kishu with zero knowledge at the 147-bit floor, the digits go from 4.98
million to 3.23 million to 2.57 million, and one step from 0.459 s to 0.393 s to 0.355 s.

**Spendability under exclusion** (the user's argument, on the statement page). An exceptional case
has no proof. Such messages can be constructed, so the argument rests on who has to hash them: a
note's creator proved its commitment with the checks, or created it with the Orchard circuit before
discrete logarithms could be found; a spend repeats that message exactly; the viewing keys'
commitments are over the spender's own keys; and the trees are rehashed, which the user expects for
Sapling and Orchard recovery too. One case is left, a sender's: a recipient's address can probably
be made to meet an exceptional case in its own chunks, so that no output to it has a proof, which a
sender can detect before proving. Whether such an address should be invalid when decoded is not
decided. ZIP 2005 asks for complete additions throughout and is to be revised separately.

**Hinoki's opening profiles.** The replay script has a sweep, and its table is tracked: both
fixtures at first rates of 1/16 to 1/128, with the query grinding and the fold arity varied apart.
The commitment is proportional to the codeword, 0.12 to 0.14 ns a bit. BEEP's own work follows the
witness, 2.4 to 2.8 ns a bit, and the rest of BEEP is grinding, which grows as the rate falls. I had
attributed BEEP to the codeword from two profiles that also differed in grinding. Sixteen bits of
query grinding cost 1.3% of the Action circuit's proof and save 4.9 kbytes. The product of time and
size is least at a first rate of 1/32 for the earlier recovery circuit. A doubling of the witness at
one profile adds 6,600 to 7,100 bytes; for Kishu a doubling of the step adds 662 bytes at the
147-bit floor. The estimator charges the commitment by the codeword's bits and takes the grinding as
the profile's, and gives the six replayed proofs 2.2% to 4.6% low. Runs in different sessions
differed by up to 4%.

**On grinding** (the user). It is legitimate where it is a small proportion of the proving time. In
the case considered it is in one phase: the attacker pays its factor on every attempt at that phase,
which would otherwise cost a hash, and the honest prover pays it once beside a whole proof.

**A census of the prototype's circuits by region**, not yet tracked. A change to the compiler
records what each gate and lookup row adds to the relation, by the advice cell that owns it, and a
test sums that by the name of the region. The sums are exact for both circuits. The
IronwoodJoinSplit's witness outside the binary relation is 6.03 million bits, of which 2,565
complete additions are 4.82 million, at 1,881 bits and 20 products each; they divide as 576
fixed-base windows, about 1,020 in two variable-base multiplications, and about 970 in Sinsemilla.
The Action circuit has the same cost for a complete addition and for a Poseidon permutation. So the
prototype's circuit would gain from the same two changes as the model, by an estimated quarter of
its proving time, though its witness would still be padded to $2^{23}$ bits. Its arithmetization
takes products of higher degree, so its best form of these additions is not Kishu's and is to be
counted by compiling it, not by multiplications.

**Not done, for Hinoki**: a tracked patch, table, and recipe for the census; the binary relation's
gates by hash; the mapping from this study's inventory of gadgets to the prototype's regions; a rule
for a proof's size at another length; and then the estimated configurations, ranked with the
strongest assumption. A draft comment for the prototype's pull request, on the census and the
additions, is written and not posted.

**How to work here**: commit at each logical boundary without asking, since a commit can be revised;
but once the user has suggested an edit, more are likely, so batch a run of edits and use the
quickest build that suffices. Vary one parameter at a time before saying what a stage follows.

## 2026-12-09, later: a live tree, the census, and estimated Hinoki configurations

Branch `hinoki`, pushed by the user at the commit that restated the sender's case; seven commits
since, not pushed.

**The IronwoodJoinSplit's tree is live.** The model had priced an input's path as the recovery
circuit's, 27 levels with a static cap, which is right for a frozen pool. The Ironwood pool still
takes notes, so no level can come from a cap, and the depth is a choice: 32, the depth of the
Orchard and Ironwood trees (the user). A level costs under 1% of the circuit and doubles the
capacity. As a very conservative bound, blocks of 100 Mbytes every 10 seconds holding nothing but
these proofs would fill 32 levels in 186 days; the user does not take that load as one to plan
for. The statement page has a "Design rationale" section, with "Note commitment tree" and "Elliptic
curve operations", and links the formalization's files where the scalar multiplications'
incomplete additions are proved sound.

**The census is tracked.** Two patches, a script, and a table: the prototype's compiler records
what each gate and lookup row adds to the relation, by the advice cell that owns it, and tests sum
that by the Halo 2 region's name; the binary relation's builder reports its bits by path and by
hash call. The sums are the compiled totals exactly. A BLAKE3 compression is about 18,400 bits of
the binary relation and a BLAKE2b compression about 61,800, the same within 1% whatever the call's
length. The prototype's fixed-base windows are of four bits, selected by a gate; its Sinsemilla
generators are bound by a lookup.

**Estimated configurations.** A circuit is priced by its inventory of gadgets, each at the census's
unit cost, and the measured circuit's rates. The inventory is the model's own and agrees with the
census of the prototype's IronwoodJoinSplit in every kind: nine fixed-base and two variable-base
multiplications, 487 Sinsemilla chunks, two Poseidon permutations, 16 BLAKE2b compressions, two
paths. Two designs: as the prototype builds, and with the Orchard circuit's gadgets and Sinsemilla
that excludes exceptions. With the second the IronwoodJoinSplit is estimated at 0.445 s against the
measured 0.594 s. The estimates are configurations of the Hinoki family, one for each design and
padded length, plotted against the transaction's time and the verifier's alone. The verifier's time
does not move with the profile; it is taken to follow products and binary gates, and gives the
measured circuit's 11% low. Choosing a window width for Hinoki would need a new gadget and is left
out (the user: fine for now). Only the IronwoodJoinSplit and a recovery transaction of one input
have inventories.

**Hinoki's native relation** is not Plonkish: a witness of bits; slots, which are intervals of
those bits read as integers of a declared width; equations over Pallas that are sums of products of
linear forms in the slots, of high degree; indexed lookups; and a relation of XOR and AND gates over
the binary field on further bits, bound to slots.

**A possible direction** (the user: record it, not for now). Hinoki's relation and Kishu's are close
enough for a shared model in the manner of CCS: constraints as sums of products of matrix-vector
products, with three additions that both systems have in some form. Variables are typed by a
declared range, with a cost of proving the range in each system; constraint sets over several
fields share one witness through bindings; and a lookup is a kind of constraint that a system
without a lookup argument lowers to constraints. It would have two levels: an application as an
inventory of gadgets, which now exists for Hinoki, and each gadget in such a form over its natural
field, with lowering rules to a target for the degree and for arithmetic emulated in another field.
The choices that are now inside cost formulas, windows and multiplication routes, would become
choices among lowerings, and one description of a gadget would price every family.

**Open for Hinoki**: inventories for the other applications, with the hashes that the prototype has
no binary circuit for scaled from BLAKE2b and BLAKE3; whether costs follow the padded length; and
the binary sum-check's rate.

## 2026-12-09, evening: the figures' basis as a requirement, and Hinoki on hashes

Branch `hinoki`. This entry follows the one above; the branch is ready for a pull request.

**A fault of mine, found by the user.** The estimated Hinoki configurations removed the measured one
from the page's data for a day. The model prunes, within a family, any configuration that another
beats on all its own measures, which is sound where those measures do not depend on the
application. A one-proof configuration's measures are those of the circuit it carries, so two that
carry different circuits must not prune each other. They no longer do. The check that would have
caught it is to ask the page, at the settings a change is for, which configurations it plots.

**How well figures are founded is a requirement of its own** (the user), beside the assumption:
measured, calibrated, modelled, and last estimated, by configuration. A configuration is dominated
only by one whose figures are at least as well founded. The frontier table's column gives each
configuration's own basis. The 170-bit floor's configurations keep their families' assumptions (the
user: the figures are better founded now; they are all still design changes); the configurations
derived from BEEP are still ranked with the strongest assumption.

**Hinoki on circuits of hashes alone.** Such a circuit is priced by the AND gates of its Boolean
circuit: the prototype's binary relation takes 1.76 bits a gate of BLAKE3 and 1.70 of BLAKE2b.
Ten applications have estimates, where the witness pads to $2^{21}$ to $2^{25}$ bits; the longer
ones extrapolate the rates by up to two doublings, against the rule to interpolate only, because a
Bonsai verifier pads to $2^{25}$. It is estimated at 3.26 s, where Kishu's is 0.378 s without zero
knowledge and the model's BitZ 0.107 s. A table on the page gives each estimate by part. Why Hinoki
is dear there: every witness bit, those of the binary relation among them, is carried through the
Pallas side, the bit sum-check and the product trees, which a circuit with no Pallas arithmetic
would not need; and the binary sum-check's rate is the least sure.

**What the product trees are.** They are the exponent lift that joins a claim over Pallas to a
commitment of bits in the binary field: each bit's Pallas weight is split into three integer
digits, and for each digit a product tree with leaves $1 + (g^{d_i} - 1) b_i$ has root $g^s$ for the
integer sum $s$. GKR runs down the trees. It is not the lookups' argument, which is LogUp over
Pallas and takes under a millisecond, and it is no part of the binary relation's proof. Kishu has
none of it, since its commitment and its constraints share one field; it pays a range check on
every digit and emulates Pallas arithmetic instead.

**Why the model's BitZ is probably optimistic, more exactly.** Its 6 to 7 ns a committed bit is the
proof of concept's measured opening with the paper's share for the PIOP, on witnesses of SHA-256
and multiplications modulo $2^{32}$, applied to any circuit. Hinoki's Pallas side is 44 ns a bit:
its bit sum-check over Pallas has no counterpart in those figures, and its product trees are six
times the proof of concept's, which the three wide digits of a Pallas weight would explain. Not
confirmed in either code base. Running the proof of concept on a witness modulo a 255-bit prime
would settle whether BitZ's rows for Pallas circuits should move.

**Spread tables** (the user). A lookup from a value to its spread form, zeros between its bits, does
bit logic by integer addition in the arithmetic part, as Halo 2's SHA-256 gadget does. In Hinoki it
would trade the binary relation, where XOR is free and an addition costs about 32 gates at 118 ns
a bit, for the arithmetic part, where an addition is nearly free and an XOR costs lookups at 44 ns
a bit over three or four times the bits. By rough arithmetic that is about level for BLAKE2 and
BLAKE3, and better for SHA-2's and SHA-3's wide bit logic. It cannot be counted yet: the
prototype's compiler has indexed lookups for Sinsemilla's table alone, and any other table costs a
selector bit a row at each use.

## 2026-12-09, last: two pull requests, and where things stand

The work of the entries since 2026-12-07 is in two pull requests. The first is merged, and the
second is a draft.

- zcash/pqzcash#51, merged, from the branch `what-a-transaction-pays`: Hinoki as a measured family
  at both revisions, the opening measured and charged to every transaction, the cut at 7σ, the
  doodad rule, and the Booleanity projection's section. It ends at the commit that gives the
  Booleanity projection its section.
- zcash/pqzcash#50, from the branch `hinoki`: everything after that. Its description was written for
  the whole and is to be trimmed of the first part's sections.

The cut is along the history as it was, with no commit changed, because the themes are interleaved
and nearly every commit regenerates figures in the same files: a split by theme would be a rebase
with a conflict at almost every step. The working-notes commit that covers the doodad rule and the
Booleanity projection is in the second part.

The comment on the census and the additions is posted on the prototype's pull request,
zcash/orchard#605. It offers a pull request for the compiler's counting change.

**Open**, none of it blocking either pull request: whether the BitZ proof of concept can be run on a
witness modulo a 255-bit prime, which would say whether the model's BitZ rows for Pallas circuits
should move; inventories for the other applications with curve arithmetic; whether Hinoki's costs
follow the bits in use or the padded length; the binary sum-check's rate; the planning run for the
faster opening schedule; whether the opening's commitment time is already charged as the mask's;
and the zk note's body, which still speaks of the aggregator.

## 2026-12-09, after the merges: the grid's shape, a Hinoki section, and Tanuki

zcash/pqzcash#50 is merged, as #51 was. Branch `product-tree-shape`, from the merged `main`.

**The product trees, compared.** The entry above says that Hinoki's product trees take six times
the BitZ proof of concept's. Measured at the same $2^{23}$ bits, on mains, it is about nine: 189 ms
against 20.7 ms. The proof of concept cannot open at a 255-bit modulus: its prime is at most 113
bits, since the exponent lift needs the integer sum under the binary field's group order. So the
question of the entry above was the wrong one. BitZ opens at a small random prime whatever the
ring is, with one tree a column, and pays for Pallas in committed quotients. Hinoki opens over
Pallas with three digits of 86 bits and a tree for each. The model's BitZ rows stay as they are.

**The shape of the grid of bits** accounts for the rest. Three of the nine is the digits. The other
three is that the proof of concept is built for a wide grid, $2^{13}$ rows, and takes 4.2 times as
long in Hinoki's $2^{17}$, where it is slower for each tree than Hinoki is. Hinoki's trees take the
same time in any shape of up to $2^{15}$ rows and longer above. A column costs 16 bytes of proof for
each digit, so a wide grid is a larger proof. Both programs are measured in six shapes, by a new
script for the proof of concept and more rows of Hinoki's sweep.

**The measured IronwoodJoinSplit by shape**, with its row count read from the environment by a
fourth patch: its time is level within 3.8% from $2^{14}$ to $2^{17}$ rows and 13% longer at
$2^{18}$, so the product of its time and size is least at the prototype's own $2^{17}$ rows. The run
at that shape reproduces the measured proof's size, and its time within 0.3%. The earlier recovery
circuit's knee is at $2^{16}$: a knee belongs to a circuit. Each shape whose product is within 15%
of the least is a measured configuration of the family (the user's rule), which is $2^{15}$ to
$2^{18}$ rows. The verifier's time moves with the shape, which the page had not allowed for.

**A Hinoki section of the book** (the user), under Proof Systems after Kishu's: an introduction,
"Hinoki's Arithmetization", which is new, and "Hinoki's Measurements and Estimates", which is what
the frontier page's Hinoki section held. The frontier page keeps what it plots and on what terms.
The arithmetization page was written from the prototype's source: a witness of bits; slots; a
compiler that specializes gates row by row, resolves copy cycles to one wire, and infers widths;
equations over Pallas as sums of products of linear forms; lookups by LogUp for two table formats;
a binary relation bound to cells; and one opening through the exponent lift.

**Guards, one a claim** (the user: a failure should show what has failed). The shape's guards are
six, each around its own sentence. That caught two wrong claims of mine as they were written. The
older guard on Hinoki's estimates still bundles six claims.

**Tanuki, a possible family** (the user; not modelled). Hinoki's commitment, opening, and binary
relation, with Kishu's way of doing Pallas arithmetic, by limbs or by projection from a smaller
checking field, and constraints of degree two. Under a commitment to bits a Booleanity check proves
nothing, and tribits lose their reason, so the hybrid would drop both; the user has not answered
whether ze meant them kept. It would have fewer trees in the lift and sum-checks in a small field,
and would emulate Pallas. With no Akita the checking field is free to choose, and a prime of about
113 bits makes it close to BitZ as its paper gives it. Priced from Hinoki's measured parts, it would
say how much of the gap between the model's BitZ and measured Hinoki is the choice to work over
Pallas.

**Open**: the guard on Hinoki's estimates, to split; Tanuki, if wanted; and the items of the entry
above but for the first.

**How to work here**: the proof of concept's benchmark needs `RAYON_NUM_THREADS=1` as well as its
own flag for one thread; vary one parameter in both programs before calling a gap unexplained; and
measure the circuit that is plotted, since another circuit's curve has its knee elsewhere.

## 2026-12-09, night: to do later, a planner that prices a row by its digit base

Recorded at the user's word, for later. Akita's opening has a floor of about 110 ms for a Kishu step
of up to $2^{21}$ digits, and is about four fifths of a Kishu proof at every size. The floor is the
tail of the fold chain: every opening ends in the same last levels, and a row there costs several
times what it does at the top, since the digit base rises from $2^3$ to $2^6$ as the witness
shortens. The planner's score is proof bytes at a weight of $2^{18}$ plus the folds' output
lengths, with no account of the digit base, so it always folds to the end.

Two things follow, the second of which is the new one.

- **The run already deferred**: plan and time the Kishu shapes at a lower weight, $2^4$, and plot
  each configuration at both weights. At nine planes and $2^{22}$ coefficients that weight saved 21%
  of the opening for 19 kbytes. A Kishu step with no zero knowledge is opened at one plane, which
  has not been timed at another weight.
- **Change the planner's objective** (the user: we can change the planner). A score that prices a
  row of a fold by its digit base, from the measured costs of a row at each base, would let the
  planner find schedules that are both small and fast, where a lower weight can only trade bytes
  for time. It needs the planner's cost of a level made a function of its base, in the patch for
  the Akita checkout; the rows' measured costs by base, of which two are in the entry of
  2026-12-08, afternoon; and then the same planning and timing run as above.

The comparison that this bears on: with no zero knowledge the IronwoodJoinSplit in one proof is
195 ms in Kishu against an estimated 217 ms in Tanuki, so a fifth of Kishu's opening decides which
is ahead.

## 2026-12-09, night: Tanuki, and Kishu's one proof

zcash/pqzcash#52 is merged. Branch `tanuki`, from the merged `main`, three commits, not pushed.

**Tanuki** (the user's design and name) is Kishu's arithmetization over Hinoki's commitment and
opening: a variable is an integer of a declared width, committed as its bits, so no range check is
proved; constraints of degree two over the 64-bit field's extension; Pallas by the fingerprint
route; hashes in the arithmetization; and a lift of two digits. The other reading, a hash-based
commitment to field elements, was set aside: such a code gains nothing from a digit being small,
and a field element costs about a hundred times a bit to commit. It has a page of the book and is
a family on the plot, estimated from parts with stated sources. For the IronwoodJoinSplit it is
217 ms, with the product trees 42% of that and the two transplanted parts, the trees at two digits
and the bit sum-check, 51%. It has no verifier's time yet, so it is plotted only where both
measures are the transaction prover; the decider's cost is the next thing to estimate (the user).

**The arithmetization is shared** (the user). Kishu's witness is defined for the writer of a
circuit as integers of declared widths below the modulus, which are then split into as many
tribits as possible with the remainder as bits; the model's `word_digits` already did this. So a
word of $k$ bits is $k$ bits in both designs, and one description of a gadget serves both.

**Hinoki's hashes are 45% of its proof**, 268 ms: the binary sum-check, the same bits' share of the
Pallas side, and packing. In Kishu's arithmetization the same hashes are fewer bits by 1.6 times,
since an addition is linear over a prime field and a carry chain over the binary one. The hash
bits pay the Pallas side for nothing, which could be avoided: the comment posted on zcash/halo2#1021
suggests columns of their own for the binary relation's bits and bindings in the binary field.

**Kishu's one proof was overcharged.** A step's room left out the step's own transcript and the
fingerprint route's, which are verified in a merge above; one proof has no merge above it. With
that corrected the IronwoodJoinSplit in one proof with zero knowledge is 0.346 s at the 147-bit
floor, from 0.380 s, and is 2% cheaper than two steps with proof-carrying data, where it was 8%
dearer. Shorter steps with no merge are offered for one proof alone; they change nothing, because
Akita's opening is nearly flat below $2^{21}$ digits, at about 110 ms. That floor is why Tanuki
is ahead on a recovery transaction of one input, 98 ms against 133 ms, and behind on the
IronwoodJoinSplit, 217 ms against 195 ms: Kishu has a floor and Tanuki a slope.

**Open**: Tanuki's decider; whether Hinoki's costs follow the bits in use or the padded length,
on which Tanuki's standing against Kishu for a small circuit depends; the other applications in
Tanuki, which need each application's constraint counts kept as counts; hashes in a binary
relation that skips the lift; the planner, in the entry above; and the older guard on Hinoki's
estimates, which still bundles six claims.

**How to work here**: a configuration that is in the page's data and selected may still be drawn
at no setting, so ask the page for the table's rows at the settings a reader would use; and read
the code before explaining a label, since "of them the merge" described the configuration and not
what one proof used of it.

## 2026-12-10: the decider, Tanuki's standing, and Hinoki's new revision (unfinished)

Branch `tanuki`, from the merged `main`, not pushed. This entry covers the commits since the
entry "Tanuki, and Kishu's one proof", and an update of Hinoki that is part done.

**Deciders.** Hinoki's verifier was timed inside its stages. At the revision then measured the
binary relation was 58% of it, and about 39 ms followed neither the products nor the gates, which
a two-circuit fit had put into the rate for a product; the rule for other circuits is now taken
from the stages. Tanuki's decider is estimated as the opening's verification, at two digits of
three, and one pass over Kishu's coefficients. The checkbox for no proof-carrying data now sets
what a decider is (the user): with it on, a decider is the whole verification of the one proof,
shown for the transaction prover's application, and Kishu's has the evaluation of its constraints
added. The model has no such count for BitZ, the $\mathbb{F}_2$ family, or Akita's own fields.

**Tanuki** is a codename, pending a decision of whether to merge its changes into Hinoki (the
user). It is priced on the ten applications of hashes alone as well, and set against Hinoki part
by part. A Halo 2 circuit can be compiled to its arithmetization, which I first denied; the user
would rather, for production, translate the gadgets into Clean, prove them correct, and run that
to emit the constraints. Later, LogUp is to be tried in Kishu (the user).

**The PLONK with FRI prototype is removed** from the model and the pages (the user).

**Hinoki has moved, and the model has not followed yet.** The prototype now has masking for zero
knowledge, incomplete additions in its scalar multiplications as this study suggested, a binary
relation of about half the bits, and additions of whole words checked by equations. It gains a
commit every hour or two, so a revision is named and not chased. Measured and tracked at orchard
c454be8da78a, which pins halo2 65459b313387:

- `estimates/hinoki-variants.tsv`, by `scripts/hinoki-variants.sh`: seven opening profiles, one
  thread, ten proofs each, with the prover's and the verifier's stages. With compact masking a
  proof takes 386 ms and is 71.7 kbytes, with a verifier of 91 ms and a prover's peak of 70
  Mbytes of allocated bytes; with no masking 353 ms, 66.3 kbytes, and 85 ms. The earlier revision
  took 594 ms with no masking. Masking costs about 8%. A second run on a quiet machine agreed
  within 1% for six profiles.
- The patches for that revision, with no revision in their names: the backend's timers and its
  census, and the circuit's profile switches, counting allocator, and census tests.

Done and not yet tracked, because the model's guards tie the census to the measured record: the
census at that revision. The IronwoodJoinSplit is 2,401,348 bits outside the binary relation,
1,301,396 inside, 33,668 products, and 18,836 equations; complete point additions are 17 regions
where they were 2,565; a BLAKE3 compression is about 11,000 bits of the binary relation where it
was 18,400. "Compact" is a form of the masking, not of the opening: there is no unmasked compact
profile.

**What remains of the update**, one change to make together (the user: redo the census first,
then update everything at once, at the latest revision):

1. The model's measured record, the verifier's stages, and the measured configurations, from
   the table: with zero knowledge the masked compact profiles whose product of time and size is
   within 15% of the best, labelled as masked, and two with no masking.
2. The census table and what is built on it. The prototype's circuit is now what the model
   called the design with Orchard's gadgets, so the two designs become one, with its gadgets'
   costs read from the new regions.
3. The rates, from the unmasked profile's stages, by the binary relation's bits, since the
   benchmark no longer prints its gates; then the estimates for other circuits, and Tanuki.
4. The pages: Hinoki's measurements, its arithmetization where it gives counts, Tanuki, and the
   frontier page's Hinoki section, which still says that it is not zero-knowledge.
5. The earlier revision's patches removed, and its analyses that were not made again either made
   again or said to be of that revision: the replay's check of the rates, the opening's
   profiles, and the grid's shapes against the BitZ paper's code.

A first step of item 1 was begun and set aside, since it does not run until item 2 is done with
it: the measured record read from the table, with the earlier one kept under another name.

**What the new revision does to Tanuki's case.** Two of its three advantages over the earlier
Hinoki were things that Hinoki could do for itself, and has: a smaller arithmetic witness and a
leaner binary relation. What is left is the field of the constraints: the sum-checks over Pallas,
three digits in the lift, and a binary relation whose sum-check is still 61 ms and whose
verification is over half of the verifier. The user expects the gap to narrow and Tanuki to keep
a substantial lead; that is not yet computed.

**How to work here**: say which revision a figure is of before quoting it, and check a pull
request's head again before starting on it; a census that attributes each gate to a cell must be
kept in step with any pass that removes gates; and write a script or a commit message with the
file tool whenever a command would need a second here-document.

## 2026-12-10, later: Hinoki's new revision in the model, and where Tanuki stands

Branch `tanuki`, not pushed. The update that the entry above lists is made, in one commit.

**The model's Hinoki** is of orchard c454be8da78a, which pins halo2 65459b313387. Its record is read
from the table of profiles. Five profiles are measured configurations: three with compact masking,
shown where zero knowledge is required, and two with none. With no masking a proof takes 0.353 s and
is 66 kbytes, with a verifier of 85 ms; with compact masking, 0.386 s and 72 kbytes. The estimates
for other circuits are of a proof with no masking, so with zero knowledge the family shows the
IronwoodJoinSplit alone.

**One design.** The prototype's circuit has incomplete additions in its scalar multiplications and
exception-excluding ones in Sinsemilla, by a running product of differences. So the design that
took Orchard's gadgets is gone, and a circuit with curve arithmetic is priced from the census of
the prototype's own. The model's other families already price Sinsemilla with a check on each
addition (the user: every proof system should have that optimization).

**Kept from earlier revisions**, in a last section of the measurements page (the user): the
replay's check of the rates and of the verifier's rule, the opening's profiles, and the product
trees against the BitZ paper's code. The earlier measurement is `HINOKI_EARLIER` in the model, and
its patches stay so that those figures can be regenerated. Nothing at the new revision checks that
its rates carry to another circuit, since one circuit is measured there.

**Tanuki's lead has narrowed.** Its estimate for the IronwoodJoinSplit is 269 ms, 24% under
Hinoki's 353 ms, where it was 217 ms against 594 ms. Hinoki's witness is now 3.70 million bits and
Tanuki's is 6.14 million, since Hinoki's curve arithmetic is native and Tanuki commits a quotient
beside each product. So the product trees, the rest of the opening, and the commitment each take
longer in Tanuki, and what it saves is the binary relation and the bit sum-check over Pallas. For
circuits of hashes alone it is between three tenths and two fifths of Hinoki's estimate. Its
verifier is 20 ms against 85 ms. Against Kishu with no zero knowledge it is 38% above for the
IronwoodJoinSplit and 6% under for a recovery transaction of one input.

**How to read that** (the user). Tanuki's comparison is mainly with Hinoki: both are hash-based
and avoid lattice assumptions, with different trades. Kishu's advantage is that it reaches a higher
security floor efficiently for one who accepts lattice assumptions. Kishu, Hinoki, and Tanuki are
all leading candidates. And Tanuki's circuits and profile have not been chosen again for it: the
circuits are Kishu's, chosen for Akita's costs, and the profile is Hinoki's for a witness of half
the length, with a first rate of 1/64 that doubles Tanuki's commitment. Improvements are to be
expected.

**Open**: Tanuki with its own profile and with circuits chosen for a count of bits; a lookup
argument in Tanuki and Kishu, whose constraints pay for a table at every selection; a second
circuit measured at the new revision, to check the rates; estimates of a masked proof for other
circuits; whether a cost follows the bits in use or the padded length, which the new revision's
one witness, 88% full, does not settle; and the items of the entry of 2026-12-09, night, that are
not the decider.

**How to work here**: a hash application's priced range is from half the measured circuit's length
to four times it, which now excludes the circuits hashed with SHA-3 for Tanuki; and a variable
named in the figures' function may shadow a helper of the model, so run the model after each
block.

## 2026-12-10, evening: one quotient, Tanuki's zero knowledge, and the masking by layer

Branch `tanuki`, a draft as zcash/pqzcash#53. The commits after the pull request was opened are
not pushed.

**One quotient for a step's multiplications**, on Kishu's fingerprint route, which Tanuki takes
(the user had assumed it was already so). A multiplication commits its result alone; the verifier
draws a weight for each relation after the witness is committed; and the prover commits one integer
for the weighted sum before the primes are drawn. Deferring reductions in the usual sense gains
nothing on this route: an addition is a linear form and free, and each multiplication's result is
needed. The limb route and BitZ are left alone (the user). The IronwoodJoinSplit in Kishu is 2.26
million digits, from 2.98 million, and one proof of it with zero knowledge takes 0.308 s, from
0.346 s. Tanuki's witness for it is 3.98 million bits, from 6.14 million, which pads to Hinoki's
length, and its estimate is 175 ms, from 269 ms: half of Hinoki's 353 ms.

**Where it comes from.** Campanelli and Hall-Andersen have the fingerprinting, and a quotient for
each reduction. Aerie replaces the quotients of its divisibility checks by a random projection
drawn after the commitment, which is this. Both are cited on the circuits page. Aerie also keeps
out of its commitment whatever is defined from committed data, and reduces a claim on it by a
further sum-check stage; with one quotient shared, that would let a formula's unreduced
intermediates go uncommitted. That is not counted and would be a protocol design.

**What the shared quotient needs proved** is sketched on the circuits page, with its bounds
computed by the model. Two things came out of it. Three primes test the one identity to 126.4
bits, where they gave a relation with its own quotient 127.6, so both are under 128. And a weight
for each relation is a hash for every few relations: little for a native verifier, far too much
inside a merge's circuit. Weights that are a tensor of one challenge for each bit of the index
cost nothing for each relation and need a fourth prime. **Not decided** (asked of the user): which
form to take. The model prices a weight for each relation and does not charge a merge for
deriving them, so its configurations with proof-carrying data are low by that.

**Hinoki and the binary relation's bits.** At the measured revision, which is still the head, the
binary relation's bits go through the whole Pallas side of the opening. What landed is that the
relation is smaller: XORs are derived wires, and word additions are equations over Pallas. A
follow-up comment on zcash/halo2#1021 says so. Word additions give some of the slice's bits a
Pallas weight of their own, so binding in the binary field no longer covers everything.

**Tanuki with zero knowledge** is priced by Hinoki's compact masking, from Hinoki's circuit at
one profile with the masking and without: 197 ms for the IronwoodJoinSplit, 13% over its 175 ms,
against Hinoki's measured 386 ms and Kishu's 308 ms. The user's caution: Hinoki's masking is
probably not optimized, so this is likely an upper estimate, and for the same reason Hinoki's
cost is no ground for raising BitZ's derived charge for zero knowledge.

**The masking by layer.** Five more profiles mask one more layer each, in the full form. Full
masking adds 102 ms to a proof. The commitment and BEEP are 78 ms of that, and the two layers over
Pallas together 6.5 ms, within the difference between two runs. So the part that Tanuki would do in
its own field is small, and its estimate has 4.9 ms for it. A benchmark of a masked sum-check
over the 64-bit field was not written; the user took the bound as enough.

**Tanuki against the model's BitZ.** BitZ's 73 ms for the IronwoodJoinSplit is a proof of about 315
kbytes at rate 1/2. At rate 1/64, Hinoki's and Tanuki's, the model's configuration with zero
knowledge is 167 ms and 136 kbytes, and at 1/32 it is 122 ms and 140 kbytes, against Tanuki's 197 ms
and 71 kbytes with zero knowledge. The rest of the difference is one product tree a column where
Tanuki has two; a share for the PIOP that is taken from the paper's table for another workload; and
no grinding charged to BitZ.

**Open**: the form of the weights; rates measured across families, BitZ at Hinoki's and Hinoki at
BitZ's, so that they compare at the same rate (the user, for later); Tanuki with a checking field
of one prime of about 110 bits, which would give one tree a column; uncommitted intermediates
after Aerie; and the open items of the entry above.

**How to work here**: a profile's ladder says how much is masked, and only two ladders are
zero-knowledge, so a table of profiles is filtered by kind before anything is plotted; a figure
marker cannot sit inside a math span; and before saying that a prototype has or lacks a feature,
read the revision's source and its own protocol notes.

## 2026-12-10, night: the fingerprint route's column sums corrected, and four short primes

Branch `tanuki`, draft zcash/pqzcash#53; these commits are not pushed.

**The mistake.** A column sum is a row's weight times a digit, added down a column, and it is
checked as one claim in the 64-bit field, so it must not wrap around the modulus. The model had
about the square root of a step's length in terms for each sum, with 52-bit primes and a 61-bit
word. Those do not fit: with Kishu's signed digits of magnitude up to 4 such a sum reaches about 64
bits. The route's first version had sums of $2^9$ terms over bits, which was consistent; the count
drifted to the square split when the digits became tribits. Nothing tied the three factors
together. Every figure for Kishu on the fingerprint route before this, the merged pages' among
them, undercounts the sums. The user found it by asking how many values a sum has.

**As it is now.** A guard holds the bound: a weight, times the most terms, times the digit's
magnitude, below half the modulus for Kishu and below it for bits. The shared quotient's weights
are a tensor of one challenge for each bit of a relation's index (the user), so a merge derives
nothing for each relation. The route takes four primes of the shortest length that tests the
identity to 128 bits, which is 45 bits (the user: a fourth prime costs less than longer primes do,
since a shorter prime leaves room for more terms). How many terms a sum has is a trade between
the prover and the verifier (the user): square where a merge verifies the step, and as many as
exactness allows for one proof, where the verifier's work on the sums is to stay a small part of
its time. Tanuki is charged the route's sums, which it was not, and its verifier the weights.

**Results.** Kishu's fingerprint route is ahead of its limb route in every case. The
IronwoodJoinSplit in one proof with zero knowledge is 0.307 s, and with proof-carrying data
0.337 s. Tanuki is 175 ms for it with no zero knowledge and 198 ms with. Between the correction
and the four short primes the tree briefly held three 54-bit primes, at which the route lost to
limbs and Tanuki was 229 ms; those figures are in one commit's pages only.

**Open**: a column sum's word is as wide as the field, whose modulus is 59 below $2^{64}$, so a
word can hold a few values that are not below the modulus, and the sketch does not argue them
away; the sketch's worked steps are for a weight for each relation, and the tensor form has one
sentence; the shared quotient on the limb route, which the user set aside; sums over columns that
hold only bits, which could be longer in Kishu; and the constants that recompute the 64-bit
modulus, to fold into one.

**How to work here**: when a width is the product of several factors, guard the product; a
parameter that is a trade between two parties should say which party's cost binds in each
setting; and before building on a route, check its own bound.

## 2026-12-10, last: a merge's charge, the page's defaults, and where the branch stands

Branch `tanuki`, draft zcash/pqzcash#53. The commits since the pull request was opened are not
pushed, and its description is of the branch as it was then.

**A merge is charged for the fingerprint route's weights**: two multiplications for each row of
the grid and two for each column, for each prime, in its circuit. Each merged step takes the grid
that costs it fewest digits, which is square or twice as tall. At $2^{21}$ digits the merge's
multiplications are 1.08 million digits beside 91,000 for the column sums. So with proof-carrying
data the limb route is the cheaper, and with one proof the fingerprint route is. The counts are
from how the claim has to be checked, not from an implementation, and the work may be deferrable
to the decider (the user is fairly sure that it is), which the circuits page says is not worked
out.

**The figures as they stand**, with zero knowledge at the default floor. Kishu, the
IronwoodJoinSplit: 0.307 s in one proof by the fingerprint route, and 0.376 s in two steps with
proof-carrying data by limbs. Tanuki: 175 ms with no zero knowledge, 198 ms with Hinoki's masking.
Hinoki, measured at orchard c454be8da78a: 353 ms with no masking, 386 ms with compact masking.

**The frontier page opens** at 128-bit hash-based soundness and no proof-carrying data (the user).

**Tal Derei built Tanuki**, compiled from the Halo 2 circuit: 751 ms on an M3 Pro, against 515 ms
for a hybrid that keeps Pallas for the gates and takes the 64-bit field for the bit sum-check, which
he kept. Tanuki's page reports it and says that it does not confirm the page's estimates. The
prototype has moved to halo2 70562ba5371a and orchard 1763f46a6e16: that hybrid, the hash-only
columns out of the arithmetic opening, and reused work in the opening. The model's Hinoki is two
steps behind.

**Open, in the order that the user set**: the model's Hinoki moved to that revision, which is a
benchmark; then whether a merge can defer the route's weights. After those: the sketch's two holes,
which are the tensor form's argument and a 64-bit word's values that are not below the modulus;
guards of today that hold more than one claim; and the pull request's description.

## 2026-12-10, end: Hinoki's hybrid prover measured, and Tanuki's trees from it

Branch `tanuki`, draft zcash/pqzcash#53, pushed only up to the commit that cites the origin of
fingerprinting; everything after is local. The pull request's description is of the branch as it
was then and is to be rewritten against the live text once the branch is pushed.

**The hybrid.** At orchard 1763f46a6e16, which pins halo2 64b8146cc390, the prototype has a second
prover: Pallas for the gates and lookups, the bit sum-check over a 64-bit field, and fingerprints
that bind its integer sums to the claim over Pallas. Its author calls that field "Akita"; the
study's code does not (the user), and the model calls the prover Hinoki. It is always masked.
Measured on the IronwoodJoinSplit: a proof 0.319 s, 69 kbytes, verifier 85 ms, where the earlier
prover with compact masking takes 0.386 s. With the binary witness not in columns of its own it is
0.350 s. Its opening by part: the binary relation's claim 63 ms, the product trees 54 ms, BEEP 40
ms, the ring switch 14 ms, fingerprints 4 ms. So the hashes are a fifth of a proof and its largest
item. The earlier prover, run again as a control, agrees with its table within 2%.

**In the model**: the hybrid's two profiles are the family's masked configurations
(`estimates/hinoki-hybrid.tsv`); the record that rates and estimates come from is still the
earlier prover's with no masking. The patches for the new revisions are the sixth of each
directory, and each applies to an unpatched clone. The scratch build is beside the orchard clone,
with the patched halo2 next to it.

**Tanuki's trees** are now at the hybrid's measured two-digit trees, for each column that the
witness fills, in place of the earlier prover's three-digit trees at two thirds. Tanuki is 183 ms
for the IronwoodJoinSplit with no zero knowledge and 207 ms with. Its bit sum-check is still a
transplanted rate, 13 ms; the hybrid's own over the same field is 44 ms for a witness padded so,
which is an upper reference, since it carries weights from Pallas in limbs. With that the proof
would be 213 ms.

**The Tanuki experiment** (branch `tanuki-experiment` of zcash/halo2, at 57624ca96283) was read, not
built. It shares one quotient, with a weight for each relation and three 64-bit primes, keeps the
Halo 2 circuit's products of up to eight factors, and after its author's second pass has an XOR
as the estimates have it: its expression inside the word addition that takes it, with no bit
committed. So the two differ in what the products cost and in the circuit, not in how an XOR is
treated. I had said otherwise twice.

**Next, in the order that the user set**: build that experiment with stage timers and find why it
takes 751 ms where the hybrid takes 515 ms on its author's machine, which needs the orchard side
that drives it, not yet found, and a timed run; then whether a merge can defer the fingerprint
route's weights to the decider. Also open: the page's Tanuki guards hold several claims each; the
sketch's two holes; Goldilocks as the checking field (the user, for later); rates measured across
families at the same rate.

**How to work here**: a command holds one here-document; scratch never goes under the system's
temporary directory; and a reason that someone gives for a result is quoted as theirs until the
code or a measurement bears it out.

## 2026-12-11: the Tanuki experiment measured, the constraint term's rate, and the witness

Branch `tanuki`, draft zcash/pqzcash#53, pushed up to the notes of the entry above, with its
description rewritten then. The three commits of this entry are local.

**The experiment.** Its driver is the branch `tanuki-experiment` of zcash/orchard, which pins the
branch `tanuki-experiment-recovery` of zcash/halo2. Measured as Hinoki is, on one thread, with
synthesis left out: the hybrid from the same build 320 ms; the experiment with the hashes kept in
the binary relation 442 ms; with the hashes as words over the 64-bit field and each XOR committed
678 ms; with the XORs inlined 592 ms; with the gates' advice substituted as well 505 ms. By stage,
that last variant's commitment and opening agree with Tanuki's estimate within a tenth. Its two
sum-checks do not: 320 ms where the estimate charged 65 ms. The bit sum-check is 174 ms with the
hashes as words and 54 ms with them in the binary relation, since each hash bit has a weight of its
own and the routine is fast only for a word's bits. The constraints are 146 ms, of which 105 ms is
902,144 products of two bits at 116 ns each. The quotient over the integers, which I had guessed
was the cost, is 15 ms.

**The constraint term's rate.** A term in Kishu and Tanuki had the Booleanity sum-check's rate,
3.3 ns, which Akita reaches by small tables that a constraint cannot use. It is now the hybrid's
measured bit sum-check rate, 10.2 ns for each padded bit (the user), and the range check's products
keep the old rate. Two programs measure an unstructured product near ten times the new charge:
Akita's range check at base 64, and the experiment. So the charge may still be generous, and the
pages say so.

**The witness.** Building the witness is charged in Kishu, for each digit, and in Tanuki, for each
bit, at the experiment's measured 3.2 ns. Synthesis is in no family's time, and will not affect
which proof system is chosen (the user).

**The doodad is halved** (the user: the rule is the all-in cost of using a digit, so building it
goes in, and 6.5 and 9.5 were awkward). A bit is 13 and a tribit 19; one more with zero knowledge;
the mask 30 for each digit of the step's length; a term 20, or 16 and one for each coefficient.

**The figures as they stand**, the IronwoodJoinSplit at the default floor. Kishu with zero
knowledge: 0.324 s in one proof, 0.414 s with proof-carrying data. Kishu's one proof with no zero
knowledge: 174 ms. Tanuki: 234 ms, and 253 ms with Hinoki's masking. Hinoki's hybrid, measured:
0.319 s.

**Checked and found sound**: Kishu needs no sum-check of its own for its linear claim. Akita's
second stage is a sum-check over the committed digits that takes the opening claim as a public
table of weights, fused with its relation, so a claim with arbitrary weights joins that stage.

**Next** (the user): the range of rates extended so that Hinoki and Tanuki can be compared with BitZ
at the same rate, which is a benchmark.

**Open**: a sum-check with a path made for single bits and for products of bits, which would test
the rate; whether a dense table of weights costs Akita's second stage more than the weights that
its measured opening had; the pull request's description, which says that the experiment's
slowness is not investigated; whether a merge can defer the fingerprint route's weights to the
decider, which is next in the user's order; the sketch's two holes; Goldilocks as the checking
field; rates measured across families at the same rate.

**How to work here**: a guard that keeps a list of its own can drift from the page, so it reads
the list that the figures come from; a table column must not hold two quantities at two rates; and
a guess at where a program's time goes is checked against its stage timers before it is told.

## 2026-12-11, later: Hinoki at four rates, and the pull request's end

Branch `tanuki`, draft zcash/pqzcash#53. The user pushed up to the notes of the entry above, and
the description was rewritten then. The commits of this entry are local.

**The rates.** The prototype's policy takes a first code's rate from 1/16 to 1/128 only. The hybrid
over that whole range, the IronwoodJoinSplit on one thread: 300 ms and 76.4 kbytes at 1/16, 309 ms
and 72.0 kbytes at 1/32, 330 ms and 69.5 kbytes at 1/64, 380 ms and 66.8 kbytes at 1/128. Only the
commitment follows the rate, from 14 ms to 82 ms; the rest of a proof is about 290 ms at every
rate. So the rate does not explain the difference between Hinoki's time and BitZ's, and a rate
nearer to a half would save the hybrid a few milliseconds. The hybrid at 1/16 and 1/32 is a
configuration of the family (the user). The sweep's own run at 1/64 is 3% above the hybrid's
table: the times are good to about that, since the opening's grinding is a random search.

**The pull request ends here** (the user). Left for later work: BitZ at lower rates, which would
compare the two at the same rate (it is not known that BitZ can reach Hinoki's proof size) and
needs a reading of what its proof-of-concept accepts;
whether a merge can defer the fingerprint route's weights to the decider; a sum-check with a path
made for single bits and for products of bits; whether a dense table of weights costs Akita's
second stage more; the sketch's two holes; and Goldilocks as the checking field.

**The device's leaf** in the hardware-wallet pages is charged for building its digits as a step's
digits are (the user): its online work is 0.275 ms on an M4 core, from 0.239 ms.

## 2026-12-11, night: Hinoki's hybrid at the prototype's faster prover

zcash/pqzcash#53 is merged. Branch `hinoki-faster-prover`, from the merged main; local until the
user pushes, and then a draft pull request.

**The prototype moved** to orchard b869a8bdb874, which pins halo2 480c663ee542: a faster bit
sum-check and binary projection, the indexed tables of the own-columns layout lowered to gates over
Pallas, and a smaller opening. Its trace now marks synthesis itself and ends each stage's line with
a time. Its own profile for the hybrid sets the slack below the Johnson bound explicitly, as
`6-8~14-10`, and counts queries as distinct.

**Measured**, the IronwoodJoinSplit on one thread, synthesis left out. The hybrid: 272 ms, 63
kbytes, verifier 70 ms, where it was 319 ms, 69 kbytes, and 85 ms. By rate: 242 ms and 72 kbytes at
1/16, 252 ms and 67 kbytes at 1/32, 327 ms and 62 kbytes at 1/128. The explicit slack changes the
size by under 2% at three rates, and is in no configuration. The earlier prover is 9% and 10%
faster at this revision than its record, which is still of its own revision.

**In the model**: the hybrid's table and the sweep are of this revision, with the eighth patches;
the sixth are removed. The masked configurations are the hybrid with its own columns at 1/16,
1/32, and 1/64; with the binary witness joined it is outside the threshold now. No census at this
revision. The script's table mode takes profile names.

**What followed in the estimates**, since a constraint term is charged the hybrid's bit sum-check
rate, now 7.0 ns: a term is 15 doodads and a counted term 11; Kishu with zero knowledge is 0.320 s
in one proof and 0.405 s with proof-carrying data; Tanuki is 209 ms, and 228 ms with masking, 44 ms
under the hybrid.

**Why a masked proof's size varies** from run to run: the openings are Merkle multiproofs, the
queries follow the transcript, and a masked proof's transcript is fresh each time. An unmasked
proof is the same size every time.

**Open**: the record of the earlier prover could move to this revision, which needs its twelve
profiles and a census; why the explicit slack does not shrink the proof at 1/64; and what the
entry above lists.

**How to work here**: a pattern that must match a no-break space has it written explicitly; a
figure before a noun carries the noun; and a command holds one here-document, which I broke three
times today.

## 2026-12-11, late: the circuits counted from their operations

Branch `hinoki-faster-prover`, draft zcash/pqzcash#54; this commit is local until the user pushes.

**The change** (the user: the subtractions were error-prone). The recovery circuit and the
IronwoodJoinSplit are records of operations, each a number of times, priced by one function in
Kishu and one elsewhere. No circuit is another with parts taken away, and the estimate's lump of
14,500 multiplications is gone. The IronwoodJoinSplit's table of parts has its operations written
from the same records.

**What the lump was hiding**: the nullifier's Poseidon over Pallas's base field, charged 288
multiplications, and two single complete additions in a recovered note, of $[\alpha]\,G$ to
$\mathsf{ak}$ and of $\mathsf{cm}$ in the nullifier. An input of the IronwoodJoinSplit has the
second alone. Sinsemilla's additions are named exception-excluding where the operations are listed
(the user).

**The control**: 335 figures of the two circuits, in every arithmetization and policy, recorded
before and after. All are within 1.7%, and the differences are the 52 multiplications of rounding
in the lump and an input's one addition fewer.

**Open**: the two hash variants that are still written as one compression less another
(`NONFINAL_PIOP`); the recovery page's own description of the key's part, which is
by hand; and what the entries above list.

## 2026-12-11, night: the recovery statements for the older pools, as first drafts

zcash/pqzcash#54 is merged. Branch `recovery-statements`, from the merged main, local.

**Three pages** under the shielded protocol in the book: recovery from Orchard, from Sapling, and
from Sprout. Each is a first draft from the entries of 2026-12-06, in the specification's notation,
with its own list of what is not settled. None is in the model.

- **Sprout**: the JoinSplit statement's conditions for an input, which are all hashes; no
  decryption.
- **Sapling**: the note is taken from its ciphertext, decrypted in the circuit; the keys by one ZIP
  32 step from the parent's key.
- **Orchard**: the IronwoodJoinSplit's input with Orchard's derivations, and a second form with the
  ciphertext and two ways of pinning the diversified base. Which form is undecided.

**An output's rho** (the user): the input's nullifier truncated, plus an offset, so that each
pool's values have a range of their own in the 255-bit encoding of a field element. Sapling:
$(\mathsf{LEOS2IP}_{256}(\mathsf{nf}) \bmod 2^{252}) + 5 \cdot 2^{252}$. Sprout:
$(\mathsf{LEOS2IP}_{256}(\mathsf{nf}) \bmod 2^{253}) + 6 \cdot 2^{252}$. Sapling's truncation is
covered by the specification's assumption on BLAKE2s truncated to 251 bits, since collision
resistance at 251 bits implies it at a longer truncation that keeps those bits. Sprout's makes an
additional assumption, on truncated SHA256Compress.

**The specification types a Sprout nullifier as bits**, and encodes it as bytes without giving the
order. That is an error there, which the user will correct; the Sprout page says so, and its last
two sentences on it come out when the specification is corrected.

**Next** (the user): write the recovery circuits for Orchard, Sapling, and Sprout.

**Open, beyond the pages' own lists**: a rho at or above the field's modulus is not a canonical
encoding, and the IronwoodJoinSplit types an input's rho as a field element, so a later spend of a
recovered note needs that statement changed or another one.

## 2026-12-11, afternoon: the shielded protocol's overview and the commitment trees' rehashing

Branch `recovery-statements`, draft zcash/pqzcash#55, pushed up to the statements' first commit.

**The user's edits**, reviewed and built here: the interim protocol's and the shielded protocol's
overview pages, which name the statements SproutToIronwood, SaplingToIronwood, OrchardToIronwood,
and IronwoodJoinSplit, and say that the Ironwood pool is retained and why; and a new page,
"Commitment tree rehashing", in the book under the shielded protocol.

**Rehashing** (the user agreed): for Sapling, Orchard, and Ironwood it is needed for soundness,
since a Pedersen hash and Sinsemilla are not collision-resistant against a
discrete-logarithm-breaking adversary. For Sprout it is an optimization.

**The tree hash is not yet chosen** (the user). Its output length is a parameter,
$\ell^{\mathsf{pool}}_{\mathsf{MerkleRehash}}$. If BLAKE3 is chosen, the page gives how: keyed, with
a 32-byte key of a prefix, the pool's name, the layer, and the position, so that every hash in
every tree has a key of its own. A leaf's layer is a tag, and a leaf's input is each statement's.

**The leaves**: Sprout's holds the note commitment alone, with no ciphertext (the user). Sapling's,
and Orchard's with the ciphertext, hold the commitment, the ephemeral key, the ciphertext's first
52 bytes, and a digest of its other bytes by a hash that is not yet chosen. Orchard's by the
derivations alone holds the commitment.

**Review findings left open**, for the user to rule on:

- The IronwoodJoinSplit's page and the model take BLAKE2b-384 for the tree at the 170-bit floor;
  the tree page's BLAKE3 form has no counterpart for it.
- The shielded page says that inputs share spend authority; the Sprout statement has a spending
  key for each input.
- The pool names in the tree hash's key have no entry for Ironwood, whose tree is rehashed too.
- The pages are titled "Recovery from ..." where the overview says "...ToIronwood".
- Three terms for one event: "closed to note creation", "the Sapling pool commitment freeze", and
  "the freeze".
- The overview links ZIP 273, which the local copy of the ZIPs does not have.
- The Sapling and Orchard statements' digest of the ciphertext's other bytes has no definition.

**Next** (the user): the recovery circuits for Orchard, Sapling, and Sprout, as records of
operations in the model.

## 2026-12-11, evening: the statements' names, the leaves, and the tree hash's two forms

Branch `recovery-statements`, draft zcash/pqzcash#55, pushed; its description is up to date with
the pages.

**Two terms, consistently** (the user): "the ⟨pool⟩ToIronwood statement" for the three statements,
in titles, text, and the book's contents; and "closed to note creation" for a pool that takes no
more notes, in place of "the freeze" and "frozen". "ZIP 2005's Recovery Statement" is that ZIP's own
name and stays. The Zoodles section's page on recovery from Ironwood still says "frozen", of a
different event, and was left.

**The tree hash** (the user) is expected to be BLAKE3 or BLAKE2b-384. Each hash is addressed by its
pool, layer, and position: in BLAKE3's key, or in BLAKE2b's 16-byte personalization. Depths are
assumed to be at most 32, so a position takes 32 bits and a layer one byte. The pool names include
Ironwood. $\textsf{LEAF\_TAG}$ is $\mathtt{0xFF}$.

**A leaf** is a byte sequence chosen by each statement, zero-padded to the hash's output length if
shorter. Sprout's, and Orchard's by the derivations alone, is the note commitment itself. A leaf
that holds a ciphertext is compressed with the leaf tag.

**The plaintext's fields** (the user) are auxiliary inputs in the Sapling and Orchard statements,
and the decrypted bytes are checked to equal their encoding. Orchard's lead byte is the constant.

**Sprout** (the user) was closed to note creation at NU7, by ZIP 2003, which disallowed version 4
transactions. Sprout transfers can only be in version 4 transactions, so the ZIP also ended the
spending of Sprout notes by JoinSplits (the user confirmed). The Sprout page no longer lists either
as unsettled.

**Of the review's findings above**, these are closed: BLAKE2b-384's counterpart on the tree page,
the pool name for Ironwood, the pages' titles, and the terms for the closing. Still open: shared
spend authority against Sprout's key for each input; the digest of a ciphertext's
other bytes; and the two forms' different spellings of the ZIP prefix.

**Next** (the user): the recovery circuits for Orchard, Sapling, and Sprout, as records of
operations in the model.

## 2026-12-12: an output's ρ by a hash to the twist, and the argument's sketch

Branch `recovery-statements`, draft zcash/pqzcash#55, pushed; its description is up to date, merged
into the user's own edits of it.

**The attack that set this off** needs no discrete logarithm. The Ironwood Action circuit does not
enforce the derivations of $\mathsf{rcm}$ and $\text{ψ}$, so it accepts a note with an Orchard
note's contents, which has that note's nullifier. One spent by an Action and the other by
OrchardToIronwood would give two valid outputs with one $\text{ρ}$ if $\text{ρ}$ were the nullifier.
Between the IronwoodJoinSplit and OrchardToIronwood there is no such case, since the two derive
$\mathsf{rcm}$ with different first bytes (the user's reason for leaving the lead byte out of
ZIP 2005's hash).

**The decision** (the user): an output's $\text{ρ}$ in the three ToIronwood statements is
$\mathsf{HashToTwist}_x(\mathsf{pool^{old}}, \mathsf{nf}^{\mathsf{old}})$: a hash to the field, the
simplified SWU map's other candidate on iso-Pallas, and the isogeny's x-coordinate. It is never a
Pallas x-coordinate, so never an Ironwood nullifier, with no assumption. It is an encoding in RFC
9380's terms, at most 24 values of the field element give one $\text{ρ}$, and it avoids its
exceptional cases by a constant as $\mathsf{DiversifyHash^{Orchard}}$ avoids the identity (the
user). The truncations and offsets are gone. The new page has the alternatives and why each lost:
ranges (the pools' nullifiers do not fit the field), a map from the curve to its twist (the curve
has more points, and no rational map exists), an offset or a negation (a new assumption), a hash to
the field (reduces to a discrete logarithm), and a beacon (depends on when the Action circuit
stops).

**The diversified base** in OrchardToIronwood is pinned by $\mathsf{DiversifyHash}$ (the user),
which shares the map and the isogeny with the hash to the twist. Pinned, a note is a function of the
key, the ciphertext, and $\text{ρ}$; free, an opening is a claw that needs an assumption about
Sinsemilla.

**A second new page** sketches the security argument, recapping ZIP 2005. Its Sapling and Sprout
parts were not discussed with the user and are the thinnest. The user's terms: a note is
*Orchard-valid* or *Ironwood-valid* if it passes § 4.20.2's checks; Faerie Gold needs two valid
notes, and a roadblock is between a valid note and the adversary's note in the same pool.

**Open**: the hash to the field and the constant; whether OrchardToIronwood's form by the
derivations alone is dropped; a proof; the term for nullifiers that Action circuits revealed.

**Next** (the user): the recovery circuits for Orchard, Sapling, and Sprout, as records of
operations in the model. The gadgets now include the simplified SWU map with its isogeny.

## 2026-12-13: the three ToIronwood circuits in the model

Branch `recovery-statements`, draft zcash/pqzcash#55. The commits of this entry are local until the
user pushes.

**The three circuits are records of operations**, each an application of the frontier page with an
estimate in Tanuki, and each statement's page has its count by part. In Kishu's digits by the
fingerprint route, at the 170-bit and the 147-bit floor: SproutToIronwood 1.73 and 1.05 million;
SaplingToIronwood 3.59 and 2.83 million; OrchardToIronwood, in its form with the ciphertext, 3.38
and 2.61 million. The IronwoodJoinSplit is 4.04 and 2.25 million, so Sapling's and Orchard's are
larger than it at the lower floor and smaller at the higher, where its two live paths cost more.

**New operations**: a SHA-256 compression; a BLAKE2s compression; a ChaCha20 block, counted from
BLAKE2s's; Jubjub's arithmetic; a path from a leaf that is not hashed; and a leaf that holds a
ciphertext, as a message of the tree's hash (three compressions of BLAKE3, two of BLAKE2b-384).

**The hash to the twist's hash to the field** is the group hash's (the user), with the first of its
two elements taken: two BLAKE2b compressions and a reduction. Its message is the pool's name padded
to 8 bytes and the nullifier, its domain separator is “z.cash:ZIP-XXXX-rho”, and its fallback's
input is the pool's 8 bytes alone (the user).

**What a product's factors may be** (the user asked for the gaps to be fixed, for both curves). On
the limb route the factors together may be scaled by up to 4: two sums fit, and a multiple by
Jubjub's constant $d$ does not, so it is reduced first, at one multiplication more for an addition
or a doubling, which is high. On the fingerprint route a constant lengthens the tested integer and
leaves the primes as they are. The Pallas formulas need nothing more on either route. The model
asserts each of these.

**SaplingToIronwood accepts some notes that a receiver rejects** (the tag, the ephemeral key's
derivation). Its page argues that this breaks none of Balance, spend authority, and Spendability.

**By hand, with no gadget**: the hash to the twist's 50 multiplications; DiversifyHash's 52 for each
map; the ChaCha20 block.

**Open**: the Sprout tree's depth, taken as 27 (the user will get the number of commitments; a
zebra node does not report it); a point's encoding beyond its coordinate's bits; the limb route's
linear reduction, charged as a multiplication; a multiplication over Jubjub's base field in the
Pasta-native arithmetization; Hinoki has no estimate for these circuits; OrchardToIronwood's form by
the derivations alone is not counted.

## 2026-12-13, later: the trees' hash, the hash to the twist's cases, and the first proof

Branch `recovery-statements`, draft zcash/pqzcash#55, rebased onto the main that has #56 and #57 and
pushed. Its description is up to date. A second branch, `toironwood-proofs`, is the placeholder
section for formal verification (zcash/pqzcash#58, not merged) with this branch merged in; the
proofs are to be written on it. It is local.

**BLAKE3 for the rehashed trees at every security level** (the user), Ironwood's among them. The
model prices a circuit's paths, its cap, and a leaf with a ciphertext at BLAKE3 under every policy
but the arithmetic hash's (`tree_policy`), so a statement's circuit no longer depends on the level
and the statements' tables have one column. The transcript's hash is still the level's. The two
arguments, which the tree's page keeps apart:

- A closed pool's tree: nobody chooses a leaf, so an attack is a second preimage, and addressing
  every hash keeps the number of targets from multiplying across positions.
- Ironwood's tree, which grows: an attack can be a collision, at about 128 bits. A collision between
  two note commitments gives the same counterfeit note at about $2^{127}$, with no discrete
  logarithm, and the statements cannot make a commitment longer.

A search found the addressing technique analysed exactly for trees made honestly (XMSS-T, SPHINCS+
and its machine-checked proof), and no exact analysis of a tree keyed by position that grows with
chosen leaves. The generic quantum collision bound is lower for both the tree and the commitments.

**The hash to the twist's exceptional cases, corrected.** The page had four. For Pallas's constants
only $u = 0$ is one. The map's special branch at another $u$ would need 13 to be a square; a root of
$g$, or $Y(x) = 0$, would be a point of order 2; the twist's candidate could be the abscissa of the
isogeny's kernel, which the page had missed and which no $u$ gives; and the result is never 0.
Three of these are facts about particular constants, checked numerically by
`scripts/hash-to-twist-check.py`, which the book's build runs, and not yet proved. The hand count is
42 multiplications.

**OrchardToIronwood's page** has the one statement, with the ciphertext, as SaplingToIronwood's
does (the user). The derivations alone are a section on an alternative not taken.

**Sprout without rehashing** (the user asked): its own tree, 29 levels of SHA-256 with the cap that
the model's rule gives it, is 227,640 digits a path against the rehashed 158,993, and the circuit is
13% larger. A cap's cost is mostly constraint terms, which a count of digits does not show.

**Formal verification.** The order agreed (the user): the hash to the twist is off the curve; no
injection from Pallas's abscissas to its twist's; the Edwards addition's six products; the limb
route's room; the security arguments. General facts about curves go in CompElliptic, and this
protocol's constructions here. The first general theorem is proved on a branch of CompElliptic,
`sswu-twist`, and not committed: the candidate that the simplified SWU map does not take is off the
curve, outside the special branch and where $g$ has no root. Next is the 3-isogeny's identity for an
abscissa off the curve, which has to allow for the kernel's abscissa.

**Open**: the three facts about constants, as proofs; the Sprout tree's depth; the items of the
entry above.

## 2026-12-14: the proofs' branch, and the first theorem's state

zcash/pqzcash#55 is merged. Its description and title were brought up to date after the merge.

**Branches.** `formal-verification` (zcash/pqzcash#58, open) is the placeholder section rebased
onto the main that has #55, and `toironwood-proofs` starts from it; the proofs for this repository
go on `toironwood-proofs`. A branch is brought up to date by rebasing, not by merging (the user).

**The security page** names three properties (Balance, spend authority, Spendability), and says
that none is defined rigorously, that Spendability is argued against Faerie Gold and roadblocks
alone, and that spend authority does not follow from the other two as argued. It lists what more
is needed.

**The first theorem, in CompElliptic**, on a branch `sswu-twist` from its main, in a worktree.
Nothing there is committed. Three files are changed and all check with no errors:

- `Hashing/SimplifiedSWU.lean`: `SSWUParams.otherX`, the abscissa of the candidate that the mapping
  does not take, in the specification's steps with the choice the other way; and
  `not_onCurve_otherX`: outside `ta = 0`, on a curve with no point of ordinate 0, no point of the
  curve has that abscissa. The statement is in terms of `OnCurve` (the user), which is the form
  that the disjointness of ρ values needs: a nullifier is the abscissa of a point on the curve.
- `Hashing/BranchCovers.lean`, which already had the two candidates `x1` and `x2` and their relation
  `g_x2_eq`: a lemma `split_true_iff`, factored out of the existing `map_x`, for what the mapping's
  square-root split tests; `otherX_eq`, that for `u ≠ 0` the other candidate is `x2` where
  `g (x1)` is a square and `x1` otherwise; and `not_onCurve_otherX_of_ne_zero`, the theorem under
  the file's own hypotheses, `-1` a square and `u ≠ 0`.

That `-1` is a square and `Z` is not gives `ta ≠ 0` for `u ≠ 0` in general, which is the library's
existing `ta_ne_zero_of_u_ne_zero`. So the page's fact that 13 is a nonsquare needs no separate
proof: it follows from `-13` a nonsquare and `-1` a square, both of which the library has for
Pallas.

**Before committing there**: a full build; `#print axioms` on the new theorems, which must show
the three standard axioms alone (it did for the first, before its restatement); and entries in
`TrustBoundary.lean`'s census, `assert_axioms` for the theorems and `assert_computable` for
`otherX`. A hypothesis is named for what it says, `hno_y_zero` and not for what it is equivalent
to (the user).

**Next**: the 3-isogeny's identity for an abscissa off the curve, in `Isogenies/ThreeIsogeny.lean`,
as "a point of the codomain over the image abscissa gives a point of the domain over the
abscissa", away from the kernel's abscissa. Then the Pallas instance: the kernel's abscissa is not
reached and the image is never 0, the two facts about constants that are still only checked
numerically. Then, here, `HashToTwist` as the ρ page defines it, and that its result is the
abscissa of no Pallas point.

## 2026-12-14, later: claim 1 proved in CompElliptic for u ≠ 0, and what the map reaches

**In CompElliptic**, daira/CompElliptic#42 (a draft) now has, on top of the first theorem:

- `ThreeIsogeny.key_identity_abscissa`, `mapX`, `onCurve_of_onCurve_mapX`, and `not_onCurve_mapX`:
  away from the kernel's x-coordinate, and on a codomain with no point of y-coordinate 0, the
  isogeny's x-map sends an x-coordinate that no point of the domain has to one that no point of the
  codomain has.
- `otherX_ne_of_not_isSquare`: neither branch of the simplified SWU map reaches an `x` at which
  `(B + A·x)·(A·x - 3·B)` is a nonsquare. Each of `x₁ = x` and `x₂ = x` is a quadratic in
  `t = Z·u²`, one with the other's coefficients reversed, since the second branch is the first
  composed with `t ↦ 1/t`. So that product is the discriminant of both.
- `ThreeIsogeny.xnum_ne_zero_of_resolvent_noncube`: the x-map's cubic numerator, in the variable
  `3·x - 2·x₀`, is a depressed cubic, so the library's existing Cardano certificate
  (`Fields.cubic_no_root_of_resolvent_noncube`) shows that it has no root.
- For Pallas: `otherX_ne_x₀` (the discriminant at `x₀` is 2993325, a nonsquare),
  `iso_xnum_ne_zero` (the certificate's two constants, with the Sage script that computes them in a
  comment), `not_onCurve_mapX_otherX`, and `mapX_otherX_ne_zero`.

So the two facts about Pallas's constants that the ρ page has as numerical checks are proved, and
so is its main claim for `u ≠ 0`: the result is the x-coordinate of no Pallas point, and is not 0.
The ρ page still says "not yet proved"; change that when the pull request merges. Three of the
Pallas theorems carry the census's mark for a compiled check, because their statements name the
map's parameters, which include the field's root of unity. There is no Vesta counterpart, and none
is wanted (the user).

**What the map reaches** is on the ρ page, with a script that the book's build runs
(`scripts/hash-to-twist-coverage.py`). The other candidate reaches about 3/8 of the x-coordinates
of iso-Pallas's twist. The isogeny is three-to-one on the twists, because its kernel is rational
there, so its image has index 3. With N x-coordinates in N/3 fibres, the values reached are between
N/8 and N/3, and about 129/512 of N if the x-coordinates are reached independently, which the count
on small curves confirms. Two random inputs collide with probability about 10/q, so a collision is
about 2^125.3 work. The user judged that enough: Sapling's hash for the incoming viewing key has a
251-bit output. A third value from the hash to choose a coset of the image was considered and not
taken: it would add about 0.8 bits, and a circuit would have to pin the sign of a square root.

**Left for claim 1**: in this repository, `HashToTwist` as the page defines it, with the hash to the
field and the constant at `u = 0`, and the statement that its result is the x-coordinate of no
Pallas point and is not 0. That needs a dependency on CompElliptic at a revision with the theorems
above. The three constants cannot be evaluated until the ZIP's number fixes the domain separator,
so what the statement needs of them is a hypothesis for now. Open: whether the composition of the
other candidate with the isogeny's x-map is named in CompElliptic or here.

## 2026-12-15: claim 1 proved in this repository, on Lean v4.35.0

**The first claim is proved here.** `PQZcash/ToIronwood/HashToTwist.lean` defines
`HashToTwist_x` as the ρ page does, with the hash to the field as a parameter, and proves
`extractP_ne_hashToTwistX`: the result is not `Extract_P` of any element of Pallas's group. Its one
hypothesis is that the hash of each pool's identifier alone is not 0. `message_injective` says that
the hashed message determines the pool and the nullifier. Byte strings are `List UInt8`, as in
Ironwood. `PQZcash/TrustBoundary.lean` is a census with CompElliptic's commands; the theorem
carries one compiled check, through the definition of the simplified SWU map's parameters. The book
has a chapter for it, kept to what is not obvious (the user), and the ρ page no longer says that
the facts about Pallas's constants are unproved.

**The map** is `Pallas.mapToTwistX` in CompElliptic (the user: the composition belongs there), with
`x_ne_mapToTwistX` for every element of the group, the identity included. This repository pins the
branch of daira/CompElliptic#42, a draft, so the pin moves when that branch is rewritten and again
when it merges.

**Toolchain.** CompElliptic's main moved to Lean v4.35.0 and the module system, and this package
moved with it. A file in module form opens with `module`, imports publicly what its statements and
exposed bodies name, and imports privately what only its proofs use: tactics, and modules of lemmas
cited inside proofs. A proof nested in an exposed definition's body is private scope, which was
tested before relying on it. Crossing from v4.30.0 to v4.35.0, Mathlib's clone under a package
directory refuses to check out once on a case-insensitive file system, because Mathlib renamed
`MathlibTest/instances` to `Instances`; removing the one file that the error names clears it.

**The verification plan** (zcash/pqzcash#61, merged) lists, among its foundations, the toolchain
pin and the census, which this branch has, and dependencies on Clean and on Ironwood's package.
Ironwood pins CompElliptic at a v4.30.0 revision, so this package cannot depend on Ironwood's until
Ironwood is ported; the plan's alternative is a copy of the specifications. The plan's ledger track
is claim 5 here, and claims 1 to 4 are its "supporting lemmas".

**Next**: claim 4, that no map from Pallas's x-coordinates to its twist's is injective. Then the
Edwards addition's six products, the room on the limb route, and the security arguments. For claim
1 what remains is the page's second claim, that two outputs with one ρ give a collision in the
hash, of which `message_injective` is a step, and the three constants once the ZIP's number is
fixed.

## 2026-12-15, later: claim 5 begun, and the plan for issuance by block height

**What is proved only where an argument cites it** (the user). Of the five claims listed for
proof, the three that explain a choice are dropped: that no map from Pallas's x-coordinates to its
twist's is injective, the Edwards addition's six products, and the room on the limb route. Claim 1
is done. Claim 5, the security arguments, is the work.

**The form of the arguments** (the user) is the Ironwood formalization's: a violation computes a
break as data, by a computable reduction. The reductions are the composable layer and the
substance. An extractor is a function from a prover's run to a witness or a failure, and composes
with them. Probabilities are taken once, at the end, and are not the point.

**In Lean, on `toironwood-proofs`:**

- `PQZcash/ToIronwood/RhoUniqueness.lean`. `collisionOfRhoEq`: two spends with different
  nullifier-set keys and one ρ compute a collision in the hash to the twist. `rho_nodup` is the
  list form. `HashToTwistCollision.classify`: such a collision is a message that hashes to 0, two
  messages with one hash to the field, or two nonzero field elements with one image under the map.
- `PQZcash/Ledger/Balance.lean`, namespace `PQZcash.Ledger.MultiPool`. Multi-pool balance integrity,
  as the user defined it: after a prefix of the ledger, each shielded pool's balance is
  non-negative, the transparent balance is non-negative (consensus), and all of them sum to the
  issuance so far. The ledger is witness-annotated: a pool's balance is computed from the notes in
  the witnesses that the knowledge-soundness extractors of the proof systems actually used return.
  Say "knowledge soundness", and "an instance of a statement", never "a proof of a statement".
- A `Statement` there is a statement as deployed, with one proof system, a window, and at most one
  pool that it spends from and one that it creates notes in. Ten entries: the Sprout JoinSplit
  under BCTV14 and under Groth16, Sapling's Spend and Output (two statements, at the user's
  review: a Spend creates no note and an Output spends none, which is why the pools are optional),
  the Action in the Orchard pool and in the Ironwood pool, the IronwoodJoinSplit, and the three
  ToIronwood statements.
- A transaction has the height of its block, and a window is a range of block heights (the user:
  modelling heights is easier than having a reader wonder whether glossing over them matters).
  `HeightsMonotone` says heights do not decrease, and `WindowsRespected` that each part is an
  instance of a statement whose window holds its transaction's height.
- The two deterministic halves: `sum_balances_eq_issuance`, from every transaction conserving
  value, and `shieldedBalance_nonneg`, from a pool's spends of nonzero value being among the notes
  created in it earlier, with multiplicity, which is Ironwood's Balance-subset conclusion for each
  pool. `balanceIntegrityAt_succ` joins them. That each statement conserves value, and that its
  spends are covered or compute a break, are the arguments still to be made.

**Heights and issuance** (the user), in that module:

1. `HeightsStep`: from one transaction to the next the height stays the same or goes up by one.
   `heightsMonotone_of_heightsStep` proves that heights then do not decrease.
2. Issuance is a function from block height to the value issued in that block. It is credited at
   the transactions where the height goes up, and the ledger's first transaction counts as one
   (`credit`, `creditsFrom`). `sum_creditsFrom_none` says that each block's issuance is credited
   once: under `HeightsStep` the credits sum to the issuance of the blocks from the first height
   to the last. The sum clause is now that every transaction's changes sum to zero.

**For the arguments.** A ToIronwood statement reveals the value that leaves the old pool (the user,
2026-12-17: this is settled, and was wrongly listed here as open). The statements' pages do not yet
show it among the primary inputs. With Sapling's two statements separate, conservation for Sapling
is a property of a transaction's Spends and Outputs together, through the value commitments and the
binding signature.

**Importing Ironwood.** The user's decision is that this package will import Ironwood's, which
needs Ironwood on Lean v4.35.0. That port is under way in its own repository, and until it lands
the model here mirrors Ironwood's definitions without importing them. Mathlib is replacing its
`PMF` by measures, which Ironwood's probability layer is built on, so the port defines the uniform
distributions it needs.

## 2026-12-16: the OrchardToIronwood page is less detailed than the SaplingToIronwood one

Done on 2026-12-17. The page now declares the primary and auxiliary inputs with their types, writes
out every group of conditions, and has the sections "Why each condition is there" and "Notes that a
receiver would reject".

The second section's argument is a sketch adapted from the SaplingToIronwood page's. Two of its
steps are particular to Orchard, and the page lists them as not settled:

- A note has one nullifier because the keys are derived from the spending key, since Orchard's
  commitment to the incoming viewing key does not bind a discrete-logarithm-breaking adversary.
- Two leaves' nullifiers differ, by Orchard's own argument for its nullifiers at the time the
  notes were made.

## 2026-12-16: the model's table selection is split in two halves; Hinoki splits in three

To do (the user): update the performance model's selection from a table.

- The model prices a selection by an index of `w` bits as two halves: `selection(window_bits)`
  in `pareto-model.py` counts limb constraints of `2^(w // 2) - 1` terms, so a Sinsemilla chunk
  of ten bits is split 5 + 5.
- Hinoki now splits the ten bits 3 + 3 + 4, which is more efficient. At zcash/halo2#1021's head
  `15752abd5e2a`, `hinoki/circuit/relation/split_lookup.rs` has `SIDE_BITS = 3` twice and
  `HIGH_BITS = 4`. The witness holds the subset monomials of each group, and each query gives
  two coordinate equations that share one fixed coefficient matrix.
- The same revision has no lookup argument: commit `ef10e505fc3b` removed LogUp, and the writeup
  says the split Sinsemilla lookup is lowered to factored Pallas equations. Check what the
  pages and the model still say about LogUp when the selection is updated.

## 2026-12-16: how the circuit proofs will be done

**Decision** (the user). The circuit proofs for this protocol take the approach of
zcash/halo2#1036. The circuit is written with Halo 2's API. A transcriber renders what it
constrains as Lean, and the proofs are written against that rendering. What is useful in the
Ironwood formalization is ported across. We do not try to make this work with Clean.

**What the approach is.**

- A transcription states the circuit without placement, as a set of propositions over the
  cells of each region. A gate is a set of equations, with its simple selectors stripped. A
  lookup is membership in a table whose contents are included. A copy constraint is a named
  equality. There is no verifying key, and no floor planner is run.
- The same pull request has a Lean library of gadget contracts, on Mathlib alone. Each
  instruction of the ECC, Sinsemilla, Merkle, Poseidon, and utility gadgets has a `Contract`, a
  `Constraints` predicate in the shape of its gates, and theorems `sound` and `complete`.
- zcash/orchard#614 uses it to prove soundness and completeness of all three versions of the
  Action circuit against the Action statement.

**Why not Clean.**

- These circuits are not proved with Halo 2's proof system. They are compiled into Hinoki or a
  similar system, which has no regions. So the transcription leaves placement out because it
  would be superfluous, not as a gap.
- What Clean has that the transcriber lacks is a verified model of Halo 2's key generation: the
  floor planner, selector compression, and permutation assembly. That models machinery the
  target proof system does not have.
- Clean's other part is a language for writing circuits in Lean. The transcriber replaces it,
  and generates the Lean statement from the Rust, where Clean's route writes it by hand and ties
  it to the Rust by comparing a dump.
- A variant of the transcriber emits the same circuit written to Clean's interfaces: a
  synthesis program and an explicit constraint system. It is not needed for the same reason.

**What to port from Ironwood, and what not.**

- To port:
    - the arguments above the circuit, from a statement to ledger data or a break, and the
      security games;
    - the knowledge-soundness contract, as an interface;
    - the general machinery for random oracles, Fiat–Shamir, Schwartz–Zippel bad sets, and
      costed oracles;
    - the form of the arguments, in which a violation computes a break as data.
- To port where a gadget is not in the pull request's library: the mathematics of the gate,
  from Ironwood's theorem files, which are stated over plain field values.
- Not to port:
    - Ironwood's circuit layer, which is written against Clean;
    - its key-generation pipeline;
    - its verifier soundness, which is for the inner-product argument over Vesta.
- No bridge between curves is needed. The pull request's library takes the Pallas fields and
  curve from CompElliptic, as this repository does. (This entry first said that it used
  Mathlib's Weierstrass curve, which was true of an earlier head of the pull request.)
- The library takes window tables, the Sinsemilla generator table, and the group order as
  hypotheses. CompElliptic pins the orders, and the tables can be checked by evaluation.

**The bridge to the proof system.** It runs from "the compiled relation is satisfied" to "the
transcription's root proposition holds". That is the correctness of the compiler from a Halo 2
circuit to the proof system's relation. For Hinoki at zcash/halo2#1021's head `15752abd5e2a`:

- a gate is specialized at each row where it is active, and a copy cycle becomes one variable,
  both of which correspond directly to the transcription;
- a range gate compiles to a cell's width, which needs a lemma for each pattern the compiler
  recognizes;
- there is no lookup argument (see the entry above).

The compiler's output can be validated for each circuit, by a checker in Lean, in place of
verifying the compiler.

**The table selection belongs to the gadget** (the user). Prove the selection from a ten-bit
table at the gadget layer, for that specific table, rather than as a property of the compiler.
Today the split into three groups is done by Hinoki's compiler, and the Sinsemilla chip does an
ordinary lookup. So this needs a gadget that states the selection as equations itself. Then the
transcription shows gates, the contract is of the same kind as every other gadget's, and the
compiler has no lookup case for these circuits. The compiler may still recognize those gates in
order to batch them; that changes how the prover evaluates equations, not which equations are
in the relation.

**Two corrections made on the way.**

- Ironwood's circuit fixtures are reproducible from public sources. The dump tooling is
  published in zcash/halo2#934 (merged) and zcash/orchard#547 (open), and all ten fixtures
  regenerate byte for byte from them. Ironwood's provenance file for those fixtures still says
  otherwise (zcash/ironwood#207).
- Hinoki had a LogUp argument for the generator table. It was removed on 2026-12-14.

**Next.**

- Try the approach on a new gadget. The hash to the twist is the candidate: its mathematics is
  already in Lean, in CompElliptic and in this repository, so the trial measures the circuit
  side.
- Read zcash/orchard#614 properly, in particular how its Action statement compares with
  Ironwood's.
- Confirm in Hinoki's compiler that the subset monomials of a selection are constrained to be
  products of the index's bits.

## 2026-12-16: GordieHowe looked at, not added to the model

GordieHowe is the proof system of "Faster and Smaller Anonymous Credentials from Standardized
Signatures" (Chad Sharp and Paul Grubbs, ePrint 2026/2615). It began as a fork of Longfellow:
Ligero-style commitments, masked GKR, a batched zero check, lookups, and ring switching. Its
code is at github.com/cmlsharp/gordiehowe. It was surveyed against this study's requirements and
is not in the model.

- **It is not succinct.** The prover commits to its witness as rows of a Reed–Solomon code and
  opens columns. So a proof grows with the square root of what is committed, and the verifier
  is linear in the program. Its second version makes proofs less than half the size of the
  first's, by batching, and does not change that growth.
- Only small statements are measured: 102,673 bytes for an ECDSA credential statement at the
  second version, on an AMD EPYC 9754. Nothing near this study's statement sizes is measured.
- Its security levels are below this study's floor: at least 116 bits against quantum
  adversaries at the first version, and "up to 127" at the second.
- It has two things that the candidates here lack. Its knowledge soundness and zero knowledge
  are proved in the quantum random-oracle model and machine-checked in Lean, with no proximity
  conjecture. And it proves natively over several fields, including a 256-bit prime field.
- Work toward smaller proofs is on research branches, not merged. One aggregates many proofs.
  Another folds one proof's own committed table, and its note says the bound it proves misses
  its own soundness targets. Those branches concern proofs for payments with nullifiers.

To look at again if the folding of a single proof matures. The machine-checked soundness proof
is relevant to how a hash-based system's soundness might be formalized here.

## 2026-12-17: the balance argument begun, and the statements changed for it

The work is to prove balance integrity for the interim protocol, assuming knowledge soundness of
every statement. Scope for now (the user): the four interim statements, with each pool's state
at its closure taken as given. All ten statements later.

**Changes to the statements' pages**, each a ruling of the user's:

- A statement reveals pool balance values in place of one net value. A ToIronwood statement
  reveals the balance value of the pool that it spends from, and the Ironwood pool's. The names
  are $\mathsf{v}^{\textit{SproutPoolBalance}}$, $\mathsf{v}^{\textit{SaplingPoolBalance}}$,
  $\mathsf{v}^{\textit{OrchardPoolBalance}}$, and $\mathsf{v}^{\textit{IronwoodPoolBalance}}$. A
  pool's balance value is the net value that leaves that pool, as in the protocol specification.
  So the value that leaves an old pool is revealed, which an earlier entry listed as open.
- Inputs and outputs are indexed from zero.
- $\mathsf{rcm}$ is derived as $\mathsf{H^{rcm}}$ of the note, as ZIP 2005 has it since
  zcash/zips#1563.
- In a rehashed tree a node has a left child and an optional right child. A node with one child
  hashes it alone, and the length of the input separates the two cases. So there is no empty
  leaf, no $\mathsf{Uncommitted}$ sentinel, and no root of an empty tree. The reason is the
  position in each hash's key: with it, the roots of empty subtrees cannot be cached.
- The model still counts five range checks for a ToIronwood statement, where there are now six
  values. The pages say that the sixth is not counted. To do with the next change to the model.

**NU8 has activated.** The Sapling pool is closed to deposits (ZIP 219). Transparent outputs
can be spent with Bonsai signatures (ZIPs 273, 274, and 333; NU8 is deployed by ZIP 280). The
scheme that activated has BLAKE2s and BLAKE2b-512, which is the variant that the model prices,
and it has been audited. The Bonsai page's counts were made from an earlier revision of the
scheme's repository and have not been compared with ZIP 274.

**The Lean package's layout and style** (the user's rulings):

- `Vocabulary` holds the break events as structures carrying their data, and the definitions
  they are stated in. That is the first of the Ironwood book's three layers. `Statements` holds
  the statements, `Ledger` the ledger model and its reductions, `Security` what is ported from
  the Ironwood formalization, and `ToIronwood` the theorems about the hash to the twist.
- Namespaces follow the files. The type of a ledger is `TxLedger`.
- A declaration's type starts a line at its colon, where the signature spans more than one line.
  Operators are spaced by how tightly they bind: `2^d`, `base + 2^d`, `i+1`.
- No file names its authors. The book's metadata lists them, and the README points there.
- Terms: a *positioned note* is a created note with its position; a *balance-subset break* and
  a *pinning break* are what the reductions compute. "Breaks as computed data" is the name of
  the convention.

**The IronwoodJoinSplit statement in Lean** is an adaptation of Jack Grigg's statement for the
Orchard Lean package, which is not yet published there. It is to be replaced by an import of
his. Until then the package requires the halo2 Lean library and the Orchard Lean package at the
heads of zcash/halo2#1036 and zcash/orchard#614. Those are commits on branches that are still
rebased, so the pins may need to be moved.

**What is proved.** The setting is a ledger of IronwoodJoinSplit instances, each with a witness that
satisfies the statement, on a pool whose earlier notes are given. Consensus is taken as two rules.
Every anchor is the root of the pool's tree before some transaction not after its own. The
nullifiers revealed are all different.

Then the notes of nonzero value that are spent are among the pool's positioned notes, with
multiplicity. Otherwise the ledger computes a break. The reductions:

- `balanceSubsetOrBreak`, generic: spends pinned to positioned notes, each spent once, are
  covered.
- `leafOrCollision`: a path that has a tree's root opens the tree's leaf at its position, or
  computes a collision in a node's hash.
- `pinOrBreak`: a spend of nonzero value is the note of the entry at its position, or computes
  a collision in the tree or two notes with one commitment x-coordinate.
- `nullifierEqOrBreak`: two spends of one note reveal one nullifier, or compute two sets of
  keys for one address.

The deterministic layer of ZIP 2005's key-binding theorem is ported from the Ironwood
formalization, unchanged but for its namespaces.

**What is not proved**, in the order to do it:

1. Conservation: each instance's balance condition, summed, with a consensus rule that ties a
   transaction's transparent change to its pool balance values.
2. The connection of the pool's result to `BalanceIntegrityAt`, which is stated for another
   model of a ledger.
3. The link from the IronwoodJoinSplit's key-binding break to the ported reduction. It needs
   the commitment to the incoming viewing key written as a scalar multiple of a base, which is
   where the adversary's discrete logarithms become a hypothesis.
4. A reduction for two notes with one commitment x-coordinate, to a collision up to sign in the
   hash that gives a note's randomness. The Ironwood formalization does not have it.
5. The three ToIronwood statements, which have no Lean statement. Their note binding goes
   through decryption and is a different argument.

No probability is taken anywhere, by design.

## 2026-12-17, later: lifetimes, bundles, and the value removed from circulation

Three changes to the ledger model, each a ruling of the user's. None is a new proof.

- A statement has a *lifetime*, where it had a window: `Lifetime`, `Lifetime.Contains` (whether
  a block height occurs within a lifetime), `Lifetimes`, and `LifetimesRespected`.
- A transaction is a list of *bundles*, and a bundle is a list of *descriptions* (ZIP 248). A
  bundle may mix kinds of description, as a Sapling bundle does. Value balances are at the level
  of the bundle: `Bundle.poolBalance` gives a balance value for each pool that the bundle
  involves. `Bundle.Conserves`, `Bundle.valuePoolDelta`, and `Tx.Balances` state conservation,
  and `Tx.conserves_of_bundles` derives a transaction's from its bundles'.
- `Tx.zip233Amount` is the value that a transaction removes from circulation (ZIP 233). It is
  modelled because it affects total issuance: the sum clause is issuance less the total removed.
  Nothing else about who holds value within a pool is modelled, since balance integrity does not
  need it.

A correction to the header of `Balance.lean`, from review of the pull request. Spending a note
that was never created could make a pool's balance negative, but it does not necessarily. And
the header does not claim anything that needs balance integrity, which is not yet proved.

**Open, about the model:**

- SproutToIronwood, SaplingToIronwood, OrchardToIronwood, and IronwoodJoinSplit are separate
  bundles. A ToIronwood bundle declares two pool balance values, and ZIP 248's model gives a
  bundle one value pool delta. How the two are to be encoded there is not settled.
- Version 5 and version 6 transactions remain valid and are not modelled.

**Next** is unchanged from the previous entry's list, with one refinement: conservation (item 1)
is to go through `Bundle.Conserves`, from the IronwoodJoinSplit's `balance` condition.

## 2026-12-18: what closing a pool has to mean, and the ChaCha20 assumption

Two changes to the pages, both from questions raised by the draft ZIP that closes pools to note
creation (zcash/zips#1582), which now cites the first.

- **"What closing a pool has to mean"**, a new subsection of the ToIronwood security sketch, under
  "The setting". A note made after a pool is closed must not be spendable, and zero value is not
  enough. The earlier circuit constrains its witness. For the note commitment to bind that witness,
  the commitment scheme must be binding and the proof system must be knowledge sound. Neither holds
  against a discrete-logarithm-breaking adversary in the earlier protocol. It is one argument
  whichever of the two fails: the subsection does not split the cases, on the user's ruling. A
  ToIronwood statement can then accept another note for the same commitment, with another value. The
  SaplingToIronwood and OrchardToIronwood pages link to it.
- **The decryption argument's assumption**, on the SaplingToIronwood page: a key's ChaCha20 block
  behaves as a random function of the key, when an adversary *knows and can influence* the key. Not
  "can choose": the key is the output of a key derivation. Not "knows" alone. The page says that the
  argument "is not excluded" for a discrete-logarithm-breaking adversary, not that it holds. It also
  says that a proof has to model the block, for example as a random oracle, since the block of a
  given key is a particular function.

The book says "proof system" and the protocol specification says "proving system". The
difference is left unresolved here for now (the user).

The pull request's description was updated for these and for the previous entry's changes. No
change to what is proved or to the list of what is next.

## 2026-12-19: Epoch read; a review of the proofs answered; the ledger's sequencing to be modelled

### Epoch

Shielded Labs published Epoch on 2026-12-18 (ShieldedLabs/epoch-joinsplit, read at `ade2e39c9514`).
It is not in the model yet.

- **What it is.** R1CS over 𝔽₂ on 64-bit words: a packet is 64 lanes of one AND, and XOR,
  rotation, and constants are free. The witness is packed 128 bits to an element of 𝔽₂¹²⁸ and
  committed with Reed–Solomon codes in three stages. It has one circuit, the Recovery JoinSplit,
  on the same public input as Hinoki's fixture, with a Lean specification and proofs of circuit
  soundness and completeness. Its proof is about 81 kbytes.
- **Its recorded figures** (theirs, MacBook Air M4, an earlier protocol revision): proving takes
  605 ms on one worker and 192 ms on six, against 307 ms and 186 ms for their build of Hinoki.
  It verifies in 23 ms against 74 ms.
- **Its circuit techniques.** A Pallas multiplication is checked as `ab = pq + r` with hinted `q`
  and `r`, modulo 2⁶⁰ and ten pairs 2ʲ − 1, 2ʲ + 1, with signed digits so that a partial product
  costs no AND. Sinsemilla uses a table for each chunk position, so a chunk is one addition.
  Fixed-base windows are 8 bits. A variable-base multiplication hints its result and checks a
  four-way split with the endomorphism, in 64 double-and-add steps. Lookups make one-hot flags
  and take each output bit as an XOR of flags.
- **Why the model's Boolean circuits looked expensive.** The model prices the IronwoodJoinSplit
  as a Boolean circuit at 940.7 million ANDs. Epoch's circuit is 130.5 million. So the model
  overestimates by 7.2 times, and Flock is not dearer than Epoch for each AND: its measured rate
  is 0.74 ns a bit, against about 4.6 ns for Epoch's recorded run. There are two causes. A
  multiplication is priced at 119,560 ANDs (the cheapest of schoolbook, Karatsuba, and Toom-3,
  with a Montgomery reduction at 1.5 times that), where Epoch's is about 32,000. And the counts
  of multiplications are those of a prime-field circuit: seven for a Sinsemilla chunk, 1,590 for
  a variable-base multiplication, 15 for a complete addition.
- **Possible reductions in Epoch's circuit** were filed as ShieldedLabs/epoch-joinsplit#45, with
  the script that counted them posted there. The main one is to carry each value's residues
  between gadgets and to check an addition as three relations, which takes a chord addition from
  95,047 rows to 80,841. The script's search over moduli returns Epoch's own configuration for
  one multiplication, which supports its counts. They have not been compared with Epoch's
  exporter.
- **Tried and not worth it** (the issue has the figures): Karatsuba inside a residue leaf, other
  moduli, a joint table for two Sinsemilla chunks, wider or staggered joint windows in the
  variable-base loop, triple-and-add, applying the endomorphism in the loop, and a multiplier
  such as 2 − ω.

**To decide before Epoch goes into the model** (asked, not answered): the branch; whether to
take the circuit's counts from Epoch's exporter and timings from a run on the study's machine,
both of which need a build and the second a benchmark; whether to price Epoch only for the
IronwoodJoinSplit or to extrapolate; whether to reprice Flock's Boolean circuits with the same
counts; and the floor at which Epoch is shown. Its proved bound is 128 bits in the random-oracle
model.

### The review of zcash/pqzcash#60

Tal Derei's review of 2026-12-15 was answered in three commits.

- **The pins.** The halo2 and Orchard Lean packages move to later revisions of zcash/halo2#1036
  and zcash/orchard#614, with no change to this package's files.
- **The hash to the twist.** `rho_nodup` is deleted: it assumed that no collision exists, and
  one always does. The census pins `collisionOfRhoEq` and `classify` with `assert_computable`.
  The break structures say that they are data, and each terminal break gives its probability for
  a random oracle and `q` queries. The book names the proof step that rests on the compiled
  check, and the index states the theorem's hypothesis.
- **Covering.** The condition compares the spends and the created notes of the same prefix, so
  that a Sprout JoinSplit can spend a note of its own transaction. This is an interim form: see
  the next subsection.

Rulings (the user): the commit that combined a toolchain move with a theorem is not worth
rewriting history for; the unused public declarations are for later; the order of merging is
zcash/pqzcash#59, then #60, then the rest of that stack, which puts the conflicts in #63. The
two branches both add `PQZcash/TrustBoundary.lean`, and both change `lakefile.toml`, the
manifest, `PQZcash.lean`, and the verification plan.

Still open from the review: the convention for fees in `transparentDelta`, which needs a
ruling; tracking issues for what is not done; and three nits (the coverage script's Lake
version, a citation of § 5.4.9.7 for `extractP`, and "the two bounds need no assumption" in the
description).

Two things are owed in CompElliptic, on the user's word, and need a branch there:

- prove the order of the root of unity for Pallas's base field by `decide`, so that no entry of
  the census needs `+native`. After a re-pin, the `import all` goes and the book's paragraph
  about compiled code is deleted;
- prove that `Pallas.mapToTwistX` sends at most 24 field elements to one value. `MapCollision`'s
  docstring says "not proved here" until then.

### The ledger's sequencing, to be modelled explicitly

The user was not satisfied with a covering condition that does not order the descriptions
within a transaction, although a cycle of spends cannot change a balance. The decision is to
model the sequencing explicitly, since Spendability needs it anyway.

The facts (the user):

- A spend's note is created in an earlier block. No pool lets a spend use a note that another
  transaction of the same block created.
- Before NU7, a Sprout JoinSplit may also spend a note that an earlier JoinSplit of its own
  transaction created. Its anchor is then an interstitial treestate, which never existed in the
  sequential ordering of treestates. The IronwoodJoinSplit does not reintroduce this.
- A model that is looser than consensus is safe for balance. It is not safe for Spendability,
  which must not claim chains of spends that cannot occur.

The design, as far as it is agreed:

- Follow the structure of zcash/ironwood where there is no reason not to: `Model.lean` for the
  annotated ledger and the consensus rules, `Effects.lean` for positioned outputs and positioned
  spends read off the witnesses, then `Balance.lean`. Its Balance-subset is one inclusion of
  multisets of positioned notes, and the edge from a spend to its output is the equality of two
  positions. Keep that simplicity.
- `Balance.lean` holds things that are not specific to balance (the ledger's shape, block
  heights, lifetimes). They move out. The namespaces follow the files.
- Diverge from zcash/ironwood where there is a reason: block heights and the earlier-block rule;
  several pools, with a description as a view of an instance; and a spend of a note of its own
  transaction, for the two Sprout JoinSplit statements.
- Positions are two-dimensional (the user): "block then index-within-transaction". The path
  position in an interstitial tree is not a chain position, so a spend's position cannot simply
  be a leaf index.

Not settled: what the two coordinates are. Two readings were put to the user: (transaction,
index among that transaction's notes in the pool), which gives every note one name; or (leaf
index as of an earlier block's final treestate, offset within the transaction), which keeps
zcash/ironwood's leaf index and adds a dimension only for a Sprout chain. The Ironwood pool's
own model has the same looseness as the old condition: its anchors are at the granularity of
transactions.

**Next:** the user's answer on the coordinates; then move the model out of `Balance.lean` with
no change to any statement, add the effects with positions, restate Balance-subset and balance
integrity over them, and bring the Ironwood pool's model to block heights.

## 2026-12-19, later: the sequencing settled, an audit by the new skills, and Merkle paths defined

zcash/pqzcash#59 merged, and the branch of zcash/pqzcash#60 was rebased onto it with no conflicts.
The rebase changed no Lean file and no page.

### The ledger's sequencing: Sprout's interstitial treestates are left out

Decided (the user): the model does not have Sprout's interstitial treestates, and the gap is to be
documented where the anchor rule is stated. Modelling them costs much more than first thought, and
they matter only to the two historic Sprout JoinSplit statements, not to the four interim ones.

So the model is zcash/ironwood's, with blocks where it has transactions:

- a position is a leaf index, and an anchor is the pool's tree at the end of an earlier block;
- Balance-subset is one inclusion: the spends of nonzero value of the first `i + 1` transactions are
  among the positioned outputs of the blocks before transaction `i`'s block;
- the covering condition that compares the same prefix was for Sprout, and this replaces it.

What was learnt, in case they are modelled later:

- A position would have two coordinates (the user): the position in the tree at a block anchor,
  then an optional index among the commitments appended within the transaction. The second
  coordinate is what tells the transaction's first appended commitment from the leaf that the chain
  later puts at the same index.
- Consensus resolves each JoinSplit's anchor separately. zcashd's `CheckShieldedRequirements`
  (`src/coins.cpp`) looks first among the output treestates of the transaction's earlier JoinSplits,
  and otherwise among the chain's anchors. A chain anchor is pushed once for a block, after all its
  transactions, and the empty tree is always one. So a later JoinSplit may start again from a block
  anchor, and two JoinSplits may build on the same earlier one. The interstitial treestates of a
  transaction form a tree, as § 3.5 of the protocol specification says.
- With them, no single inclusion works for a whole prefix. A spend of an earlier transaction of the
  same block may be covered by a note that the later transaction must not see.

### The skills from zcash/pqzcash#59, applied

The three skills are `fv-preflight`, `proof-comment-style`, and `spec-fidelity-audit`. An audit of
the branch with them found these, and they are fixed:

- **`NoteCommitBreak` was inhabited by a degenerate witness.** A note's value and randomness were
  naturals, and a commitment takes 64 bits of the one and uses the other as a scalar. `Note` now has
  them in `Fin (2^64)` and `Fin q`.
- **`KeyBindingBreak` dropped the key derivations**, so an adversary who can find discrete
  logarithms could compute one from nothing, and the ported key-binding reduction could not consume
  it. It now holds two `DerivedKeys`, each with its spending key and the statement's derivations.
- **The collisions in the tree's hashes did not name their model.** Their docstrings now give it,
  and `NoteCommitBreak`'s says that it is intermediate.
- **`pinAt` and `RhoSource.rho`** had no census entry of their own.
- **The statements' pages gave a path no absent sibling.** See below.

Compliant: every module is built, there are no umbrella imports, and the sources have no `sorry`,
`native_decide`, `noncomputable`, or `@[simp]`. Every theorem has a docstring, and every reduction
is a plain `def`. The IronwoodJoinSplit statement matches its page condition by condition, and the
hash to the twist matches its page's five steps.

Left open by the audit:

- `NoteCommitBreak` does not record how either note's randomness was derived. Which derivations
  are available depends on where the entry's note came from, so this waits for the reduction that
  needs it.
- The four census entries with a compiled check wait on the proof owed in CompElliptic.
- `Balance.lean` has one line over 100 columns, to be fixed when the ledger's shape moves out.
- The module docstrings of `RhoUniqueness.lean` and `BalanceSubset.lean` are long and have no
  sections.
- The two ported files keep zcash/ironwood's prose, which names files that are not in this
  package.
- For the user to rule: whether a reduction's docstring should use the skill's italic *either* and
  *or*. Also whether closed em-dashes stay in the Lean sources, where the skill's search flags them.
- Not checked: the ported key-binding file against zcash/ironwood line by line; the steps of the
  hash to the twist that are CompElliptic's; any mutation test.

### A valid Merkle path, defined once

The commitment tree's page has a new section, "Merkle paths". An entry of a path is a hash, or ⊥
where the node on the path has no sibling. The user chose that over an input for the position of the
tree's last leaf, since a path's ⊥ entries carry the same information where it matters. On the last
leaf's own path they are the zero bits of that position. On another leaf's path that holds above the
highest bit at which the two positions differ, and below it every node has a sibling. No statement
checks the entries against the tree's size, because a wrong shape reaches the root only by a
collision, which `leafOrCollision` proves.

The page also gives a leaf the type of a hash. The four statements' pages use the optional entry
and point to the section.

Noticed and left: on the Sapling and Orchard pages, `pos` ranges over the original tree's depth,
while the path has the rehashed depth's number of entries. No page says what the rehashed depths of
the closed pools are, or how a cap would enter.

**Next:** move the ledger's shape out of `Balance.lean` with no statement changed. Then add the
effects with positions, and restate Balance-subset and balance integrity over them, with the gap for
Sprout documented. Then bring the Ironwood pool's model to block heights.

## 2026-12-19: a created note records how it was made

The entry above left `NoteCommitBreak` open. It is fixed, and what was learnt on the way is here.
The reasoning is in the module docstring of `PQZcash/Vocabulary/IronwoodJoinSplit.lean`.

### Notes, note tuples, and plaintexts

Three objects had two names between them.

- A **note** is the protocol specification's: what a commitment opens to, with its randomness. It
  is `Note`. zcash/ironwood calls this a note tuple, since its own type for a note leaves the
  randomness out.
- ZIP 2005's **note tuple** is `(rseed, noterepr)`, the input of $\mathsf{H^{rcm}}$. It is
  `NoteTuple`, with $\text{ψ}$ computed, not stored.
- A **note plaintext** is a third thing, and is not modelled. The IronwoodJoinSplit derives the
  randomness only as for the lead byte `0x03`, so nothing here needs a lead byte. The user notes
  that a Sapling plaintext from before ZIP 212, with lead byte `0x01`, holds `rcm` and no `rseed`.

Each tuple is the input of what binds in its era: the commitment before a quantum adversary, and
the hash after. A tuple gives a note, and forgetting the tuple is the bridge to zcash/ironwood's
argument.

### What a created note is

`Entry` was described as an entry of the pool's tree. The pool has two trees, the original one and
the rehashed one, and both are over the same list. So it is renamed `CreatedNote`: what the witness
of a description holds for one of its outputs, with the x-coordinate of the output's commitment.

That is well defined for an annotated ledger, relative to the annotation and not to the
commitment. What a witness holds depends on which statements are accepted at the height:

- an Action leaves the randomness free, so its witness holds a note;
- a statement of the interim protocol derives the randomness, so its witness holds a tuple.

A created note records which (`Creation`).

### Why it records that

A spend under the interim protocol needs the arguments of both eras. Take a spend that opens a
created note's commitment to another note, with $\mathsf{H^{rcm}}$ as a random oracle.

- If the created note was made under the interim protocol, the bound needs its tuple as well. Two
  different tuples with one commitment is an event of the kind of a collision.
- If it was made by an Action, and the spend's tuple was first hashed afterwards, the hash has to
  hit a value that the commitment fixes. That is the case that ZIP 2005 bounds.
- If it was made by an Action, and the spend's tuple was hashed before, two notes for one commitment
  are computed from the adversary's run up to the Action. That is zcash/ironwood's break, which
  gives a discrete-logarithm relation in the AGM.

An earlier claim in this work, that the spend's derivation alone suffices, was wrong: it misses the
first and the third cases. No reduction from the break is made yet.

`NoteCommitBreak` now holds the created note and the spend's tuple, and that the two notes have
one $\text{ρ}$, which the rehashed leaf fixes.

### Rulings (the user)

- The random oracle model is implicit in these arguments, and a use of the AGM is marked.
- "Know" may be used informally. Where precision matters, say it in terms of the proving system's
  extractor: what it returns, and what can be computed from the prover's run.
- Say what a thing is before what it is not.
- Do not add an abstraction because zcash/ironwood or ZIP 2005 has it, unless it is known to be
  needed.

**Next:** as in the entry above.

## 2026-12-19: the ledger's model, its effects, and Balance-subset over positions

### What was done

- **The ledger's shape moved out of `Balance.lean`.** `Ledger/Model.lean` has the shape, the
  statements, the nullifiers, block heights, and statement lifetimes. `Ledger/Effects.lean` has what
  a ledger creates and spends. The layout is zcash/ironwood's. The three files and
  `BalanceSubset.lean` share the namespace `PQZcash.Ledger.Model`, as zcash/ironwood's files share
  one, so that a method on `Tx` can be defined in any of them (later renamed to the namespaces of
  their files, except for those methods).
- **Positions.** A description's spends carry the position that the witness gives for each. A
  created note's position is its index among the pool's created notes.
- **Balance-subset is one inclusion of positioned notes** (`BalanceSubset`). For each
  transaction, the pool's spends of nonzero value so far are among the positioned outputs of the
  blocks before the transaction's block. `blocksBefore` is the longest prefix of the ledger with
  heights below a given one. It is a prefix whether or not heights are monotone, so positions in
  it are positions in the whole ledger.
- **Non-negativity** follows from Balance-subset by forgetting the positions, and balance
  integrity takes Balance-subset for each pool.
- **The generic reduction** is restated over positions. A spend is pinned at its own position, so
  nothing is searched for, and a clash (later renamed to a repeat) is two spends at one position.
  The Ironwood pool's reduction follows it.
- **Sprout's interstitial treestates** are not modelled, as decided. The effects' module docstring
  says what that leaves out.
- **Every break structure subscripts both fields of a pair.** `NodeCollision`, `LeafCollision`, and
  `KeyBindingBreak` follow `HashToTwistCollision` and `Clash` (later renamed to `Repeat`) in that.
- **The Ironwood pool's model is at block heights.** A transaction of it has the height of its
  block, and heights do not decrease. An instance's anchor is the root of the pool's tree before
  some height that is not above its transaction's height, so a note that another transaction of
  the same block created is not in that tree. The conclusion is over the notes created before the
  block of transaction `t`, which is the shape of `BalanceSubset`. The pool's ledger is its own,
  and is not related to the model's ledger.
- **The pool's ledger runs from the pool's start.** A transaction of it holds descriptions. A
  description is an instance of the IronwoodJoinSplit, or a description of another statement, of
  which the model has only the notes created, taken as given. There is no separate list of notes
  given at the start, so a position is counted from the pool's start. An anchor is the tree at
  the end of the block preceding the activation, or of a later block, and `Valid` takes the
  activation height.
- **The Actions' spends are in the pool's model.** A description can be an Action, with its spend as
  the Action's witness had it (`ActionSpend`: the position, the note, the nullifier, the keys, and
  three conditions of the Action statement) and the note that it creates. Balance-subset for the
  Actions' spends is a hypothesis (`ActionsBalanceSubset`), which the user agreed to take as given
  for now. It corresponds to zcash/ironwood's result, and nothing here relates it to that. The
  pool's reduction then extends Balance-subset to all the spends, or computes a break.
- **A note that an Action spent and that an instance spends again** has two nullifiers only if the
  nullifier keys differ. That computes an `ActionKeyBindingBreak`: the Action's keys and a set of
  derived keys for one address. It is an intermediate break, and no bound on it is proved.
- **Balance integrity is stated over the chain value pool balances**, which are computed from public
  data (`chainValuePoolBalance`). It had been stated over each pool's annotated balance. With one
  shielded pool the sum clause makes the two agree. With four it gives only that the totals agree,
  so the earlier statement did not imply that each pool's chain value pool balance is non-negative.
  The annotated balance is for the proof. If every bundle conserves value for each pool, a pool's
  chain value pool balance is its annotated balance. If the pool has Balance-subset, that is
  non-negative. Neither premiss is proved for the model's ledger yet. The sum clause follows from
  the public rule that a transaction balances.
- **The Ironwood pool in the model's ledger** (`PQZcash/Ledger/IronwoodBalance.lean`). The model's
  ledger and the pool's *agree on the Ironwood pool* when they have the same transactions at the
  same heights, which spend and create the same notes in the pool. That is a hypothesis. If they
  agree, the model's ledger has Balance-subset for the Ironwood pool, or the pool's ledger computes
  a break. The other hypotheses are the pool's: validity, and Balance-subset for the Actions'
  spends.
- **A bundle of IronwoodJoinSplit descriptions conserves value** (`joinSplitBundle_conserves`,
  later renamed to `ironwoodJoinSplitBundle_conserves`), by
  the statement's balance condition. The bundle declares the sum of its instances' balance values
  for the Ironwood pool, and zero for the others. How the transaction format gives a bundle its
  balance value is not settled.

On the pages:

- The commitment tree's page states the assumption about positions. For a pool that is closed to
  note creation, the positions used until it was closed are within the rehashed depth. On the
  Sapling and Orchard pages `pos` ranges over the rehashed depth.
- Integer ranges are written in the protocol specification's style, or as a chained inequality
  where an end is open. No page has a bracketed interval any more.

### Rulings (the user)

- Both of a pair take subscripts, as in `msg₁` and `msg₂`, whether they are fields or variables. A
  prime is easy to misread.
- "Without repeats", and not "with multiplicity", where the notes are positioned. A pool's
  positioned notes do not repeat (`nodup_positioned`), so the inclusion of multisets says that each
  spend is among them and that no positioned note is spent twice.
- A structure with named fields, in place of numeric accessors into a pair.
- Actions and the interim statements are unlikely to be accepted at one height. The design of the
  IronwoodJoinSplit assumes that pre-quantum Actions do not add to the pool once the interim
  protocol is activated. A wallet that does not support the interim protocol then cannot migrate
  from Sapling or Orchard to Ironwood. It could send the funds to post-quantum transparent
  addresses. But it would partly defeat the point of activating the IronwoodJoinSplit if a
  discrete-logarithm-breaking adversary could still drain the Sapling and Orchard pools.
- An anchor in the interim protocol must be for the end of the block preceding the activation, or
  later. This is an explicit consensus rule. The rehashed tree is well defined at the end of any
  earlier block, but a full node will not have an index of those roots and should not need one.
  Computing it would take a number of hashes linear in the number of leaves, and up to one more for
  each level of the tree at each earlier block. A node might not even have all the earlier note
  commitments, since it could prune them. For the Sapling and Orchard pools it would need the note
  ciphertexts as well, which their rehashed leaves hold. The index could be downloaded, but it would
  be undesirable to need that.
- The rule on anchors is for every pool. The rehashing of a closed pool's tree drops everything
  after the pool's closure. So it is not assumed that nothing is appended between closure and the
  activation, and a closed pool's rehashed tree is static.
- An empty tree has no root. The Ironwood pool is not empty when its tree is rehashed. A later
  protocol with a new pool would need an anchor field to be able to refer to the empty tree. Its
  encoding is left open, since it is not an issue for the interim protocol.
- "Statement lifetimes", where it would be ambiguous what has a lifetime.
- Working notes do not need commit hashes. A hash in prose has at least 12 characters.
- Balance integrity is defined only over the chain value pool balances, which anyone can compute.
  The annotated ledger is an abstraction for the security proof, and nobody sees the note values in
  it. A security definition must not be redefined in porting it, and above all not weakened. Work
  with a known gap is not merged unless the gap is very thoroughly documented, and it is usually
  better to fix it.
- zcash/pqzcash#60 has become unwieldy to review, and stops here. The rest of the stack that
  zcash/pqzcash#59 began merges first, and #60 is then rebased onto it. That replaces the order of
  merging in the first entry of this date.

### Next

Once the rest of that stack has merged, rebase zcash/pqzcash#60 onto main. Both add
`PQZcash/TrustBoundary.lean`, and both change `lakefile.toml`, the manifest, `PQZcash.lean`, and the
verification plan, so those will conflict.

Then, in a later pull request (the user): factor the Ironwood pool's composition over what a
statement supplies. It is written for one statement: the pinning, the cases of a clash, and the
hypothesis for the earlier era. Each further statement then adds its statement, its two reductions,
and its break structures. The three ToIronwood statements come after that. Balance integrity of a
ledger of the interim protocol needs them: their bundles create notes in the Ironwood pool and spend
from the others.

No reduction is made from the three intermediate breaks: `NoteCommitBreak`, `KeyBindingBreak`, and
`ActionKeyBindingBreak`. For the last, the expectation is that both eras' arguments bound it, as for
`NoteCommitBreak`. That needs proof (the user).

Still open with the user:

- the description of zcash/pqzcash#60, which does not mention today's changes;
- three commit subjects over 72 characters;
- a reply to the review, and the fee convention in `transparentDelta`;
- closed em-dashes in the Lean sources, and the italic *either* and *or* of the new skill;
- the five decisions for Epoch; and
- a branch and a fetch for the two proofs owed in CompElliptic.

## 2026-12-20: where zcash/pqzcash#60 stands, and the rulings of the day

The entry above was kept up to date as the work went, and has what was done. This one has the
state, the rulings that it does not have, and what is next.

### Where it stands

- **No more code goes into zcash/pqzcash#60.** It has the Ironwood pool's Balance-subset or a
  break, for the IronwoodJoinSplit's spends and for a note that an Action also spent. It has that
  result carried to the model's ledger, under a hypothesis that the two ledgers agree on the pool.
  It has conservation for a bundle of IronwoodJoinSplit descriptions. Balance integrity is stated
  over the chain value pool balances.
- **Its description is rewritten** and is current. It is about two thirds of its earlier length.
- **The review of 2026-12-15 is not answered on the pull request yet.** A reply is drafted, with a
  reply to the one unresolved thread. Three points in it wait for the user: the convention for
  fees in `transparentDelta`, whether tracking issues are filed for what is not done, and three
  nits that are not done (the coverage script's Lake version, a citation of § 5.4.9.7 for
  `extractP`, and the page's title in `HashToTwist.lean`).
- **The module docstring of `Balance.lean` has a section on counterfeit notes.** One spend of a
  counterfeit note does not make a pool's balance negative at once. Balance integrity excludes it
  all the same, as the ruling below says.

### What was learnt about zcash/ironwood

Its balance integrity is stated with the shielded balance read off the witnesses, beside a
transparent balance that is public. With its one shielded pool, the clause that the two sum to
the issuance makes the witness-read balance equal the public one, so its statement implies the
property over public balances. The fact that links a transaction's witnesses to its declared
value balance is a parameter of its generic results, and its `ValueShape.premissOrBreakFallible`
discharges it from the binding signature. With four shielded pools the same form of statement
does not imply the public property, which is why it was restated here.

### Rulings (the user)

- Balance integrity is required of every ledger, and in the model no honest user's keys are
  hidden from the adversary. So an adversary who can create a note of nonzero value illegitimately,
  or raise a note's value by one zatoshi, can go on to spend every note in the pool, which makes
  the balance negative. An attack that balance integrity does not exclude could only lower the
  value of some notes.
- A premiss that is not proved is written as a condition, and not as a reason. "By conservation,
  the two balances are equal" reads as if conservation were proved.
- A sentence or a clause does not open with a preposition of one syllable and a bare pronoun,
  where a pause or a clause that could stand alone follows. Name the referent, or use a longer
  preposition. Other such openings are fine where the referent is plain.
- Inline math in a description or a comment on GitHub is written in the form with a code span
  inside the dollar signs.
- The three commit subjects that are over 72 characters stay as they are.

### Next

1. Post the replies to the review, once the three points are ruled on.
2. Once the rest of the stack that zcash/pqzcash#59 began has merged, rebase zcash/pqzcash#60 onto
   main. The entry above lists the files that will conflict.
3. In a later pull request: factor the Ironwood pool's composition over what a statement
   supplies, and then the three ToIronwood statements. The estimate given to the user was three
   to five working sessions for the four interim statements, with breaks as computed data. Bounds
   for the intermediate breaks are a separate and larger piece.

## 2026-12-21: the review answered in the tree, fees, and two changes to the statements

### What was done

- **The three nits** of the review of 2026-12-15 are fixed: the coverage script names the
  toolchain's version of Lake, `extractP` cites § 5.4.9.7, and two module docstrings give the page's
  title as it is.
- **Tracking issues** are filed for the description's "Not done" list: zcash/pqzcash#71 (the three
  ToIronwood statements), zcash/pqzcash#72 (Balance-subset and conservation for the statements
  before the interim protocol), zcash/pqzcash#73 (the intermediate breaks), and zcash/pqzcash#74
  (the proportions that the hash to the twist reaches).
- **The docstrings of every Lean file of zcash/pqzcash#60** follow the user's review of
  `PQZcash/Ledger/Balance.lean`. The rulings below have the rules. The heading "Conservation" has a
  definition under it. The two ported files keep zcash/ironwood's docstrings, and each has a header
  note that says which files and results of zcash/ironwood those name that this package does not
  have.
- **Fees are modelled explicitly**, as the v7 transaction format of ZIP 248 has them. A transaction
  has the value of its fee bundle, its block subsidy if it is a coinbase transaction, and the value
  that it removes from circulation. Its transparent delta is its outputs less its inputs, and
  lockboxes are treated as part of the transparent pool. `Tx.Balances` is the format's rule that a
  transaction's value pool deltas sum to zero. `SubsidiesIssued` and `FeesBalance` are the rules
  for a block's subsidy and for its fee bundles.
- **Balance integrity is stated at the end of each block** (`BalanceIntegrityBefore`). The
  transparent balance is the sum of the transparent deltas, with no separate credit of issuance.
- **The SaplingToIronwood statement allows two key derivations**: the protocol specification's, from
  a spending key, and one ZIP 32 step from a parent's key. An auxiliary input says which.
- **A rehashed leaf of the Sapling or the Orchard pool does not hold a digest** of the rest of the
  note's ciphertext. Its hash is two compressions of BLAKE3 where it was three. By the model, that
  lowers the SaplingToIronwood and OrchardToIronwood circuits by a little under 1% in Kishu's
  digits.

### What was learnt

- **The transparent delta.** It was documented as the net value that a transaction adds to the
  transparent pool. Read that way, a transaction that paid a fee did not balance, and a coinbase
  transaction's subsidy was counted twice, once in the credit of issuance and once in its outputs.
  No proof failed, since the rule that a transaction balances is a hypothesis. The effect was that
  the hypothesis was false of every real ledger.
- **The middle of a block.** A coinbase transaction is the first of its block, and it collects fees
  that the later transactions pay. So no accounting for each transaction is exact within a block.
  With explicit fees, the balances after a prefix sum to the issuance, less the value removed, plus
  the fee bundles' values so far, and that last term is zero at the end of a block.
- **The ZIPs.** In ZIP 248 every flow of value is a value pool delta, and a transaction's deltas sum
  to zero. The fee bundle's value is the negation of a transaction's fee, and for a coinbase
  transaction it is the block's fees. The coinbase bundle's value is the block subsidy, less the
  deposits into lockboxes, less the part of the fees that ZIP 235 removes. ZIP 233's amount is a
  transaction's own, and is separate from ZIP 235's, which is a block's.

### Rulings (the user)

- Fees are modelled explicitly. That matches the v7 format, and is a clearer model for the earlier
  formats too. Fee handling matches v7.
- Balance integrity is stated for each block. Blocks balance exactly from NU6, by ZIP 236. Before
  that a miner could claim less, and what was not claimed is modelled as value removed, as ZIP 233's
  amount is.
- Lockboxes are treated as part of the transparent pool.
- ZIP 235's rule is left out of the model. It does not affect a balance, and only fixes how much of
  the fees is removed.
- A mandatory payment is not called a contribution or a donation.
- In a docstring, a result that holds under a condition is written "If P, then Q", with the whole
  conditional in bold. A balance, a value, a note, or a spend that is the witnesses' is called
  annotated, and a public rule is not. A bound that is not proved is "expected to bound" its break.
- A long sentence with alternative arms is a bulleted list, and a reference to an identifier is
  scoped to one arm or to the whole. The either and or of such a list are not emphasized.
- A heading for a notion has a precise definition of the notion under it.
- The SaplingToIronwood statement allows the derivation of § 4.2.2 of the protocol specification
  for `ask` and `nsk`, as well as ZIP 32's. The auxiliary input is `derivation`, with the values
  `ZIP32` and `PROTOCOL_SPEC_422`, encoded as 0 and 1. Both derivations use PRF^expand, so a circuit
  can use the same instance of BLAKE2b-512 for both. The two derivations are written with the
  `cases` environment.
- The digest of the rest of a ciphertext is dropped from the Sapling and Orchard leaves. It took
  the leaf's hash from two compressions of BLAKE3 to three, and it is not needed.

### Next

1. Once the rest of the stack that zcash/pqzcash#59 began has merged, rebase zcash/pqzcash#60 onto
   main again. It is rebased onto main as of the merge of zcash/pqzcash#70.
2. In a later pull request: factor the Ironwood pool's composition over what a statement supplies,
   and then the three ToIronwood statements.

The replies to the review are posted, and the description of zcash/pqzcash#60 is current.

Still open with the user: closed em-dashes in the Lean sources; the five decisions for Epoch; and a
branch and a fetch for the two proofs owed in CompElliptic. The proof-comment-style skill italicizes
the either and or of a reduction's dichotomy, and the bulleted lists here do not.

## 2026-12-21, later: what reconciling zcash/pqzcash#60 with the stack of zcash/pqzcash#63 needs

The stack is zcash/pqzcash#63, zcash/pqzcash#64, and zcash/pqzcash#67. Its first pull request ports
Ironwood's trust discipline. zcash/pqzcash#60 has its own census, on CompElliptic's commands. This
entry lists what the rebase of zcash/pqzcash#60 onto the stack has to settle. The comparisons are
with zcash/ironwood's main at the merge of zcash/ironwood#225, and with CompElliptic's main at the
merge of daira/CompElliptic#42.

### What differs

- **Three copies of the census commands.** Ironwood has `Zcash/Meta/AxiomCheck.lean`, CompElliptic
  has `CompElliptic/Meta/AxiomCheck.lean`, and zcash/pqzcash#63 adds `PQZcash/Meta/AxiomCheck.lean`.
  The third is nearer to Ironwood's than to CompElliptic's. zcash/pqzcash#60 imports CompElliptic's.
- **The module system.** CompElliptic's copy is a module, and so is every file of zcash/pqzcash#60.
  The files of the stack have no module header, and its lakefile sets `allowNonModules`.
- **The flags.** In zcash/pqzcash#63 the flags `+native(…)` and `+choice` are a `+` followed by a
  keyword. In the other two copies each is one atom, which is then a reserved token in every file
  that imports the commands, so that `decide +native` does not parse there. An entry is written
  the same way under either.
- **The endpoint census.** zcash/pqzcash#63 has Ironwood's: `scripts/check_endpoint_census.sh`,
  `PQZcash/Meta/EndpointCensus.lean`, and the `CensusCheck` target. Its pattern keeps only the
  semantic markers, and drops Ironwood's name prefixes. CompElliptic has no endpoint census.
- **The csimp census.** All three have `scripts/check_csimp_census.sh`, with the same logic. The
  stack keeps its forged test declarations under `PQZcash/Meta/Tests/`, as Ironwood does, where
  CompElliptic has a top-level `MetaCheck/` directory.
- **The ambient roots.** CompElliptic's list has `CompPoly`, and the list of zcash/pqzcash#63 does
  not. Neither has `Halo2`, `Orchard`, or `Clean`.
- **The dependencies.** zcash/pqzcash#63 requires Clean, CompElliptic at the merge of its port to
  the module system, and Mathlib. No file of the stack imports Clean. zcash/pqzcash#60 requires
  CompElliptic's main at the merge of daira/CompElliptic#42, the halo2 Lean library, the Orchard
  Lean package, and Mathlib.
- **The targets.** zcash/pqzcash#63 adds the default targets `MetaCheck` and `CensusCheck`, and CI
  builds them with `--no-cache`.
- **Headers.** No Lean file of the stack has a copyright header. The files of zcash/pqzcash#60
  have one.

### What to do at the rebase

1. **Choose the commands.** Either the package imports CompElliptic's commands and keeps only the
   endpoint census of its own, or it keeps the stack's copy. The user's ruling so far is that the
   module differences are fine and are fixed at the rebase. With the stack's copy, that means
   giving its files module headers, since a module cannot import a file that is not one. That
   last point is to be confirmed by building.
2. **One census file.** Both add `PQZcash/TrustBoundary.lean`. The entries of zcash/pqzcash#60 go
   into the stack's file, under a heading for each layer, and its docstring is merged with the
   stack's.
3. **The compiled check across packages.** The entries of zcash/pqzcash#60 with
   `+native(CompElliptic.Fields.Pasta.pallasBase)` need the owner's private declaration ranges,
   for which its census has `import all CompElliptic.Fields.Pasta`. Check that the stack's copy
   of the commands accepts those entries.
4. **The ambient roots.** Decide whether `CompPoly` joins the stack's list, as in CompElliptic's.
   Then build the census with the halo2 and Orchard packages in an entry's import closure, and
   classify whatever the sweep for compiled-body overrides reports.
5. **The dependencies.** One revision of CompElliptic, the later one. Clean stays only if
   something imports it. The manifest is regenerated by Lake and is not merged by hand.
6. **The lakefile and the workflow.** Keep the stack's default targets and its build arguments.
   `allowNonModules` goes once every file is a module.
7. **The endpoint and csimp scripts.** No declaration of zcash/pqzcash#60 has an endpoint marker
   in its name, and none uses `@[csimp]`, `@[implemented_by]`, or `@[extern]`. So both scripts
   should pass as they are, and the build confirms it.
8. **The text that both change**: the verification plan, the root module `PQZcash.lean`, and the
   version of Lake that the coverage script names.

### Outside the rebase

- **The flags' fix goes to the other two copies.** The docstring of the stack's copy says that a
  change to the commands should be reflected in CompElliptic's and Ironwood's.
- **The commands under-report some axioms** at this toolchain, in all three copies.
  leanprover/lean4#15226 was closed on 2026-12-11, and Lean v4.35.0 was published before that.
  zcash/ironwood#238 and daira/CompElliptic#39 track the audit, and whichever copy this package
  uses needs the same care.
- **Copyright headers** for the stack's files are the user's call.

## 2026-12-21: a first review of the stack of zcash/pqzcash#63

The user asked for a review of the stack for readiness, with a review for soundness to come later.
What was read: all of zcash/pqzcash#63 against the two other copies of the census, the Lean files
of zcash/pqzcash#64 in full, and of zcash/pqzcash#67 its README, its provenance, its workflow, its
two scripts, one fixture, and the outline of its replay code. CI passes on all three.

### What was checked against the Rust

The comparison is with zcash/halo2 at the commit that the fixtures of zcash/pqzcash#67 pin, on the
branch `hinoki-fingerprint-verifier`. A first pass had used an older state of that branch, which
has since been rewritten, so the comparison was redone at the pin.

- The fp64 field's modulus, and its quadratic extension by a square root of 2.
- The 128-bit binary field's polynomial and bit order, and the product that pins both.
- The context strings of BLAKE3: the ten of the model, and the tag of the binary cell bindings.
- The transcript's framing of messages and samples.
- What each of the two proofs of work hashes and tests.
- What a salted Merkle leaf and a Merkle node hash.

All of them agree.

### Findings

- **zcash/pqzcash#63 requires Clean, and no file of the stack imports it.** Its presence is also
  the stated reason for the `--no-cache` build argument. The notes of 2026-12-16 record that the
  circuit proofs do not use Clean, and the verification plan still lists it for the Halo 2 gadgets.
- **The Lean files cite the Rust and its specification by path, with no revision.** The fixtures of
  zcash/pqzcash#67 do pin their commits.
- **The random-oracle bounds are for classical queries**, and no file says so.
- **The context strings name the wrong things** (the user): "Halo2" should be "Hinoki", and "BitZ"
  should name the technique, such as fingerprinting. "BEEP" stays, since it is the name of what is
  reused directly. This is not blocking. It is a change to the Rust first, and the Lean table and
  the fixtures follow.
- **The fixtures are 9.1 Mbytes of generated text**, rewritten whenever a pin moves. A capture
  carries every byte that the transcripts hashed, as hexadecimal, because Lean has neither BLAKE3
  nor the verifier yet. In a full run, most of it is the transcript of the BEEP opening, which
  absorbs 32,769 values of 16 bytes that are not in the proof.
- **The regeneration script resets and cleans the checkout under `REGEN_WORK_DIR`**, and empties
  its output directory there. It refuses a symbolic link, and nothing else marks the directory as
  the script's own.
- **Nothing was found that blocks the merge**, apart from the question about Clean, which is the
  user's.

### For the later review

- The lift of the random-oracle bounds to quantum queries.
- What the model of BLAKE3 assumes: that its modes and its contexts are independent oracles, and
  that each 64-byte block of output is uniform. The model's own docstring says that a bound below
  about q²/2²⁵⁶ says nothing about the real hash.
- The uses of BLAKE3 that are not modelled: the key's digests, the mixer of the masks, and the
  prover's keyed streams under secret seeds.
- What a proof of work buys the challenge after it, which is not proved, and the binding of a
  chain of four transcripts as one statement, which is not stated.
- Merkle binding is about two openings. The rows that a prover committed to and did not open are
  left to the proof of BEEP.
- The replay code, `PQZcash/Hinoki/Capture/Replay.lean`. Every fact about a fixture means what
  that file's checks mean. Its decoders fall back to a default on bad input (an empty list, zero
  bytes), and a check of well-formedness is what guards them.
- A fixture is one run of one circuit at one pinned revision. The fingerprint's point is a
  constant, so it guards against mistakes and is no bound against chosen tables.
- The key file is not checked against its digests in Lean.
- The facts proved by `native_decide`, together with the census commands' under-reporting at
  this toolchain (leanprover/lean4#15226).
- What the 32,769 values are that the opening's transcript absorbs. Their count matches the
  weights of the packed claim and its target, and that was not traced in the Rust.

## 2026-12-21, later: the review posted, and what zcash/pqzcash#60 takes on

### What was done

- **The three reviews are posted**, on zcash/pqzcash#63, zcash/pqzcash#64, and zcash/pqzcash#67.
  One point blocks zcash/pqzcash#67: with `REGEN_WORK_DIR` set, the regeneration script resets and
  cleans a checkout named `orchard` there, and removes a directory named `out`, which can be a
  person's own.
- **Issues are filed** for what does not block: zcash/pqzcash#75 (citing the Rust by revision),
  zcash/pqzcash#76 (the context strings' names), zcash/pqzcash#77 (the fixtures' size),
  zcash/pqzcash#78 (the manifest's digests), and zcash/pqzcash#79 (uses of `native_decide`).
- **An issue for the analysis under quantum queries is drafted.** It waits for the user to check
  its references against the papers.
- **The SaplingToIronwood page explains its key derivation.** It says why the keys are tied to a
  hashed secret, and why one ZIP 32 step pins them.

### Rulings (the user)

- Clean is removed, in zcash/pqzcash#60.
- Citing the Rust by path is fine for now, since revisions would go stale often. The docstrings
  point to the fixtures' provenance file, and they cite revisions once the code is more stable.
- The bounds that are for the classical random-oracle model say so.
- The regeneration script may treat a subdirectory of `REGEN_WORK_DIR` as its own, to reset and
  to clean, if the subdirectory is clearly named for its purpose with "temp" in its name. It must
  not do so for `REGEN_WORK_DIR` itself.
- The SaplingToIronwood statement keeps the tie of `ask` and `nsk` to a spending key or a parent's
  key. `CRH^ivk` binds `ak` and `nk`, which is enough for balance. But a holder of the full
  viewing key has both, and could find `ask` and `nsk` as discrete logarithms.
- On the ZIP 32 branch, the argument depends on `I` committing to the parent's `ask` and `nsk`,
  and on `I_L` being expanded again as a random oracle before the sums. Without the first, an
  adversary could choose the parent's values last.

### Next, in zcash/pqzcash#60 once it is rebased onto the stack

1. Remove the dependency on Clean.
2. Say in the docstrings which bounds are for the classical random-oracle model.
3. Make the docstrings that cite the Rust point to the fixtures' provenance file.

The entry above on reconciling the census has the rest of what the rebase has to settle.

### Sapling keys in zcashd's wallet

The user asked whether a person with only zcashd's wallet export files could lose Sapling funds
under the SaplingToIronwood statement. This is from zcashd's own history.

- **v2.0.0** made a Sapling key from a random spending key, as § 4.2.2 of the protocol
  specification derives it. It did not create Sapling addresses on mainnet: only regtest could, or
  testnet with two developer options. Sapling activated on mainnet at height 419200, and the
  end-of-support height of v2.0.0 was 441512.
- **v2.0.1**, tagged on 2018-10-14, enabled Sapling on mainnet with ZIP 32 keys at
  `m/32'/133'/k'`, from the wallet's seed. So on mainnet the wallet's own Sapling keys have always
  been ZIP 32 keys.
- **From v4.7.0** the seed is a mnemonic phrase, and a legacy Sapling key is derived from it under
  the legacy account.
- **A wallet export**, by `z_exportwallet` or `dumpwallet`, has the seed. It has each Sapling key
  as an extended spending key, with its key path and seed fingerprint where the wallet has them.
  `z_exportkey` gives one extended spending key.

So a full export gives the ZIP 32 derivation its witness, since the parent's key is rederived from
the seed. An extended spending key alone does not: it has the child's parts and not the parent's.
Neither does a key that the wallet imported from elsewhere. That is the case that the
SaplingToIronwood page lists as not settled.

### ZecWallet, not finished

The user also asked for the history of ZcashFoundation/zecwallet. What was read, through the API:

- Its releases run from v0.1.5 on 2018-10-16 to v1.8.7 on 2023-04-10. It was a Qt application
  until the 0.9 releases, and is an Electron one from 1.4.
- Its first release creates addresses by zcashd's `z_getnewaddress`. Its main branch calls
  `z_getnewaddress` with `sapling`, `z_importkey`, and `z_exportkey`. It has no code for a
  mnemonic phrase.

Not read yet: the releases between 0.2 and 0.9, which zcashd each release bundled, and what the
main branch's mention of a paper wallet is. So it is not yet established that no release made
Sapling keys by itself.

## 2026-12-22: SaplingToIronwood derives only ask, and flow diagrams for the statements

### What was done

- **The SaplingToIronwood statement derives only `ask`.** Each input witnesses a point `pre_nk`,
  which is checked to be on the curve, and takes `nk` as its multiple by the cofactor. Its `ivk` is
  `CRH^ivk` of `ak` and that `nk`. The statement does not have an `nsk`, a derivation of an internal
  key, or an `ovk` or a `dk`. An input's `rcm` has to be below the order of Jubjub's subgroup, and
  the plaintext's field is `rseed` for every note. By the model the circuit is 2,756,250 of Kishu's
  digits, which is 1.6% less than it was, at every security floor.
- **The security sketch's section on that statement follows the change.** Note binding rests on
  `CRH^ivk` as an oracle, and key binding on its collision resistance. The derivation of `ask` is
  what spend authority needs.
- **Flow diagrams**, in mermaid, after ZIP 2005's flow diagram for the Orchard protocol. The
  SaplingToIronwood and OrchardToIronwood pages each have a key, a diagram of one input, and a
  diagram of the key derivation. The IronwoodJoinSplit's page has a key and diagrams of one output,
  one input, and the key derivation. The SproutToIronwood page has a key and a diagram of one
  input. A bold line is a derivation that the statement enforces and the pool's earlier statement
  does not.
- **The book draws every mermaid diagram in mermaid's default theme**, on a light ground that the
  stylesheet gives it, in each of the book's themes.
- **Clarifications on the other statements' pages.** The OrchardToIronwood page says that the
  derivation of `ask` also keeps a holder of the full viewing key from spending, and that ZIP 32
  derives every Orchard key as an `sk`. The sum of a statement's two balance values is "the net
  value" that leaves the shielded pools. The IronwoodJoinSplit's page says that the types carry
  "some of the conditions".
- **Issues.** zcash/pqzcash#81 is for the analysis of the Hinoki bounds under quantum queries, with
  its references checked against the papers. zcash/pqzcash#82 is to price Jubjub's scalar
  multiplications on the Montgomery form.
- **A page on wallets.** "Wallet compatibility with the recovery statements" is a page of the book.
  It has the survey of wallets' keys that the sections below record. It adds the FROST wallets that
  zcash/pqzcash#49 lists, with that issue's advice to move funds out of FROST groups, and the
  recovery tools ZeWIF and ZExCavator.

### What was learnt

- **zcashd's `z_exportkey`** gives the extended spending key of the one address. That key is at
  `m/32'/133'/k'` from v2.0.1, and at `m/32'/133'/0x7FFFFFFF'/k'` from v4.7.0. The export does not
  hold the parent's key, and the command refuses a unified address. zcashd's wallet has always found
  a note at any diversified address of a key that it holds. Its legacy commands never gave out more
  than a key's default address.
- **A witnessed `nk` does not cost any security.** A holder of the full viewing key can find `ask`
  and `nsk` as discrete logarithms, and still does not have a derivation of `ask`. The best quantum
  attack is a Grover search for a second `ak` and `nk` with a given `ivk`. It takes about 2^125.5
  iterations whether `nsk` is derived or not, since `ivk` is 251 bits.
- **The scalar multiplications on Jubjub are counted in twisted Edwards form**, at 13
  multiplications a bit. Orchard's exception-avoiding multiplication, on the Montgomery form, would
  be six a bit. By a count that is not in the model, that saves 46% of an input's multiplications
  over Jubjub's base field, 35% of an input's digits, and 21% of the circuit's.
- **The model does not have an estimate of Hinoki on this circuit.** Hinoki's prototype does not
  have a gadget for BLAKE2s, ChaCha20, the Pedersen hash, or Jubjub's arithmetic. A rough estimate
  that prices each by analogy puts the circuit at about 5.3 million witness bits, padded to 2^23.
  With the Montgomery form it comes to about 4.1 million, which is between 96% and 98% of 2^22. That
  is too close to call.
- **Laying out a mermaid diagram.** The order in which a diagram's lines are declared sets its
  layout, and a line that is declared earlier tends to be drawn further left. What worked, beside
  reordering:
  - a search over the orders of declaration, which renders each candidate in a headless browser and
    counts the pairs of lines that cross;
  - an invisible node with invisible links beside a line, which keeps another line from crossing
    that line;
  - an invisible neighbour at each end of a long line, which keeps the line straight;
  - a longer link, which moves a node by a rank, and can make a diagram narrower or give a crowded
    part of it more room.

  The search's first counter excused any meeting of two lines near either line's end, and so missed
  a line that ran under a box. It now excuses only two lines that end at the same box.

### Rulings (the user)

- Because `CRH^ivk` is collapsing, any `nsk` is safe. The argument that a viewing key must not be
  equivalent to a spending key applies only to `ask`.
- The witnessed point is called `pre_nk`, and it has to be checked to be on the curve.
- The plaintext's field is `rseed` even where it holds `rcm`, as in the protocol specification.
- The condition that `rcm` is below the subgroup's order does not have a case on the lead byte,
  which matches §§ 4.20.2 and 4.20.3 of the protocol specification.
- A master key is not used directly as a spending key, so the page does not mention one.
- The Montgomery form is worth trying, though it is too close to call whether it lowers Hinoki's
  padded length.
- In a page's flow diagrams, the diagram of one input comes before the diagram of the key
  derivation. A diagram does not have a border. Its lines cross as little as possible, and a diagram
  of an input has the nullifier on the left and the Merkle path on the right. A crossing stays where
  removing it would break a symmetry of the diagram.
- In prose, a negative subject is replaced by its agent and a negated verb: "the statement does not
  tie them", and not "nothing ties them".
- "Witnessed key" and "lone key" are the technical terms, for every pool, for a key where the
  holder has, or does not have, a secret that a statement derives the key from by hashing. They are
  not terms for text that a wallet's user reads. The security sketch defines them.
- A lone key of the Orchard pool cannot be recovered, and that is not an open point. For the
  Sapling pool, which categories of lone keys can be served, if any, is open.

### Sapling keys in ZecPaperWallet

This is from the source of adityapk00/zecpaperwallet at five of its tags, which run from 0.1 of
2019-06-13 to v1.2 of 2019-08-31.

- **An ordinary paper wallet** has the key of each Sapling address at `m/32'/133'/k'`, from a seed
  of 32 random bytes. With the option `--nohd`, each address has a seed of its own, at index 0. The
  JSON output, the PDF, and the web page each give the seed and the path beside the extended
  spending key. So a paper wallet that was kept whole gives the ZIP 32 derivation its witness. The
  desktop version's window shows the address and the key, and the PDF that it saves is written by
  the same code.
- **A vanity address of release 0.4** has its key at `m/i`, a non-hardened child of a master key,
  for the first `i` that gives the prefix. The master key's seed is random, and it is not output.
  The output is the address and the child's extended spending key. Release 0.4 was the latest
  release for two days, from 2019-06-26.
- **A vanity address from release 0.5 on** takes the key at `m/32'/133'/0'` from a random seed. It
  replaces that key's diversifier key by one that it makes from another seed, which is the seed
  that it searches for the prefix. The output is again the address and the extended spending key,
  and neither seed.

So a vanity key does not have a witness for the SaplingToIronwood statement. Its holder has `ask`,
and does not have a spending key or a parent's key that `ask` is derived from. A key from release
0.4 would not have one even with its parent's key, since the statement's ZIP 32 step is a hardened
one. At the two tags where this was checked, 0.4 and v1.2, only the command-line version makes
vanity addresses.

### Sapling keys in ZecWallet's full-node wallet

This completes the entry of 2026-12-21. It is from the source of ZcashFoundation/zecwallet at the
tags v0.2.7, v0.3.0, and 0.7.9, and from the notes of its 107 releases.

- **Every key is zcashd's.** At each of those tags the wallet makes a Sapling address by
  `z_getnewaddress`, and exports and imports keys by `z_exportkey` and `z_importkey`. It does not
  generate a key itself. Sapling support came in v0.2.0, of 2018-10-22, when the wallet used a
  zcashd that the person ran. It has embedded a zcashd since v0.3.0, of 2018-11-12.
- **"Export All Private Keys" does not export the seed.** It lists the wallet's addresses and calls
  `z_exportkey` for each one. So the file that it saves has an extended spending key for each
  Sapling address, which is a child's key without its parent's.
- **"Backup wallet.dat" copies zcashd's wallet file**, which has the seed.
- **An imported key** is given to zcashd, where it stands alone. The import dialog's code mentions
  keys pasted from a paper wallet.
- **From v1.8.0**, of 2022-07-10, the embedded zcashd is version 5. The notes of that release's
  first beta say that the person first has to back up the wallet's secret phrase with zcashd's own
  tool.
- **Not checked.** At 0.7.9 the release script looks for a marker string in the zcashd that it
  embeds, so that zcashd is a build of the wallet's author. Whether its wallet code is zcashd's own
  was not read.

### Sapling keys in YWallet

This is from hhanh00/zcash-sync, the wallet's library, at the head of its master branch, which is
dated 2023-03-24. The repository has later work on other branches, and that was not read.

- **An account from a seed phrase** has its Sapling key at `m/32'/133'/a'`, for the account's index
  `a`. The seed is BIP 39's, and an extra word after the phrase is taken as its passphrase. The
  account's backup holds the phrase and the index, so it gives the ZIP 32 derivation its witness.
- **The backup also holds the account's extended spending key**, and the wallet gives that key out
  by itself too. A person who kept only the key has a lone key.
- **An account from a pasted extended spending key** does not have a seed, and its backup is that
  key.
- **Its key tool** derives keys at `m/32'/133'/a'` and at `m/32'/133'/a'/i'` from an account's
  seed, for use elsewhere. Each is one hardened step below a key that the seed gives.

### Sapling keys on a Ledger device, and in Zkool

This is from Zondax/ledger-zcash at the head of its main branch, dated 2025-02-12, and from
hhanh00/zkool2 at the head of its main branch, dated 2026-12-22.

- **The Zondax application does not use the device's seed as ZIP 32's seed.** It derives an Ed25519
  key from the device's seed at the fixed path `m/44'/133'/0'/0'/0'`, and takes 32 bytes of that key
  as the seed for ZIP 32. A Sapling key is then at `m/32'/133'/a'`, and the application refuses an
  account index that is not hardened.
- **So such a key is one hardened ZIP 32 step below a parent**, which is what the statement needs.
  The parent's key does not leave the device. The device's recovery phrase gives it, by the same
  derivation in software.
- **Zkool does that derivation.** It does not drive the Zondax application any more, and it
  restores such an account from the device's recovery phrase as an account in software.
- **Zkool's own accounts** have the Sapling key at `m/32'/133'/a'` from a seed phrase. It also
  accepts a pasted extended spending key, which is then a lone key.
- **The Ledger application that Zkool does drive** gives it a unified full viewing key, and Zkool's
  code says that such an account has the transparent and the Ironwood pools only.
- **Zkool's FROST key generation is for Orchard keys**, and not for Sapling ones. Its module's
  documentation says that a group does not have a spending key, since `ak` comes out of the key
  generation. It says that for the two earlier versions of the key generation `rivk` satisfies
  neither branch of ZIP 2005's Recovery Statement. Such a group's keys do not satisfy the
  OrchardToIronwood statement either, which derives `ak` from a spending key. Such a key is a lone
  key, and its notes cannot be recovered.

### Sapling keys from Vultisig's threshold library

This is from vultisig/frost-zcash at the head of its main branch, dated 2026-03-02. The repository
calls its scheme FROZT.

- **Its distributed key generation** makes `ask` the shared secret of a FROST key generation, so a
  single party does not hold it, and takes `nsk`, `ovk`, and `dk` at random. Such a key does not
  have a spending key or a parent, and the parties do not have `ask` to put in a witness.
- **Its key import** starts from a BIP 39 seed. It takes `ask` at `m/32'/133'/a'` and shares it
  among the parties, and takes `nsk`, `ovk`, and `dk` from the same key. Whoever kept the seed has
  the witness, and can also spend alone.
- Whether a key of either kind holds funds on mainnet was not looked into.

### Sapling keys that Argos recovers, and ZecWallet Lite

Argos is Sovright's recovery tool, and it does not make keys. This is from sovright/argos at the
head of its main branch, dated 2026-12-19. ZecWallet Lite's own library,
adityapk00/zecwallet-light-cli at the head of its master branch, was read afterwards. It agrees with
Argos's reading. Its `export` command gives the extended spending key of an address, and not the
seed.

- **Argos takes four kinds of source**: a BIP 39 seed phrase of ZecWallet Lite, a ZecWallet Lite
  wallet file, a zcashd wallet file, and a Sapling extended spending key as a string.
- **A ZecWallet Lite account** has its Sapling key at `m/32'/133'/a'` from the phrase's seed, so
  the phrase gives the ZIP 32 derivation its witness. A ZecWallet Lite wallet file holds the seed.
  It can also hold a Sapling key that was imported, which is a lone key.
- **A key that is given as a string is taken as the whole of what a person has.** The module's
  documentation names `z_exportkey`, zcashd's wallet tool, and a paper backup as the places that
  such a string comes from.
- **From a zcashd wallet file Argos takes the stored keys.** It reads the file's seed only to check
  that the stored keys are all of the wallet's keys.
- **Its rehearsal for NU8**, on a private network on 2026-12-19, spent a note of an imported
  Sapling key after the activation height. A lone key spends by the Sapling protocol's own Spend
  statement for as long as that statement is accepted.

### Sapling change in zcashd's unified accounts

In zcashd's source at v6.20.0, a unified account sends its Sapling change to an address of the
account's internal key. ZIP 32 derives that key with the same `ask` and with another `nsk`. The
statement derives only `ask`, and takes `nk` as a witness, so it serves such a note with the
account's own derivation of `ask`.

### Which of these keys the statement serves

The SaplingToIronwood statement, as its page has it, serves a note of a *witnessed key*. That is a
key where the person has kept a secret that `ask` is derived from by hashing:

- a wallet file of zcashd, or an export of it that has the seed;
- an ordinary paper wallet of ZecPaperWallet, with its seed;
- a seed phrase of YWallet, of Zkool, of ZecWallet Lite, or of an account that Vultisig's library
  imported;
- the recovery phrase of a Ledger device that ran the Zondax application; and
- any of those for a note at an internal address.

It does not serve a note of a *lone key*. That is a key where the person does not have such a
secret, and has `ask` itself at most:

- a lone extended spending key, as from zcashd's `z_exportkey`, from ZecWallet's "Export All Private
  Keys", or from a wallet that showed the key;
- a key that was pasted into a wallet from one of those, when the place that it came from is lost;
- a vanity address of ZecPaperWallet; and
- a key from Vultisig's distributed key generation.

### What a lone extended spending key holds

By ZIP 32, a Sapling extended spending key is `ask`, `nsk`, `ovk`, `dk`, and a chain code, and the
extended full viewing key of the same address is `ak`, `nk`, `ovk`, `dk`, and the same chain code.
The two differ only by discrete logarithms. So a person who has only an extended spending key does
not hold any hashed secret that a holder of the extended full viewing key lacks. Once discrete
logarithms can be found, a statement's conditions cannot tell those two people apart. Both hold
`dk` and the chain code, which a holder of the plain full viewing key or of an incoming viewing key
does not have.

### The split of zcash/pqzcash#60, decided and not yet finished

- **The stack.** zcash/pqzcash#63 and zcash/pqzcash#64 are merged. zcash/pqzcash#67 is open, and
  the point about its regeneration script stands.
- **Ruling (the user).** A commit's Lean changes and its document changes are not separated,
  since they correspond. So a split of this branch is a cut in the order of its commits.
- **The split.** zcash/pqzcash#60 keeps the commits up to "PQZcash: docstrings say what is
  annotated, assumed, or expected", followed by "Ledger: explicit fees and subsidies, and balance
  integrity per block" and the notes entry for that work. A second pull request, on the branch
  `keys-and-diagrams`, has the rest and is stacked on the first. It starts with the two page
  changes of 2026-12-21, which are the specification's key derivation and the leaves without the
  digest, and with the notes on reconciling the census. It ends with the wallet compatibility
  page.
- **The rebase of zcash/pqzcash#60 onto main.** The entry of 2026-12-21 on reconciling the census
  lists what it has to settle. Seven files are changed on both sides: the root module, the census
  file, the lakefile, the manifest, the toolchain file, the coverage script, and the book's
  verification plan. The toolchain is the same on both sides. The plan is to keep the census
  commands that main now has, and to move this branch's entries under them. Whether a module can
  import main's files, which do not have a module header, is to be confirmed by building.
- **Other reviews of the day.** Three pull requests of zcash/halo2 were reviewed, and
  zcash/halo2#1048 was filed for two cases that MockProver's region checks do not see.

### Next

1. Still unread for Sapling keys: YWallet's later branches, the applications of YWallet and of
   ZecWallet Lite, and whether a key from Vultisig's distributed key generation holds funds on
   mainnet.
2. Finish the split above: rebuild the second branch on the first, rebase the first onto main with
   the census reconciled, and rebase the second onto it. Then the later pull request, as before.

## 2026-12-23: modules first, and zcash/pqzcash#60 rebased onto main

### What was done

- **zcash/pqzcash#84 makes every Lean file of main a module**, and removes the dependency on
  Clean. The conversion follows the port of zcash/ironwood#243. The census commands also take that
  port's error for a `+native` entry, which names the `import all` that the entry needs. The
  lakefile does not allow files that are not modules any more, so the files of zcash/pqzcash#67
  need the same conversion.
- **The split of zcash/pqzcash#60 is finished.** Its branch is rebased onto the branch of
  zcash/pqzcash#84, and the branch `keys-and-diagrams` is rebased onto it.
- **Every rebased commit has the four shared files by one rule.** Main and zcash/pqzcash#60 both
  change the census, the root module, the lakefile, and the manifest. The census is main's file,
  with this branch's imports, its `import all` of the module that owns the compiled check, its
  paragraph on the entries' flags, and its sections. The root has this branch's imports and main's
  comment. The lakefile and the manifest are main's, with this branch's pin of CompElliptic and its
  two packages.
- **Main's census commands accept every entry of this branch.** The package builds with warnings
  as errors at the tip, and at the commit that updates the pins of the halo2 and Orchard packages.
  The other commits were checked against the rule, and were not built.
- **Two commit messages were reworded** for what the rebase changed. The package already requires
  CompElliptic and Mathlib when the hash to the twist arrives, and main had already corrected the
  coverage script's comment.
- **Namespaces follow the files** in the part of the package that zcash/pqzcash#60 adds. The
  IronwoodJoinSplit statement is in `PQZcash.Statements.IronwoodJoinSplit`. The ledger's effects,
  its balances, and Balance-subset are each in the namespace of their file, and so are the two
  ToIronwood files.
- **The definition of Balance-subset moved to the file of that name.** It was in the file of the
  balances, which uses it. The file of its name had only the reduction that establishes it.
- **zcash/pqzcash#88 renames the file of the 128-bit field** to `Fields/F128.lean`, after its
  namespace.
- **Two spends at one position are a `Repeat`**, where the reduction to pinned spends had `Clash`.
  The word follows the "without repeats" of the pages. Its docstring says that it is a fact about
  a list and not a break, which is why it is not called a collision.
- **The model's view of an instance of the IronwoodJoinSplit names the statement in full.** It is
  `ironwoodJoinSplitDescription`, and a bundle of them is `ironwoodJoinSplitBundle`. The model
  also has Sprout's JoinSplit statements, so `joinSplitDescription` and `joinSplitBundle` did not
  say which statement they were for.
- **The SaplingToIronwood statement has a pre-quantum spend limit.** `saplingPreQuantumSpendLimit`
  is a primary input that consensus sets. A statement that takes at most that value out of the
  Sapling pool, over both of its inputs, does not have to derive `ask`. So the holder of a lone key
  who has `ask` can spend in such a statement. The statement's page, the security sketch, and the
  wallet compatibility page have it. The model charges it at 129 of Kishu's digits. No proof was
  attempted.
- **zcash/pqzcash#89** asks that the docstrings say which bounds are for the classical
  random-oracle model. That was to be done in zcash/pqzcash#60, and was not.

### What was learnt

- **A module cannot import a file that is not a module.** A file that is not a module sees
  everything of a module that it imports, including what the module does not expose. Both were
  checked at this toolchain.
- **In a module, a proof inside an exposed definition is checked early.** A later proof cannot
  fill in an implicit argument that such a proof's goal mentions, and the proof fails with a goal
  that contains metavariables. One definition of main's needed its recursive call to name three
  implicit arguments.
- **The files' namespaces followed two schemes.** In both halves of the package, some files had
  the namespace of their own name and some had that of their directory. Four files did neither.
  Three of the ledger's files shared the namespace of a fourth, and the file of the 128-bit field
  did not have the name of its namespace. The renames above bring this branch's files to the first
  scheme, but for the ported key-binding file, which is `Basic.lean` in the namespace of its
  directory. Main's files for the census commands, the oracles, the polynomials, and the model of
  BLAKE3 keep the namespace of their directory.
- **The package has two random-oracle vocabularies.** This branch has collision types over a
  function. Main has them over a family of oracles, with the list of queries that the two points
  are among, which is what its probability bounds need.
- **GitHub's stacked pull requests need every branch in one repository.** So these pull requests,
  which come from a fork, are a stack only in the order of their branches.

### Rulings (the user)

- The conversion to modules comes before the rebase, and is a pull request of its own.
- Commits are granular, except that mechanical edits such as the conversion to modules can be one
  commit.
- The verification plan's mentions of Clean go in the change that removes the dependency.
- The census commands stay in step with the port of zcash/ironwood#243.
- Definitions that both halves use belong under `PQZcash/Oracle/`.
- The user takes over zcash/pqzcash#67 after zcash/pqzcash#60, at its author's request.
- A file's declarations are in the namespace of the file's name. The one exception is a function
  that is called by dot notation on a type of another file, which stays in that type's namespace.
  The three declarations that were already made that way stay as they are.
- The oracle model of BLAKE3 keeps its namespace. zcash/pqzcash#80 adds the hash itself as
  `PQZcash.Hash.Blake3`, and a second namespace of that name would sit beside it.
- The spend limit is on the total that one SaplingToIronwood statement takes out of the pool. It is
  not a limit on a note, or on a transaction.
- Consensus gives the limit as a public input, so that a network upgrade can set it and a soft fork
  can lower it. The policy that sets it for each statement is for a higher level. The policy has to
  bound the overall rate. It can also mitigate unfairness and denial of service, and give a large
  note an opportunity to be spent.
- At or under the limit, a discrete-logarithm-breaking holder of a note's full viewing key can
  spend the note. That is an accepted limitation. It does not apply to the Ironwood pool, so the
  way to protect funds is still to move them there before such an attack is practical.
- The OrchardToIronwood statement does not get such a limit. Its key derivation checks are required
  for Balance as well as for spend authentication, since they fix the nullifier.
- The definition of a lone key does not change with the limit.

### Next

1. Still unread for Sapling keys: YWallet's later branches, the applications of YWallet and of
   ZecWallet Lite, and whether a key from Vultisig's distributed key generation holds funds on
   mainnet.
2. In zcash/pqzcash#60: say in the docstrings which bounds are for the classical random-oracle
   model. The pointers from the docstrings that cite the Rust to the fixtures' provenance file wait
   for zcash/pqzcash#67.
3. zcash/pqzcash#67 and the branches after it import the file of the 128-bit field by its old
   name, so they follow when the rename is merged.
4. The later pull request, as before. It also restates this branch's two key-binding reductions
   over main's collision types, which record the queries.
5. The policy for the pre-quantum spend limit, and the arguments for the SaplingToIronwood
   statement with it: Balance as before, and spend authority above the limit.

## 2026-12-24: a simpler ρ for outputs, and what the Orchard keys' checks are for

Nothing in this entry is in a page or in the model yet.

### Decided (the user)

- **The pre-quantum spend limit of the SaplingToIronwood statement is confirmed.**
- **Hardware wallets.** The statements for the Orchard protocol's keys are to support ZIP 2005's
  `SoK^sk`, proved on the device, with a link commitment to `nk`, `ak`, and `rivk_legacy` as its
  public input. Consensus has to verify that proof for Balance as well as for authority, where an
  input is at an external address. The SaplingToIronwood statement does not need such support.

### Candidate design (later rejected)

- **An output's ρ does not need the hash to the twist.** ρ is a Pallas base field element in one
  place only, which is the input to Poseidon in the nullifier's derivation. Everywhere else it is
  255 bits. So a ToIronwood output's ρ can be a value from `q_P` to `2^255 - 1`, which no existing
  note has:
  - `ToNonBase^Orchard(x) = q_P + (LEOS2IP(x) mod (2^255 - q_P))`;
  - `H^ρ(pool^old, nf^old) = ToNonBase^Orchard(PRF^expand_{nf^old}([0x0E, pool^old]))`, where
    `pool^old` is 0 for Sprout, 1 for Sapling, and 2 for Orchard; and
  - `PRF^nfOrchard_nk(ρ) = PoseidonHash(nk, ρ mod q_P, floor(ρ / q_P))`. The third argument
    chooses Poseidon's capacity element: `2^65` for 0, as now, and `LEOS2IP_32("Zcnf") * 2^32`
    for 1.

  The analysis of the hash to the twist is not needed any more.
- **Where that work goes.** The pages and the model change in zcash/pqzcash#87. The Lean for the
  hash to the twist is replaced in a pull request of its own. What CompElliptic gained for the
  twist is reverted in a pull request there.

### Checked

- `0x0E` is not among the first bytes that the protocol specification lists for `PRF^expand`.
- The specification's `PoseidonHash` has the capacity element `2^65`, so existing nullifiers do
  not change.
- The map from ρ to `(ρ mod q_P, floor(ρ / q_P))` is injective below `2^255`. The new range has
  about `2^254` values.

### What was learnt

These are sketches. No one has checked them, and none is decided.

- **`ivk_int` is binding against a discrete-logarithm-breaking adversary, and `ivk_ext` is not.**
  The randomness of `ivk_int` is `H^rivk_int_{rivk_ext}(ak, nk)`, a hash of the commitment's own
  message and of `rivk_ext`. For an existing key, `rivk_ext` is a hash of `sk` alone. So at an
  internal address Balance needs only the check of `rivk_int`. At an external address it needs
  all three derivations from `sk`, which also give the authority.
- **A key could be anchored by a note at its internal address** (the user's argument). If the
  tree had such a note at the cut-off, the key's `(ak, nk, rivk_ext)` was fixed while
  `Commit^ivk` was binding, and `ivk_ext` is determined by it. So a lone key's external notes
  could be recovered with Balance. For the Ironwood pool the note has to be under the root before
  activation, since that pool still takes notes.
- **The second input's slot could check the anchoring note**, under a mode bit, at the circuit's
  present size. The slot's public nullifier cannot be left free.
- **Authority in these forms is pre-quantum**: knowledge of `ask`. Whether a limit bounds it, as
  for Sapling, is open.

### Next

1. The new ρ in the pages and the model, in zcash/pqzcash#87 (not done: that design was rejected).
2. The pull request that replaces the Lean for the hash to the twist.
3. The pull request in CompElliptic.
4. For the user to decide: the authority at an internal address, and whether to take up the
   anchoring form. An issue for it is drafted and not filed.

## 2026-12-24, later: the recovery statements do not make notes

### Decided (the user)

- **The recovery spends are separated from the Ironwood outputs.** The statements are
  SproutRecovery, SaplingRecovery, and OrchardRecovery. Each spends notes of its pool and reveals
  the value that leaves the pool. An IronwoodJoinSplit in the same transaction makes the Ironwood
  notes, with inputs of value zero. The reasons, as raised on an R&D call:
  - an output's ρ is then the nullifier of a dummy Ironwood spend, which already has to be
    analysed against roadblock attacks, so the analysis of ρ's uniqueness is simpler;
  - privacy is not lost, since a recovery proof would have to reveal its total value in any case;
    and
  - the cost is proof size, and one IronwoodJoinSplit serves a transaction however many notes it
    recovers.
- **This replaces the candidate of the entry above**, which took an output's ρ from the values at
  or above `q_P`.
- **Each proof is a signature of knowledge on the sighash**, which is possible because proofs are
  authorizing data. So the statements are bound to their transaction, and separating them does
  not make a proof malleable. Absorbing the sighash early in the Fiat–Shamir transcript is enough
  for a simulation-extractable signature of knowledge.
- **The sketch of the security argument is `recovery-security.md`**, with a redirect from its old
  address. The book's chapter on the Lean proof of the hash to the twist is deleted. The Lean
  directory is to be named for the recovery statements as well, in another pull request.
- **A choice in a statement's conditions** is written "x if a condition, otherwise y" only where it
  fits on one line. A longer one is a `cases` environment. A row that is wider than the book's
  column is wrapped.
- **The diagram of a SaplingRecovery input has `rcm` left of `pk_d`**, as the OrchardRecovery one
  has. The two decryptions have one structure, and now look alike.
- **ELK, mermaid's other layout engine, is an acceptable dependency if it helps.** Its layout
  library is under the EPL-2.0, and a pinned copy that is not modified is acceptable. Its layout of
  the SaplingRecovery input's diagram was judged very different and not clearer, so the book does
  not take it.
- **The OrchardRecovery statement's leaf pins a note's ρ.** An Orchard note's ρ is not in its
  ciphertext, so a spender could vary it, which a spender of a Sapling note cannot do. That was
  not known to break anything: each value of ρ is a fresh query of the hash that gives `rcm`,
  with one opening. With ρ in the leaf, a note is a function of the key and the leaf in both
  statements, so the two arguments have one form, which is reason enough. The leaf is also the
  IronwoodJoinSplit's with the ciphertext's part added. Its hash is three blocks of BLAKE3,
  where it was two.
- **Names.** A leaf's hash is `MerkleLeafHash` with its pool as a superscript, since the three
  differ. The derivations of `rcm` and ψ have ZIP 2005's names: `Derive_rcm`, and `H^ψ`. A diagram
  omits the superscripts of all three, and a sentence beside it says so. Each of the two key
  derivation diagrams says that it is identical to the other statement's.

### What was done

- **The rename**, in the pages, the model's names, and the frontier page's applications.
- **The three statements lost their outputs** in the pages and the model. The shielded protocol's
  page has a section on how recovered value enters the Ironwood pool, and the sketch's section on
  ρ became one on Faerie Gold. The page on an output's ρ, and the two scripts that the build ran
  for it, are removed. A redirect takes that page's address to the new section.
- **The circuits are smaller**, in Kishu's digits, which are the same at every security floor:

  | Statement | With outputs | Without |
  |---|---|---|
  | SproutRecovery | 1,049,636 | 439,502 |
  | SaplingRecovery | 2,756,379 | 2,146,245 |
  | OrchardRecovery | 2,584,944 | 1,974,810 |

  The IronwoodJoinSplit is 2,250,354 digits. The SaplingRecovery and OrchardRecovery circuits were
  larger than it, and are smaller now.
- **Tanuki's table does not have the SproutRecovery circuit any more.** Its witness is about
  0.45 million bits, which pads to `2^19`. The model prices Tanuki and Hinoki only where a witness
  pads to between `2^21` and `2^24`, the lengths near the measured circuits'.
- **The conditions that ran past the book's column are wrapped**: the one on an input's Merkle
  path on all four statements' pages, and three more on the SaplingRecovery page.
- **ρ is in the OrchardRecovery leaf**, in the page, the sketch, and the model. The circuit is
  1,997,242 digits with it, which is 1.1% more.
- **Four diagrams were straightened by hand**, most of it by the user: the inputs of the
  SaplingRecovery, OrchardRecovery, and IronwoodJoinSplit statements, and the key derivation.

### What was learnt

- **A ToIronwood statement was already two halves that only ρ joined.** It had a public balance
  for each of its two pools, and no condition related them. The transaction's balance did that.
- **A dummy input is covered by the IronwoodJoinSplit's own argument.** An input of value zero is
  exempt from its path alone, and the statement enforces its derivations like any other input's.
- **Mermaid's curve setting does not straighten a line.** A line that spans more than one rank is
  drawn through a waypoint in each rank that it passes, and the layout places the waypoints. The
  setting, for a diagram or for one line (`linkStyle N interpolate linear`), only changes how the
  waypoints are joined.
- **ELK with the book's mermaid build.** Mermaid 11 moved ELK to a package of its own. Version
  0.1.7 of that package works with the book's build, mermaid 11.6.0, if it is registered before
  the first diagram is drawn. Mermaid draws when the page has loaded, so a page has to turn that
  off first. That version passes three of ELK's options on: the node placement strategy, the
  merging of edges, and the cycle breaking strategy. It does not let a diagram choose ELK's edge
  routing, so lines are right-angled.
- **A formula that is wider than the column can be found by measuring the built pages** in a
  browser, row by row for an array.
- **An invisible link places a node, where reordering the declarations does not.** A node
  lines up with the middle one of its neighbours on a side. So an invisible input or output,
  to a hidden node, that makes the count odd with the wanted neighbour in the middle gives a
  vertical line. An invisible link between two nodes pulls them together. Fifteen single
  moves of a declaration had left one layout unchanged.
- **Dagre takes the side with fewer crossings.** A line that is wanted on the other side of a node
  has to be forced there, by a rank or by a spacer.

### Next

1. The pull request for the Lean sources: the hash to the twist and the argument for ρ that uses
   it are removed, and the directory is renamed.
2. The pull request in CompElliptic that reverts what it gained for the twist.
3. A measurement of Hinoki at a witness that pads to `2^19` or `2^20`, so that the SproutRecovery
   circuit is priced. It is a benchmark.
4. How many inputs a recovery statement takes. One input of SproutRecovery is 219,633 digits, so
   about ten would fit the IronwoodJoinSplit's size.
5. The frontier page prices each statement alone. A transaction that recovers is one or more
   recovery statements and an IronwoodJoinSplit, which it does not price as a whole.
6. Stale prose. The shielded protocol's page says that the recovery statements are not priced by the
   model. The SaplingRecovery and SproutRecovery pages each have an item "Cost" under what is not
   settled.
7. The anchoring form of the entry above is simpler now. A recovery statement has no output, so
   no ρ is made from the second slot's nullifier.
8. The policy for the pre-quantum spend limit, and the arguments for the SaplingRecovery statement
   with it, as before.

## 2026-12-25: the arguments reviewed, and what an input of value zero reveals

### Decided (the user)

- **A SaplingRecovery input of value zero reveals `PRF^nfSaplingDummy`**, which is
  `PRF^nfSapling` with the BLAKE2s personalization "ZcashDnf". BLAKE2s is assumed to be
  collision-resistant across personalizations, and in the random-oracle model the two are
  independent oracles. Real Sapling notes of value zero exist. They are treated in the same way,
  which does not matter.
- **An OrchardRecovery input of value zero reveals `Extract_P([ψ] K^Orchard)`**, which leaves out
  the commitment and `PRF^nfOrchard`. ψ is an element of the base field that is used as a scalar,
  as in `DeriveNullifier`. The bias is of the order of `2^-168`, and is to be worked out when the
  argument is formalized.
- **The criteria for such a remedy.** A statement can still hide how many notes it spends. The
  argument is as simple as possible. It is in the random-oracle model, with conventional assumptions
  on the primitives and no additional heuristics. A straightforward lift to the quantum
  random-oracle model is preferred. The bound is about `q / 2^125` or `q^2 / 2^250` classically. An
  argument by claw-finding is acceptable, as ZIP 2005 has them, and nothing more complicated is.
- **Rejected: lead byte `0x03` for an OrchardRecovery input of value zero.** Orchard never used
  that lead byte, and it would put `H^rcm` in the circuit.
- **The OrchardRecovery leaf's hash is confirmed** as its page has it:
  `MerkleRehash^Orchard(LEAF_TAG, pos, cm || I2LEOSP_256(ρ) || ephemeralKey || C)`. So is the
  IronwoodJoinSplit's: `MerkleRehash^Ironwood(LEAF_TAG, pos, cm || I2LEOSP_256(ρ))`.
- **The anchoring form of the entry above is zcash/pqzcash#92.** Its second slot reveals what an
  OrchardRecovery input of value zero reveals, made from a seed that is chosen afresh for each
  statement, so one anchoring note serves any number of statements. If it is done, it is to be a
  mode of the present circuits, so that such a spend cannot be told from another.
- **A truncation in a statement is written `truncate_k`**, the protocol specification's notation.
- **The Montgomery form for Jubjub's scalar multiplications is separate work.** The figures of
  zcash/pqzcash#82 are from before the recovery statements lost their outputs. Its argument
  stands.

### What was done

- **The OrchardRecovery page's argument for pinning the diversified base is completed.** It said
  that with the base pinned, a note is a function of the key and the leaf. That needs every other
  part of the note to be pinned as well. The page has a table of what fixes each part, and says
  what a free part would give.
- **The sketch of the security argument is corrected in the same places**, and in three smaller
  ones. The ChaCha20 block is among the functions that it models. It names the two statements that
  take a note by decrypting it. It gives a trial's probability for each pool.
- **The two statements are changed for an input of value zero**, with the sketch's argument
  against roadblocks. No figure of the model changes, since it does not count selections.

### What was learnt

These are sketches, and no one else has checked them.

- **"One trial for each candidate key" needs every part of a note to be fixed by the key and the
  leaf.** To an adversary that knows discrete logarithms, an Orchard commitment is a sum of terms:
  one for each ten bits of the note's encoding, and one for `rcm`. For a given ρ the terms fall on
  two sides. One side is made from `rseed` by the hashes: the terms of ψ and of `rcm`. The other
  is made from the key, the diversified base, and the value. A free ρ, or a free part on the first
  side alone, is one more trial for each value. A free part on the second side alone is a search
  under Sinsemilla's hash. A free part on each side is a claw.
- **An input of value zero was a way to block a Sapling note.** It does not need a path, so its
  `nk`, its commitment's opening, and its position were free, and with lead byte `0x01` so was
  `rcm`. A discrete-logarithm-breaking adversary with a recipient's `nk` could solve for the `rcm`
  that opens a note's commitment as a note of value zero. With the note's position, that input would
  reveal the note's nullifier. The Sapling protocol's Spend statement has the same exemption, and is
  safe only while a commitment binds.
- **A nullifier that is a hash and one that is a point fail differently.** A hash has to be hit by
  reproducing its inputs. So one free scalar breaks it, and a domain of its own repairs it. A point
  can be aimed at any target once logarithms are known. It is safe only where every term is a hash's
  output, and a domain inside one term, or an added point, does not separate anything. ZIP 226's
  split notes and the draft ZIP for Orchard balance proofs both keep the nullifier a sum in the
  group, which separates domains only while discrete logarithms are hard.
- **A bound for a claw needs only one of its two sides to be uniform.** The other side may have
  any distribution. So such a bound needs no assumption about Sinsemilla's hash or the Pedersen
  hash. Where a side is made from two kinds of query, as an address is from a key and a
  diversifier, the bound in queries is a product of three counts.
- **A trial matches with probability about `1/r` for Sapling and about `2/r` for Orchard.** A
  Sapling leaf holds the u-coordinate, which determines a point of Jubjub's subgroup. An Orchard
  leaf holds an x-coordinate, which two points share.
- **The choice of personalization costs nothing in a circuit.** "ZcashDnf" differs from
  "Zcash_nf" in one byte, and only in bits that are zero in the first and one in the second. So
  the selected bits of the hash's initial state are the bit for a real input or its complement.

### Next

1. The pull request for the Lean sources, and the one in CompElliptic, as in the entry above.
2. The Montgomery form in the model, and the figures of zcash/pqzcash#82.
3. A measurement of Hinoki at a witness that pads to `2^19` or `2^20`. It is a benchmark.
4. How many inputs a recovery statement takes, and the price of a transaction as a whole.
5. Stale prose, as in the entry above.
6. The bounds with their lift to a quantum adversary, and the bias of ψ as a scalar, when the
   arguments are formalized.
7. The policy for the pre-quantum spend limit, as before.

## 2026-12-25, later: review of zcash/pqzcash#87, and a first search for more attacks

### Decided (the user)

- **SaplingRecovery's `ask` is not zero**, with the type of § 4.2.2 of the protocol
  specification, at a reviewer's question. The identity is not valid as the `ak` of a full
  viewing key, by § 5.6.3.3. The Spend statement's check for small order rejects it as well, so
  the restricted form is the one that matches that statement.
- **A note commitment or an incoming viewing key that is `⊥` has no proof.** The
  IronwoodJoinSplit's conditions did not say so, which was a bug.
- **SaplingRecovery takes an ephemeral key as a point.** `KDF^Sapling` hashes the field's bytes, and
  those are a point's canonical encoding for every Output description on the chain. ZIP 216 records
  that no publicly visible field of a transaction before NU5 has a non-canonical encoding, and the
  rule is enforced for the whole chain.
- **A recovery statement's positions are within its tree.** That is not strictly necessary, and
  it is cleaner.
- **Notes sent out of band cannot be recovered** from the Sapling pool or the Orchard pool, and
  the pages say so.
- **Consensus accepts a nullifier once, within a statement as well**, and the pages say so.
- **The recovery statements do not use the outgoing ciphertext.** `pk_d` is only there, and a sender
  need not make that ciphertext decryptable. The pages say so beside the note on notes sent out of
  band.
- **A diagram draws two values from one source as one value.** The SaplingRecovery input's diagram
  has `(leadByte, rseed)` as the value that `Derive_rcm` takes, which keeps its layout. A value that
  a statement fixes, such as an Orchard note's lead byte, is not drawn, and the prose beside the
  diagram says why.
- **Vultisig's threshold library** is reported to be an experimental prototype that was not used
  in any wallet. So it is out of the wallet page's table.
- **The order of the open pull requests.** zcash/pqzcash#88 first, then zcash/pqzcash#87, then the
  removal of the hash to the twist from the Lean sources, and then the stack of
  zcash/pqzcash#67, bottom-up. That order was put to the user, and is not confirmed.

### What was done

- **The CompElliptic revert** is merged as daira/CompElliptic#44. The tree is the one from before
  daira/CompElliptic#42, except for the README's line on the Claude models that were used.
- **The Lean sources**: zcash/pqzcash#94, which is merged, removes the hash to the twist, gives the
  ledger's model the three recovery statements with no output pool, and moves the CompElliptic
  revision to its main. Nothing was left in `PQZcash/ToIronwood`, so there is no directory to
  rename.
- **zcash/pqzcash#92** is filed for the anchoring form, with the slot's value as an
  OrchardRecovery input of value zero has it.
- **The pages** have the changes under "Decided", the stale remarks on pricing removed, and
  truncations written as `truncate_k`.
- **The consensus rules that the statements rely on** are on the shielded protocol's page. A proof
  is bound to its transaction by its signature of knowledge on `SigHash`, which has to commit to
  every statement's other primary inputs. A transaction balances by the v7 format's rule, and a
  pool's balance does not go below zero. From activation the earlier statements are not accepted in
  any shielded pool. The sketch argues that a note has one nullifier across the two eras, by key
  binding.
- **The prose wrapper keeps a list marker off the start of a line.** A rewrap had put `1.` at the
  start of a line of the SaplingRecovery page, and Markdown made a list of the paragraph. The
  wrapper glues such a word to the one before it.
- **The pull request's last commits were rewritten once**, to fold a correction into the commit that
  introduced the text. ZIP 216 activated with NU5, and its section on retroactive applicability
  settles the check that the SaplingRecovery page had listed as open.

### What was learnt

These are sketches, and no one else has checked them.

- **The first pass over the four statements found nothing as serious as the roadblock.** It
  looked at every auxiliary input that a condition does not pin, every exemption and selection,
  and the sets that two eras share.
- **A second `nk` for one note would be a double spend.** It needs a collision of the map from
  `sk` to `ivk` for Orchard, or of `CRH^ivk` for Sapling. Both are generic, and at the level that
  the pools already accept.
- **A Sapling ephemeral key of small order gives every key one plaintext.** An opening still
  needs the committed `pk_d`, so it is not known to give an extra opening.
- **`KDF^Sapling` hashes bytes and not a point.** A point of Jubjub with a zero u-coordinate has a
  second encoding, which ZIP 216 disallows from NU5. A statement that hashed a point's canonical
  encoding could not decrypt a note with a key that was encoded in that way. ZIP 216 records that
  the chain does not have one.
- **The Action statement accepts a commitment that is `⊥`**, since an exceptional case of
  Sinsemilla is a discrete logarithm relation. A statement for this adversary cannot.
- **Tal Derei's stack of six pull requests** sits on an older main from its second member up. Its
  Lean files are not modules, which main has required since zcash/pqzcash#84.

### Next

1. A check of the consensus rules on the shielded protocol's page against the transaction format,
   once that is specified. The argument for a note spent in both eras is a sketch, to be checked as
   well.
2. A small circuit of hashes alone, so that Hinoki can be measured at a witness that pads to
   `2^19` or `2^20`.
3. Then the tightening of the arguments, and a formalization.
4. The pull request for the Lean sources, and the stack, as under "Decided".

## 2026-12-26: BLAKE2s for BLAKE3, counted and measured

### Decided (the user)

- **Every use of BLAKE3 is to become BLAKE2s, except `H^qk`**, as a hedge against advances in
  cryptanalysis. The two have the same round function, in ten rounds and in seven. `H^qk` is left as
  it is for now. The 170-bit floor keeps BLAKE2b-384. Whether the switch is applied is still to be
  decided.
- **BLAKE3's figures stay, as a comparison.** BLAKE2s becomes the baseline, and the model gets it as
  a hash policy of its own.
- **A rehashed tree's hash has its address in its personalization**: `"ZM"`, a letter for the pool,
  the level as one byte, and the position as four. The letters are `T` for Sprout, `S` for Sapling,
  `O` for Orchard, and `I` for Ironwood. There is no salt, since nothing in Zcash uses one.
- **A primitive is costed afresh in each arithmetization.** A cost is not scaled from another
  hash's, and it is not borrowed from another arithmetization's unless the two are close enough,
  which is then said. The point of the comparison is to tease the differences apart.
- **Nothing is called measured until it is measured.**
- **The prototype's budget of word additions is not assumed to be optimal.** What is optimized for
  one hash is optimized for the other.
- **The modelling goes before the switch**, as two pull requests, the second stacked on the first.
- **A section of the protocol specification is cited as a ZIP cites it**: a reference entry with the
  section's named anchor and the specification's version.

### What was done

- **The tree-hash page defines `MerkleRehash` on BLAKE2s-256**, with the reason for the hash. That
  commit is on the branch for the switch.
- **A BLAKE2s gadget on the prototype's own mixing function**, in a scratch copy of its proof
  library. It is checked against digests from Python's `hashlib`, with a witnessed position, a
  one-child node, and the leaves of 116 and 148 bytes. A test counts what two paths of 32 levels
  take, as the prototype's circuit builds them. It reproduces the census's 758,212 bits for the
  prototype's two BLAKE3 paths.
- **A port of the prototype's tree to BLAKE2s, chosen at run time**, with its three budgets of word
  additions settable. At the prototype's current revision the unmodified circuit still matches its
  pinned key.
- **The benchmark was run for both hashes at the same settings**, at the model's revision and at the
  prototype's current one. The current one is its branch as of 21 December 2026.

None of the gadget, the port, or the tables is in the repository yet.

### What was learnt

- **The counts, for two paths with constant folding.** With the prototype's 3,900 word additions,
  BLAKE3 takes 758,212 slots and 454,220 product gates, and BLAKE2s 1,045,709 and 745,000. With
  every three-operand addition a word addition, BLAKE3 takes 791,304 and 245,140, and BLAKE2s
  1,098,606 and 343,348. With none, 722,088 and 687,684, and 1,014,618 and 980,250.
- **A word addition costs about 8 slots and saves about 60 product gates**, for either hash. A carry
  chain for three words is 61 slots and 61 gates.
- **The position in the personalization is nearly free**: 992 slots over two paths with carry
  chains.
- **The port's packed witness is what the count predicts**: 3,990,241 bits at the prototype's
  budgets.
- **At the prototype's current revision**, BLAKE3 takes about 288 ms at its best budgets and BLAKE2s
  about 380 ms, which is 32% more. That is on one thread, by medians of ten proofs in two passes.
  The verifier goes from 64 ms to 75 ms, and the proof from 63.0 to 69.6 kbytes. The time is
  synthesis and proof together, as that benchmark reports it.
- **Most of that is a step and not the rounds.** The masked layout is $2^{22}$ bits for BLAKE3 at
  the prototype's budgets and $2^{23}$ bits for BLAKE2s at every budget. BLAKE3 pushed into the
  larger layout takes about 352 ms. So about 62 ms of the 92 ms is the layout's doubling, and about
  28 ms the hash.
- **At the model's revision the prover with no masking does not have the step**: about 350 ms and
  386 ms, 10% more. Its masked provers have it, as at the current revision.
- **For BLAKE3 the budgets do not matter below the step**, and the prototype's are the ones that
  stay below it. Every budget that stays in the smaller layout is within 283 to 299 ms. The verifier
  is faster with more word additions: 76 ms with none, and 64 ms with all the paths'.
- **For BLAKE2s the best is every three-operand addition as a word addition**, for the paths and for
  `PRF^expand`.
- **The plain and hybrid profiles are two provers**, not one with and without masking. The cost of
  masking in one prover is the plain profile against the compact masked one.
- **The Sapling circuit's 21,006 constraints for a BLAKE2s compression** are 262 for each G
  function, of which 134 make the bits of the additions' results Boolean. A bit arithmetization does
  not need those. The count is for a 255-bit field and for a first block with constant words, so a
  prime field's price is to be counted by field and by position.
- **Where to double.** Take $c$ as the cost of a bit of padded length, and $g$ as the cost of a
  product gate. Keeping $n$ three-word additions as carry chains at a padded length $N$ breaks even
  with doubling at $n = c N / (61 g)$.

### Next

1. The gadget with its count, and the port with its sweep, as tracked patches and scripts, with
   their tables under `estimates/`.
2. The measurements page's account of both.
3. A prime field's count of each hash, by field and by position.
4. BLAKE2s as a hash policy in the model that is not the baseline. Those four are the first pull
   request.
5. Then the switch, rebased onto it: the baseline, the frontier page's control, the guards one by
   one, and the prose.
6. The conversion of the pages' bare citations of the specification.

## 2026-12-26, later: the count and the measurement are in the repository

### Decided (the user)

- **The Ironwood tree could safely go down to 30 levels, and it stays at 32 for now.** The two
  levels are kept in hand, in case they are needed to bring the IronwoodJoinSplit under a step of a
  prover's layout. They do not do that by themselves.
- **A tree for Ironwood that is part static and part dynamic is of little benefit.** The notes from
  before activation are about $2^{20.4}$ of the tree's $2^{32}$ leaves, so taking them out does not
  free a level.
- **The modelling is one pull request and the switch another**, stacked on it. This entry's work is
  on the first one's branch.

### What was done

- **The gadget and the port are tracked patches**, with a script for the count and one for the
  benchmark, and their two tables are under `estimates/`. The regeneration chapter has the commands.
  The earlier entry's sentence that nothing was in the repository is of its own time.
- **The model reads both tables**, and asserts that the count of the prototype's two BLAKE3 paths is
  its census's.
- **The count has the recovery statements' paths**, in a static tree of 27 levels for each of the
  Sprout, Sapling, and Orchard pools. Their leaves are of two and three blocks. It also has a cap of
  each depth from 8 to 16 levels. For those it has a BLAKE3 gadget for several blocks, checked
  against the native function.

### What was learnt

- **A cap of $k$ levels is $2^k - k - 1$ product gates and 256 committed bits**, as the table's
  multilinear form in the position's top bits. It is 8,434 gates at 13 levels, 16,625 at 14, and
  33,008 at 15.
- **The best cap is 14 levels for either hash** with carry chains. With every three-operand addition
  a word addition it is 15 for BLAKE2s.
- **With the best cap, BLAKE2s adds 115,378 slots to SproutRecovery's two paths, 132,568 to
  SaplingRecovery's, and 139,952 to OrchardRecovery's.** The IronwoodJoinSplit's two paths gain
  292,530, and cannot have a cap. With no cap the three gain 239,262, 256,456, and 263,820.
- **Whether a recovery statement crosses Hinoki's step is not known.** That takes its whole witness,
  and the prototype does not have those circuits.
- **BLAKE2s at its best budgets is about 310,000 bits above the step, and at its smallest witness
  about 185,000.** The first is the count's exact difference from a BLAKE3 setting that is just
  above the step.

### Next

1. The measurements page's account of the count and the benchmark.
2. A prime field's count of each hash, by field and by position.
3. BLAKE2s as a hash policy in the model that is not the baseline.
4. Then the switch's branch rebased onto this one: the baseline, the frontier page's control, the
   guards one by one, and the prose.

## 2026-12-26, later still: BLAKE2s as a hash policy in the model

### What was done

- **The model has BLAKE2s as a hash policy**, beside BLAKE3 and not as the baseline. Kishu's
  configurations are made under it, and every application is costed under it. A view of the
  configurations under one conventional hash does not include the other's, so no existing figure
  moved.
- **A hash-based variant, and an Akita variant with a prime-field merge, is not made under
  BLAKE2s.** The model does not have a prime field's count of a BLAKE2s compression, or its native
  cost.
- **Both pull requests are open as drafts**: this branch's, and the switch's, which is stacked on
  it.

### What was learnt

- **Kishu barely notices the hash.** For the IronwoodJoinSplit at the 147-bit floor with zero
  knowledge, the circuit is 2,563,986 digits under BLAKE2s against 2,250,354. One proof with no
  proof-carrying data takes a step of $1.25 \times 2^{21}$ digits against $1.125 \times 2^{21}$, and
  0.336 s against 0.320 s. With proof-carrying data it is two steps of $1.625 \times 2^{21}$ against
  $1.5 \times 2^{21}$, and 0.427 s against 0.404 s. The proof is about 74.5 kbytes either way.
- **Tanuki crosses a power of two, as Hinoki does.** Its estimate has a witness of 4,264,001 bits
  under BLAKE2s against 3,950,113, so it pads to $2^{23}$ and not $2^{22}$: 310 ms against 227 ms,
  and 76.4 kbytes against 70.6. It is over by about 70,000 bits, which the Ironwood tree's two spare
  levels might undo. That has not been run.
- **The measurement of Hinoki changed only the hash of the tree inside the statement.** The
  prototype's own hashing, of its transcript, its commitment, and its sampling, is BLAKE3 in both
  columns. What that would cost as BLAKE2s is not measured.
- **A lane-parallel BLAKE2s for NEON was not found as a library.** The BLAKE3 crate hashes four
  inputs at once with NEON. The `blake2s_simd` crate vectorizes on x86 alone, and none of its recent
  forks adds NEON. Valar Group's Bonsai has a multi-lane BLAKE2s kernel with a NEON back end, which
  is the same kind of optimization, but every lane there starts from one shared chaining value.

### Next

1. Under BLAKE2s, Zoodles' preimage authorization prices `H^qk` with BLAKE2s, where it is to stay
   BLAKE3. Separate it.
2. The model's figures under BLAKE2s on the pages, with the measurements page's account of the count
   and the benchmark.
3. A prime field's count of each hash, by field and by position.
4. The cost of the proof system's own hash as BLAKE2s: a count of what the prover hashes, and both
   hashes timed natively at the same vectorization.
5. Then the switch's branch: the baseline, the frontier page's control, the guards one by one, and
   the prose.

## 2026-12-26, last: both hashes in one build of the prototype, and the statements' sizes

### Decided (the user)

- **A choice that affects consensus or security is a compiler flag, not a Cargo feature.** A feature
  is additive, and another crate can enable it by accident.
- **The Bonsai payment should not be the default spend.** A prover that holds the spending key pays
  more for it and gains nothing. Its use is for hardware wallets.
- **A view, not yet a decision: implement proof-carrying data**, so that proof trees of different
  sizes cannot be told apart. The question that is left is whether to expose the Bonsai option
  before then.
- **A suggestion under consideration:** a 2×2 with the spending-key route alone, and a larger size
  that is one circuit with both routes, chosen in the witness. The sizes are wanted first.
- **Prover timing is not treated as a leak between the two routes.** An implementation typically
  makes proofs by one route only.
- **The model is to gain** the verification of a Bonsai Lite signature as an application of its
  own, the payment at 2×2 and at 5×5, and the IronwoodJoinSplit at 5×5. They go with the page's
  change, in one pull request that is stacked on the costing one.

### What was done

- **Hinoki has moved to the repository zakura-core/common.** Its tree is BLAKE2s-256 there, with the
  address in the salt and the personalization `ZcashIRW`. That differs from the tree-hash page,
  which has the address in the personalization. The prover's own hashing is BLAKE2s too, with
  four-lane NEON code of its own.
- **A local branch of that repository makes the hash a compiler flag.** `--cfg hinoki_hash="blake3"`
  selects BLAKE3 for the prover's suite and for the recovery trees, with vector code that mirrors
  the BLAKE2s code and is tested against the `blake3` crate. Two more flags give a tree of 30
  levels, and join-splits of other sizes. The branch is not pushed, and nothing of it is tracked
  here yet.
- **Benchmarks on that branch**, on mains with one worker: 200 proofs for each variant, in four
  interleaved rounds.
- **An issue for a NEON backend** is filed as oconnor663/blake2_simd#36. Nothing was filed at
  BLAKE3-team/BLAKE3, where every point has an issue or a pull request already.
- **The Bonsai page has a section on Bonsai Lite**, on a branch stacked on the costing one.

### What was learnt

- **Zakura's zero suffix** (zakura-core/common#1082) makes a code's dimension the occupied length.
  The domain stays a power of two, so the prover's step remains and the proof's size follows what
  is used.
- **BLAKE2s against BLAKE3, with every other optimization the same.** Synthesis and proof take
  345 ms against 212 ms for the 2×2 join-split, 702 ms against 568 ms for the 5×5, 397 ms against
  300 ms for OrchardRecovery, and 533 ms against 457 ms for SaplingRecovery. Where the two share a
  layout, BLAKE2s costs 17% to 32% more. The 2×2 also crosses a step, and costs 63% more.
- **A tree of 30 levels matters only where it changes the layout.** It takes the 2×2 with BLAKE2s
  from 345 ms to 251 ms. Where the layout stays, the difference is under 1%.
- **A single proof's time spreads by about 10%**, since the proof-of-work searches take a random
  number of attempts. Ten samples do not resolve a difference of 2%.
- **The payment costs one signature check whatever its size**: 536 ms against 352 ms at 2×2, and
  899 ms against 700 ms at 5×5. It verifies Bonsai Lite, an experimental profile with nodes of 18
  bytes, and not ZIP 274's parameters. That profile has changed since the release that the
  prototype pins.
- **Occupied words, with BLAKE2s and 32 levels.** A layout is the least power of two that holds the
  data words and 2,048 pads. The plain join-split has 30,916 words at 2×2, 43,737 at 3×3, 56,512 at
  4×4, 69,332 at 5×5, 82,105 at 6×6, 94,880 at 7×7, and 107,653 at 8×8. The payment has 62,280,
  75,101, 87,874, 100,656, 113,429, 126,202, and 139,014. So a note is about 12,790 words, and the
  signature check about 31,340 at every size.
- **With 30 levels** the plain join-split has 30,426, 43,001, 55,531, 68,106, 80,633, 93,163, and
  105,690 words, and the payment 61,790, 74,365, 86,893, 99,430, 111,957, 124,485, and 137,052.
- **The row count of the Halo 2 side does not change the occupied words.** It only decides whether
  a size builds.
- **A level of one path is 122.5 words with BLAKE2s and 87.8 with BLAKE3.** With BLAKE3 the 2×2 has
  28,616 words at 32 levels and the 5×5 has 63,549.
- **A deadlock in the prototype**, not in the local branch: a lazily set lock's initializer runs
  parallel code on the pool that its callers run on. It showed once, in a test run.
- **The `blake3` crate has NEON only for the chunks of one long message.** Short messages are
  compressed by its portable code. Vector code for them was worth about 30% of the proving time.

### Next

1. For each hash and each depth, the largest join-split that fits each layout, plain and with the
   Bonsai check, with the proof sizes. BLAKE2s is built for sizes up to 20. BLAKE3 is not yet.
2. The deadlock's fix, as a pull request of its own to that repository.
3. The model's new applications, and a count of Bonsai Lite's verifier from its specification.
4. The local branch as tracked patches and a script, with the measurements as tables.
5. A comment on the BLAKE3 tracker with the figure for vector code on AArch64.

## 2026-12-27: the largest statement for each layout, and what limits the largest layout

### Decided (the user)

- **The selection between the two authorizations may be estimated**, without building the statement
  that has both.
- **An authorization that is not used takes a fixed trace as its witness**, which the prover copies.
  So the choice of authorization does not gate any compression.
- **The benchmarks are not run again for the tracked tables.** The tables are of the rounds that
  were already taken.

### What was done

- **The local branch of the Zakura repository is tracked here** as ten patches, with a script for
  the sizes and one for the times, and their tables under `estimates/`. The regeneration chapter has
  the commands. Applied to the pinned revision, the patches give the branch's tree. The branch is
  also on a fork of that repository. The earlier entry's sentence that nothing of it was tracked is
  of its own time.
- **The branch counts more than it did.** It compiles join-splits of up to 20 notes, and takes the
  opening's profile from the environment. It prints what an opening's policy occupies and
  discloses, and a test maps what each profile accepts. It also counts the payment with its keys
  derived from a spending key as well, which is what a statement with either authorization
  occupies before it selects between the two.
- **Every size was counted from the patched clone**, with one verified proof each, for BLAKE2s and
  BLAKE3 and for trees of 32 and 30 levels.

### What was learnt

A layout of $2^k$ words holds $2^k - 2{,}048$ occupied words. In what follows the four variants are
in the order BLAKE2s with 32 levels, BLAKE2s with 30, BLAKE3 with 32, and BLAKE3 with 30.

- **The largest plain join-split.** $2^{15}$ words hold none, 2×2, 2×2, and 2×2. $2^{16}$ words
  hold 4×4, 4×4, 4×4, and 5×5. $2^{17}$ words hold 9×9, 9×9, 10×10, and 10×10.
- **The derivation from a spending key adds 1,177 words to a payment** of up to 9 notes. It is
  three calls of BLAKE2b, their reductions, and the multiplication that gives `ak`. At 15 notes and
  more it adds 1,690 words, which is not explained.
- **The largest statement with either authorization is 2×2 in $2^{16}$ words and 7×7 in
  $2^{17}$**, for every variant, before the selection. The 2×2 occupies 63,457, 62,966, 61,159,
  and 60,807 words, so it has 31, 522, 2,329, and 2,681 to spare. The 7×7 occupies 127,378,
  125,661, 119,335, and 118,105 words.
- **The selection is estimated at about 30 words, and is not built.** It is `rivk_ext` as a
  witness with its range check, a bit for the choice, and conditional equalities on cells that the
  payment has already. So the 2×2 with BLAKE2s and 32 levels is too close to call.
- **$2^{18}$ words are limited by the mask, and not by the domain.** The opening's policy refuses
  parameters under which it would disclose more values than the mask has pad words, which is
  2,048. What it discloses is 16 values for each query of the first level, 7 for each of the
  second, a few for each fold, and the final message. With folds of 16 and 8 the final message is
  the occupied length over 128. At $2^{17}$ words a full domain discloses 1,926 values. At $2^{18}$
  the final message alone would reach 2,048 words, and the join-split's profile is accepted up to
  156,032 occupied words of 260,096.
- **So under its own profile $2^{18}$ words hold 9×9 with BLAKE2s and 10×10 with BLAKE3**, for the
  payment and for either authorization.
- **Other profiles lift that limit.** A second fold of 16 accepts 234,496 words, which hold 15×15,
  15×15, 16×16, and 17×17 with either authorization. With a first rate of 1/128 as well, the profile
  accepts 254,976 words, which hold 16×16, 17×17, 18×18, and 18×18. With 24 bits of query grinding
  as well, it accepts the whole domain, which holds 17×17, 17×17, 19×19, and 19×19.
- **Near misses.** The plain 2×2 with BLAKE2s and 32 levels is 196 words over $2^{15}$. The plain
  5×5 with BLAKE3 and 32 levels is 61 words over $2^{16}$. The 8×8 with either authorization, with
  BLAKE3 and 30 levels, is 529 words over $2^{17}$ before the selection, where the payment alone
  fits with 647 to spare.
- **Proof sizes.** The largest statements' proofs are 62 to 63 kbytes in $2^{15}$ words, 68 to 72 in
  $2^{16}$, 81 to 84 in $2^{17}$, and 85 to 91 in $2^{18}$. A proof's size varies by about half a
  kbyte from run to run.
- **The hang of the earlier entry is not a deadlock among the prototype's locks.** It is a stall of
  minutes near a run's start, after which the run goes at the normal pace. At the Zakura
  repository's unmodified main, four of eight runs of the recovery tests stalled. The 28 tests of
  the join-split's `proof` module reproduce it alone, in two of five runs, where a healthy run takes
  15 seconds. Thirteen of them are stuck together, and each of those builds a key of its own.
- **In a stall, every thread that is not waiting is inside `vm_copy`.** The `realloc` of macOS calls
  it to move a large block, as a vector of the circuit's builder grows. A healthy run sampled at 30
  seconds has almost none of its time there. The lazily set lock's initializer does not run parallel
  code, so the earlier entry's explanation was wrong. What holds the threads there, and what
  releases them, is not known. It is filed as zakura-core/common#1137.
- **A reading of 0% CPU from `ps` on macOS proves nothing** where `ps` lacks the entitlement that it
  asks for. It reports 0.0 for a process that is busy on every core.

### Next

1. What triggers the stall: which of the thirteen tests, and how many keys built at once. The
   payment's tests alone did not stall in six runs. Then the builder's vectors sized ahead, as a
   mitigation to try.
2. The model's new applications, and a count of Bonsai Lite's verifier from its specification.
3. A comment on the BLAKE3 tracker with the figure for vector code on AArch64.
4. Why the derivation from a spending key adds more words at 15 notes than at 9.
5. A count of one BLAKE2b compression in this circuit, for what sharing compressions between the
   two authorizations would save.

## 2026-12-27, later: the Zakura tables on the measurements page, and a Bonsai Lite verifier in the model

### Decided (the user)

- **The tree's address stays in the personalization.** The prototype's salt is its own choice.
- **The prototype's payment statement is the IronwoodJoinSplit with Bonsai Lite auth here**, and
  `ijs_with_bonsai_lite` in identifiers. The prototype's own names are cited as they are. (Its
  identifier was later renamed to `ijs_bonsai_lite_only`, when that name came to mean a statement
  that allows either authorization.)
- **A link to Hinoki is to its directory at a pinned commit**, and not to the repository alone.

### What was done

- **The measurements page has a section on the Zakura repository.** Every figure in it is the
  model's. The model reads the four tables and checks them against one another.
- **The statement's identifiers are renamed** in the scripts, the tables, and the model.
- **A Bonsai Lite verifier is an application of the model**, counted from the released
  specification, with its account on the Bonsai page.
- **This branch's pull request is open as a draft**, zcash/pqzcash#101, stacked on #98.
- **The stall's issue has a reproduction that takes 15 seconds when healthy**, and a sample of
  healthy runs to set a stalled one against.
- **A comment on BLAKE3-team/BLAKE3#386** has the figure for vector code on AArch64.

### What was learnt

- **Bonsai Lite's verifier is 327 compressions of BLAKE2s and 48 of BLAKE2b.** Every short hash is
  one block, since a node is 18 bytes. It is 7.10 million digits in Kishu, where Bonsai is 16.5
  million, and Kishu proves it alone in 0.555 s with a proof of 75 kbytes.
- **The prototype's own signature check is about 4.0 million bits**, where the model's uniform count
  for BitZ is 6.68 million.
- **A healthy run of the prototype's tests has almost none of its time in `vm_copy`**: under 5
  thread-samples of about 70,000, at 30 seconds. A stalled run has every working thread there.
- **The 28 tests that reproduce the stall do so together and not in parts.** The whole group stalled
  in two of five runs on 16 threads, and in none of three on 4. Its three parts alone did not stall
  in six runs each, though one run of the join-split's proof tests took three times the usual.
- **The circuit compiler's hash tables are not seeded**, so they do not vary from run to run. That
  rules out one way in which a random value could make one build pathological.

### Next

1. The IronwoodJoinSplit at 5×5 as an application: the record with each note's parts taken five
   times.
2. The IronwoodJoinSplit with Bonsai Lite auth at both sizes. Its record is the join-split's, less
   the derivation from the spending key, plus two range checks, the hash of the public key, the
   derivation of `rivk_ext`, and one verifier.
3. A statement that allows either authorization, as an estimate.
4. The pull request's description, which says that the model does not have these applications.
5. The stall: the group at 1, 2, and 8 test threads, a sample of a healthy run in its first 15
   seconds, and whether a stalled run's builders grow larger vectors.

## 2026-12-27, later still: one statement for either authorization, and the IronwoodJoinSplit at more sizes

### Decided (the user)

- **The IronwoodJoinSplit with Bonsai Lite auth allows both kinds of authorization in one
  statement.** That improves privacy, and it costs very little. The prototype's statement differs:
  it has Bonsai Lite auth alone.
- **The prototype's statement is `ijs_bonsai_lite_only` in identifiers**, and "the statement with
  Bonsai Lite auth alone" in prose. A statement that allows both authorizations is not described
  with "alone".
- **The model has the IronwoodJoinSplit at 2×2, 5×5, and 7×7, each with and without Bonsai Lite
  auth.** The statement with Bonsai Lite auth alone is not among its applications.
- **The sharing of compressions between the two authorizations is priced**, in each arithmetization
  by its own rules.
- **The multiplication that gives `ak` from `ask` stays** in the statement that allows either.
- **An application's name has one form**: an IronwoodJoinSplit, with Bonsai Lite auth or not, then
  its Ironwood notes in under one key, and its notes out.

### What was done

- **The prototype's statement is renamed** in the scripts, the tables, the model, and the pages.
  Both tables regenerate unchanged under the new name.
- **Five applications are in the model**, on the frontier page, and in a section of the Bonsai page.
- **The statement with either authorization is priced by a design that has not been built.** Each of
  the spending key's three hashes shares its BLAKE2b compression with a hash that only the signature
  needs. `H^ask` shares with the hash of the public key to `qk`. `H^nk` shares with the block of the
  padded seed that starts Bonsai Lite's wide hash. `H^rivk_legacy` shares with the hash of `ak` and
  `nk` under `qk`. The choice's bit selects their messages. With the spending key the signature
  cannot verify, so the verifier's checks are gated by the choice. The pairing and the gating are
  this study's, to be confirmed.

### What was learnt

- **Bonsai Lite auth adds 7.07 million digits in Kishu at every size**, to 2.25 million at 2×2, 5.25
  million at 5×5, and 7.25 million at 7×7. One signature authorizes every input.
- **Kishu proves each statement in one proof**, at the 147-bit floor with zero knowledge. The plain
  statement takes 0.320 s, 0.481 s, and 0.580 s at the three sizes. With Bonsai Lite auth it takes
  0.656 s, 0.797 s, and 0.890 s. Every proof is 74 to 76 kbytes.
- **The sharing saves three BLAKE2b compressions and a reduction**: 116,251 digits in Kishu, and
  109,531 AND gates in BitZ or Flock. The statement then has 51 compressions of BLAKE2b in its keys
  and its verifier.
- **The selection is small in every arithmetization.** It is 1,586 AND gates where bit logic is AND
  gates, one for each selected or gated bit. In Kishu it is 400 product terms and 13 digits. A
  message word is an addend of one addition in each round, so a selected word is a term in each and
  not a digit.
- **A selection between two constants costs nothing.** A shared compression's initial state, its
  counter, and its last-block flag are constants of each use, so each is linear in the choice's bit.
- **BitZ has a cliff between these statements.** It proves up to 14.2 million bits in one proof, in
  0.108 s with a proof of 342 kbytes. The plain 7×7 and the two larger statements with Bonsai Lite
  auth are 19.6 to 26.3 million bits, and take two steps: 1.25 s and 572 kbytes.
- **Tanuki's estimate** is 567 ms for the plain 5×5 and 683 ms for the plain 7×7. With Bonsai Lite
  auth it is 643 ms at 2×2 and 816 ms at 5×5. The 7×7 with Bonsai Lite auth pads past the lengths
  that the estimate prices.

### Next

1. The pull request's description, which says that the model does not have these applications.
2. The design that prices the statement with either authorization, to be confirmed: which hashes
   pair, and which of the verifier's checks are gated.
3. The IronwoodJoinSplit's statement page has the spending key alone. A statement that allows either
   authorization is not specified there.
4. Tanuki's price for the 7×7 with Bonsai Lite auth.
5. The stall: the group at 1, 2, and 8 test threads, a sample of a healthy run in its first 15
   seconds, and whether a stalled run's builders grow larger vectors.

## 2026-12-27, last: the Bonsai Lite option on the statement's page, the stall retested, and a review

### Decided (the user)

- **ZIP 2005 is to be updated for the Bonsai Lite option.** The update has not been started.
- **The stall is to be retested on a newer macOS.** Upstream did not see it there.

### What was done

- **The IronwoodJoinSplit's page has a section, "The Bonsai Lite option".** It says that the
  signature's route follows ZIP 2005's `use_qsk` branch, with a Bonsai Lite public key where that
  branch has `qsk`, and with the signature in place of `SoK^qsk`. It says that the option is priced
  and is not specified. That framing is this study's, to be confirmed.
- **The pull request's description and title cover the five applications and that section.**
- **The stall of zakura-core/common#1137 was retested**, after upstream closed the issue as fixed by
  zakura-core/common#1149 and zakura-core/common#1150. The runs were at the merge of the second, and
  at the revision just before the first as a control. A comment on the issue has the result.
- **zcash/pqzcash#135 was reviewed**, and the review is posted there. The pull request adds an
  executable BLAKE2s and BLAKE2Xs in Lean, a specification of five oracles for Hinoki's BLAKE2s
  suite, and a check of a key digest. Tal Derei is taking it over.

### What was learnt

- **The stall is still there on macOS 15.3.1 after both fixes.** The test was the 30 tests of
  `recovery::ironwood_join_split::proof` at 16 test threads, which take 5.6 to 6.6 s in a healthy
  run. Before the fixes, 3 runs of 31 stalled, for 19 s, 72 s, and 180 s. At the merge of the second
  fix, 2 runs of 40 stalled, for 26 s and 86 s. With so few stalls, the runs cannot tell the two
  rates apart. Five runs of the whole `recovery` group at that merge were healthy, at 59 to 63 s.
- **A stalled run is in the same place in the allocator, at other call sites.** In the one that was
  sampled, every working thread was in `realloc`, under `szone_realloc`, `vm_copy`, and
  `mach_msg2_trap`. Seven threads came from `pasta_curves::glv::batch_mul_same_scalar_in_place`, and
  two from Hinoki's `circuit::relation::Compiler` and `circuit::layout::Layout::compile`. Those are
  not the vectors that the second fix sizes ahead. So sizing vectors ahead at one site seems to move
  the stall to another.
- **Upstream's runs on macOS 26.7.3 did not stall.**
- **A run that spans a sleep of the machine reads as a stall.** The control's runs after the machine
  first slept were discarded. An unattended batch is launched so that the machine cannot sleep
  (`caffeinate -i -s` on a MacBook), and the power log is read before any time is.
- **How the prototype makes `qk` for a Bonsai Lite key.** It is the first 32 bytes of BLAKE2b-512
  over the public key, with the personalization `Zcash_Bonsai_qk_` and no key. The public key is 36
  bytes, an 18-byte seed and an 18-byte root, so the hash is one compression. The prototype marks
  that personalization, and its signing context, as not assigned yet. From `qk` on it follows
  ZIP 2005: `rivk_ext` is `PRF^expand` under `qk`, over the domain byte `0x0D`, `ak`, and `nk`. ZIP
  2005 itself has `qk` as a hash of `qsk`, by BLAKE3's key derivation, and it does not have a Bonsai
  Lite key.
- **From the review of zcash/pqzcash#135:**
  - Its BLAKE2s agrees with an independent implementation on 1,320 inputs of 0 to 329 bytes, and on
    18 streams. Every digest in the change recomputes.
  - Its injectivity theorem is over a description of a call, and not over BLAKE2s's inputs. A
    Merkle hash that is given the transcript's personalization leaves the whole build passing.
  - Its checks are over inlined copies of the label bytes and the personalizations, and not over the
    definitions that it exports. The kernel can check those definitions directly, on upstream's
    pinned vectors.
  - In upstream's transcript, a state's digest is never a challenge. The transcript expands the
    digest with BLAKE2Xs, takes that many bytes of the stream, and absorbs them back. A fifth
    personalization, `HinokiKC`, hashes chunked sections of key digests.

### Next

1. ZIP 2005's update for the Bonsai Lite option. As this study sees it, the update has four points
   to settle:
   - the hash to `qk`, and its personalization;
   - which key and which profile;
   - whether the hash's input binds the profile; and
   - how the route is kept apart from that of `qsk`.
2. Then the option's conditions, written out on the IronwoodJoinSplit's page.
3. The design that prices the statement with either authorization, and the framing of the
   signature's route, to be confirmed.
4. Tanuki's price for the 7×7 with Bonsai Lite auth.
5. The stall on a newer macOS, with the same two batches.
6. A review of Tal Derei's formalization of Hinoki.

## 2026-12-28: `derivation` in place of `use_qsk`

### Decided (the user)

- **An auxiliary input, `derivation`, chooses how an IronwoodJoinSplit's spend is authorized**, as
  the SaplingRecovery statement's input of that name chooses a key derivation. It replaces ZIP
  2005's `use_qsk`.
- **Its options are `SK` and `BONSAI_LITE`.** `QSK` is a reserved option, and it is not planned to
  be implemented initially.
- **ZIP 2005 is to be updated to match the model.**
- **The personalization of the hash to `qk` is to be `ZcashBonsaiLt_qk`.** The prototype's is
  `Zcash_Bonsai_qk_`, which is acceptable, but the scheme is Bonsai Lite and not Bonsai.
- **The signing context is to be `Zcash ZIP XXXX Bonsai Lite auth`**, with the number of whichever
  ZIP defines it. The prototype's is `Zcash Ironwood HW spend`. That names hardware, and such a
  signature could be of use outside hardware wallets. A context that named the IronwoodJoinSplit
  would be too specific as well. The design could change so that it is not a join-split, or is used
  for a different pool, and it would keep the same authorization.
- **`H^rivk_ext` pins the derivation: each derivation has its own first byte of `PRF^expand`.** ZIP
  2005's `H^rivk_ext` under `qk` is `ToScalar^Orchard` of `PRF^expand` under `qk`, over the byte
  `0x0D`, `ak`, and `nk`. That byte is to mean that `derivation` is `QSK`. The byte for
  `BONSAI_LITE` is `0x0E`. It had been used tentatively for `H^ρ`, in a design that was then
  rejected, so it is free.
- **Why (the user's reasoning).** With the derivation pinned, a full viewing key can be authorized
  only by the derivation that was intended for it. That can be analysed with a clean binding or
  collapsing assumption on a single hash: `PRF^expand`, instantiated as BLAKE2b-512 and reduced
  modulo $r_{\mathbb{P}}$. If `qk` can instead be derived in several ways under one `H^rivk_ext`,
  the statement has to allow each of them for any full viewing key. The analysis then needs an
  assumption across hashes, here between BLAKE3's key derivation and another instance of
  BLAKE2b-512. An attack does not look likely, but that assumption is very ad hoc. That the
  prototype's hash to `qk` differs from ZIP 2005's does not remove the need for it.
- **The route by `sk` is covered by the same hash.** `H^rivk_legacy(sk)` is `ToScalar^Orchard` of
  `PRF^expand` under `sk`, over the byte `0x08`. So every route gives `rivk_ext` as
  `ToScalar^Orchard` of `PRF^expand` under a key, over a first byte and the rest. A collision
  between two routes is a collision of that function on two inputs that differ, since their first
  bytes do.
- **A Bonsai Lite signature is over `SigHash` and a range of input indices.** The range is
  half-open, $i \leq \mathsf{index} < j$, over the transaction's Ironwood input indices, and each
  end is a uint16. A proof has its starting index as a public input and the signature's range as an
  auxiliary input, and it checks that the signature covers all of its inputs. So a signature
  authorizes every input of its join-split, and it can be shared across proofs.
- **Why indices are enough.** `SigHash` commits to all of the effecting data, with the nullifiers
  in their positions. So signing over indices is equivalent to signing over the nullifiers at those
  positions.
- **The range is defined for the Ironwood inputs alone.** Bonsai Lite auth is only for new keys, so
  how a range is encoded for another pool is left for later.

### What was done

- **The IronwoodJoinSplit's page, the Bonsai page, and the model's comments name `derivation`.**
  The statement that the page specifies is the case `SK`. Its section on the Bonsai Lite option
  describes the case `BONSAI_LITE` by the design that the model prices, and not as a branch of
  `use_qsk`.
- **The model prices `derivation` as one bit, and the signed range as four uint16s of witness.**
  They are the range's two ends, and the two differences that the comparisons range-check. Where
  bit logic is AND gates, the two additions that compare are charged as well. The model asserts
  that the first stage of the signature's digest is still one compression.

### What was learnt

- **A proof cannot be moved between positions** (str4d's observation, by way of the user). A
  nullifier is a public input and is unique.
- **A Bonsai Lite signature is not over the nullifiers, so it is what could be transplanted** (the
  user). The Sapling and Orchard protocols had a theoretical issue of this kind. A spend
  authorization signature could be moved from one input to another with the same `ak`, which the
  holder had not intended to sign for. It needed the same `α`, and so the same `rk`. The
  prototype's signature is on `SigHash` alone, and it is meant to authorize every input of its
  join-split, or of its group of recovered inputs. `SigHash` commits to every nullifier of the
  transaction, so such a signature cannot serve another transaction. Within its transaction,
  whoever holds it could use it in another statement that spends under a key bound to its public
  key. This is potentially relevant for cases where multiple parties are jointly constructing a
  transaction, including the case of a hardware signer and a host wallet. The signed range closes
  that potential attack.
- **The first stage of the signature's digest has 40 bytes for the context and whatever else is
  signed.** It is one BLAKE2b compression over the randomizer, the public key, two bytes that frame
  the context, the context, and `SigHash`, which is 88 bytes without the context. A starting
  nullifier would take 32 of the 40, and leave 8 for the context. The range's two uint16s take 4,
  so the 31-byte context fits.

### What is open

- **The encoding of `derivation`'s values.** The SaplingRecovery statement encodes its two values as
  0 and 1. With `QSK` reserved, this input has a third.
- **What the model does not fix about the Bonsai Lite route**, which ZIP 2005's update has to
  settle: which key and which profile, and whether the hash's input binds the profile.

### Next

The list of the entry above, with one change. Its first item is ZIP 2005's update to match the
model: `derivation` in place of `use_qsk`, and the route for `BONSAI_LITE`. The framing in its third
item is settled by this entry, and the pricing design is still to be confirmed.

## 2026-12-29: SaplingRecovery over Jubjub's base field, the layout's step, and what an estimate of Hinoki has to show

### Decided (the user)

- **SaplingRecovery could be proved over Jubjub's base field.** It is a proof of its own, so Hinoki
  could be instantiated over that field for it, and Jubjub's arithmetic would be native. This is an
  idea to price, and nothing is decided. The model is to have the code that counts it, and a second
  SaplingRecovery application that assumes native constraints over Jubjub "when the proof system can
  be run that way".
- **Hinoki is to have estimates for circuits that are not built, beside its measurements.** "The
  fact that the model of Hinoki only includes measurements and not estimates for other circuits is a
  hindrance, given that only a small number of circuits are implemented." Mixing the two raises a
  question of comparability, which is met if the frontier page's popup says which a configuration
  is.
- **A measured circuit that is a variant of its specified statement is checked against an
  estimate.** The page shows the estimated performance of the statement as specified. The estimator
  is also run on the circuit that was measured, and the two have to match within a tolerance, or the
  gap is documented.
- **The Montgomery form would gain little for Jubjub's scalar multiplications**: "it doesn't change
  the rank, with or without the change to use the native Jubjub base field". Its exceptional cases
  would also have to be proved not to occur.
- **A circuit enforces the type that its statement specifies for each input**, primary or auxiliary,
  and canonicity wherever a representation as bits or bytes is used. Below the statement's level of
  abstraction, an implementation is free in how it represents its witness.
- **The study's pin of the Zakura repository is to move to the prototype's head**: "ten patches are
  not hard to rebase. We need to update and remeasure anyway".

### What was done

- **zcash/pqzcash#139 is filed**, on the step in the prover's time at a layout's boundary. It gives
  three routes round the step: floating the rate at a crossing; a grid with as many columns as are
  occupied, which the prototype partly has; and several codewords of different lengths. It notes
  that a binary field does not allow a domain of three times a power of two.
- **The fv-preflight skill has a subsection on the inputs of a circuit**, on a branch of its own,
  with three places generalized from Clean. It has no pull request yet.
- **A suggestion is posted on zcash/pqzcash#136**, which adds the classical random-oracle caveats to
  the query-bounded bounds. The user reviewed that pull request and found no problem.
- **zcash/pqzcash#82 is retitled** by the user, as "Optimize Jubjub's scalar multiplications in
  SaplingRecovery". Its body is still the original.

### What was learnt

- **How the prototype holds Jubjub's field over Pallas.** An element is four limbs of 68 bits. A
  congruence is checked modulo $p$ natively and modulo $2^{272}$ on the limbs, with a quotient of
  259 bits and two carries of 73 bits.
- **What a native instantiation leaves open.** Whether the prototype has anything specific to Pallas
  is not checked. A second instantiation is also one more to verify and to formalize.
- **Only Hinoki's price changes with a native field.** Kishu, Tanuki, and BitZ price a Jubjub
  multiplication as a Pallas one already, since both are emulated there.
- **The prover's step at a layout's boundary is 37% for the 2×2 join-split**, measured at the
  earlier pin. zakura-core/common#1082 made a proof's size and its queries follow the occupied
  length, and left the layout a power of two, so the step stays. The model's estimator of Hinoki
  predicts 9.3% for the same step, since only its commitment term follows the padded length.

**A count of the variants of Jubjub's arithmetic in SaplingRecovery**, by the structure of the
prototype's gadgets. It is a scratch count that is not in the model, and only the statement's total
is measured. The statement is 51,931 words at the earlier pin, of which Jubjub's arithmetic is about
36,000.

| Variant | Jubjub's words | The statement's words | Against the prototype's | Layout |
|---|---:|---:|---|---|
| Over Pallas, an addition in four congruences | 33,199 | 49,131 | 5% fewer | $2^{16}$ |
| Over Pallas, two additions a bit with the gate as it is | 44,613 | 60,545 | 17% more | $2^{16}$ |
| Over Pallas, Montgomery operations in the windows | 32,424 | 48,356 | 7% fewer | $2^{16}$ |
| Over Pallas, Montgomery operations in the windows and the fixed sums | 28,442 | 44,374 | 15% fewer | $2^{16}$ |
| Native, Edwards operations in windows | 9,188 | 25,120 | 52% fewer | $2^{15}$ |
| Native, two additions a bit with three cells | 9,069 | 25,000 | 52% fewer | $2^{15}$ |
| Native, two additions a bit with two cells | 7,100 | 23,032 | 56% fewer | $2^{15}$ |

An addition in four congruences takes $d\,u\,v$ as an operand's third coordinate. The Montgomery
variants are not charged for their exceptional cases. The native variants are not priced in time or
in proof size.

### What is open

- **Which families can run SaplingRecovery over Jubjub's base field**, and the tolerance for an
  estimate against a measurement. Both are the user's to say.
- **The rewrite of zcash/pqzcash#82** from the model's figures.
- **A reply on zcash/pqzcash#135**, which was read again at its new head.

### Next

The patches' rebase on the prototype's head. Then the model: an estimator of Hinoki for the
statements that are not built, its check against the ones that are measured, and SaplingRecovery
over Jubjub's base field as a second application.

## 2026-12-30: the patches rebased on the prototype's head, and designs under discussion for the IronwoodJoinSplit

### Decided (the user)

- **A transaction's IronwoodJoinSplit proofs chain value commitments**, which hides each proof's
  balance without a homomorphic commitment. Each proof has an input and an output commitment. The
  output of each but the last is the input of the next. The first input commits to 0 and the last
  output commits to the pool balance, both with fixed randomness. The running value has the type
  $\{-\mathsf{MAX\_MONEY}\,..\,\mathsf{MAX\_MONEY}\}$. Each proof checks that its output is its
  input plus its own balance over the integers, so the number of proofs needs no limit. A statement
  is written with such types, and is not fully specified until their encodings as inputs are given.
- **The order of work**: finish the pull request that moves the Zakura measurements, "and then make
  another one that adds the value commitments to the current IronwoodJoinSplit (they are needed
  anyway), and adds another page exploring variations".

### Under discussion, and not decided

- **Whether the 2×2 size is needed at all.** "Hinoki proving is really very efficient, and we may
  not need the 2×2 case at all. That would simplify things."
- **A separate spending key for each input**, where no Bonsai Lite signature is used. The
  $\mathsf{PRF^{expand}}$ calls of the further keys could be multiplexed into the compressions of
  the Bonsai Lite verifier, which are idle then. A key has four such calls, a multiplication
  $[\mathsf{ask}]\,\mathcal{G}$, and its $\mathsf{Commit^{ivk}}$.
- **Spend authorization by $t$ of $n$ keys**, which zcash/pqzcash#69 asks for: any two of three
  keys, one never sufficing, indistinguishable on chain from a single signer, and with the pair that
  signed hidden. The user's idea is to combine several proofs: what has been authorized so far is
  remembered in the commitments that are passed between a transaction's proofs. To keep it simple,
  $n$ has a cap, and the set of signers is a bit vector of that length. The key hashes are in a
  Merkle tree. A proof shows that the key that it verifies a signature for is at position $i$ of the
  tree, and it sets bit $i$. The coordinator may be a party, by its spending key and without a
  Bonsai Lite signature. Then 2 of $n$ with the coordinator as a party is one ordinary proof.
- **What that leaves open:**
  - The policy's encoding. A tree of 16 leaves has 4 levels of hashing.
  - The state has to hold $t$ as well as the root. Otherwise a proof that spends nothing could close
    a run under a smaller threshold.
  - A key that is listed twice counts twice, which only the members can check when the policy is
    made.
  - Runs of two policies in one transaction.
  - Whether a signed commitment to $\mathsf{SigHash}$ is wanted.

### What was done

- **The patches are rebased on zakura-core/common at 46bd38c7a3b3**, as nine commits. The patch that
  counted a payment with both derivations is dropped, since the repository's payment statement now
  allows either authorization itself.
- **Each of the nine commits type-checks by itself**, with the repository's own hash and under the
  flag for BLAKE3. At the tip the tests pass in both configurations.
- **The comparison of the two hashes stays fair.** On AArch64 every vector path of the prover goes
  through one alias, which the flag points at the BLAKE3 code. What is only BLAKE2s is outside a
  proof's time: the lists of blocks that are built ahead, a seed of the low-memory prover, and the
  paths for x86.

### What was learnt

- **What changed in the prototype between the pins.** Its modules are renamed. A node of the tree is
  split into a prepared node and its compression. The mask has 3,072 pad words. The payment
  statement allows either authorization, chosen by a private bit, and computes both derivations. It
  verifies Bonsai Lite as that scheme's own first release has it.
- **The statements' sizes at the head**, with BLAKE2s and 32 levels. The IronwoodJoinSplit is 30,916
  words at 2 notes and 43,737 at 3, so a note is 12,821 words and the rest is 5,274. With either
  authorization it is 61,776, 74,597, and 100,352 words at 2, 3, and 5 notes, so the rest is 36,134.
  The 2×2 with either authorization has 688 words to spare in $2^{16}$, and the 5×5 has 27,648 to
  spare in $2^{17}$.
- **A tree of 30 levels brings the 2×2 back under $2^{15}$ words only with 2,342 pad words or
  fewer.** The statement is 30,426 words at 30 levels, as at the earlier pin.
- **A limit on the number of proofs is not needed for the chained values.** With at most 4,096
  proofs a running sum would fit 64 signed bits, and the check in each proof makes the limit
  unnecessary.
- **What the further keys' hashes could share.** The Bonsai Lite verifier has 48 compressions of
  BLAKE2b. One hash of the external $\mathsf{rivk}$ cannot be shared with them, since the route by
  signature needs it.

### What is open

- **Whether the prototype's pad words come down again**, which decides whether 30 levels save the
  2×2 a layout.

### Next

The measurements at the head, in this repository: the patches, the scripts, the tables, the model's
section, and the pages. Then the benchmarks.

## 2026-12-31: the Zakura measurements at the prototype's head, Bonsai Lite's first release, and a page for it

### Decided (the user)

- **The study's pin of the Zakura repository moves to the prototype's head**, zakura-core/common at
  46bd38c7a3b3, and the measurements are taken again there.
- **The model prices Bonsai Lite as its own first release has it.** That is the profile that the
  prototype verifies.
- **Bonsai Lite has a page in the interim protocol's section**, since that protocol is what uses it,
  with the context that it needs from the Bonsai page.
- **Hinoki is the most important system to give costings for**, and on such a page its performance
  figures come first.
- **A sentence repeats the unit after each of its figures**, and does not leave it implicit after
  the first.
- **The statement for Bonsai Lite verification will need to be spelled out.** The pages give it by
  reference to the scheme.
- **For the pull request that follows this branch**, beside the chained value commitments of the
  entry above, and not on a page yet:
  - The Bonsai Lite form of $\mathsf{H^{rivk\_ext}}$ hashes $[\mathtt{0x0E}]$, $\mathsf{ak}$,
    $\mathsf{nk}$, and then three bytes $[t, n, \mathsf{sk\_can\_approve}]$, under $\mathsf{qk}$. So
    a full viewing key is
    $(\mathsf{qk}, \mathsf{ak}, \mathsf{nk}, t, n, \mathsf{sk\_can\_approve})$, and the hash need
    not change if more parties are supported later. $\mathsf{qk}$ stays a hash of the Bonsai Lite
    public key, since $\mathsf{PRF^{expand}}$ takes a key of 256 bits and that public key is 36
    bytes.
  - The baseline statement supports $(t, n, \mathsf{sk\_can\_approve})$ of $(1, 1, 0)$, $(1, 2, 1)$,
    and $(2, 2, 1)$. One approval is a Bonsai Lite signature that covers every input. The other is
    knowledge of the spending key that $\mathsf{ak}$ and $\mathsf{nk}$ derive from, and it counts
    only if the flag is set. The statement requires at least $t$.
  - With a second spend authority, $\mathsf{qk}$ is not derivable from the wallet's seed, and so
    neither is $\mathsf{ivk}$. The documentation of that option is to recommend backing up
    $(\mathsf{qk}, t, n, \mathsf{sk\_can\_approve})$ beside the seed.
  - The variant to price on the Bonsai Lite page authorizes in one of three ways:
    - a Bonsai Lite signature alone, for all of the inputs;
    - the signature with the spending key, for all of the inputs, where the hashes that derive from
      that key cannot share compressions with the verifier's; or
    - a separate spending key for each input, where all the keys but one share their hashes with the
      verifier's compressions, which are idle.

    Each key may be used at its external or its internal address, chosen by a bit for each input.

### What was done

- **The ten patches are rebased on the prototype's head.** The patch that counted a payment with
  both derivations is dropped, since the repository's payment statement now allows either
  authorization itself. A new tenth patch takes a least layout for an opening from the environment,
  under the flag for other sizes.
- **Every table of the Zakura section is regenerated**, and a table of statements at larger layouts
  than their own is added. The statements are two: the IronwoodJoinSplit, and the one with Bonsai
  Lite auth, which is the repository's payment statement.
- **The model has guards for the section's claims that no figure carried**: what the opening's
  policy refused, how the profiles differ, and the revision and counts that the regeneration chapter
  cites. That chapter describes the markers, so it cannot carry any, and its wording is matched.
- **Bonsai Lite's parameters are those of `zpq-blake2-144` 0.1.0-alpha.1**: 17 FORS trees of height
  10, layers of heights 12 and 9, five bits of the message digest that have to be zero, and
  signatures of 8,954 bytes. The model computes the signature's size from them. A verification is
  317 compressions of BLAKE2s, where the earlier form had 327, and still 48 of BLAKE2b.
- **The page on Bonsai Lite** has the scheme, with what a reader needs of Bonsai, the signature, and
  the verifier's hash calls as a table from the model. Then it has the IronwoodJoinSplit with Bonsai
  Lite auth, with Hinoki's measured figures at its head, and the verifier alone in the other
  families.

### What was learnt

- **The prover is between 10% and 14% faster at the head for the same statements.** With BLAKE2s and
  32 levels the 2×2 IronwoodJoinSplit takes 302 ms and the 5×5 takes 606 ms.
- **A tree of 30 levels no longer saves the 2×2 a layout.** The mask has 3,072 pad words where it
  had 2,048, so the statement is 730 words over $2^{15}$ at 30 levels.
- **Bonsai Lite auth adds between 88 ms and 97 ms** to an IronwoodJoinSplit at 2, 5, and 7 notes,
  and 30,860 words at 2 notes. Seven notes is the largest size with it that fits $2^{17}$ words.
- **What a layout costs follows the opening's second fold, and is for each word of the layout.** A
  statement of 2 notes was proved at its own layout and at larger ones. The step to the next layout
  is about 2.8 µs a word with a second fold of 8, and 2.5 µs with a second fold of 16, whichever
  statement it is. The step after it is twice as large.
- **The opening's policy accepts the whole domain of every layout up to $2^{18}$ words** under each
  profile that was tried. What it refused was only a statement over the largest layout.
- **The prototype's test wallet signs a range of five inputs.** A timing test of a larger statement
  has to sign its own range, or its proof does not verify.
- **The rounds of one set of benchmarks are run without a pause between them.** A round that began
  as the machine woke from sleep ran up to 6% fast, and was left out.
- **Upstream now calls the earlier form of Bonsai Lite its benchmark prototype.** Keys and
  signatures of that form do not verify under the release.
- **A statement's words and its layout predict a join-split's time, and not a recovery
  statement's.** The fit is 24 ms, 3.5 µs for each occupied word, and 2.6 µs or 2.5 µs for each word
  of the layout, by the second fold. It returns each of the eighteen measured times of the two
  join-split statements within 4%. It is 10% under for OrchardRecovery and 21% under for
  SaplingRecovery, which were counted at the head at 34,525 and 51,932 words. The prototype prints a
  statement's arithmetic columns, of 512 words each: 9 and 14 for each note in a join-split, 64 in
  OrchardRecovery, and 98 in SaplingRecovery. So the words that hold arithmetic over Pallas are 61%
  of the 2×2 join-split's, and 95% and 97% of the two recovery statements'. Pricing those words and
  the binary relation's words apart does not close the gap: fitted on the join-splits, it is 14% and
  26% under.
- **A proof's time at the head follows the binary relation's bits, the products over Pallas, and the
  layout.** An eleventh patch for the prototype prints a statement's relation by kind, and the eight
  measured statements were counted with it, with BLAKE2s and 32 levels. The fit is 33 ms, 28 ns for
  each bit of the binary relation, 1.6 µs for each product over Pallas, and 2.6 µs or 2.5 µs for
  each word of the layout, by the second fold. It returns all twenty measured times within 4.2%. The
  two recovery statements are 4% under. A term for the witness's other bits does not help: with the
  products in, its rate comes out negative. So the recovery statements take longer for their words
  because they have more products over Pallas for each word, SaplingRecovery most. The fit is in the
  model, with a guard that it returns each measured time within 5%, and the counts are a tracked
  table. The measurements page has both, with the fit's prices for the join-splits of 3, 4, and 6
  notes.

  | Statement | Words | Bits | Bits of the binary relation | Products over Pallas |
  |---|---:|---:|---:|---:|
  | IronwoodJoinSplit, 2×2 | 30,916 | 3,792,238 | 1,578,798 | 37,522 |
  | IronwoodJoinSplit, 5×5 | 69,332 | 8,686,201 | 3,720,249 | 84,889 |
  | IronwoodJoinSplit, 7×7 | 94,880 | 11,948,843 | 5,147,883 | 116,467 |
  | With Bonsai Lite auth, 2×2 | 61,776 | 7,730,356 | 5,517,997 | 37,534 |
  | With Bonsai Lite auth, 5×5 | 100,352 | 12,649,949 | 7,659,988 | 84,901 |
  | With Bonsai Lite auth, 7×7 | 125,697 | 15,886,961 | 9,087,082 | 116,479 |
  | OrchardRecovery | 34,525 | 4,243,856 | 2,144,430 | 46,028 |
  | SaplingRecovery | 51,932 | 6,488,678 | 1,803,018 | 130,478 |

- **The census is carried to the head.** The earlier patches did not apply, since the compiler has
  changed. It numbers a gate's cells after copies are resolved, and it writes the gates of a
  repeated shape later on other workers. Two things made the port short. The layout keeps a number
  with each gate that nothing reads, and static synthesis already visits each advice cell with its
  region's name. Under the flag that number is the gate's owner, which is the cell of its first
  advice query on its row. The compiler adds up what each gate writes, by its owner. The rows of a
  statement sum to its relation's counts.
- **A fixed-base multiplication still pays for itself.** By the census of the 2×2 IronwoodJoinSplit
  it is about 1,755 products and 65,000 witness bits, in 64 windows of four bits. A variable-base
  multiplication is about 6,007 products and 226,000 bits. The model's inventory of a join-split has
  the census's regions exactly, at 2, 5, and 7 notes.
- **SaplingRecovery's products are its arithmetic over Jubjub's field.** Nearly all of its 130,478
  are in 6,238 congruences on limbs and 582 selections of a point.
- **What a hash call adds to the binary relation depends on the call.** A thirteenth patch counts
  the binary relation's bits by hash call and by compression, and its counts are a tracked table. In
  the 2×2 IronwoodJoinSplit a compression of BLAKE2b is about 33,000 bits, in the hashes of the keys
  and the notes. A level of a path, which is one compression of BLAKE2s, is about 15,700 bits. Those
  calls are 99% of that statement's binary relation. Bonsai Lite auth adds 317 compressions of
  BLAKE2s, which is the model's count for the scheme, at about 8,000 bits each. It adds 50 of
  BLAKE2b, at about 21,600 bits each. So a compression is not one figure, and an estimate of a
  statement that is not built has to say which kind of call each of its hashes is.
- **The model's estimates of Hinoki on circuits of hashes are of an earlier revision's rates, and
  are far above the head's.** They give a Bonsai Lite verifier alone 0.94 s, where Bonsai Lite auth
  adds under 0.1 s to a measured statement.

### What is open

- **An estimator of Hinoki at the prototype's head.** The entries of 2026-12-08 and 2026-12-09 have
  the method, which is to be carried to the head. It is a census of the relation by region, and
  rates for a witness bit, a product over Pallas, and the binary relation. The rates are checked on
  the circuits that are measured. The head's measurements add a term for each word of the layout.
  The fit above is in the model, and so is the census by region, which a twelfth patch prints.
  Pricing a statement that is not built still needs a function from a statement's inventory to its
  counts, with the kind of each of its hash calls.
- **The frontier's configurations of Hinoki** are measured at the earlier revisions.
- **The design that prices the IronwoodJoinSplit with Bonsai Lite auth** allows exactly one
  authorization. Two of its three shared compressions do not hold in the variant above.

### Next

Work out what the Bonsai Lite verifier does for its hashes that the rest of the circuit does not,
and whether it can be applied there (the user). Then the pricing of statements that are not built. A
pull request for the variant of the statement, the chained value commitments, and a page of
variations. ZIP 2005's update follows the statement.

## 2026-12-31, later: Hinoki's measurements page back in the book, and Hinoki on the frontier from Zakura Common

### Decided (the user)

- **Hinoki's measurements page is a chapter of the book again.** It had been taken out as stale, and
  its measurements in Zakura Common are current.
- **The page has the current measurements alone.** Its parts on earlier builds are deleted as stale.
  This supersedes the ruling of 2026-12-10 that an analysis made only at an earlier revision stays,
  in a section of its own. The condensing of the page by zcash/pqzcash#137 is kept: "there was too
  much detail".
- **Old figures of Hinoki are not kept for the sake of another page's references to them.** Tanuki's
  page has lost its passages on them. It says that its figures are stale, for two reasons: they rest
  on an earlier build of Hinoki, and that build hashed with BLAKE3. Tanuki is not going to be
  deployed.
- **The frontier plots Hinoki as it is measured in Zakura Common, with BLAKE2s and 32 levels.** Its
  configurations show whether zero knowledge is required or not. Synthesis is measured apart, and
  the popup gives it.
- **The families that were priced with BLAKE3 as their own hash are to be priced with BLAKE2s.**
  Hinoki is measured with BLAKE2s, so leaving them at BLAKE3 would misleadingly favour them. They
  are BitZ, the binary-field family, and Flock-Akita. Akita's variants, WHIR, and Plonky3 have no
  configuration under BLAKE2s, and are to have one. For now a BLAKE2s compression is estimated at
  10/7 of a BLAKE3 one, natively and in a prime field's gates, which is the ratio of their rounds.
  The estimate is to be documented as one.

### What was done

- **The chapter is restored**, in its old place, in place of the redirect that stood for it. The
  Hinoki chapter's opening, the frontier page, and the protocol's page of reported performance link
  to it.
- **The page is its six sections on Zakura Common.** It links to the Hinoki chapter's other pages
  for the commitment domain, the mask, the compiled relation, and the application circuits. The
  model lost the 48 guards that only the deleted sentences carried.
- **Synthesis is timed apart from proving.** The benchmark script has a fifth set, which runs each
  statement with the prover's own trace on. The trace has a line before a proof's synthesis and one
  after it, and a new table has the time between them, over two rounds of 50 proofs.
- **Hinoki's configurations on the frontier are the eight statements that are timed with BLAKE2s and
  32 levels**, each for its own application: the IronwoodJoinSplit and the one with Bonsai Lite auth
  at 2, 5, and 7 notes, OrchardRecovery, and SaplingRecovery. A time leaves synthesis out, as every
  family's does. The earlier builds' configurations, and their estimates of other circuits, are not
  made any more. So Hinoki has no configuration for an application that it does not build.
- **The IronwoodJoinSplit's page quotes Hinoki from Zakura Common**: 0.304 s without synthesis and
  59.6 kbytes, with a BLAKE2s tree of 32 levels. It had quoted an earlier build with a BLAKE3 tree.

### What was learnt

- **zcash/pqzcash#137 moved nothing out of the measurements page.** It condensed it in place. What
  overlaps with the page is the protocol chapter's figures from Hinoki's own document: a benchmark
  of the payment statement on twelve workers, and a table of sizes.
- **Hinoki's own document is of an earlier revision than the model's.** It has the 2×2 payment
  statement at 60,599 words, where the count at the model's revision is 61,776. Between the two
  revisions that statement came to allow a spending key as well, and to sign a range of inputs.
- **Synthesis is small, but for SaplingRecovery.**

  | Statement | Synthesis | Of its time |
  |---|---:|---:|
  | IronwoodJoinSplit, 2×2 | 4.69 ms | 1.5% |
  | IronwoodJoinSplit, 5×5 | 10.5 ms | 1.7% |
  | IronwoodJoinSplit, 7×7 | 13.9 ms | 2.0% |
  | With Bonsai Lite auth, 2×2 | 4.92 ms | 1.2% |
  | With Bonsai Lite auth, 5×5 | 10.6 ms | 1.5% |
  | With Bonsai Lite auth, 7×7 | 15.5 ms | 2.0% |
  | OrchardRecovery | 3.79 ms | 1.1% |
  | SaplingRecovery | 89.9 ms | 19% |

  Why SaplingRecovery's is so much longer is not traced. Bonsai Lite auth adds almost nothing to
  synthesis, since its hashes are in the binary relation, which is evaluated after synthesis.
- **A traced proof's time, with its synthesis, is within 4% of an untraced one's**, for each of the
  eight statements.
- **By the time that is plotted, Hinoki's 2×2 IronwoodJoinSplit takes 4.2 times the model's estimate
  for BitZ with zero knowledge.** By the earlier build's time it was 3.7 times.
- **Only Kishu and Hinoki can be all BLAKE2s at the 128-bit and 147-bit floors.** Kishu has a
  BLAKE2s policy for its own hashes and the application's. BitZ, the binary-field family, and
  Flock-Akita are priced with BLAKE3 as their own hash under every policy. Akita's variants, WHIR,
  and Plonky3 have BLAKE3 or an arithmetic hash, since the model has no count of a BLAKE2s
  compression in a prime field.

### What is open

- **The model still holds the earlier builds' tables and figures of Hinoki**, with the patches and
  the regeneration chapter's sections for them. Nothing plots them. Tanuki's estimates are computed
  from them, and so is Kishu's rate for a constraint's product term, which is the earlier hybrid
  prover's bit sum-check.
- **The protocol chapter's sizes and its payment benchmark** are of Hinoki's document's revision.
- **Whether BLAKE2s becomes the frontier page's default conventional hash.** It is BLAKE3, with
  BLAKE2s priced beside it.
- **Estimates of Hinoki for statements that are not built**, as in the entry above.

### Next

BLAKE2s for the families that are priced with BLAKE3. Then as in the entry above.

## 2026-12-31, last: BLAKE2s as the frontier page's conventional hash

### Decided (the user)

- **BLAKE2s replaces BLAKE3 as the conventional hash on the frontier page**, in both of its options
  for conventional hashes, and at the 170-bit floor as the alternative to a hash that matches it.
  "Everything that referenced BLAKE3 should be referencing BLAKE2s instead unless there is a very
  good reason." With arithmetic hashes allowed, the Poseidon configurations join the BLAKE2s ones.
- **The text's figures are to be requoted under BLAKE2s too.** Those of every family but Kishu are
  then estimates.
- **A family's BLAKE2s is estimated from its BLAKE3 where it is not counted**, and the code and the
  prose say so. A compression is 10/7 of BLAKE3's in a prime field's gates and natively. Its block
  in a Flock-style witness is $2^{15}$ bits, which may be conservative.
- **BitZ's measured times are charged the difference of the native costs** for each compression of
  its commitment's tree and of its verifier's paths. BitZ is to be measured again with BLAKE2s.
- **Tanuki starts unticked on the frontier page**, since its figures are stale.

### What was done

- **Every family has configurations under BLAKE2s** at the 128-bit and 147-bit floors. Akita's
  variants, WHIR, and Plonky3 take the estimated gates and native cost. BitZ, the binary-field
  family, and Flock-Akita have their own hash as a setting that is in force while a configuration is
  priced, as a digit's price is.
- **The page's options select BLAKE2s**, for the configurations shown and for an application's
  hashes. The 170-bit floor's policy with BLAKE3 is replaced by one with BLAKE2s, and its eight
  figures on the signature page and the security floors page are requoted.
- **The page says how BLAKE2s is estimated**, and that the figures that its text quotes are still of
  configurations with BLAKE3, which the plot does not show.

### What was learnt

- **Under BLAKE2s a merge of BitZ or the binary-field family has about twice the gates**, since the
  block doubles. Its prover is between 1.6 and 2.8 times its BLAKE3 one, and its decider between 1.2
  and 1.7 times. BitZ has fewer configurations, since more of its merges are past the measured
  sizes.
- **At the 170-bit floor with BLAKE2s, Kishu's merge with zero knowledge is 2.3 million digits**,
  where it was 1.7 million with BLAKE3. Its commitments are 15% cheaper than with BLAKE2b-384, where
  they were 39% cheaper.
- **The new zero-knowledge configurations of Akita's own fields are all past the longest measured
  opening.** They have no transaction prover.
- **The differences between the two hashes beyond their rounds do not change a cost in the model.**
  - A message's compressions are counted for each hash as it is specified. BLAKE2s is sequential, a
    compression for each 64 bytes. BLAKE3 has a parent compression for each chunk of a long message.
    A transcript under BLAKE3 is a chain of keyed calls, a compression a block, which is BLAKE2s's
    own count.
  - A tree's node is one compression with either, and a leaf is a compression for each 64 bytes.
  - The model uses BLAKE3's extendable output nowhere.
  - A domain separator costs nothing with either. BLAKE3 takes one as a key of 32 bytes. BLAKE2s has
    8 bytes of personalization and 8 of salt, and its tree parameters, which have a node's depth and
    offset. A longer constant separator is a first block, and the state after it is a constant in a
    circuit.
  - A direct count by the model's method for BLAKE3, 80 quarter-rounds at 262 gates and 256 gates of
    output, is 21,216 gates for a BLAKE2s compression. The estimate by the rounds' ratio is 21,286.
- **The requoting is a re-derivation and not a substitution.** A figure in the text is of a
  particular configuration, such as a step of $2^{21}$ digits, and under BLAKE2s that configuration
  may not exist. With the model's baseline switched, it stops at the first such figure.

### What is open

- **The text's figures under BLAKE2s.** The model has 230 uses of the BLAKE3 policy in the code of
  its figures, and the prose has 129 figures and 18 guards that are named for BLAKE3. Each claim is
  to be derived again.
- **The commitment tree's hash.** Its page specifies BLAKE3 in its keyed mode, at every floor, with
  its reasons. Whether it becomes BLAKE2s, and how the pool, the level, and the position are then
  encoded, is a decision about the protocol.
- **BitZ measured with BLAKE2s.**
- **The model's BLAKE3 configurations** are still made and are in the page's data, for the text's
  figures and the page's self-check.

### Next

The text's figures under BLAKE2s, a section at a time. Then as in the entries above.

## 2026-12-31, after that: the switch taken up again, and the entries of 26 December

### Decided (the user)

- **BLAKE2s is the baseline in all cases, and BLAKE3 is still compared with it.** The comparison
  that matters is for Hinoki, on the statements that might be deployed: the IronwoodJoinSplit in
  both variants, and the recovery statements. A comparison that is already made for another proof
  system is not dropped, and is not a priority.
- **The commitment tree's hash changes to BLAKE2s-256**, by the specification that the branch for
  the switch had.
- **`H^qk` is BLAKE3 by definition.** It is going to be removed, and until it is removed it stays
  BLAKE3.
- **The tree-hash page is as intended**, with a hash's address in its personalization. Zakura's tree
  differs from it: it omits the pool, the level, and the position. That should not affect the
  performance significantly.
- **A BLAKE2s compression in a prime field is taken at Sapling's count**, 21,006 constraints, in
  place of the estimate scaled from BLAKE3's.

### What was done

- **The rehashed trees' hash is BLAKE2s-256**, with a hash's address in its personalization, by the
  commit of zcash/pqzcash#99. The security floors page and the two recovery statements' pages that
  named BLAKE3 for those trees say BLAKE2s.
- **The frontier page has BLAKE3 as a fourth choice of hashes, for comparison.** It shows the
  configurations with BLAKE3 in place of BLAKE2s at the 128-bit and 147-bit floors.
- **Zoodles' authorization by preimage has the quantum key's hash as BLAKE3 under the BLAKE2s
  policy.** The model had priced it as the policy's hash there. No quoted figure moved.

### What was learnt

- **This switch was planned on 26 December, and the plan was not read before the work of this day
  began.** The three entries of that date have its rulings and its steps, and a draft pull request
  was open for it.
- **The model has `H^qk` as BLAKE3 under every policy** in the IronwoodJoinSplit, in the recovery
  statements, and in the hardware wallet's statement alone. Zoodles' authorization by preimage was
  the exception: there the quantum key's hash was priced as the policy's hash.
- **Two things of this day's work depart from those rulings.**
  - A cost was not to be scaled from another hash's. The estimate of a BLAKE2s compression at 10/7
    of BLAKE3's is such a scaling, which the user ruled for now. Sapling's circuit has a BLAKE2s
    compression at 21,006 constraints, which is a count for a prime field.
  - The two hashes were to be timed natively at the same vectorization. No lane-parallel BLAKE2s for
    NEON was found as a library, so the native ratio on the study's machine may not be 10/7.

### What is open


- **A prime field's count of a BLAKE2s compression** in place of the scaled estimate, and both
  hashes timed natively.
- **The text's figures under BLAKE2s**, as in the entry above.
- **Hinoki's comparison with BLAKE3** on the frontier. Its times with BLAKE3 are measured for the
  IronwoodJoinSplit and for two recovery statements, and are on the measurements page. The statement
  with Bonsai Lite auth is not timed with BLAKE3.

### Next

The text's figures under BLAKE2s, a section at a time.

## 2026-12-31, at the day's end: the statements' costs with BLAKE2s, and what is left of the requoting

### Decided (the user)

- **The requoting of the text's figures goes on in this pull request**, and is not left for a later
  one.

### What was done

- **The statements' costs are quoted with BLAKE2s**, in Kishu, BitZ, and Flock. They are 62 figures,
  for the IronwoodJoinSplit and its variants, the recovery statements, and a Bonsai verifier. No
  guard failed.
- **The model's choice of Kishu's best configuration takes a hash policy**, and a view of the
  configurations that pins a conventional hash has that hash's configurations.

### What was learnt

- **Kishu takes between 5% and 9% longer for a join-split with BLAKE2s**, at the 147-bit floor with
  zero knowledge, in one proof.

  | Statement | With BLAKE3 | With BLAKE2s |
  |---|---:|---:|
  | IronwoodJoinSplit, 2 notes | 2.25 million digits, 0.320 s | 2.56 million digits, 0.336 s |
  | IronwoodJoinSplit, 5 notes | 5.25 million digits, 0.481 s | 6.03 million digits, 0.524 s |
  | IronwoodJoinSplit, 7 notes | 7.25 million digits, 0.580 s | 8.35 million digits, 0.629 s |
  | With Bonsai Lite auth, 2 notes | 9.16 million digits, 0.654 s | 9.47 million digits, 0.688 s |

- **The figures are requoted a part at a time.** A part of the model's figures is given BLAKE2s
  explicitly, the model is run, and what fails is worked out again. Switching the model's baseline
  at once stops at the first figure of a configuration that BLAKE2s does not have.
- **The next part moves 201 figures and fails five guards.** It is every other figure of Kishu's
  transactions. The five claims are these.
  - A lineage step of Zoodles' sorted tree is under a sixth of a bucket's digits.
  - The lineage step's best length is longer than the spend's own, and at that length the spend
    costs under a tenth more than its least.
  - Kishu's best configuration for the earlier recovery circuit takes two steps with zero knowledge,
    each shorter than the one step that it takes without.
  - The rule of thumb for a transaction's cost is within an eighth of the step table.
  - A merge's sum-checks cost the same for each digit in use, at every step length of the table.

### What is open

- **Those five claims under BLAKE2s**, and the 201 figures with them.
- **The rest of the text's figures**: Akita, WHIR, the frontier page's account of hashes, and the
  170-bit floor's comparisons. Then the model's baseline, and the frontier page's sentence that its
  text still quotes BLAKE3.
- **Hinoki's comparison with BLAKE3 on the frontier.** The statement with Bonsai Lite auth is not
  timed with BLAKE3.
- **BitZ measured with BLAKE2s, and both hashes timed natively at the same vectorization.**

### Next

The five claims, and that part's figures. Then the rest of the text's figures.

## 2026-12-31, the split: the switch on its own pull request

### Decided (the user)

- **The work is in two pull requests.** zcash/pqzcash#141 has the work on Hinoki: the measurements
  chapter, Hinoki on the frontier from Zakura Common, Tanuki's staleness, and the
  IronwoodJoinSplit's page quoting Hinoki from Zakura Common. zcash/pqzcash#99 has the switch from
  BLAKE3 to BLAKE2s, stacked on it.

### Next

On the switch's branch, the five claims and the rest of the text's figures.

## 2026-12-31, carried over: three decisions, and points of 25 to 28 December that these notes did not have

### Decided (the user)

- **The chained value commitments, and authorization by $t$ of 2 keys, come in a pull request after
  zcash/pqzcash#99.**
- **Zoodles' epoch nullifier with BLAKE2s has the nullifier key and rho as its message, and the
  epoch in the personalization.** The message is 64 bytes, which is one compression. The question
  had been open since 25 December.
- **A statement that allows both authorizations is not described with the word "alone".** That word
  is for a statement with the signature's route only. Decided on 27 December.

### What was done

- **The model has that message for the epoch nullifier under BLAKE2s.** Its count was one
  compression already, of rho and the epoch with the key in no block, as under BLAKE3's keyed mode.
  No figure moved. The Zoodles messages page says how the nullifier is keyed with BLAKE2s.
- **The SaplingRecovery page has its small-order points among the reasons for its conditions**, and
  not among what is not settled. The security sketch's list of what is open loses them too.

### What was learnt

- **A consensus rule keeps a Sapling ephemeral key of small order off the chain.** § 4.5 of the
  protocol specification requires that an Output description's $\mathsf{cv}$ and $\mathsf{epk}$
  are not of small order. The SaplingRecovery page had said that what the statement needs of
  $\mathsf{epk}$ was not worked out.
- **One message is most of what Hinoki's transcript absorbs.** A proof of the 2×2 IronwoodJoinSplit
  absorbs about 1.74 Mbytes. The opening's weight vector alone is 1,638,400 bytes: 25 bytes for each
  of the $2^{16}$ packed words, which are 16 of the word's value and 9 of framing. The verifier
  absorbs the same. This was read on 26 December, at an earlier revision of Zakura Common than the
  model's.
- **A route that a proof does not take keeps its hashes in the statement**, so that the two cases
  cannot be told apart. What can be saved is in generating the witness: those hashes' inputs are
  fixed, so their trace is computed once. Settled with the user on 26 and 31 December.
- **Zakura Common is licensed as MIT or Apache-2.0, as this repository is.** The tracked patches of
  it are derived from its sources, and are under the same terms.

### What is open

- **The Zoodles messages page's table has no column for BLAKE2s.** It comes with the requoting of
  that page.
- **Whether the long transcript message costs the prover anything that matters.** It is not
  measured. The user expects that it does not. A side hash for the messages that are expected to be
  long would be the remedy. No issue is filed for it.
- **Whether a conventional assumption can stand in for the model of the ChaCha20 block.** A
  reduction to the block's security as a pseudorandom function does not go through as it stands,
  since the adversary sees the key. This is not looked into further.

### Next

As in the entry above. These points do not change its order.

## 2026-12-31, after the split: Bonsai Lite's parameters confirmed, and why SaplingRecovery's synthesis is long

### Decided (the user)

- **The Bonsai Lite page does not give the heights to which a key's trees are built**, for a regular
  key or a custody one. Only verification is needed, and verification does not use them.

### What was done

- **The Bonsai Lite page's table lost its row on a regular key's live heights.** The page says after
  the table why the build heights are left out.
- **The regeneration chapter says that the frontier's configurations of Hinoki are measured in
  Zakura Common.** It had said that they were of the earlier builds, which was true until this day's
  work on the frontier. The model still reads the earlier builds' tables, for Tanuki's estimates and
  for the rate of a bit sum-check.

### What was learnt

- **Valar Group confirmed Bonsai Lite's parameters.** Adam, of Valar Group, said that these are the
  parameters that the group is operating on, and that no plan to change them further is being
  tracked. A confirmation from Dev is pending. Their table equals the model's constants and the
  page's, row by row: nodes of 18 bytes, 17 FORS trees of height 10, layers of heights 9 and 12, 144
  chains with a digit sum of 91, five forced zero bits, a public key of 36 bytes, and a signature of
  8,954 bytes.
- **A regular key and a custody key differ for the signer alone.** A custody key builds its trees
  whole, and can sign at every position. A regular key builds a part of each tree. Keys and
  signatures are the same sizes for both, and the verifier takes no mode. So the statement and the
  model's count do not depend on the kind of key.
- **SaplingRecovery's long synthesis is the witness of its Jubjub arithmetic.** This is read from
  Zakura Common's source and from the census, and is not profiled. The statement does Jubjub's
  arithmetic in a foreign field, with a value as four limbs of 68 bits. It has 6,238 congruences of
  that field, and no other measured statement has any. The witness of each is computed with integers
  that are allocated on the heap, and each point operation takes two inversions in Jubjub's base
  field. The 89.9 ms of synthesis is about 14 µs for each congruence.

### What is open

- **A profile of SaplingRecovery's synthesis.** It would say how the time divides between the
  integers' arithmetic and the inversions. It is a timed run.

### Next

As in the entries above.
