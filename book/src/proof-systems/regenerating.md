# Regenerating the study's numbers

Every number on the PCS frontier page and in the two notes comes from one of three places: a
constant in [`pareto-model.py`](../../../ragu-pcs/pareto-model.py) typed from a paper or a
specification; a constant computed by a script in [`scripts/`](../../../ragu-pcs/scripts/) from an
external checkout; or the model's own arithmetic. This file says how to redo the first two kinds.
Paths are relative to [`ragu-pcs/`](../../../ragu-pcs/).

## The page's figures and guards

`python pareto-model.py` writes `pareto.html`, the standalone page, and the same page for the book
in four files that the book's chapter includes and serves: `pareto-book.html` (the text),
`pareto.css` (scoped to the page and coloured from mdbook's theme, with the plot and controls kept
dark), `pareto.js` and `pareto-data.js`. Every figure that the text quotes sits between markers in
[`pareto-template.html`](../../../ragu-pcs/pareto-template.html), in the two notes,
[`pasta-proof-size.md`](../../../ragu-pcs/pasta-proof-size.md) and
[`zk-fiat-shamir-with-aborts.md`](../../../ragu-pcs/zk-fiat-shamir-with-aborts.md), and in the
hardware wallets page, [`hardware-wallets.md`](../../../ragu-pcs/hardware-wallets.md), as
`<!--fig:NAME-->value<!--/fig-->`, and the model fills them when it writes the page. A qualitative
statement that the model can check is a named `guard(name, text, holds)` in `define_figures()`, and
the sentence it guards sits between `<!--guard:NAME:HASH-->` and `<!--/guard-->`, the hash the first
six hex digits of SHA-256 over the guard's text; a sentence that carries several guards names them
with commas. The run fails, and so does the book build, which runs the model, when any of these
holds:

- a figure's value in a tracked file differs from the model's;
- a guard no longer holds;
- a guard's hash in a marker differs from its text's, which means the guard was reworded and the
  sentence must be read again;
- a guard has no marker in any file, or a marker names no guard.

Commands:

```
python pareto-model.py            # write pareto.html; fail on a stale figure or marker, or a failed guard
python pareto-model.py --fill     # also write the current values and hashes back into the tracked files
python pareto-model.py --figures  # list every figure and every guard
```

`--figures` also lists the candidates behind two choices that the model makes: the mask's width
that minimises each of Kishu's zero-knowledge transactions, and, for the hardware wallet's vector at
each floor, every base tried for its masking coefficients, with the vector's digits, the bound on
its randomness's squared norm, its matrix's rows, and its response's size.

A new number in the text gets a `fig()` in `define_figures()` and a marker where it is quoted; a
qualitative statement that the model can check gets a `guard()` and a marker around its sentence.
`--fill` prints each changed figure as old → new and each changed guard with its new text, which is
the list of sentences to read before committing. A constant that a script computes goes in the model
with a comment naming the script and its inputs, as `MODULE_RANK_SUMS_147`, `WIDTH_SHRINK_147` and
`WHIR_147` do.

## External checkouts

The scripts expect the checkouts and their outputs under `work/`, which git ignores, or under the
directory that `RAGU_PCS_WORK` names. The tracked outputs are under
[`estimates/`](../../../ragu-pcs/estimates/). The local changes are patches under
[`scripts/patches/`](../../../ragu-pcs/scripts/patches/), one directory per repository, numbered in
the order they apply as `git format-patch` names them, and applied with `git am`.
[`scripts/akita-checkout.sh`](../../../ragu-pcs/scripts/akita-checkout.sh) makes the three Akita
checkouts: it clones the pinned revision, initialises the lattice-estimator submodule, and applies
`0001`, `0006`, and `0007` in the clone; `0001`, `0002`, `0004`, and `0005` in the first worktree;
`0001` to `0003` and `0008` in the second.

| Directory | Source | Local changes |
|---|---|---|
| `work/akita-src` | LayerZero-Labs/akita at 60b82bc30f4f8f1130ccd71fe10b0b9bed909ab9, branch `pasta-widths` | [`scripts/patches/akita/0001-*`](../../../ragu-pcs/scripts/patches/akita/0001-Pallas-and-Goldilocks-moduli-width-re-pricing.patch): estimator-only Pallas and Goldilocks moduli, the `pasta_rank` and `catalog_reprice` examples, the pricing-width override; and [`scripts/patches/akita/0006-*`](../../../ragu-pcs/scripts/patches/akita/0006-bench-narrow-digits-at-the-64-bit-modulus-in-the-matvec.patch): a group of the matrix-vector benchmark for narrow digits at the 64-bit modulus; and [`scripts/patches/akita/0007-*`](../../../ragu-pcs/scripts/patches/akita/0007-bench-time-the-opening-of-a-batch-of-equal-groups.patch): a benchmark of the opening of a batch of equal groups |
| `work/akita-src-150` | a worktree of the same clone, branch `pasta-widths-147` | `0001-*` and [`scripts/patches/akita/0002-*`](../../../ragu-pcs/scripts/patches/akita/0002-The-147-bit-policy-and-its-compression-cells.patch): the 147-bit policy and the re-sized compression cells; its width tables are regenerated by the pipeline, not patched; and [`0004-*`](../../../ragu-pcs/scripts/patches/akita/0004-bench-time-the-Stage-1-direct-range-check-prover-alo.patch) and [`0005-*`](../../../ragu-pcs/scripts/patches/akita/0005-bench-time-the-whole-Stage-1-range-check-at-each-dig.patch): harnesses that time Akita's range check |
| `work/akita-src-170` | a worktree of the same clone, branch `level3-170` | `0001-*`, `0002-*`, [`scripts/patches/akita/0003-*`](../../../ragu-pcs/scripts/patches/akita/0003-A-165-bit-policy-and-a-three-map-compression-chain-f.patch): a single policy and a three-map compression chain, for planning only; and [`scripts/patches/akita/0008-*`](../../../ragu-pcs/scripts/patches/akita/0008-A-170-bit-policy-in-place-of-the-165-bit-one-for-plan.patch): that policy at 170 bits |
| `work/whir-src` | WizardOfMenlo/whir at afec1fa, `cargo build --release` | [`scripts/patches/whir/0001-*`](../../../ragu-pcs/scripts/patches/whir/), for the configurations derived from BEEP only |
| `work/bitz-poc` | albert-garreta/BitZ-PoC at 8ced3b985 | [`scripts/patches/bitz/0001-*`](../../../ragu-pcs/scripts/patches/bitz/), for the configurations derived from BEEP only; built by `scripts/bitz-rerun.sh build` |
| `work/plonky3-src` | Plonky3/Plonky3 at f98331687e47106a64ab82a77e2e1d0d66c9161b | none |
| a Ragu checkout | tachyon-zcash/ragu at 7914b3b86037e1fb0795a3ffd0cbf9198c2ade92, the revision Tachyon pins, and a worktree of it named `ragu-tachyon-pin` beside it at the same revision | [`scripts/patches/ragu/0001-*`](../../../ragu-pcs/scripts/patches/ragu/0001-ragu_pcd-count-a-step-s-gates-and-constraints.patch) on the worktree: a `counting` feature of `ragu_pcd` that reports the size of a step's circuit |
| a Tachyon checkout | tachyon-zcash/tachyon at b482fbf32fb9e3329754674460647dd921561fcc, beside the Ragu checkout | [`scripts/tachyon-gates/`](../../../ragu-pcs/scripts/tachyon-gates/), copied to `work/gates/` there |
| an Orchard benchmark crate | a crate depending on the orchard 0.16.0 release from crates.io, running its `benches/circuit.rs` | the profiler removed, the recipient counts widened to 1, 2, 4, 8, 16, and `pasta_curves` 0.6.1 with its `asm` feature |

Akita's crates build with `RUSTUP_TOOLCHAIN=1.96.0`, which the scripts set. The Akita runs take
hours, and the benchmarks need an otherwise idle machine. Note: on a MacBook, it may be helpful for
long-running jobs to run under `caffeinate -i` to stop the machine from sleeping.

## Pedersen-IPA

- **The proof size and the circuit budget**
  ([`ragu-size-model.py`](../../../ragu-pcs/ragu-size-model.py)): the component structure is Ragu's
  wire format, and the gate and constraint counts are the ones that ragu_pcd's tests pin
  (`crates/ragu_pcd/tests/internal.rs`). `python ragu-size-model.py` prints the checked-in proof's
  length, and `python ragu-size-model.py budget` the budget table. The frontier model fails if that
  is not the length that Ragu's own test pins (`encoded_length_is_a_function_of_profile_and_rank` in
  `crates/ragu_pcd/src/serialization/format.rs`). After a Ragu change: set `RAGU_REVISION` in the
  frontier model; read the pinned counts off those tests and the component counts off
  `crates/ragu_pcd/src/internal/` into the constants at the top of the size model; and measure the
  fuse again.
- **The fuse** (`PEDERSEN_FUSE_SECONDS`): in the Ragu checkout,
  `cargo bench -p ragu_pcd --features multicore --bench criterion_fuse -- 'fuse/serial'`, the
  Merge2 step at the wallet rank with one worker, on one core, the accelerated backend's time.
  Udon's AArch64 assembly is in `ragu_pcd`'s default features at this revision. The model calibrates
  the Pedersen prover to it.
- **Tachyon's circuits** (`TACHYON_STEPS`): apply the patch under
  [`scripts/patches/ragu/`](../../../ragu-pcs/scripts/patches/ragu/) with `git am` to the Ragu
  worktree at 7914b3b8, copy [`scripts/tachyon-gates/`](../../../ragu-pcs/scripts/tachyon-gates/) to
  `work/gates/` in the Tachyon checkout (its manifest points at `../../crates/tachyon` and at the
  worktree beside the checkout), and `cargo run --release` there. It prints the gates and
  constraints of each of Tachyon's steps, and of Ragu's rerandomization step, at header 9 and a
  stage of 5 values. The model's entries also name each step's Poseidon permutations, the lengths
  of its fixed-base scalars, and its openings, which are read off the step's source in
  `crates/tachyon/src/stamp/proof/`.
- **Halo 2** (`HALO2_SECONDS`): Orchard 0.16.0's `benches/circuit.rs` proving group with the
  recipient counts widened, built with rustc 1.100.0 and `pasta_curves` 0.6.1 with `asm`; the
  two-action and sixteen-action times on one thread.

## Akita

- **Openings, slopes, rows and the catalog report** (`AKITA_128`, `SLOPE[128]`, `ROWS`,
  [`estimates/`](../../../ragu-pcs/estimates/)):
  [`scripts/akita-pasta-estimates.sh`](../../../ragu-pcs/scripts/akita-pasta-estimates.sh) builds
  the patched Akita and runs the rank ladder
  ([`pasta-rank.csv`](../../../ragu-pcs/estimates/pasta-rank.csv)), the catalog re-pricing, the
  re-plans under each pricing override, and the 128-bit width tables for Pallas and Goldilocks. It
  writes the TSVs and CSVs that [`estimates/`](../../../ragu-pcs/estimates/) holds. The catalog
  security report there is `gen_schedule_artifacts --catalog-report` over the shipped families,
  built with the `catalog-security` feature, as the re-plan scripts run it. The per-K group runs
  behind the opening tables are not kept under [`estimates/`](../../../ragu-pcs/estimates/); the
  re-plan scripts reproduce them.
- **The 170-bit floor's plan** (`AKITA_170_PLANNED`, `SLOPE[170]`,
  `LEVEL3_COMPRESSION_CELLS`, `MODULE_RANK_SUMS_170`):
  [`scripts/akita-170-pipeline.sh`](../../../ragu-pcs/scripts/akita-170-pipeline.sh), on the
  `level3-170` worktree, regenerates the width tables at 170 bits (about four hours;
  `SKIP_TABLES=1` resumes), re-sizes the nine compression cells and checks that each covers its
  map, rebuilds, and runs the re-plan into `work/akita-170-out/replan`. Then:

  ```
  python scripts/akita-150-page-inputs.py work/akita-170-out/replan
  python scripts/linf-accumulation-widths.py 170 \
      work/akita-src-170/crates/akita-params/src/sis/generated_sis_table - - \
      > estimates/linf-accumulation-widths-165.tsv
  python scripts/derive-linf-widths.py 147 170 estimates/linf-accumulation-widths.tsv pallas \
      > estimates/linf-accumulation-widths-derived.tsv
  python scripts/rank-scale.py estimates/catalog-security.tsv \
      work/akita-src/crates/akita-params/src/sis/generated_sis_table \
      work/akita-src-170/crates/akita-params/src/sis/generated_sis_table \
      estimates/linf-width-table-goldilocks.csv estimates/linf-width-table-goldilocks.csv
  ```

  The first prints the opening's bytes; its slopes are from 2^14 to 2^16, and the model's are from
  the 2^14 and 2^24 rows of the same files (2^26 for Goldilocks). The second writes that floor's
  accumulation widths for the 64-bit and 128-bit moduli, and the third derives Pallas's, which the
  estimator has not been run for at that floor. Deriving all three moduli and running
  `scripts/derive-linf-widths.py --check DERIVED.tsv estimates/linf-accumulation-widths-165.tsv`
  gives the rule's error against the estimator: a median of +0.015 in log2 of the width for the
  64-bit modulus and +0.021 for the 128-bit one, with 5th to 95th percentiles of about -0.14 to
  +0.59. The last command's `own` line is that floor's module-rank growth for the catalog's own
  moduli; its `q64` line is not meaningful there, since the 64-bit modulus's CSV table at that floor
  has not been generated and the 128-bit one stands in for it.
- **The 147-bit floor** (`AKITA_147`, `SLOPE[147]`):
  [`scripts/akita-147-pipeline.sh`](../../../ragu-pcs/scripts/akita-147-pipeline.sh), on the
  worktree that the checkout script made, regenerates its width tables at 147 bits (hours;
  `SKIP_TABLES=1` resumes), re-sizes the compression cells, rebuilds and runs
  [`scripts/akita-147-replan.sh`](../../../ragu-pcs/scripts/akita-147-replan.sh); then `python
  scripts/akita-150-page-inputs.py work/akita-147-out/replan` prints the two dicts in the model's
  shape. [`scripts/akita-150-tables.sh`](../../../ragu-pcs/scripts/akita-150-tables.sh) writes CSV
  width tables at a given floor for every modulus, and the Pallas table alone is
  `infinity_width_table --policy Quantum147BitADPS16 --profiles pallas --format csv --profile
  local-minimum --output ...` in the worktree: 5.5 hours with the estimator built without its
  `parallel` feature.
- **The 170-bit floor's derived parts** (floor key 170): the Pallas modulus's accumulation-width
  table is extrapolated from the 147-bit rows by
  [`scripts/derive-linf-widths.py`](../../../ragu-pcs/scripts/derive-linf-widths.py), whose
  `--check` tests the rule on the estimator's own tables; the compression chain's security
  (`LEVEL3_COMPRESSION_CHAIN`, `SHIPPED_COMPRESSION_CHAIN`) is printed by
  [`scripts/compression-chain.sh`](../../../ragu-pcs/scripts/compression-chain.sh) from Akita's
  single-instance estimator, in a checkout with the estimator's examples built.
- **Module-rank growth** (`MODULE_RANK_SUMS_147`): over the weakest instance of each of the catalog
  report's 115 schedules, the least module rank that covers its width at each floor, mapped through
  each variant's modulus:

  ```
  python scripts/rank-scale.py estimates/catalog-security.tsv \
      work/akita-src/crates/akita-params/src/sis/generated_sis_table \
      work/akita-src-150/crates/akita-params/src/sis/generated_sis_table \
      estimates/linf-width-table-goldilocks.csv work/akita-147-out/linf-width-table-147-goldilocks.csv \
      estimates/linf-width-table-pallas.csv work/akita-147-out/linf-width-table-147-pallas.csv
  ```

- **Width shrink** (`WIDTH_SHRINK_147`): the median of the 128-bit width over the 147-bit one, per
  modulus and ring dimension, over the cells where neither width is at the estimator's search cap
  and the width falls. The shipped moduli come from the production table's policy audit at each
  floor, Pallas and Goldilocks from the CSV tables:

  ```
  python scripts/width-shrink.py 147 \
      work/akita-src/crates/akita-params/src/sis/generated_sis_table/policy_audit.csv \
      work/akita-src-150/crates/akita-params/src/sis/generated_sis_table/policy_audit.csv \
      pallas=estimates/linf-width-table-pallas.csv:work/akita-147-out/linf-width-table-147-pallas.csv \
      goldilocks=estimates/linf-width-table-goldilocks.csv:work/akita-147-out/linf-width-table-147-goldilocks.csv
  ```

- **The accumulation matrix** (`LINF_WIDTHS`,
  [`estimates/linf-accumulation-widths.tsv`](../../../ragu-pcs/estimates/linf-accumulation-widths.tsv)):
  the largest width that Akita's ℓ∞ estimator certifies at each module rank and each bound of the
  catalog's ladder, at ring degrees 512 and 1024, for the Pallas, 64-bit and 128-bit moduli at both
  floors. The 64-bit and 128-bit moduli come from the production tables the estimator writes into
  `akita-params` (`generated_sis_table/q64.rs`, `q128.rs`, in the pinned checkout at 128 bits and
  the 147-bit worktree at 147), Pallas from the CSV width tables above; the Goldilocks CSV tables
  are checked to coincide with the 64-bit modulus's rows, which the Goldilocks variant reads. The
  estimator evaluates only the catalog's own cells, so a bound is rounded up to the ladder:

  ```
  python scripts/linf-accumulation-widths.py \
      128 work/akita-src/crates/akita-params/src/sis/generated_sis_table \
          estimates/linf-width-table-pallas.csv estimates/linf-width-table-goldilocks.csv \
      147 work/akita-src-150/crates/akita-params/src/sis/generated_sis_table \
          work/akita-147-out/linf-width-table-147-pallas.csv work/akita-147-out/linf-width-table-147-goldilocks.csv \
      > estimates/linf-accumulation-widths.tsv
  ```

- **The hiding padding's hardness** (`HIDING_PADDING_ATTACK_BITS`, `HIDING_PADDING_SWEEP`): the
  pinned lattice estimator in Akita's `third_party` submodule, which the checkout script
  initialises, under Sage, costs every LWE attack on the knapsack-LWE instance behind the hardware
  wallet's padding at 5,000 bits and 1,024, 1,385, and 2,048 rows, then sweeps the padding from
  3,500 to 6,000 bits at the device's 1,024 rows, by 250 and by 50 where the floors are crossed,
  under the ADPS16 quantum model: `sage scripts/knapsack-lwe-check.py` from `ragu-pcs`, about an
  hour. With arguments it runs one sweep at other rows, as for the 170-bit floor, whose wallet
  matrix has 2,048 rows: `sage scripts/knapsack-lwe-check.py 2048 5500 8000 250`, then
  `2048 6050 6200 50` and `2048 6208 6240 8` around the crossing, a few minutes in all
  (`HIDING_PADDING_SWEEP_2048`). The last also prints the primal attack at that floor's padding
  (`HIDING_PADDING_LEVEL3_PRIMAL_BITS`).

- **The pruned leanSPHINCS key** (`LEANSPHINCS_PRUNED_LIFETIME`, `LEANSPHINCS_KEYGEN_COMPRESSIONS`):
  the proved signature limits are the table "Proved lifetimes" in sphincs.art's
  `formal/sphincs/README.md`, and key generation in compressions is its cost script's count:
  [`scripts/leansphincs-keygen.py`](../../../ragu-pcs/scripts/leansphincs-keygen.py), run as
  `python scripts/leansphincs-keygen.py SPHINCS_ART_CHECKOUT`, with the checkout at 8157875.
- **The opening of a batch of groups, by their number**
  ([`estimates/akita-group-batch.tsv`](../../../ragu-pcs/estimates/akita-group-batch.tsv)):
  [`scripts/akita-group-batch.sh`](../../../ragu-pcs/scripts/akita-group-batch.sh), in the clone, on
  one core of an otherwise idle machine. Each group is one dense polynomial of 2^20 evaluations over
  the 64-bit field. Akita's catalog has no schedule for more than two groups, so the script plans
  one for each count with Akita's generator, a quarter of an hour at eight groups, and then runs the
  benchmark that patch `0007` adds. The file has the planner's proof bound, the coefficients that
  the root fold passes on, and the times to commit one group, to prove, and to verify. The model
  reads the one-group row's time to prove (`AKITA_OPENING_MS`), which it charges, by the committed
  digit, to a transaction proved with no proof-carrying data; the working notes record what the rest
  shows.
- **The opening of a polynomial of bounded coefficients**
  ([`estimates/akita-bounded-opening.tsv`](../../../ragu-pcs/estimates/akita-bounded-opening.tsv)):
  [`scripts/akita-bounded-opening.sh`](../../../ragu-pcs/scripts/akita-bounded-opening.sh), in the
  clone, on one core of an otherwise idle machine. Patch `0009` adds presets whose coefficients are
  bounded: for the 64-bit field, signed values of 3, 15, 21, 27, and 30 bits, which are one, five,
  seven, nine, and ten balanced base-8 digits; and for the 128-bit field, 27 and 30 bits. It also
  adds a benchmark that commits one polynomial of a named preset and opens it. The script's `plan`
  mode plans a schedule for each preset and length, from a quarter of a minute to a few minutes
  each, and its `bench` mode runs the benchmark, some minutes in all. The bounded presets of the
  64-bit field run at $2^{19}$ to $2^{26}$ coefficients, those of the 128-bit field at $2^{21}$ to
  $2^{26}$, and the two dense presets at $2^{16}$ to $2^{25}$. The one-digit and nine-digit presets
  are filled three ways: uniformly over the range, and as a rounded Gaussian with a range of 14
  standard deviations and of
  7. The others are filled uniformly. The file has, for each preset, length, and fill, the share of
  coefficients whose top digit is nonzero, the times to commit, to prove, and to verify, and the
  proof's bytes.
- **The commitment's rate at the 64-bit modulus** (`AKITA_MATVEC_US`): Akita's `ntt_matvec`
  benchmark in the clone, on one core of an otherwise idle machine. The "narrow" entries are the
  times named `i16_l8_…` in the group that patch `0006` adds, and the "sixteen" entries the
  benchmark's own 16-bit ones:

  ```
  cargo bench -p akita-cpu-backend --bench ntt_matvec -- 'ntt_matvec_q64/small_digits'
  cargo bench -p akita-cpu-backend --bench ntt_matvec -- \
      'ntt_matvec_q64/rank_ring_dim/w128/i16_l16_base/d(512|1024)_r[12]_'
  ```

  Each entry is the mean time in microseconds, by ring degree and module rank.
- **The range check by digit base** (`AKITA_STAGE1_NS`): in the first worktree, on one core of an
  otherwise idle machine, `cargo bench -p akita-cpu-backend --bench stage1_bases`. It prints, for
  each base and table size, the time of Akita's whole range check and its nanoseconds a digit, the
  run of least total of five.
- **Typed from the paper and the notes**: the verifier times (`AKITA_VERIFY_MS`, Table 16), the
  terminal's inner-image coordinates (`IMAGE_COORDS`, pasta-proof-size.md §6.1), and the mask's
  parameters (`MASK_*`, the zero-knowledge note's §5).

## WHIR, FRI and the limb hybrid

- **The sweeps** ([`estimates/whir-sweep.tsv`](../../../ragu-pcs/estimates/whir-sweep.tsv),
  [`estimates/whir-sweep-grind.tsv`](../../../ragu-pcs/estimates/whir-sweep-grind.tsv)): the
  reference binary at 2^17, 2^18 and 2^20 variables over `Field256` and `Goldilocks3`, rates 1/2 to
  1/64, maximum proof of work 0, 16, 20 and 24 bits, 128 bits in the Johnson regime, three verifier
  repetitions:

  ```
  target/release/main -l 128 -d 17 -r 3 -f Field256 -p 20 --reps 3
  ```

Each run prints `Proof size`, `Average hashes` and `Prover time`, which are the TSV's `proof_KiB`,
`verifier_khashes` and `prover_ms`; `first_samples` and `queries` are the first round's sample count
and the sum over rounds from its `commit ... samples N` lines.
- **The quadratic extension under BEEP**
  ([`estimates/whir-sweep-beep.tsv`](../../../ragu-pcs/estimates/whir-sweep-beep.tsv)): with the
  patch under `scripts/patches/whir/` applied by `git am` and the build repeated,
  [`scripts/whir-sweep-beep.sh`](../../../ragu-pcs/scripts/whir-sweep-beep.sh) runs the same grid
  over `Goldilocks2` and prints the table. The patch is a diagnostic, not a sound configuration: it
  takes the fold's error as BEEP's, and BEEP's samples are not sent. It quotes lines of the
  reference implementation, which is MIT or Apache-2.0. The table's sizes and counts are
  deterministic; its prover times are not used.
- **The higher floor** (`WHIR_147`):
  [`scripts/whir-sweep-147.sh`](../../../ragu-pcs/scripts/whir-sweep-147.sh) runs the same binary at
  128 and 147 bits over both fields at rates 1/2 to 1/8; the model takes the mean ratios.
- **Zero knowledge** (`ZK_BYTES`, `ZK_HASHES`, `ZK_PROVER`): Plonky3's HVZK-WHIR benchmark,
  `RUSTFLAGS="-Ctarget-cpu=native" cargo bench --bench zk_overhead -p p3-whir -- whir_zk_overhead`
  in `work/plonky3-src`.
- **FRI's factors** over WHIR (1.95 on the proof, 2.07 on the hashes) are the WHIR paper's
  measurements, typed.

## Hinoki

These instructions reproduce the model's figures of Hinoki. The configurations of the [PCS
frontier](pcs-frontier.md#hinoki) are measured in Zakura Common, by the section on the Zakura
repository. Every other section is of earlier builds. The frontier does not plot those builds. The
model still reads their tables, for Tanuki's estimates and for the rate of a bit sum-check. It
records their Orchard and Halo 2 revisions for the baseline (`HINOKI`), the masked profiles
(`HINOKI_HYBRID_REVISIONS`), and two cross-checks (`HINOKI_EARLIER` and `HINOKI_REPLAY`). [Hinoki's
Measurements and Estimates](../../../ragu-pcs/hinoki-measurements.md) has the study's measurements
in Zakura Common. The [Bonsai payment measurements](hinoki/protocol/performance.md) come from a
separate run there.

### The baseline's revision

The patches for this revision are
[`scripts/patches/orchard/0005-*`](../../../ragu-pcs/scripts/patches/orchard/), which builds against
a halo2 checkout beside the orchard one, lets the opening's profile be set from the environment,
counts the prover's allocated bytes, and has the census's tests; and
[`scripts/patches/halo2/0004-*`](../../../ragu-pcs/scripts/patches/halo2/) and `0005-*`, which time
synthesis apart from proving, time the verifier's stages, and record what each gate and lookup row
adds to the relation. None changes what is proved. Apply them to side-by-side `halo2` and `orchard`
clones at the revisions recorded in `HINOKI`.

- **The profiles' table** (`HINOKI_VARIANTS`, from which `HINOKI` and the measured profiles are
  read) is [`estimates/hinoki-variants.tsv`](../../../ragu-pcs/estimates/hinoki-variants.tsv),
  written by [`scripts/hinoki-variants.sh`](../../../ragu-pcs/scripts/hinoki-variants.sh) through
  [`scripts/hinoki-variants.py`](../../../ragu-pcs/scripts/hinoki-variants.py) and
  [`scripts/hinoki-stages.py`](../../../ragu-pcs/scripts/hinoki-stages.py). For each of twelve
  profiles, of which five mask one more layer of the proof each, it proves the circuit twice on one
  thread, a warm-up and ten measured proofs each time: untraced, for the times, the proof's size,
  and the prover's peak of allocated bytes; and traced, for the prover's and the verifier's stages.
  With Rust 1.97.1, on mains with nothing else running, in the orchard clone:

  ```
  RUSTFLAGS='-C target-cpu=native' cargo +1.97.1 bench \
      --features recovery-circuit --bench recovery --no-run
  scripts/hinoki-variants.sh run DIRECTORY target/release/deps/recovery-*
  scripts/hinoki-variants.sh table DIRECTORY > estimates/hinoki-variants.tsv
  ```
- **The census of the circuits by region**
  ([`estimates/hinoki-census.tsv`](../../../ragu-pcs/estimates/hinoki-census.tsv)) is by
  [`scripts/hinoki-census.sh`](../../../ragu-pcs/scripts/hinoki-census.sh), which builds and runs
  the patch's two tests. They compile a key for the Action circuit and for the IronwoodJoinSplit
  with `HALO2_BITZ_COUNTS` naming a file, to which the compiler writes what each gate and lookup row
  adds to the relation by the advice cell that owns it, and sum those counts by region. It proves
  and times nothing:

  ```
  scripts/hinoki-census.sh ORCHARD_CLONE DIRECTORY > estimates/hinoki-census.tsv
  ```

### The hybrid prover's revision

`HINOKI_HYBRID_VARIANTS` is
[`estimates/hinoki-hybrid.tsv`](../../../ragu-pcs/estimates/hinoki-hybrid.tsv), by the same script
at the revisions that `HINOKI_HYBRID_REVISIONS` names, with the patches for those revisions:
[`scripts/patches/orchard/0008-*`](../../../ragu-pcs/scripts/patches/orchard/) and
[`scripts/patches/halo2/0008-*`](../../../ragu-pcs/scripts/patches/halo2/). They do what the
patches above do, and add the timers to the hybrid's prover and verifier. Each applies to an
unpatched clone, not on top of the patches above. The script's `hybrid` profiles are that prover,
and two of the earlier prover's profiles are run beside them as controls:

```
scripts/hinoki-variants.sh run DIRECTORY target/release/deps/recovery-* \
    hybrid hybrid-joined plain masked-compact
scripts/hinoki-variants.sh table DIRECTORY \
    hybrid hybrid-joined plain masked-compact > estimates/hinoki-hybrid.tsv
```

No census is taken at these revisions. The relation has changed since the census above, which is
of the record's revision.

### The first code's rate

`HINOKI_RATE_VARIANTS` is
[`estimates/hinoki-rates.tsv`](../../../ragu-pcs/estimates/hinoki-rates.tsv), by the same script at
the hybrid's revisions with their patches. The script's `rate` profiles are the hybrid's two
profiles and the earlier prover with no masking at first rates 1/16, 1/32, and 1/128, and each
prover's own profile is run beside them for 1/64. Its `slack` profiles are the hybrid with an
explicit slack below the Johnson bound, at three rates:

```
scripts/hinoki-variants.sh run DIRECTORY target/release/deps/recovery-* \
    hybrid hybrid-rate16 hybrid-rate32 hybrid-rate128 \
    hybrid-joined hybrid-joined-rate16 hybrid-joined-rate32 hybrid-joined-rate128 \
    plain plain-rate16 plain-rate32 plain-rate128 \
    hybrid-slack hybrid-slack-rate16 hybrid-slack-rate32
scripts/hinoki-variants.sh table DIRECTORY \
    hybrid hybrid-rate16 hybrid-rate32 hybrid-rate128 \
    hybrid-joined hybrid-joined-rate16 hybrid-joined-rate32 hybrid-joined-rate128 \
    plain plain-rate16 plain-rate32 plain-rate128 \
    hybrid-slack hybrid-slack-rate16 hybrid-slack-rate32 > estimates/hinoki-rates.tsv
```

### The Tanuki experiment

`TANUKI_EXPERIMENT` is
[`estimates/tanuki-experiment.tsv`](../../../ragu-pcs/estimates/tanuki-experiment.tsv), by the same
script at the revisions that `TANUKI_EXPERIMENT_REVISIONS` names: the branch `tanuki-experiment` of
zcash/orchard and the branch `tanuki-experiment-recovery` of zcash/halo2. The patches for those
revisions are [`scripts/patches/orchard/0007-*`](../../../ragu-pcs/scripts/patches/orchard/) and
[`scripts/patches/halo2/0007-*`](../../../ragu-pcs/scripts/patches/halo2/), and each applies to an
unpatched clone. They do what the patches for the hybrid's revision do, without the census of the
binary relation, and time the experiment's synthesis apart from its proving. The script's `tanuki`
profiles are the experiment's variants, and the hybrid is run beside them:

```
scripts/hinoki-variants.sh run DIRECTORY target/release/deps/recovery-* \
    hybrid tanuki-binary tanuki-words tanuki-inlined tanuki-compact
scripts/hinoki-variants.sh table DIRECTORY > estimates/tanuki-experiment.tsv
```

### The tree's hash

`HINOKI_HASH_COUNTS` and `HINOKI_TREE_HASH_ROWS` compare two note tree hashes at the revisions
given by `HINOKI_TREE_HASH_REVISIONS`. The baseline used BLAKE3 keyed by level. The other variant
used BLAKE2s-256 with the level and position in its personalization.

- **The counts** are
  [`estimates/hinoki-blake2s-counts.tsv`](../../../ragu-pcs/estimates/hinoki-blake2s-counts.tsv),
  written by [`scripts/hinoki-blake2s-count.sh`](../../../ragu-pcs/scripts/hinoki-blake2s-count.sh).
  The patch [`scripts/patches/halo2/0009-*`](../../../ragu-pcs/scripts/patches/halo2/) adds a
  BLAKE2s gadget on the gadgets' own mixing function, and the tests that count. A test checks the
  gadget against digests from Python's `hashlib`. Nothing is proved or timed. The model asserts that
  the two BLAKE3 paths match the count in the census.
- **The benchmark's table** is
  [`estimates/hinoki-tree-hash.tsv`](../../../ragu-pcs/estimates/hinoki-tree-hash.tsv), written by
  [`scripts/hinoki-tree-hash.sh`](../../../ragu-pcs/scripts/hinoki-tree-hash.sh) through
  [`scripts/hinoki-tree-hash.py`](../../../ragu-pcs/scripts/hinoki-tree-hash.py). The patch
  [`scripts/patches/orchard/0009-*`](../../../ragu-pcs/scripts/patches/orchard/) chooses the tree's
  hash at run time, and takes the three budgets of word additions from the environment. It builds
  against a halo2 clone beside the orchard one, named `halo2`, with the halo2 patch applied. With
  the default settings the key matches the digest pinned in that build.

```
scripts/hinoki-blake2s-count.sh HALO2_CLONE > estimates/hinoki-blake2s-counts.tsv
RUSTFLAGS='-C target-cpu=native' cargo +1.97.1 bench \
    --features recovery-circuit --bench recovery --no-run
scripts/hinoki-tree-hash.sh run DIRECTORY target/release/deps/recovery-* \
    "0 3900 all" "0" "0 1400 all"
scripts/hinoki-tree-hash.sh run REPEAT_DIRECTORY target/release/deps/recovery-* \
    "0 3900 all" "0" "0 1400 all"
scripts/hinoki-tree-hash.sh run DIRECTORY target/release/deps/recovery-* \
    "3900 all" "all" "1400 all"
scripts/hinoki-tree-hash.sh table DIRECTORY REPEAT_DIRECTORY > estimates/hinoki-tree-hash.tsv
```

The first settings were run twice, and the table's `repeat_ms` is the second run's time.

### The statements' sizes and times in the Zakura repository

This comparison uses a clone of [Zakura Common](https://github.com/zakura-core/common) at
`ZAKURA_REVISION` in the model, with the thirteen patches of
[`scripts/patches/zakura/`](../../../ragu-pcs/scripts/patches/zakura/) applied in order. Its
circuits include a statement that the repository calls its payment statement, which is an
IronwoodJoinSplit with Bonsai Lite auth: either its spending key or a Bonsai Lite signature
authorizes it. The patches add three compiler flags. One hashes the prover's messages and the
statements' trees with BLAKE3, with vector code that mirrors the repository's own for BLAKE2s. One
gives the join-split's tree 30 levels. One compiles join-splits of other sizes, prints what an
opening occupies and a relation's counts by kind, by region, and by hash call, and takes an opening
profile and a least layout from the environment. With none of the flags set, the circuits and their
keys are the repository's own.

- **The sizes** are [`estimates/zakura-sizes.tsv`](../../../ragu-pcs/estimates/zakura-sizes.tsv),
  written by [`scripts/zakura-sizes.sh`](../../../ragu-pcs/scripts/zakura-sizes.sh) through
  [`scripts/zakura-sizes.py`](../../../ragu-pcs/scripts/zakura-sizes.py). It compiles a key for a
  statement of each number of notes, for each of the two hashes and the two depths. It makes one
  proof with each key, which it verifies. Nothing is timed. The statements are the IronwoodJoinSplit
  and the one with Bonsai Lite auth, each under its own opening profile, and the second under two
  other profiles as well.
- **The map of the opening's policy** is
  [`estimates/zakura-policy-map.tsv`](../../../ragu-pcs/estimates/zakura-policy-map.tsv), by the
  same script. A test prints the most occupied words that the prover's constructor of a policy
  accepts, for each packed length and each of ten opening profiles.
- **A statement's relation by kind** is
  [`estimates/zakura-relation-counts.tsv`](../../../ragu-pcs/estimates/zakura-relation-counts.tsv),
  by the same script. It has the eight statements that the benchmarks time with the repository's own
  hash and depth, and it takes the binaries of the variant `blake2s-32`.
- **The census of those statements by region** is
  [`estimates/zakura-census.tsv`](../../../ragu-pcs/estimates/zakura-census.tsv), from the same
  runs. A row is what the regions of one name add to a statement's relation, and a statement's rows
  sum to its relation's counts.
- **The hash calls of those statements** are
  [`estimates/zakura-hash-calls.tsv`](../../../ragu-pcs/estimates/zakura-hash-calls.tsv), from the
  same runs. A row is the calls of one kind on messages of one length, with the bits of the binary
  relation that they add, or each compression by itself.

```
scripts/zakura-sizes.sh build CLONE
scripts/zakura-sizes.sh count CLONE DIRECTORY
scripts/zakura-sizes.sh table DIRECTORY > estimates/zakura-sizes.tsv
scripts/zakura-sizes.sh map CLONE > estimates/zakura-policy-map.tsv
scripts/zakura-sizes.sh relation CLONE RELATION
scripts/zakura-sizes.sh relation-table RELATION > estimates/zakura-relation-counts.tsv
scripts/zakura-sizes.sh census-table RELATION > estimates/zakura-census.tsv
scripts/zakura-sizes.sh hash-table RELATION > estimates/zakura-hash-calls.tsv
```

`build` and `count` take the variants to do after their other arguments, so that the four can run
side by side.

- **The times with each hash and each depth** are
  [`estimates/zakura-bench.tsv`](../../../ragu-pcs/estimates/zakura-bench.tsv).
- **The times of the statement with Bonsai Lite auth** beside the plain one of its size, at 2, 5,
  and 7 notes, are
  [`estimates/zakura-ijs-with-bonsai-lite-bench.tsv`](../../../ragu-pcs/estimates/zakura-ijs-with-bonsai-lite-bench.tsv).
- **The times of a statement at larger layouts than its own**, and under the other statement's
  second fold, are
  [`estimates/zakura-layout-bench.tsv`](../../../ragu-pcs/estimates/zakura-layout-bench.tsv).
- **Synthesis apart from proving**, for each statement that the first two tables time with the
  repository's own hash and depth, is
  [`estimates/zakura-synthesis.tsv`](../../../ragu-pcs/estimates/zakura-synthesis.tsv).

All four are written by [`scripts/zakura-bench.sh`](../../../ragu-pcs/scripts/zakura-bench.sh)
through [`scripts/zakura-bench.py`](../../../ragu-pcs/scripts/zakura-bench.py). A table is rounds of
50 measured proofs for each of its benchmarks, on one worker, with the rounds in alternating order.
The builds of the first two tables' statements at 2 and 5 notes do not set the flag for other sizes.
So the repository's own variant is checked against the key digests that the repository pins. The
statements at 7 notes and the larger layouts need that flag, and take the binaries of
`scripts/zakura-sizes.sh build CLONE blake2s-32`. The table of synthesis is from runs of their own
with the prover's trace on. The trace has a line before a proof's synthesis and one after it, each
with the time of day, and the table has the time between the two.

```
scripts/zakura-bench.sh build CLONE
scripts/zakura-bench.sh run CLONE HASHES 1 hashes forward 50
scripts/zakura-bench.sh run CLONE HASHES 2 hashes reverse 50
scripts/zakura-bench.sh run CLONE HASHES 3 hashes forward 50
scripts/zakura-bench.sh run CLONE HASHES 4 hashes reverse 50
scripts/zakura-bench.sh table HASHES > estimates/zakura-bench.tsv
scripts/zakura-bench.sh run CLONE AUTH 1 ijs-with-bonsai-lite forward 50
scripts/zakura-bench.sh run CLONE AUTH 2 ijs-with-bonsai-lite reverse 50
scripts/zakura-bench.sh run CLONE AUTH 3 ijs-with-bonsai-lite forward 50
scripts/zakura-bench.sh run CLONE AUTH 4 ijs-with-bonsai-lite reverse 50
scripts/zakura-bench.sh run CLONE AUTH 1 seven-notes forward 50
scripts/zakura-bench.sh run CLONE AUTH 2 seven-notes reverse 50
scripts/zakura-bench.sh run CLONE AUTH 3 seven-notes forward 50
scripts/zakura-bench.sh run CLONE AUTH 4 seven-notes reverse 50
scripts/zakura-bench.sh table AUTH > estimates/zakura-ijs-with-bonsai-lite-bench.tsv
scripts/zakura-bench.sh run CLONE LAYOUT 1 layout-up forward 50
scripts/zakura-bench.sh run CLONE LAYOUT 2 layout-up reverse 50
scripts/zakura-bench.sh run CLONE LAYOUT 3 layout-up forward 50
scripts/zakura-bench.sh table LAYOUT > estimates/zakura-layout-bench.tsv
scripts/zakura-bench.sh run CLONE SYNTHESIS 1 synthesis forward 50
scripts/zakura-bench.sh run CLONE SYNTHESIS 2 synthesis reverse 50
scripts/zakura-bench.sh synthesis-table SYNTHESIS > estimates/zakura-synthesis.tsv
```

The rounds of the first two tables were run with the patches `0001` to `0009` applied, before the
tenth was written. The tenth changes nothing unless its variable is set in the environment. The last
three were written after every round of the first three tables. They only count and print. The
rounds at 7 notes were run after the four rounds of the other two sizes, and not among them. The
third table is of three rounds. A fourth began as the machine woke from sleep, ran up to 6% fast,
and was left out. The table of synthesis is of two rounds. They were run with every patch applied.

### The earlier measurement

`HINOKI_EARLIER` and `HINOKI_EARLIER_VERIFY_STAGE_MS` are typed from runs at the earlier revision,
with the patches [`scripts/patches/halo2/0001-*`](../../../ragu-pcs/scripts/patches/halo2/) to
`0003-*` and [`scripts/patches/orchard/0002-*`](../../../ragu-pcs/scripts/patches/orchard/) to
`0004-*`. The first of each directory time synthesis apart from proving and report the process's
peak memory; halo2's third times the verifier's stages. The others, a census and a row count read
from the environment, are of analyses that the later revision's table and census have replaced.

- **The times, the proof's size, and the circuit's counts.** In the orchard clone, with each patch
  applied, on mains with nothing else running:

  ```
  RUSTFLAGS='-C target-cpu=native' cargo +1.97.1 bench \
      --features recovery-circuit --bench recovery --no-run
  RAYON_NUM_THREADS=1 caffeinate -i -s /usr/bin/time -l target/release/deps/recovery-* --bench
  ```

  The benchmark builds the key, which prints the compiled relation's counts and the binary
  relation's, and then makes a warm-up proof and ten measured ones, printing each one's bytes and
  its times to synthesize, to prove, and to decode and verify.
- **The times with the field's arithmetic in assembly** are the same with
  `--features pasta_curves/asm` added to the build.
- **The stages' times** are from one more run, traced, read by `scripts/hinoki-stages.py`:

  ```
  RAYON_NUM_THREADS=1 HALO2_FULL_BITZ_TRACE=1 HALO2_BITZ_OPENING_TIMINGS=1 \
      target/release/deps/recovery-* --bench 2>&1 | python hinoki-stages.py
  ```
- **The verifier's stages** are the medians over the ten measured proofs of one more run:

  ```
  RAYON_NUM_THREADS=1 HALO2_BITZ_VERIFY_TIMINGS=1 caffeinate -i -s \
      target/release/deps/recovery-* --bench 2>&1 | grep '^bitz_verify'
  ```

### The replay

- **The check of the rates** is a replay of the archived benchmark, at the orchard and
  halo2 revisions that `HINOKI_REPLAY` in the model names:
  [`scripts/hinoki-replay.sh`](../../../ragu-pcs/scripts/hinoki-replay.sh). Its `build` exports
  the archived revision from a clone of the pull request's branch into a new directory, pins Halo 2
  as the archived replay does, and compiles. Its `bench`, on mains with nothing else
  running, proves the Action circuit and the earlier recovery circuit at their own profiles on one
  thread, prints the relations' counts and the medians of the stages, and compares every proof with
  the reference table of lengths and digests. Its `sweep` proves the two at other
  opening profiles, ten measured proofs each, and writes
  [`estimates/hinoki-profiles.tsv`](../../../ragu-pcs/estimates/hinoki-profiles.tsv) through
  [`scripts/hinoki-profiles.py`](../../../ragu-pcs/scripts/hinoki-profiles.py); the model reads
  that table, and sets it against the earlier measurement's rates (`HINOKI_EARLIER_RATES`):

  ```
  scripts/hinoki-replay.sh build ORCHARD_CLONE DIRECTORY
  caffeinate -i -s scripts/hinoki-replay.sh bench ORCHARD_CLONE DIRECTORY
  caffeinate -i -s scripts/hinoki-replay.sh sweep ORCHARD_CLONE DIRECTORY \
      > estimates/hinoki-profiles.tsv
  ```

## The 𝔽₂ family

[`frib_optimizer.py`](../../../ragu-pcs/frib_optimizer.py) is the tracked port of Ulrich Haböck's
FRI-Binius proof-size optimizer and runs inside the model. Its calibration (`FRIB_MEASURED_MS`) and
Flock's throughput and shares are typed from the two papers.

## BitZ

`BITZ_MEASURED` is the proof of concept's own benchmark on one thread, by
[`scripts/bitz-st-sweep.sh`](../../../ragu-pcs/scripts/bitz-st-sweep.sh), after
`scripts/bitz-rerun.sh build`:

- `scripts/bitz-st-sweep.sh st 22-29 udrg:1:4:128 udrg:3:4:128` for the unique-decoding
  configurations, rates 1/2 and 1/8 at 128 bits; and
- with the patch under `scripts/patches/bitz/` applied by `git am` and the build repeated,
  `scripts/bitz-st-sweep.sh st 22-28 beep:custom:1:4:128` and so on to `beep:custom:6:4:128`, for
  the configurations derived from BEEP, rates 1/2 to 1/64.

Then `python scripts/bitz-summary.py work/bitz-out/st/sweep-*.log` gives the table of commit,
grand-product, Ligerito and verifier times and proof bytes. `BITZ_QUERIES` are the per-level query
counts of each run's resolved configuration, which its `RESULT` line carries hex-encoded.

The script sets `RAYON_NUM_THREADS=1`. The benchmark's `--threads 1` sizes only its main thread
pool, and the library's Merkle trees, encoder, combine step and lincheck fold hop onto a second
pool of every core unless that variable is set. The script also refuses to start on battery power
where it can tell. [`scripts/bitz-pcs-sweep.sh`](../../../ragu-pcs/scripts/bitz-pcs-sweep.sh) and
[`scripts/bitz-overnight.sh`](../../../ragu-pcs/scripts/bitz-overnight.sh) are earlier sweeps of
the same benchmark that do not set the variable; their times are not used.

`BITZ_SHAPE_ROWS` is the same benchmark at one length in several shapes of its grid of bits, for
the comparison of its product trees with Hinoki's:
[`scripts/bitz-shape.sh`](../../../ragu-pcs/scripts/bitz-shape.sh) writes
[`estimates/bitz-shapes.tsv`](../../../ragu-pcs/estimates/bitz-shapes.tsv), which the model reads.
Hinoki's side of that comparison is the rows of its own sweep with fewer rows in the matrix.

```
scripts/bitz-shape.sh run 23 18 17 16 15 14 13 > estimates/bitz-shapes.tsv
```

The patch is a diagnostic, not a sound configuration: it lets the Johnson profile run at a 128-bit
target by dropping three checks, which the model's comment on `BITZ_MEASURED` lists. It quotes
lines of the proof of concept, which is MIT-licensed, and of its vendored flock-mod, which is MIT
or Apache-2.0.

## Kishu

`BOOL_CHECK` holds the Booleanity draft's measured reduction (prover and verifier times, payloads,
the Booleanity projection's scan). [`spike/`](../../../ragu-pcs/spike/) models the protocol and is
not a source of page numbers.

The figure of a transaction's nodes, steps, merges, and fold, on the page [What Kishu Is Made
Of](kishu/made-of.md), is an inline SVG that
[`scripts/structure-figure.py`](../../../ragu-pcs/scripts/structure-figure.py) draws. Its layout,
its title, and the description that a screen reader gives are in the script.
`python scripts/structure-figure.py --write` rewrites the figure in the page, and without `--write`
the script fails when the page's figure is not the one that it draws. The book build runs that
check.

## Flock-Akita

`BINARY_MEASURED` is the Akita development branch's measurement of an opening over a binary field
(LayerZero-Labs/akita#285, `scripts/binary-full-size.sh` there at 8046b4cd2, the P128 root), typed.

## The applications

The recovery circuit's and the Merkle path's costs in each arithmetization (`RECOVERY_*`,
`RECOVERY_PATH_*`, `BOOL_*`) are derived in the model's comments from ZIP 2005's cost section and
the arithmetizations' own gate costs; Tachyon's nodes are the measured circuits above. Nothing
external is needed beyond the gate probe.

## CAPSS

`CAPSS_*` are the CAPSS paper's Tables 2, 3, and 6, typed; the CAPSS page's Kishu estimates
apply the model's Poseidon and digit costs to them.

## The sampler

`MASK_SAMPLE_NS` and its companions are
[`scripts/sampler-bench.c`](../../../ragu-pcs/scripts/sampler-bench.c)'s measurement: build it with
`clang -O3 -o work/sampler-bench scripts/sampler-bench.c -lm` and run `work/sampler-bench 22 32 22.9
aes` and `work/sampler-bench 22 32` on one core of an idle machine on mains, three times each, and
take the medians of the whole-path and randomness-alone lines. The `aes` form needs macOS
(CommonCrypto); the ChaCha20 form is portable.

## The carry-less multiplication

`GF128_MEASURED_NS` is [`scripts/clmul-bench.c`](../../../ragu-pcs/scripts/clmul-bench.c)'s
measurement of a GF(2^128) multiplication by PMULL against the model's word multiplication: build it
with `cc -O3 -mcpu=native -DCHAINS=16 -o work/clmul-bench scripts/clmul-bench.c` and run
`work/clmul-bench` on one core of an idle Apple Silicon machine on mains; take the GF(2^128) line's
nanoseconds. The chain count sets how many independent multiplications are in flight, and the
Goldilocks line is a scalar reference whose own rate is below the page's 3e9 a second.

## The notes' own tables

The tables in [`pasta-proof-size.md`](../../../ragu-pcs/pasta-proof-size.md) §3, §3.1, §6.2 and §6.3
are the planner's figures from
[`estimates/catalog-reprice.tsv`](../../../ragu-pcs/estimates/catalog-reprice.tsv) and
[`estimates/reprice-*.tsv`](../../../ragu-pcs/estimates/), which
[`scripts/akita-pasta-estimates.sh`](../../../ragu-pcs/scripts/akita-pasta-estimates.sh) writes; the
Pedersen figures there are [`ragu-size-model.py`](../../../ragu-pcs/ragu-size-model.py)'s. The
figures that the model also computes carry markers and refill with `--fill`.

## The Lean verifier fixtures

The files named `Fixture.lean` under
[`PQZcash/Hinoki/Fixtures/`](../../../PQZcash/Hinoki/Fixtures/) are generated. Each is one run of
Hinoki's Rust verifier on the Recovery proof, written by halo2's exporter through a test driver in
orchard.
[`scripts/regenerate-fingerprint-fixtures.sh`](../../../scripts/regenerate-fingerprint-fixtures.sh)
regenerates them from the orchard and halo2 commits that it pins and compares them with the
committed files byte for byte, and `--update` writes them in place. The fixtures workflow runs the
script in CI, and
[`scripts/check_fixture_manifest.sh`](../../../scripts/check_fixture_manifest.sh) checks each
committed file against its digest in `MANIFEST.tsv`.
[`PROVENANCE.md`](../../../PQZcash/Hinoki/Fixtures/PROVENANCE.md) has the pins, the driver of each
capture, and how to move a pin.

The exporter writes a plain Lean file, and the files of this package are modules. The script gives
each regenerated capture the header of a module before it compares or writes it: `module` after the
exporter's first line, a `public import` for each `import`, and an exposed public section around the
rest. The rule does not look at the capture.

## The BLAKE3 known answers

The known answers in [`PQZcash/Hash/Blake3.lean`](../../../PQZcash/Hash/Blake3.lean) are not
generated. They are an example of the BLAKE3 Internet-Draft, test vectors of the reference
implementation, and one output of the `blake3` crate, written into the file, where the kernel
compares them with what the Lean BLAKE3 computes.
[`scripts/check-blake3-known-answers.py`](../../../scripts/check-blake3-known-answers.py) computes
each of them again with a transcription of the draft's pseudocode into Python, and CI runs it.
With `--official` and the path of the reference implementation's `test_vectors.json`, it also
checks that transcription against every one of those test vectors.

## The layouts of a Hinoki key

The layouts in [`PQZcash/Hinoki/Layout.lean`](../../../PQZcash/Hinoki/Layout.lean) and the
parameters of the opening in
[`PQZcash/Hinoki/Beep/Policy.lean`](../../../PQZcash/Hinoki/Beep/Policy.lean) are not generated
either. They follow halo2's key generation, which the specification gives no formula for.
[`scripts/check-layouts-against-halo2.py`](../../../scripts/check-layouts-against-halo2.py)
compares them with halo2's own functions. It fetches halo2 at the commit that the fixtures' script
pins, cuts the functions by name, compiles them unchanged but for their visibility, and has them
recompute every case that
[`LayoutCases.lean`](../../../PQZcash/Hinoki/Fixtures/LayoutCases.lean) prints. The fixtures
workflow runs it in CI.
