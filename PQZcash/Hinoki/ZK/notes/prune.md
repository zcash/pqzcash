# Prune log

Backup of the state before the prune, a local archive not in this PR:
`pqzcash-zk-backup-2026-12-25-pre-prune.tar.zst`, next to the repository
(`PQZcash/Hinoki/ZK`, `PQZcash.lean`, `PQZcash/TrustBoundary.lean`).
Recover one file, from the root of the repository:
`tar -I zstd -xf ../pqzcash-zk-backup-2026-12-25-pre-prune.tar.zst PQZcash/Hinoki/ZK/<File>.lean`

Roots: `RecoveryFinal`, `RecoveryFinalComplete`, `RecoveryFinalCompleteTier2`,
`RecoveryAtInstance`, `RecoveryAtInstancePublish`, `RealPassWork`, `RoundsToy`, `TraceBasis`,
`CoinFree*`, `Prune*`.

Before: 268 `.lean` files, 125803 lines.

## Status

- [x] stage 1: files outside the import closure of the roots (verified by script).
- [x] stage 2: dead declarations; the tool reports nothing dead.
- [x] stage 2b: comments in kept files and in `TrustBoundary.lean` that named deleted things.
- [x] check that nothing kept changed (see below).
- [x] final build and checks.

## Counts

| | before | after stage 1 | after |
|---|---|---|---|
| `.lean` files under `ZK/` | 268 | 248 | 226 |
| lines of these files | 125803 | 119289 | 82004 |
| modules built (all targets) | 301 | 281 | 259 |
| endpoints pinned (census, whole repository) | 566 | 545 | 234 |

Files that another agent added while this ran (`CoinFreeCantor*.lean`) are not counted.

## Files deleted in stage 1

`ClaimToy`, `CompactSToy`, `InteractiveToy`, `Level0Toy`, `LevelToy`, `PeelToy`, `Toy`, `RetryToy`,
`OpenLast`, `RecoveryRomWorkPallas`, `RecoveryRomWorkMini`, `RecoveryRomFullMini`,
`RecoveryRomPlain`, `RecoveryRomPlainPallasMini`, `BridgeRunCompact`, `RecoveryCompactMini`,
`RecoveryRetryMini`, `ClaimMiniSteps`, `ClaimMini`, `GoodCheckExample`.

## Files deleted whole in stage 2

`BridgeRows`, `BridgeRowsMini`, `BridgeRunMini`, `ChunkHalted`, `GateMini`, `GateRomMini`,
`GoodProbFinalRom`, `PallasRom`, `PallasRomOpen`, `PlacementSTrees`, `RecoveryRomChains`,
`RecoveryRomChainsMini`, `RecoveryRomFullPallas`, `RecoveryRomOpenMini`, `RecoveryRomRows`,
`RecoveryRomRun`, `RecoveryRomRunMini`, `RecoveryRomRustMini`, `RecoveryRomSeeded`,
`RecoveryRounds`, `RecoverySourceMini`, `Round`.

## Declarations removed in stage 2

1795 user-written declarations: 221 in the files deleted whole and 1574 in kept files. Local
notations, `variable` lines, headings and sections that became unused or empty went with them and
are not counted. A kept file that is not in this list lost no declaration.

`Compose` 118, `RecoveryRomMiniCheck` 63, `Fold` 60, `PallasRowsMini` 55, `RootRowsMini` 50,
`OpenWorkLayout` 46, `Blake3Chains` 37, `FiatShamirTrees` 37, `FiatShamirWork` 34, `Novel` 34,
`RecoveryRomMini` 34, `Mask` 32, `Retry` 30, `LeavesTrees` 27, `Stage` 27, `Trace` 25, `Ideal` 24,
`RecoveryCompact` 20, `FiatShamir` 19, `Work` 19, `RealPassPallasMini` 18, `Trees` 18, `Covers`
17, `PallasRunMini` 16, `RecoverySource` 16, `RustDecoderBias` 16, `Schedule` 16,
`FiatShamirTreesBridge` 15, `Sampling` 15, `Blake3Trees` 14, `Blake3TreesBridge` 14, `ForgetLoop`
14, `RealPassMini` 14, `RecoveryRom` 14, `Xor` 14, `FiatShamirOpenBridge` 13, `BridgeRunRecovery`
12, `JointView` 12, `FiatShamirTry` 11, `Game` 11, `RecoveryCompleteFree` 11, `RecoveryRomOpen`
11, `GoodProbExtra` 10, `GoodProbFinal` 10, `NovelRows` 10, `Pins` 10, `Prefix` 10,
`RecoveryCompleteTier2` 10, `CompactSBridge` 9, `FiatShamirRetry` 9, `Disclosures` 8,
`FiatShamirForget` 8, `Interactive` 8, `Program` 8, `RecoveryComplete` 8, `RecoveryPolicyBits` 8,
`RecoveryRomFullRust` 8, `Triple` 8, `RecoveryRetry` 7, `SaltSeed` 7, `TablesMini` 7, `Uniform` 7,
`Blake3Open` 6, `ClaimChain` 6, `GoodProbRecovery` 6, `NovelCoins` 6, `ProductTree` 6,
`RankCheckComplete` 6, `RecoverySites` 6, `RootRows` 6, `SearchTapeOverflow` 6, `ShadowParts` 6,
`Blake3ChainsBridge` 5, `Blake3Work` 5, `BridgeRunLayout` 5, `FingerprintRows` 5, `Level0` 5,
`Peel` 5, `PlacementSRounds` 5, `PlacementSColumns` 5, `RecoveryAtWorkBound` 5, `RecoveryRomFullLoop`
5, `RecoveryRomPass` 5, `RecoveryRomRetry` 5, `RecoveryRomRustPass` 5, `ShadowUnread` 5, `SimRun`
5, `WorkSchedule` 5, `Blake3OpenLayout` 4, `Blake3WorkRetry` 4, `Checks` 4, `Claim` 4,
`FiatShamirOpenRounds` 4, `GoodProbAssembled` 4, `Level` 4, `NovelCheckMini` 4, `PallasRecovery`
4, `Rounds` 4, `ShadowFree` 4, `Blake3OpenWork` 3, `GateData` 3, `GoodCheck` 3, `GoodProbH2Novel`
3, `GoodProbHeader` 3, `GoodProbRank` 3, `HeaderSampled` 3, `RecoveryRomFull` 3,
`RecoveryRomFullPallasMini` 3, `RecoveryRomFullWorkMini` 3, `RecoveryRomFullWorkPallasMini` 3,
`RecoveryRomWork` 3, `RecoveryRomWorkComplete` 3, `Blake3Format` 2, `Blake3OpenBridge` 2,
`ClaimLocal` 2, `ClaimTables` 2, `CompactS` 2, `CompactSDecode` 2, `FiatShamirOpenRun` 2,
`GoodProbScalarBound` 2, `GoodS` 2, `LayoutS` 2, `PallasLayout` 2, `PositionsLoop` 2,
`PrefixRoundsS` 2, `RealPass` 2, `RecoveryAt` 2, `RecoveryAtWorkComplete` 2,
`RecoveryAtWorkCompleteFree` 2, `RecoveryAtWorkCompleteTier2` 2, `RecoveryBridge` 2,
`RecoveryPins` 2, `RecoveryRomRust` 2, `RecoveryRomWorkPlainMini` 2, `RecoveryS` 2, `RootGuess` 2,
`SearchTape` 2, `SearchTapeComplete` 2, `ShadowFreeRust` 2, `WorkChains` 2, `Blake3Forget` 1,
`FiatShamirBridge` 1, `FiatShamirHalt` 1, `FiatShamirOpen` 1, `GoodCheckCompact` 1,
`GoodProbLevelRecovery` 1, `GoodProbRom` 1, `LoopCap` 1, `MaskedLanes` 1, `OpenWorkChains` 1,
`OpenWorkRounds` 1, `PallasRows` 1, `PositionsLoopLaw` 1, `PositionsLoopSqueeze` 1, `RecoveryBase`
1, `RecoveryRomFullWorkPallas` 1, `RecoveryRomSqueeze` 1, `ColumnSlices` 1, `RustDecoder` 1,
`RustDecoderLaw` 1, `SaltSeedOpen` 1, `SqueezeRounds` 1.

## Declarations the term graph called dead and that were kept

Used by `simp`, `dsimp` or `rfl` steps of kept proofs, which leave no trace in the proof term.
Forced live after a failed build: `continueWith_abort`, `NovelRows.typeFun_apply`,
`Result.mapAbort_done`, `Result.mapAbort_abort`, `Result.map_abort`, `Result.bind_abort`. Kept
because the source of a kept proof names them: `Fold.halfSum_apply`, `Fold.pairDual_apply`,
`Fold.pairTensor_apply`, `GoodProb.cubeTable_apply`, `LayoutS.coord_apply`, `Novel.S_zero`,
`RankCheck.vec_cons_succ`, `RankCheck.vec_cons_zero`, `Recovery.dotMap_apply`, `coinsOf_nil`.

## What was checked

Against the backup, the text of every kept file outside comments differs by deletions and by
`public import` lines only. The kept constants (6891 without auxiliary ones) have the same kind
and refer to the same constants of `ZK/` in type and value as before, and there is no new
constant. The types were not compared as terms.

## Endpoint-marked theorems removed

333 theorems under `ZK/` whose names carry `_capstone`, `_error_bound`, `_prob_le` or
`_finite_security` in the sense of `scripts/check_endpoint_census.sh`, by module (namespace
`PQZcash.Hinoki.ZK` left out). 224 remain.

- `Blake3Chains`: `blake3_chains_fiatShamir_open_forget_error_bound`,
  `blake3_chains_fiatShamir_open_run_forget_error_bound`.
- `Blake3ChainsBridge`: `blake3_chains_rounds_fiatShamir_open_run_forget_error_bound`,
  `blake3_rules_rounds_fiatShamir_open_forget_error_bound`,
  `blake3_rules_rounds_fiatShamir_open_run_forget_error_bound`.
- `Blake3Forget`: `blake3_fiatShamir_forget_error_bound`.
- `Blake3Format`: `blake3_fiatShamir_try_error_bound`.
- `Blake3Open`: `blake3_fiatShamir_open_forget_error_bound`.
- `Blake3OpenBridge`: `blake3_rounds_fiatShamir_open_forget_error_bound`,
  `blake3_rounds_fiatShamir_open_run_forget_error_bound`.
- `Blake3OpenLayout`: `blake3_layout_fiatShamir_open_forget_error_bound`,
  `blake3_layout_fiatShamir_open_run_forget_error_bound`.
- `Blake3OpenWork`: `blake3_layout_fiatShamir_open_work_forget_error_bound`,
  `blake3_layout_fiatShamir_open_work_run_forget_error_bound`, `hinoki_compact_overflow_prob_le`.
- `Blake3Trees`: `blake3_fiatShamir_trees_forget_error_bound`.
- `Blake3TreesBridge`: `blake3_rounds_fiatShamir_trees_forget_error_bound`.
- `Blake3WorkRetry`: `blake3_fiatShamir_work_forget_error_bound`.
- `BridgeRows`: `Recovery.recovery_bridge_compact_successOnly_hvzk_capstone`,
  `Recovery.recovery_bridge_ideal_hvzk_capstone`.
- `BridgeRunRecovery`: `Recovery.recovery_built_bridge_ideal_hvzk_capstone`,
  `Recovery.recovery_packed_bridge_ideal_hvzk_capstone`.
- `Claim`: `Recovery.recovery_replay_ideal_hvzk_capstone`.
- `ClaimLocal`: `Recovery.recovery_replay_steps_ideal_hvzk_capstone`.
- `ClaimTables`: `Recovery.recovery_tables_ideal_hvzk_capstone`.
- `CompactS`: `CompactS.placementS_goodS_late_checked_hvzk_capstone`,
  `CompactS.placementS_late_checked_retry_hvzk_capstone`.
- `CompactSBridge`: `CompactS.placementS_interleaved_successOnly_hvzk_capstone`,
  `CompactS.placementS_rounds_fiatShamir_halt_forget_error_bound`,
  `Interactive.staged_interleaved_successOnly_hvzk_capstone`,
  `Interactive.staged_rounds_fiatShamir_halt_forget_error_bound`.
- `CompactSDecode`: `Interactive.staged_decoded_fiatShamir_halt_forget_error_bound`.
- `CompactSToy`: `CompactSToy.toy_late_checked_hvzk_capstone`,
  `CompactSToy.toy_zmod2_late_checked_hvzk_capstone`.
- `Compose`: `ComposeDemo.demo_ideal_hvzk_capstone`, `ComposeDemo.demo_simulated_capstone`,
  `ComposeDemo.demo_stage_hvzk_capstone`, `Round.coinStage_hvzk_capstone`,
  `Segment.simulated_capstone`, `Triple.operandsCoinStage_hvzk_capstone`.
- `FiatShamir`: `fiatShamir_chain_error_bound`, `fiatShamir_error_bound`,
  `fiatShamir_statisticalHVZK_error_bound`, `fsHybrid_fail_prob_le`.
- `FiatShamirBridge`: `rounds_fiatShamir_halt_forget_error_bound`.
- `FiatShamirForget`: `fiatShamir_forget_error_bound`, `fsForgetSimGame_exhaust_prob_le`,
  `fsTryRealGame_forget_exhaust_prob_le`, `fsTrySimGame_views_fail_prob_le`.
- `FiatShamirHalt`: `fsHaltRealGame_forget_exhaust_prob_le`.
- `FiatShamirOpen`: `fsOpenRealGame_exhaust_prob_le`.
- `FiatShamirOpenBridge`: `rounds_fiatShamir_open_forget_error_bound`.
- `FiatShamirOpenRounds`: `rounds_view_fiatShamir_open_forget_error_bound`.
- `FiatShamirOpenRun`: `blake3_fiatShamir_open_run_forget_error_bound`,
  `rounds_fiatShamir_open_run_forget_error_bound`.
- `FiatShamirRetry`: `fiatShamir_retry_error_bound_of_leaves`, `fsHybrid_retry_fail_prob_le`,
  `fsRetry_leaves_one_error_bound`.
- `FiatShamirTrees`: `delayedOpen_fail_prob_le`, `fiatShamir_trees_forget_error_bound`,
  `fsForget₂_views_fail_prob_le`, `fsTreesHybrid_retry_fail_prob_le`,
  `fsTreesRealGame_exhaust_prob_le`, `fsTreesRealGame_views_error_bound`,
  `fsTreesSimGame_exhaust_prob_le`, `treesGame_views_fail_prob_le`.
- `FiatShamirTreesBridge`: `rounds_fiatShamir_trees_forget_error_bound`.
- `FiatShamirTry`: `fiatShamir_try_error_bound`, `fsTryHybrid_retry_fail_prob_le`,
  `fsTryRealGame_exhaust_prob_le`, `fsTryRealGame_views_error_bound`,
  `fsTrySimGame_exhaust_prob_le`.
- `FiatShamirWork`: `fiatShamir_work_forget_error_bound`, `fsWorkHybrid_retry_fail_prob_le`,
  `fsWorkRealGame_exhaust_prob_le`, `fsWorkRealGame_views_error_bound`,
  `workForget_views_fail_prob_le`, `workGame_views_fail_prob_le`.
- `GateData`: `Recovery.recovery_key_pallas_rom_full_rust_data_run_successOnly_finite_security`.
- `GateRomMini`: `GateNvMini.exists_gm_rom_full_rust_run_successOnly_finite_security`,
  `GateNvMini.gm_rom_full_rust_run_successOnly_finite_security`.
- `GoodCheckCompact`: `CompactS.placementS_goodCheck_late_checked_hvzk_capstone`.
- `GoodProbAssembled`: `GoodProb.recovery_goodCheck_fail_extra_prob_le`,
  `Recovery.recovery_checkOf_fail_prob_le`, `Recovery.recovery_rom_check_fail_prob_le`,
  `Recovery.rom_check_fail_close_prob_le`.
- `GoodProbExtra`: `GoodProb.extra_prob_le`, `GoodProb.recovery_extra_prob_le`.
- `GoodProbFinal`: `GoodProb.rankCheck_fail_prob_le`,
  `GoodProb.recovery_goodCheck_fail_beta128_prob_le`,
  `GoodProb.recovery_goodCheck_fail_level₁_prob_le`,
  `GoodProb.recovery_goodCheck_fail_pins_level₁_prob_le`,
  `GoodProb.recovery_h2Check_fail_pins_prob_le`, `GoodProb.recovery_h2Check_fail_prob_le`,
  `Recovery.checkOf_fail_level₁_prob_le`, `Recovery.recovery_compact_exhaustion_level₁_prob_le`.
- `GoodProbFinalRom`: `Recovery.rom_check_fail_level₁_prob_le`.
- `GoodProbH2Novel`: `GoodProb.h2Check_fail_prob_le`, `GoodProb.h2_fail_prob_le`.
- `GoodProbHeader`: `Recovery.checkOf_fail_header_prob_le`,
  `Recovery.recovery_compact_exhaustion_header_prob_le`, `Recovery.rom_check_fail_header_prob_le`.
- `GoodProbLevelRecovery`: `Recovery.recovery_checkOf_fail_indep_prob_le`.
- `GoodProbRank`: `GoodProb.goodCheck_structLow_fail_pins_prob_le`,
  `GoodProb.goodCheck_structLow_fail_prob_le`, `GoodProb.goodS'_fail_prob_le`.
- `GoodProbRecovery`: `GoodProb.recovery_goodCheck_fail_pins_prob_le`,
  `GoodProb.recovery_goodCheck_fail_prob_le`,
  `Recovery.recovery_compact_exhaustion_goodCheck_prob_le`.
- `GoodProbScalarBound`: `GoodProb.recovery_scalarCheck_fail_pins_prob_le`,
  `GoodProb.recovery_scalarCheck_fail_prob_le`.
- `HeaderSampled`: `RustDecoder.recovery_points_check_fail_indep_prob_le`,
  `RustDecoder.recovery_sampled_check_fail_indep_prob_le`.
- `Ideal`: `ideal_opening_hvzk_capstone`, `ideal_opening_tape_hvzk_capstone`.
- `Interactive`: `interactive_checked_hvzk_capstone`, `interactive_checked_hvzk_error_bound`,
  `interactive_hvzk_error_bound`, `interactive_hvzk_error_bound_of_reachable`,
  `interactive_pin_check_error_bound`, `interactive_statistical_hvzk_error_bound`.
- `InteractiveToy`: `InteractiveToy.toy_baseline_error_bound`,
  `InteractiveToy.toy_checked_hvzk_capstone`, `InteractiveToy.toy_ideal_hvzk_capstone`,
  `InteractiveToy.toy_late_checked_hvzk_capstone`.
- `JointView`: `two_call_hvzk_error_bound`, `two_call_hvzk_error_bound_of_reachable`.
- `LeavesTrees`: `delayedCont₂_bad_prob_le`, `delayedLeaves₂_cache_error_bound`,
  `honestLoop₂_cache_error_bound`, `honestLoop₂_twoPhase_error_bound`.
- `Mask`: `Mask.gate_rounds_hvzk_capstone`, `Mask.lin_rounds_hvzk_capstone`,
  `Mask.mask_publicCoin_hvzk_capstone`, `Mask.mask_seq_hvzk_capstone`,
  `Mask.mask_tapes_hvzk_capstone`.
- `OpenWorkLayout`: `blake3_work_layout_fiatShamir_open_forget_error_bound`,
  `blake3_work_layout_fiatShamir_open_run_forget_error_bound`.
- `OpenWorkRounds`: `blake3_work_weave_fiatShamir_open_run_forget_error_bound`.
- `PallasLayout`: `Recovery.recovery_pallas_ideal_hvzk_capstone`.
- `PallasRecovery`: `Recovery.recovery_key_pallas_ideal_hvzk_capstone`,
  `Recovery.recovery_key_pallas_rom_open_run_successOnly_finite_security`,
  `Recovery.recovery_pallas_built_rom_open_run_successOnly_finite_security`.
- `PallasRom`: `Recovery.recovery_pallas_rom_successOnly_finite_security`.
- `PallasRomOpen`: `Recovery.recovery_pallas_batched_rom_successOnly_finite_security`,
  `Recovery.recovery_pallas_rom_open_run_successOnly_finite_security`.
- `PlacementSRounds`: `CompactS.placementS_decoded_fiatShamir_halt_forget_error_bound`,
  `CompactS.placementS_decoded_successOnly_hvzk_error_bound`,
  `CompactS.placementS_zeroStop_successOnly_hvzk_error_bound`.
- `PlacementSTrees`: `CompactS.placementS_decoded_fiatShamir_trees_forget_error_bound`,
  `Interactive.staged_decoded_fiatShamir_trees_forget_error_bound`.
- `PositionsLoop`: `blake3_loop_fiatShamir_open_forget_error_bound`,
  `blake3_loop_fiatShamir_open_run_forget_error_bound`.
- `PositionsLoopSqueeze`: `blake3_squeeze_loop_fiatShamir_open_run_forget_error_bound`.
- `Prefix`: `Recovery.recovery_schedule_ideal_hvzk_capstone`.
- `RealPassMini`:
  `NovelCheckMini.exists_nv_rom_full_rust_run_publishing_successOnly_finite_security`,
  `NovelCheckMini.exists_nv_rom_rust_run_publishing_successOnly_finite_security`.
- `RealPassPallasMini`:
  `GateNvMini.exists_gm_rom_full_rust_run_publishing_successOnly_finite_security`,
  `PallasNvMini.exists_pm_rom_full_rust_run_publishing_successOnly_finite_security`.
- `RecoveryAt`: `Recovery.recovery_at_model_rom_full_rust_run_successOnly_finite_security`,
  `Recovery.recovery_at_pallas_rom_full_rust_run_successOnly_finite_security`.
- `RecoveryAtWorkBound`: `Recovery.recovery_sites_error_bound_lower`,
  `Recovery.recovery_sites_numeric_error_bound_le`,
  `Recovery.recovery_sites_pallas_rom_full_work_plain_rust_run_numeric_successOnly_finite_security`.
- `RecoveryAtWorkComplete`: `Recovery.recovery_sites_model_attempt_fail_prob_le`,
  `Recovery.recovery_sites_pallas_rom_attempt_fail_prob_le`.
- `RecoveryAtWorkCompleteFree`: `Recovery.recovery_sites_model_attempt_fail_free_prob_le`,
  `Recovery.recovery_sites_pallas_rom_attempt_fail_free_prob_le`.
- `RecoveryAtWorkCompleteTier2`: `Recovery.recovery_sites_model_attempt_fail_tier2_prob_le`,
  `Recovery.recovery_sites_pallas_rom_attempt_fail_tier2_prob_le`.
- `RecoveryCompact`: `Recovery.recovery_compact_lateChecked_hvzk_capstone`,
  `Recovery.recovery_compact_sampled_successOnly_hvzk_error_bound`,
  `Recovery.recovery_compact_successOnly_hvzk_capstone`, `Recovery.recovery_ideal_hvzk_capstone`,
  `Recovery.recovery_placementS_sampled_successOnly_hvzk_prob_le`,
  `Recovery.recovery_placementS_successOnly_hvzk_capstone`.
- `RecoveryCompactMini`: `RecoveryCompactMini.mini_compact_successOnly_hvzk_capstone`.
- `RecoveryComplete`: `Recovery.recovery_at_model_attempt_fail_prob_le`,
  `Recovery.recovery_at_pallas_rom_exhaustion_prob_le`,
  `Recovery.recovery_pallas_sampled_attempt_fail_prob_le`,
  `Recovery.recovery_sampled_pallas_rom_exhaustion_prob_le`,
  `Recovery.recovery_sampled_pallas_rom_full_rust_run_successOnly_finite_security`.
- `RecoveryCompleteFree`: `Recovery.recovery_at_model_attempt_fail_free_prob_le`,
  `Recovery.recovery_at_pallas_rom_exhaustion_free_prob_le`,
  `Recovery.recovery_pallas_sampled_attempt_fail_free_prob_le`,
  `Recovery.recovery_sampled_pallas_rom_exhaustion_free_prob_le`,
  `RustDecoder.recovery_points_check_fail_free_prob_le`,
  `RustDecoder.recovery_rust_check_fail_free_prob_le`,
  `RustDecoder.recovery_sampled_check_fail_free_prob_le`.
- `RecoveryCompleteTier2`: `Recovery.recovery_at_model_attempt_fail_tier2_prob_le`,
  `Recovery.recovery_at_pallas_rom_exhaustion_tier2_prob_le`,
  `Recovery.recovery_pallas_sampled_attempt_fail_tier2_prob_le`,
  `Recovery.recovery_sampled_pallas_rom_exhaustion_tier2_prob_le`,
  `RustDecoder.recovery_points_check_fail_tier2_prob_le`,
  `RustDecoder.recovery_rust_check_fail_tier2_prob_le`,
  `RustDecoder.recovery_sampled_check_fail_tier2_prob_le`.
- `RecoveryRetry`: `Recovery.recovery_compact_exhaustion_prob_le`,
  `Recovery.recovery_compact_exhaustion_split_prob_le`,
  `Recovery.retrySimulator_exhaustion_prob_le`, `Retry.successOnly_exhaustion_prob_le`.
- `RecoveryRom`: `Recovery.recovery_rom_successOnly_finite_security`,
  `Recovery.recovery_rounds_successOnly_hvzk_error_bound`.
- `RecoveryRomChains`: `Recovery.recovery_model_rom_chains_run_successOnly_finite_security`,
  `Recovery.recovery_model_rom_rules_run_successOnly_finite_security`.
- `RecoveryRomChainsMini`:
  `RecoveryRomMini.exists_mini_rom_seeded_run_successOnly_finite_security`,
  `RecoveryRomMini.mini_rom_chains_run_successOnly_finite_security`,
  `RecoveryRomMini.mini_rom_seeded_run_successOnly_finite_security`.
- `RecoveryRomFull`: `Recovery.recovery_model_rom_full_run_successOnly_finite_security`.
- `RecoveryRomFullLoop`: `blake3_chains_squeeze_loop_fiatShamir_open_run_forget_error_bound`,
  `blake3_chains_squeeze_loop_seeded_open_run_forget_error_bound`,
  `blake3_rules_loop_fiatShamir_open_forget_error_bound`.
- `RecoveryRomFullMini`: `RecoveryRomMini.mini_rom_full_run_successOnly_finite_security`.
- `RecoveryRomFullPallas`:
  `Recovery.recovery_key_pallas_rom_full_run_successOnly_finite_security`,
  `Recovery.recovery_pallas_built_rom_full_run_successOnly_finite_security`,
  `Recovery.recovery_pallas_rom_full_run_successOnly_finite_security`.
- `RecoveryRomFullPallasMini`:
  `PallasNvMini.exists_pm_rom_full_rust_run_successOnly_finite_security`,
  `PallasNvMini.pm_rom_full_rust_run_successOnly_finite_security`.
- `RecoveryRomFullRust`: `NovelCheckMini.exists_nv_rom_full_rust_run_successOnly_finite_security`,
  `NovelCheckMini.nv_rom_full_rust_run_successOnly_finite_security`,
  `Recovery.recovery_key_pallas_rom_full_rust_run_successOnly_finite_security`,
  `Recovery.recovery_model_rom_full_rust_run_successOnly_finite_security`,
  `Recovery.recovery_pallas_rom_full_rust_run_successOnly_finite_security`.
- `RecoveryRomFullWorkMini`:
  `NovelCheckMini.exists_nv_rom_full_work_rust_run_successOnly_finite_security`,
  `NovelCheckMini.nv_rom_full_work_rust_run_successOnly_finite_security`.
- `RecoveryRomFullWorkPallas`:
  `Recovery.recovery_pallas_rom_full_work_rust_run_successOnly_finite_security`.
- `RecoveryRomFullWorkPallasMini`:
  `PallasNvMini.exists_pm_rom_full_work_rust_run_successOnly_finite_security`,
  `PallasNvMini.pm_rom_full_work_rust_run_successOnly_finite_security`.
- `RecoveryRomMini`: `RecoveryRomMini.exists_mini_rom_successOnly_finite_security`,
  `RecoveryRomMini.mini_rom_exhaustion_prob_le`,
  `RecoveryRomMini.mini_rom_successOnly_finite_security`.
- `RecoveryRomOpen`: `Recovery.recovery_bridge_rom_open_run_successOnly_finite_security`,
  `Recovery.recovery_model_rom_open_run_successOnly_finite_security`,
  `Recovery.recovery_model_rom_open_run_successOnly_finite_security_of_halt`,
  `Recovery.recovery_rom_open_run_successOnly_finite_security`.
- `RecoveryRomOpenMini`: `RecoveryRomMini.exists_mini_rom_open_run_successOnly_finite_security`,
  `RecoveryRomMini.mini_rom_open_run_successOnly_finite_security`.
- `RecoveryRomPlain`:
  `NovelCheckMini.exists_nv_rom_full_plain_rust_run_successOnly_finite_security`,
  `NovelCheckMini.nv_rom_full_plain_rust_run_successOnly_finite_security`,
  `Recovery.recovery_key_pallas_rom_full_plain_rust_run_successOnly_finite_security`,
  `Recovery.recovery_model_rom_full_plain_rust_run_successOnly_finite_security`,
  `Recovery.recovery_model_rom_plain_rust_run_successOnly_finite_security`,
  `Recovery.recovery_pallas_rom_full_plain_rust_run_successOnly_finite_security`.
- `RecoveryRomPlainPallasMini`:
  `PallasNvMini.exists_pm_rom_full_plain_rust_run_successOnly_finite_security`,
  `PallasNvMini.pm_rom_full_plain_rust_run_successOnly_finite_security`.
- `RecoveryRomRetry`: `Recovery.recovery_rom_exhaustion_pins_prob_le`,
  `Recovery.recovery_rom_exhaustion_prob_le`, `Recovery.recovery_rom_exhaustion_split_prob_le`.
- `RecoveryRomRows`: `Recovery.recovery_bridge_rom_successOnly_finite_security`,
  `Recovery.recovery_model_rom_successOnly_finite_security`,
  `Recovery.recovery_model_rounds_successOnly_hvzk_error_bound`,
  `Recovery.recovery_rows_rom_successOnly_finite_security`.
- `RecoveryRomRun`: `Recovery.recovery_bridge_rom_run_successOnly_finite_security`,
  `Recovery.recovery_model_rom_run_successOnly_finite_security`,
  `Recovery.recovery_rom_run_successOnly_finite_security`,
  `Recovery.recovery_rom_run_successOnly_finite_security_of_halt`.
- `RecoveryRomRunMini`: `RecoveryRomMini.exists_mini_rom_run_successOnly_finite_security`,
  `RecoveryRomMini.mini_rom_run_successOnly_finite_security`.
- `RecoveryRomRust`: `Recovery.recovery_model_rom_rust_run_successOnly_finite_security`.
- `RecoveryRomRustMini`: `RecoveryRomMini.exists_mini_rom_rust_run_successOnly_finite_security`,
  `RecoveryRomMini.mini_rom_rust_run_successOnly_finite_security`.
- `RecoveryRomRustPass`: `NovelCheckMini.exists_nv_rom_rust_run_successOnly_finite_security`,
  `NovelCheckMini.nv_rom_rust_run_successOnly_finite_security`.
- `RecoveryRomSeeded`: `Recovery.recovery_model_rom_seeded_run_successOnly_finite_security`.
- `RecoveryRomSqueeze`: `Recovery.recovery_model_rom_squeeze_run_successOnly_finite_security`.
- `RecoveryRomWork`: `Recovery.recovery_model_rom_work_run_successOnly_finite_security`,
  `blake3_work_loop_seeded_open_run_forget_error_bound`.
- `RecoveryRomWorkComplete`: `Recovery.recovery_hinoki_work_attempt_fail_prob_le`,
  `Recovery.recovery_work_attempt_fail_prob_le`.
- `RecoveryRomWorkMini`: `RecoveryRomMini.mini_rom_work_run_successOnly_finite_security`.
- `RecoveryRomWorkPallas`:
  `Recovery.recovery_pallas_built_rom_work_run_successOnly_finite_security`,
  `Recovery.recovery_pallas_rom_work_run_successOnly_finite_security`.
- `RecoveryRomWorkPlainMini`:
  `NovelCheckMini.exists_nv_rom_full_work_plain_rust_run_successOnly_finite_security`,
  `PallasNvMini.exists_pm_rom_full_work_plain_rust_run_successOnly_finite_security`.
- `RecoveryRounds`: `Recovery.recovery_placementS_rounds_fiatShamir_halt_forget_error_bound`,
  `Recovery.recovery_placementS_rounds_fiatShamir_trees_forget_error_bound`,
  `Recovery.recovery_placementS_rounds_successOnly_hvzk_error_bound`.
- `RecoverySource`: `Recovery.recovery_source_compact_sampled_successOnly_hvzk_error_bound`,
  `Recovery.recovery_source_compact_successOnly_hvzk_capstone`,
  `Recovery.recovery_source_ideal_hvzk_capstone`,
  `Recovery.recovery_source_placementS_sampled_successOnly_hvzk_prob_le`,
  `Recovery.recovery_tables_compact_sampled_successOnly_hvzk_error_bound`,
  `Recovery.recovery_tables_compact_successOnly_hvzk_capstone`.
- `Retry`: `Retry.retry_hvzk_capstone`, `Retry.retry_statistical_hvzk_error_bound`,
  `Retry.retry_successOnly_hvzk_capstone_of_forget`,
  `Retry.retry_withCount_hvzk_capstone_of_forget`, `interactive_checked_retry_hvzk_capstone`,
  `interactive_checked_retry_hvzk_error_bound`, `interactive_late_checked_retry_hvzk_capstone`,
  `interactive_late_checked_retry_hvzk_error_bound`.
- `RetryToy`: `RetryToy.toy_retry_hvzk_capstone`.
- `RootGuess`: `merkleRoot_prior_hit_prob_le`.
- `RootRows`: `Recovery.recovery_rows_compact_successOnly_hvzk_capstone`,
  `Recovery.recovery_rows_ideal_hvzk_capstone`.
- `Round`: `Round.round_hvzk_capstone`, `Round.round_publicCoin_hvzk_capstone`.
- `RustDecoderBias`: `Recovery.recovery_model_rom_rust_laws_run_successOnly_finite_security`.
- `SaltSeed`: `fiatShamir_work_seeded_forget_error_bound`, `fsWorkSeededGame_error_bound`.
- `SaltSeedOpen`: `fiatShamir_open_seeded_forget_error_bound`.
- `Sampling`: `Sampling.bind_castLaw_error_bound`, `Sampling.bind_piLaw_error_bound`,
  `Sampling.idealReal_error_bound`, `Sampling.map_piLaw_error_bound`,
  `Sampling.pallasError_prob_le`, `Sampling.recovery_sampled_hvzk_error_bound`,
  `Sampling.recovery_sampled_hvzk_prob_le`, `Sampling.reduceLaw_crude_error_bound`,
  `Sampling.schedule_sampled_hvzk_error_bound`.
- `Schedule`: `Schedule.schedule_ideal_hvzk_capstone`.
- `SearchTapeComplete`: `hinoki_work_attempt_fail_prob_le`, `work_attempt_fail_prob_le`.
- `SearchTapeOverflow`: `attempt_overflow_prob_le`, `cut_dead_prob_le`,
  `hinoki_attempt_overflow_prob_le`, `openTapes_dead₁_prob_le`, `openTapes_dead₂_prob_le`,
  `openTapes_dead₃_prob_le`.
- `Stage`: `Round.rounds_hvzk_capstone`, `stage_seq_hvzk_capstone`.
- `Toy`: `Toy.toy_hvzk_capstone`.
- `Trace`: `Trace.f128_stage_opened_hvzk_capstone`, `Trace.stage_opened_hvzk_capstone`,
  `Trace.trace_publicCoin_hvzk_capstone`.
- `Trees`: `blake3_delayedLeaves_error_bound`, `delayedLeaves_error_bound`,
  `delayedLeaves_twoPhase_error_bound`, `delayedTrace_bad_prob_le`,
  `merkleTree_hiding_error_bound`.
- `Triple`: `Triple.triple_publicCoin_hvzk_capstone`.
- `WorkSchedule`: `foldl_step_dead_prob_le`, `wrun_dead_prob_le`.
- `Xor`: `Xor.xor_stage_hvzk_capstone`.

## Notes that point to deleted files or names

Not rewritten. Line numbers of mentions of deleted files; deleted names without line numbers. The
drafts, the reviews, the working plan and the progress log are records and also name deleted things.

- `notes/assembly.md`: files: `BridgeRows` 564; `BridgeRowsMini` 565, 610, 632, 634;
  `BridgeRunCompact` 917, 995; `BridgeRunMini` 916, 945, 1019; `ChunkHalted` 667, 731; `ClaimMini`
  158; `ClaimMiniSteps` 167; `GoodProbFinalRom` 1200; `Level0Toy` 148, 161, 167, 168, 169;
  `RecoveryCompactMini` 4, 44, 155, 409, 1000, 1001; `RecoveryRetryMini` 7, 327, 408;
  `RecoveryRomFullMini` 1229; `RecoveryRomFullPallas` 1114, 1115, 1116; `RecoveryRomRows` 565,
  622; `RecoveryRomRun` 780; `RecoveryRomRunMini` 780; `RecoverySourceMini` 6, 254, 262, 567.
  Names: `ChainLayout`, `abortProb_map_splitBy`,
  `attemptSimulator_eq`, `attempt_sim_eq_simulatePrefix`, `blake3Reading₂`, `blake3TreesBound`,
  `blake3_chains_squeeze_loop_seeded_open_run_forget_error_bound`,
  `blake3_rounds_fiatShamir_trees_forget_error_bound`,
  `blake3_rules_loop_fiatShamir_open_forget_error_bound`,
  `blake3_work_layout_fiatShamir_open_forget_error_bound`, `chunk_halted_eq`, `clear_lt`,
  `column_sum_eq`, `compiled_root`, `defect_single`, `delta_one`,
  `exists_bridge_run_mini_compact_successOnly_hvzk`, `exists_bridge_run_mini_ideal_hvzk`,
  `exists_laws_coinOne`, `exists_mini_rom_run_successOnly_finite_security`,
  `exists_mini_rom_successOnly_finite_security`, `exists_rows_mini_ideal_hvzk`, `exists_simCoin`,
  `exists_source_mini_ideal_hvzk`, `flatIdx_blindSq`, `flatIdx_witness`, `forest_coordinate`,
  `forest_fingerprint`, `forest_fold`, `fsTreesRunGame`, `fsTreesSimGame`,
  `fsTreesSimGame_map_uniform`, `fsTreesSimProg`, `fullSimProg₃`, `haltedOf`, `ideal_done_pos`,
  `indepCheck_keyed_of_dualFn`, `mapAbort_eq_abort`, `masked_column_ne_clear`,
  `masked_quotient_ne_clear`, `miniBase`, `miniChains`, `miniSolve_isSome`,
  `mini_attemptFailProb`, `mini_attempt_passes`, `mini_bridge_compact_done_ne_zero`,
  `mini_bridge_compact_publishes`, `mini_exhaustion_eq_zero`, `mini_exists_simAttempt_isSome`,
  `mini_goodS'`, `mini_pinFailProb`, `mini_rom_exhaustion_prob_le`,
  `mini_rom_full_run_successOnly_finite_security`, `mini_rom_run_successOnly_finite_security`,
  `mini_simAttempt_failBlocks`, `mini_simLaw_ne_pure_none`, `modelLayout`,
  `nonempty_openedOf_iff`, `openShape_openRules`, `pivotMatrix_eq_one`, `publicFacts`,
  `publicGame_sim`, `quotient_eq_one`, `recoveryAddresses_columnStart`, `recoveryBridge`,
  `recoveryLayout_pos`, `recoveryLayout_pos_blindSq`,
  `recovery_bridge_compact_successOnly_hvzk_capstone`, `recovery_bridge_ideal_hvzk_capstone`,
  `recovery_bridge_packed`, `recovery_bridge_public`,
  `recovery_bridge_rom_run_successOnly_finite_security`,
  `recovery_bridge_rom_successOnly_finite_security`, `recovery_bridge_shape`,
  `recovery_built_bridge_ideal_hvzk_capstone`, `recovery_compact_exhaustion_eq`,
  `recovery_compact_exhaustion_prob_le`, `recovery_compact_exhaustion_split_prob_le`,
  `recovery_compact_lateChecked_hvzk_capstone`,
  `recovery_compact_sampled_successOnly_hvzk_error_bound`,
  `recovery_compact_successOnly_hvzk_capstone`, `recovery_dataStart`, `recovery_forest_lanes`,
  `recovery_ideal_hvzk_capstone`, `recovery_key_pallas_rom_full_run_successOnly_finite_security`,
  `recovery_model_rom_full_run_successOnly_finite_security`,
  `recovery_model_rom_full_rust_run_successOnly_finite_security`,
  `recovery_model_rom_run_successOnly_finite_security`,
  `recovery_model_rom_squeeze_run_successOnly_finite_security`,
  `recovery_model_rom_successOnly_finite_security`,
  `recovery_model_rom_work_run_successOnly_finite_security`,
  `recovery_model_rounds_successOnly_hvzk_error_bound`, `recovery_packed_bridgeLayout`,
  `recovery_packed_bridge_ideal_hvzk_capstone`, `recovery_packed_forestLayout`,
  `recovery_packed_quotientLayout`, `recovery_packed_sized`,
  `recovery_pallas_built_rom_full_run_successOnly_finite_security`,
  `recovery_pallas_rom_full_run_successOnly_finite_security`,
  `recovery_placementS_rounds_fiatShamir_trees_forget_error_bound`,
  `recovery_placementS_sampled_successOnly_hvzk_prob_le`,
  `recovery_placementS_successOnly_hvzk_capstone`, `recovery_rom_exhaustion_pins_prob_le`,
  `recovery_rom_exhaustion_prob_le`, `recovery_rom_exhaustion_split_prob_le`,
  `recovery_rom_run_successOnly_finite_security`,
  `recovery_rom_run_successOnly_finite_security_of_halt`,
  `recovery_rom_successOnly_finite_security`, `recovery_rounds_attempt_fail_eq`,
  `recovery_rounds_successOnly_hvzk_error_bound`,
  `recovery_rows_compact_successOnly_hvzk_capstone`, `recovery_rows_ideal_hvzk_capstone`,
  `recovery_rows_never_stuck`, `recovery_rows_rom_successOnly_finite_security`,
  `recovery_source_compact_sampled_successOnly_hvzk_error_bound`,
  `recovery_source_compact_successOnly_hvzk_capstone`, `recovery_source_ideal_hvzk_capstone`,
  `recovery_source_placementS_sampled_successOnly_hvzk_prob_le`,
  `recovery_tables_compact_sampled_successOnly_hvzk_error_bound`,
  `recovery_tables_compact_successOnly_hvzk_capstone`, `recovery_widths`, `relation_of_sat`,
  `replay_query_last`, `retrySimulator_exhaustion`, `retrySimulator_exhaustion_prob_le`,
  `romCode_earlyPos`, `romCode_reads`, `romCoins`, `romDataLayout`, `romDecoder`,
  `romDecoder_good_false`, `romDecoder_good_true`, `romDecoder_hall`, `romDecoder_timely`,
  `romFailProb_lt_one`, `romLayout_fsTreesSimGame_eq`, `romLayout_simLaw_model`, `romReader`,
  `romReading`, `romSimProg`, `romSimView`, `romSlices`, `rom_goodCheck`, `rom_goodCheck_x_zero`,
  `rom_goodCheck_y_zero`, `rootTable_of_rootRel`, `rulesLoopProver₃_chains_viewClean`,
  `rustChains`, `rustChains_valid`, `sim_abort`, `simulatePrefix`, `simulate_abort`,
  `sourceLayout`, `sourceLayout_rows`, `sourceLayout_simLaw`, `source_leaves`,
  `squeezePos_of_full`, `stuck_prob_eq_zero_of_perfectHVZK`, `successOnly_exhaustion_prob_le`,
  `tableFacts_of_rootTable`, `theta_one`, `wide_attempt_passes`, `wide₁Code`,
  `wide₁Code_earlyPos`, `wide₁Code_reads`, `wide₁_hall`.
- `notes/coverage.md`: Names: `cantor_restrict`, `covers_iff_finrank`,
  `fold_replicated`, `fold_surjective_on_prefix`, `sumcheck_round`, `theta_delta`.
- `notes/pivot-binary.md`: Names: `binary_rounds_correction`, `maskWeights_ofFn`.
- `notes/pivot-bridge.md`: files: `Round` 5. Names: `Verifier`,
  `xor_stage_hvzk_capstone`.
- `notes/pivot-pallas.md`: files: `Round` 6, 81. Names: `operandsStage`.
- `notes/pivot-trace.md`: Names: `map_uniform_announce`, `reduceWeights_last`.
- `notes/rust-drift.md`: Names: `recovery_site_counts`, `viewCount`.
- `notes/schedule.md`: files: `BridgeRows` 739; `BridgeRowsMini` 740; `ClaimMini` 455, 494, 557;
  `ClaimMiniSteps` 493; `ClaimToy` 380; `PallasRom` 872; `RecoveryRomRows` 740. Names
  : `binary_rounds_correction`, `children_masked_sub`,
  `eq_nil_of_append_eq`, `eval_gateRoundAffine_masked`, `eval_gkrRoundAffine_masked`,
  `exists_localFacts`, `exists_rows_mini_ideal_hvzk`, `exists_tableFacts`, `game_sim`,
  `game_sim_eq_simulatePrefix`, `gateConst_eq_one`, `gate_rounds_correction`, `getD_batch_dense`,
  `honest_zero`, `ideal_opening_tape_hvzk_capstone`, `incomingHolds`, `incomingHolds_of_steps`,
  `leafForm_const`, `maskWeights_ofFn`, `masked_fold_ne_clear`, `of_invariant`, `operandsStage`,
  `publicCoins`, `quotient_eq_one`, `reach_back`, `reach_fold`, `reach_init`, `real_done_checks`,
  `recoverySimulatePrefix`, `recovery_message_counts`,
  `recovery_pallas_rom_successOnly_finite_security`, `recovery_replay_ideal_hvzk_capstone`,
  `recovery_replay_steps_ideal_hvzk_capstone`, `recovery_rows_compact_successOnly_hvzk_capstone`,
  `recovery_rows_ideal_hvzk_capstone`, `recovery_rows_never_stuck`,
  `recovery_schedule_ideal_hvzk_capstone`, `recovery_schedule_length`,
  `recovery_tables_ideal_hvzk_capstone`, `recovery_widths`, `replay_query_last`, `round_clear`,
  `round_clear_ne_zero`, `rounds_correction`, `schedule_ideal_hvzk_capstone`, `simulatePrefix`,
  `stuck_prob_eq_zero_of_perfectHVZK`, `tables_mini_ideal_hvzk`, `totalWeight_limbs_le`,
  `toy_obligations`.
- Working drafts (not in this PR) that name deleted files: `BridgeLayoutMini.draft`, `BridgeRunRom.draft`,
  `GoodCheck.draft`, `GoodProb.draft`, `GoodProbRank.draft`,
  `PallasFinalClaim.draft`, `PallasRows.draft`, `RomEndpoint.draft`,
  `RomMini.draft`, `RootRecord.draft`, `RoundLayouts.draft`,
  `SimRun.draft`, `bridge-census.draft`, `bridgerun-census.draft`,
  `coinfree.draft`, `full-census.draft`, `full-endpoint.draft`,
  `instances-census.draft`, `instances.draft`, `nonvac-census.draft`,
  `nonvacuity.draft`, `open-fidelity.draft`, `open-recovery.draft`,
  `pallas-census.draft`, `pallas2-census.draft`, `rank-census.draft`,
  `rommini-census.draft`, `shadow-census.draft`, `simrun-census.draft`,
  `squeeze.draft`, `work-census.draft`.

`CoinFreeCantorExists.lean`, a file of another agent, names `Novel.cantor_eval_S` and
`Novel.cantor_restrict` in comments. Both were unused and are deleted.

## After the switch to the pruned check

The public check of the prover was changed in place: `CompactS.checkOf`, and through it
`Recovery.Decoder.good`, now names `Prune.goodCheckPruned` where it named
`GoodCheck.goodCheck`. The chain above it was repaired, and the reachability tool was run
again with the roots `RecoveryFinal`, `RecoveryFinalComplete`, `RecoveryFinalCompleteTier2`,
`RecoveryAtInstance`, `RecoveryAtInstancePublish`, `RealPassWork`, `RoundsToy`, `TraceBasis`,
`PruneCompact`, `PruneComplete`, `PruneStruct`, `CoinFreeCantor`, `CoinFreeCantorExists`.

Copy of the tree before the switch: a scratch copy (may be cleared), not in this PR. The backup named at the top of
this file is older than the switch and also holds every file and declaration listed here.

### Counts

| | before the switch | after |
|---|---|---|
| `.lean` files under `ZK/` | 228 | 225 |
| lines of these files | 82770 | 81512 |
| modules built (all targets) | 261 | 258 |
| endpoints pinned (census, whole repository) | 238 | 224 |
| pins of `PQZcash.Hinoki.ZK.*` names in `TrustBoundary.lean` | 3003 | 2967 |

### Files deleted

`RecoveryCompleteFree`, `RecoveryAtWorkCompleteFree`, `RecoveryFinalCompleteFree`: the
completeness chain with the number `1036 / 65509` for the positions (`1582 / 10 ^ 5` for one
attempt, `159 / 10 ^ 4` at the final corollary). The chain with `687 / 10 ^ 6`
(`RecoveryCompleteTier2`, `RecoveryAtWorkCompleteTier2`, `RecoveryFinalCompleteTier2`) has no
hypothesis on the positions either and is smaller, and `RecoveryAtInstancePublish` now uses
it. Ten declarations went with the files: `recoveryAttemptBoundFree`,
`recoveryAttemptBoundFree_ne_top`, `recoveryAttemptBoundFree_le`,
`recovery_attempt_fail_free_prob_le`, `recovery_sampled_attempt_fail_free_prob_le`,
`recovery_sites_sim_attempt_fail_free_prob_le`,
`recovery_sites_pallas_rom_exhaustion_free_prob_le`,
`recovery_final_rom_exhaustion_free_prob_le`, `recoveryFinalAttemptFree_le`,
`recovery_final_rom_exhaustion_free_numeral_prob_le`. `recoveryAttemptBoundOf` and
`recovery_attempt_fail_struct_prob_le` of `RecoveryCompleteFree` were kept and are in
`RecoveryComplete` now.

### Theorems moved, with their names

The import order forced it: `PruneComplete` is above `GoodProbLevelRecovery` and
`RustDecoderLaw`.

- `GoodProbLevelRecovery` to `PruneComplete`: `Recovery.recovery_checkOf_fail_struct_prob_le`,
  `Recovery.recovery_rom_check_fail_struct_prob_le`,
  `Recovery.recovery_rom_check_fail_indep_prob_le`.
- `RustDecoderLaw` to `RecoveryComplete`: `RustDecoder.recovery_rust_check_fail_struct_prob_le`,
  `RustDecoder.recovery_rust_check_fail_indep_prob_le`.

### Declarations removed as dead

31 declarations in 11 kept files. The tool reported no file dead as a whole. Headings,
sections and one namespace that became empty went with them.

- `CoinFreeTier2Bound` 7: `CoinFreeBound.rowValue`, `coinFreeBad_subset_tier2`,
  `coinFreeBad_tier2_prob_le`, `lowPairs_prob_le`, `recovery_rowValue_eq`,
  `recovery_coinFreeBad_tier2_split_prob_le`, `recovery_coinFreeBad_tier2_prob_le`. This is
  the count in two tiers for the check without pruning (`689 / 10 ^ 6`). The count for the
  pruned check (`687 / 10 ^ 6`, `PruneStruct`) uses the other declarations of the file.
- `GoodS` 6: `LayoutS.GoodS'`, `GoodS'.goodS`, `coversS'`, `h3_of_linkDet`, `RecoveryH3`,
  `RecoveryH3.h3`. The predicate of the check without pruning and its coverage.
- `CoversS` 3: `LayoutS.GoodS`, `level₁_step`, `coversS`.
- `GoodCheck` 1: `goodS'_of_goodCheck`. `goodCheck` itself is kept: the bound of the
  miniatures is proved for it and passed to the pruned check
  (`Prune.goodCheckPruned_of_goodCheck`).
- `GoodProbCoins` 5: `card_mem_eq`, `card_mem_mul`, `posLaw_mem`, `posLaw_meets_le`,
  `structLow_prob_le`. The set `structLow` is kept: `PruneStruct` shows that pruning drops a
  single on its patterns.
- `GoodProbAssembled` 1: `GoodProb.recovery_struct_prob_le`.
- `GoodProbLevelNovel` 1: `recovery_level₁Check_fail_prob_le`.
- `GoodProbLevelRecovery` 2: `GoodProb.CoinFreeIndep`,
  `recovery_goodCheck_fail_pins_struct_prob_le`. `CoinFreeIndep` was the unproved hypothesis of
  the conditional chain. That chain is now under `Prune.CoinFreeIndepPruned`.
- `PruneCheck` 2: `pruneList_subset`, `covers_of_goodCheckPruned`.
- `PruneGen` 1: `good_prune`.
- `PruneGood` 2: `goodSPruned_of_goodS'`, `recovery_coversSPruned`.

The build did not ask for any of them back. The names forced live in the first prune were
forced live again, and the same ten names were kept because a kept proof names them.

### Endpoint-marked theorems removed

14: the six with `_free_` in the files deleted, and `coinFreeBad_tier2_prob_le`,
`lowPairs_prob_le`, `recovery_coinFreeBad_tier2_split_prob_le`,
`recovery_coinFreeBad_tier2_prob_le`, `recovery_struct_prob_le`, `structLow_prob_le`,
`recovery_level₁Check_fail_prob_le`, `recovery_goodCheck_fail_pins_struct_prob_le`.

### Pins

36 pins removed from `TrustBoundary.lean`: 10 of the files deleted and 26 of the dead
declarations (5 of the 31 had no pin). No pin was added. The moved theorems keep their pins.

### What was checked

Against the copy before the switch, by a scratch script (`cmp_pins.py`, not in this PR): of the 2967
pinned names of `ZK/`, the statement of 20 theorems and the body of 3 definitions changed
(`CompactS.checkOf`, `recoveryAttemptBound`, `recoveryAttemptBoundTier2`); 43 are generated
names (`casesOn`, `recOn`, `noConfusion`, instances) that the script does not read; the rest
have the same text. Outside comments 24 kept files changed and 26 changed in comments only;
`RecoveryFinal` and `RecoveryFinalCompleteTier2` are among the 26.

### Names in notes and drafts

The review notes, `assembly.md`, `cantor.md`, `coverage-general.md` and about ten drafts
(`coinfree`, `GoodProb`, `GoodProbRank`, `GoodCheck`, `at-work`, `rust-change`, the census
drafts) name `CoinFreeIndep`, `GoodS'`, `coversS'`, the `_free_` theorems or the files
deleted. They were not edited.
