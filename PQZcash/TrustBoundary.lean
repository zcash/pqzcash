/-
Copyright (c) 2026 Post-Quantum Zcash Contributors.
Released under the Apache License, Version 2.0, or the MIT license, at your option,
as described in the files LICENSE-APACHE and LICENSE-MIT.
-/
module

public import PQZcash.ToIronwood.HashToTwist
public import PQZcash.Ledger.Balance
public import PQZcash.Ledger.BalanceSubset
public import PQZcash.Ledger.IronwoodJoinSplit
public import PQZcash.Ledger.IronwoodPool
public import PQZcash.Ledger.Merkle
public import PQZcash.Security.KeyBinding.Basic
public import PQZcash.ToIronwood.RhoUniqueness
public import CompElliptic.Meta.AxiomCheck
-- The module that owns the one `native_decide` certificate named below: `+native` checks where
-- its auxiliary axiom was emitted, which needs that module's private declaration ranges.
import all CompElliptic.Fields.Pasta

/-!
# Trust boundary, build-checked

Each `assert_axioms` below pins an upper bound on what a theorem rests on, and each
`assert_computable` checks that a definition is compiled code. A change that widens a bound
—a `sorry`, a new axiom, or a compiled check entering a proof— fails this file. The
commands are CompElliptic's, and its `TrustBoundary.lean` explains the tiers.

Entries with no flag rest on Lean's three standard axioms alone. An entry with
`+native(pallasBase)` also trusts one compiled check, about the order of the root of unity
that the Pallas base field's square roots use. It enters through the definition of the
simplified SWU map's parameters. It also enters through one of CompElliptic's lemmas about
that map, `sqrtRatio_true_iff`: the map's test for a square accepts every square. The proof
that the map's other candidate is off the curve uses that lemma.
-/

/-! ## The hash to the twist (`ToIronwood/HashToTwist.lean`) -/

assert_computable PQZcash.Vocabulary.HashToTwist.OldPool.poolid
assert_axioms PQZcash.ToIronwood.poolid_length
assert_axioms PQZcash.ToIronwood.poolid_injective
assert_axioms PQZcash.ToIronwood.message_injective
assert_computable PQZcash.Vocabulary.HashToTwist.hashToTwistX +choice +native(
  CompElliptic.Fields.Pasta.pallasBase)
assert_axioms PQZcash.ToIronwood.extractP_ne_hashToTwistX +native(
  CompElliptic.Fields.Pasta.pallasBase)

/-! ## ρ-uniqueness across the statements (`ToIronwood/RhoUniqueness.lean`) -/

assert_computable PQZcash.ToIronwood.RhoSource.key +choice
assert_computable PQZcash.ToIronwood.RhoSource.rho +choice +native(
  CompElliptic.Fields.Pasta.pallasBase)
assert_computable PQZcash.ToIronwood.collisionOfRhoEq +choice +native(
  CompElliptic.Fields.Pasta.pallasBase)
assert_computable PQZcash.Vocabulary.HashToTwist.HashToTwistCollision.classify +choice +native(
  CompElliptic.Fields.Pasta.pallasBase)

/-! ## Multi-pool balance integrity (`Ledger/Balance.lean`) -/

assert_computable PQZcash.Ledger.MultiPool.shieldedBalance
assert_computable PQZcash.Ledger.MultiPool.transparentBalance
assert_computable PQZcash.Ledger.MultiPool.issuanceTotal
assert_computable PQZcash.Ledger.MultiPool.removedTotal
assert_axioms PQZcash.Ledger.MultiPool.heightsMonotone_of_heightsStep
assert_axioms PQZcash.Ledger.MultiPool.sum_creditsFrom_none
assert_axioms PQZcash.Ledger.MultiPool.sum_balances_eq_issuance
assert_axioms PQZcash.Ledger.MultiPool.Tx.conserves_of_bundles
assert_axioms PQZcash.Ledger.MultiPool.shieldedBalance_nonneg
assert_axioms PQZcash.Ledger.MultiPool.balanceIntegrityAt_of_covered

/-! ## Balance-subset, from pinned spends (`Ledger/BalanceSubset.lean`) -/

assert_computable PQZcash.Ledger.MultiPool.collect
assert_computable PQZcash.Ledger.MultiPool.findClash
assert_computable PQZcash.Ledger.MultiPool.balanceSubsetOrBreak
assert_axioms PQZcash.Ledger.MultiPool.coe_map_le_of_injective
assert_axioms PQZcash.Ledger.MultiPool.injective_of_findClash_eq_none

/-! ## A path in a rehashed tree (`Ledger/Merkle.lean`) -/

assert_computable PQZcash.Vocabulary.RehashedTree.pathRoot
assert_computable PQZcash.Vocabulary.RehashedTree.treeRoot
assert_computable PQZcash.Ledger.Merkle.leafOrCollision +choice
assert_axioms PQZcash.Ledger.Merkle.nodePos_add
assert_axioms PQZcash.Ledger.Merkle.testBit_add
assert_axioms PQZcash.Ledger.Merkle.leafOrCollision

/-! ## Pinning a spend of the IronwoodJoinSplit (`Ledger/IronwoodJoinSplit.lean`) -/

assert_computable PQZcash.Ledger.IronwoodJoinSplit.pinOrBreak +choice
assert_axioms PQZcash.Ledger.IronwoodJoinSplit.spentNote_cmx
assert_axioms PQZcash.Ledger.IronwoodJoinSplit.pinOrBreak
assert_computable PQZcash.Ledger.IronwoodJoinSplit.derivedKeys +choice
assert_computable PQZcash.Ledger.IronwoodJoinSplit.nullifierEqOrBreak +choice
assert_axioms PQZcash.Ledger.IronwoodJoinSplit.commitIvk_rivk
assert_axioms PQZcash.Ledger.IronwoodJoinSplit.nullifierEqOrBreak

/-! ## Key binding, ported from the Ironwood formalization (`Security/KeyBinding/Basic.lean`)

The entries are the Ironwood formalization's own, for the declarations ported. -/

assert_computable PQZcash.Vocabulary.RandomOracle.CollisionUpToSign.ofOpeningBreak +choice
assert_computable PQZcash.Vocabulary.RandomOracle.CollisionUpToSign.ofBreak +choice
assert_axioms PQZcash.Security.KeyBinding.Extractor.card_ivk_ge
assert_axioms PQZcash.Security.KeyBinding.commit_scalar_pm
assert_axioms PQZcash.Security.KeyBinding.rivk_eq_finalOracle
assert_axioms PQZcash.Security.KeyBinding.sameIvk_finalOracle_pm
assert_axioms PQZcash.Security.KeyBinding.openingBreak_finalOracle_pm
assert_axioms PQZcash.Security.KeyBinding.break_finalOracle_pm
assert_axioms PQZcash.Security.KeyBinding.residual_of_finalQuery_eq
assert_axioms PQZcash.Security.KeyBinding.nk_pinned
assert_axioms PQZcash.Security.KeyBinding.ak_pinned
assert_axioms PQZcash.Security.KeyBinding.qk_or_sk_pinned
assert_axioms PQZcash.Security.KeyBinding.collision_mem_shifted_pm

/-! ## Balance-subset for the Ironwood pool (`Ledger/IronwoodPool.lean`) -/

assert_computable PQZcash.Ledger.IronwoodPool.pinSpend +choice
assert_computable PQZcash.Ledger.IronwoodPool.pinAt +choice
assert_computable PQZcash.Ledger.IronwoodPool.balanceSubsetOrBreak +choice
assert_axioms PQZcash.Ledger.IronwoodPool.entriesBefore_eq_append
assert_axioms PQZcash.Ledger.IronwoodPool.exists_anchor
assert_axioms PQZcash.Ledger.IronwoodPool.nf_ne
assert_axioms PQZcash.Ledger.IronwoodPool.balanceSubsetOrBreak
