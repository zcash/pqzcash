module

public import CompElliptic.Fields.Pasta
public import PQZcash.Fields.F128
public import PQZcash.Fields.Fp64
public import PQZcash.Hinoki.Merkle
public import PQZcash.Hinoki.Transcript
public import PQZcash.Meta.AxiomCheck
public import PQZcash.Polynomial.SchwartzZippel
public import PQZcash.ToIronwood.HashToTwist
public import PQZcash.Ledger.Model
public import PQZcash.Ledger.Effects
public import PQZcash.Ledger.Balance
public import PQZcash.Ledger.BalanceSubset
public import PQZcash.Ledger.IronwoodJoinSplit
public import PQZcash.Ledger.IronwoodBalance
public import PQZcash.Ledger.IronwoodPool
public import PQZcash.Ledger.Merkle
public import PQZcash.Security.KeyBinding.Basic
public import PQZcash.ToIronwood.RhoUniqueness
-- The module that owns the one `native_decide` certificate named below: `+native` checks where
-- its auxiliary axiom was emitted, which needs that module's private declaration ranges.
import all CompElliptic.Fields.Pasta

/-!
# Trust boundary, build-checked

The library-wide census that makes the trust claims build-time checks rather than prose: a change
that widens a declaration's trusted base — a `sorry` reached through some dependency, an unexpected
axiom, or `native_decide` where none was permitted — fails this file rather than passing silently.

Two commands from `PQZcash.Meta.AxiomCheck`, per the breaks-as-computed-data discipline:

* **Computed break reductions** get `assert_computable`: the declaration is a plain `def` — not a
  theorem, marked neither `unsafe`/`partial` nor `noncomputable` — with axioms bounded by
  `propext` / `Quot.sound`. `+choice` additionally permits `Classical.choice`; with the
  plain-`def` check this asserts choice enters only through erased `Prop` certificate fields, so
  the break data cannot have been conjured from mere propositional existence.
* **Theorems** get `assert_axioms`, an upper bound at the standard tier
  (`propext` / `Classical.choice` / `Quot.sound`). Both commands reject `sorryAx`.

Axioms bound what the *kernel* was asked to believe; they say nothing about what compiled code runs,
and a `+native` entry is a `native_decide` proof that runs it. Both commands therefore also bound
the compiled surface: outside the ambient roots (`PQZcash.Meta.ambientPackageRoots`, the Lean
toolchain and the pinned mathlib stack), nothing may substitute a compiled body
(`@[implemented_by]`, `@[extern]`) and no `partial` declaration may appear in what a
`native_decide` certificate evaluated. There is no disclosure list for the first — a substitution
in a declaration this repository owns is rejected outright — and `@[csimp]` is not an alternative:
the library does not use it, because the equality proof it requires does not address the expansion
of the trusted base. Should one appear, it needs an `assert_axioms` entry of its own, which
`scripts/check_csimp_census.sh` enforces: the compiler applies the replacement in all downstream
compiled code, but the axioms of the lemma's proof are not propagated into downstream
`native_decide` axiom tracking (lean4#7463).

That bound reaches as far as the census entries do, which is not the same as every module built. The
compiled-body sweep is stated over an entry's whole import closure rather than its dependency cone,
so one entry covers far more than it depends on — but it still runs *from* entries, and a module that
neither holds one nor is imported by one is outside every closure the sweep is stated over.

Both commands are built on `Lean.collectAxioms`, which walks a declaration's transitive
*dependencies*. Coverage therefore flows downwards only: a declaration that nothing censused
depends on is checked by nothing, however prominent it is. Deliverable endpoints are exactly the
top-level leaves, so they must be pinned *directly* — never left to inherit coverage from some
dependent, which would vanish the moment that dependent is refactored.
`scripts/check_endpoint_census.sh` enforces this in CI, and `PQZcash/CensusCheck.lean` enforces it a
second time from the elaborated environment. A public endpoint must carry one of the semantic
markers `_error_bound`, `_finite_security`, `_prob_le` (or its other spellings `_measure_le` and
`_probability_bound`), or `_capstone`. A marker counts in any position, so qualifying a claim —
`_prob_le_of_<premise>`, `_prob_le_at_<instance>`, `_measure_le_for` — never retires its pin.

Entries are grouped under a heading for the layer they belong to as that layer lands.

Entries with no flag rest on Lean's three standard axioms alone. An entry with
`+native(pallasBase)` also trusts one compiled check, about the order of the root of unity
that the Pallas base field's square roots use. It enters through the definition of the
simplified SWU map's parameters. It also enters through one of CompElliptic's lemmas about
that map, `sqrtRatio_true_iff`: the map's test for a square accepts every square. The proof
that the map's other candidate is off the curve uses that lemma.
-/

/-! ## Fields (`PQZcash/Fields/`) -/

assert_axioms PQZcash.Fields.Fp64.modulus_prime
assert_axioms PQZcash.Fields.Fp64.two_not_isSquare
assert_axioms PQZcash.Fields.Fp64.extensionParams_poly_irreducible
assert_axioms PQZcash.Fields.Fp64.card_Fq2
assert_axioms PQZcash.Fields.Fp64.ofCoordinates_mul

assert_axioms PQZcash.Fields.F128.reduction
assert_axioms PQZcash.Fields.F128.card
-- CompPoly's field laws for `F128`, which rest on its certificate that the polynomial is
-- irreducible. Pinned here so that a change of the CompPoly revision cannot weaken them.
assert_axioms BF128Ghash.instFieldConcreteBF128Ghash
assert_axioms BF128Ghash.toQuot_injective
assert_axioms BF128Ghash.toQuot_add
assert_axioms BF128Ghash.toQuot_mul

-- The Pallas base field is CompElliptic's `PallasBaseField`, the integers modulo this prime.
assert_axioms CompElliptic.Fields.Pasta.PALLAS_BASE_is_prime

/-! ## Multilinear extensions (`PQZcash/Polynomial/`) -/

assert_axioms PQZcash.Polynomial.degreeOf_extension_le
assert_axioms PQZcash.Polynomial.eval_extension
assert_axioms PQZcash.Polynomial.eval_vertex
assert_axioms PQZcash.Polynomial.multilinear_vanishing_prob_le
assert_axioms PQZcash.Polynomial.extension_agreement_prob_le

/-! ## Random oracles (`PQZcash/Oracle/`) -/

assert_axioms PQZcash.Oracle.MultiOracleComp.QueryBound.mono
assert_axioms PQZcash.Oracle.MultiOracleComp.QueryBound.bind
assert_axioms PQZcash.Oracle.MultiOracleComp.runTables_of_mem_support
assert_axioms PQZcash.Oracle.MultiOracleComp.exists_tables_of_mem_support
assert_axioms PQZcash.Oracle.MultiOracleComp.hits_prob_le
assert_axioms PQZcash.Oracle.MultiOracleComp.collision_prob_le
assert_axioms PQZcash.Oracle.MultiOracleComp.event_prob_le_of_collision
assert_axioms PQZcash.Oracle.MultiOracleComp.event_prob_le_of_hit
assert_axioms PQZcash.Oracle.MultiOracleComp.projCollision_prob_le
assert_axioms PQZcash.Oracle.MultiOracleComp.event_prob_le_of_projCollision
assert_computable PQZcash.Oracle.ProjCollision.mono
assert_computable PQZcash.Oracle.Collision.mono

/-! ## Hinoki's transcripts and Merkle trees (`PQZcash/Hinoki/`) -/

assert_axioms PQZcash.Hinoki.blake3Input_injective
assert_axioms PQZcash.Hinoki.getElem_bindingWeightBytes
assert_axioms PQZcash.Hinoki.Transcript.Valid.absorb
assert_axioms PQZcash.Hinoki.Transcript.Valid.sample
assert_axioms PQZcash.Hinoki.Transcript.digestQuery_inj
assert_axioms PQZcash.Hinoki.Transcript.sampleQuery_inj
assert_axioms PQZcash.Hinoki.Transcript.digestQuery_ne_sampleQuery
assert_axioms PQZcash.Hinoki.Transcript.workQuery_inj
assert_axioms PQZcash.Hinoki.Transcript.circuitWorkQuery_inj
assert_axioms PQZcash.Hinoki.Transcript.of_checkWork
assert_axioms PQZcash.Hinoki.Transcript.of_checkCircuitWork
assert_axioms PQZcash.Hinoki.Transcript.leadingZeros_prob
assert_axioms PQZcash.Hinoki.Transcript.work_prob_le
assert_axioms PQZcash.Hinoki.Transcript.checkWork_prob_le
assert_axioms PQZcash.Hinoki.Transcript.checkCircuitWork_prob_le
assert_computable PQZcash.Hinoki.Transcript.collisionOfContexts +choice
assert_axioms PQZcash.Hinoki.Transcript.ncard_half_fibre
assert_axioms PQZcash.Hinoki.Transcript.runTables_chainGame
assert_axioms PQZcash.Hinoki.Transcript.chain_prob_le
assert_computable PQZcash.Hinoki.Merkle.collisionOfClimbs +choice
assert_computable PQZcash.Hinoki.Merkle.collisionOfOpenings +choice
assert_axioms PQZcash.Hinoki.Merkle.binding_prob_le

/-! ## The hash to the twist (`ToIronwood/HashToTwist.lean`) -/

assert_computable PQZcash.Vocabulary.HashToTwist.OldPool.poolid
assert_axioms PQZcash.ToIronwood.HashToTwist.poolid_length
assert_axioms PQZcash.ToIronwood.HashToTwist.poolid_injective
assert_axioms PQZcash.ToIronwood.HashToTwist.message_injective
assert_computable PQZcash.Vocabulary.HashToTwist.hashToTwistX +choice +native(
  CompElliptic.Fields.Pasta.pallasBase)
assert_axioms PQZcash.ToIronwood.HashToTwist.extractP_ne_hashToTwistX +native(
  CompElliptic.Fields.Pasta.pallasBase)

/-! ## ρ-uniqueness across the statements (`ToIronwood/RhoUniqueness.lean`) -/

assert_computable PQZcash.ToIronwood.RhoUniqueness.RhoSource.key +choice
assert_computable PQZcash.ToIronwood.RhoUniqueness.RhoSource.rho +choice +native(
  CompElliptic.Fields.Pasta.pallasBase)
assert_computable PQZcash.ToIronwood.RhoUniqueness.collisionOfRhoEq +choice +native(
  CompElliptic.Fields.Pasta.pallasBase)
assert_computable PQZcash.Vocabulary.HashToTwist.HashToTwistCollision.classify +choice +native(
  CompElliptic.Fields.Pasta.pallasBase)

/-! ## The ledger (`Ledger/Model.lean`) -/

assert_axioms PQZcash.Ledger.Model.heightsMonotone_of_heightsStep

/-! ## Effects (`Ledger/Effects.lean`) -/

assert_computable PQZcash.Ledger.Effects.positionedOutputs
assert_computable PQZcash.Ledger.Effects.blocksBefore
assert_computable PQZcash.Ledger.Effects.nonZeroSpends
assert_axioms PQZcash.Ledger.Effects.nodup_positioned
assert_axioms PQZcash.Ledger.Effects.mem_positioned_iff
assert_axioms PQZcash.Ledger.Effects.takeWhile_prefix_takeWhile
assert_axioms PQZcash.Ledger.Effects.blocksBefore_prefix_take

/-! ## Multi-pool balance integrity (`Ledger/Balance.lean`) -/

assert_computable PQZcash.Ledger.Balance.shieldedBalance
assert_computable PQZcash.Ledger.Balance.transparentBalance
assert_computable PQZcash.Ledger.Balance.issuanceTotal
assert_computable PQZcash.Ledger.Balance.removedTotal
assert_axioms PQZcash.Ledger.Balance.sum_creditsFrom_none
assert_computable PQZcash.Ledger.Balance.chainValuePoolBalance
assert_computable PQZcash.Ledger.Balance.blockEnd
assert_axioms PQZcash.Ledger.Balance.take_blockEnd
assert_axioms PQZcash.Ledger.Balance.sum_subsidy_take
assert_axioms PQZcash.Ledger.Balance.blocksBefore_eq_filter
assert_axioms PQZcash.Ledger.Balance.sum_feeDelta_blocksBefore
assert_axioms PQZcash.Ledger.Balance.sum_chainValuePoolBalances_eq_issuance
assert_axioms PQZcash.Ledger.Balance.chainValuePoolBalance_eq_shieldedBalance
assert_axioms PQZcash.Ledger.Balance.shieldedBalance_nonneg
assert_axioms PQZcash.Ledger.Balance.balanceIntegrityBefore_of_balanceSubset

/-! ## Balance-subset, from pinned spends (`Ledger/BalanceSubset.lean`) -/

assert_computable PQZcash.Ledger.BalanceSubset.collect
assert_computable PQZcash.Ledger.BalanceSubset.findRepeat
assert_computable PQZcash.Ledger.BalanceSubset.balanceSubsetOrBreak
assert_axioms PQZcash.Ledger.BalanceSubset.coe_map_le_of_injective
assert_axioms PQZcash.Ledger.BalanceSubset.coe_map_positioned_le
assert_axioms PQZcash.Ledger.BalanceSubset.injective_of_findRepeat_eq_none

/-! ## A path in a rehashed tree (`Ledger/Merkle.lean`) -/

assert_computable PQZcash.Vocabulary.RehashedTree.pathRoot
assert_computable PQZcash.Vocabulary.RehashedTree.treeRoot
assert_computable PQZcash.Ledger.Merkle.leafOrCollision +choice
assert_axioms PQZcash.Ledger.Merkle.nodePos_add
assert_axioms PQZcash.Ledger.Merkle.testBit_add
assert_axioms PQZcash.Ledger.Merkle.leafOrCollision

/-! ## Pinning a spend of the IronwoodJoinSplit (`Ledger/IronwoodJoinSplit.lean`) -/

assert_computable PQZcash.Vocabulary.IronwoodJoinSplit.NoteTuple.note +choice
assert_computable PQZcash.Vocabulary.IronwoodJoinSplit.Creation.note +choice
assert_computable PQZcash.Ledger.IronwoodJoinSplit.spentTuple +choice
assert_computable PQZcash.Ledger.IronwoodJoinSplit.createdTuple +choice
assert_computable PQZcash.Ledger.IronwoodJoinSplit.pinOrBreak +choice
assert_axioms PQZcash.Ledger.IronwoodJoinSplit.spentNote_cmx
assert_axioms PQZcash.Ledger.IronwoodJoinSplit.pinOrBreak
assert_computable PQZcash.Ledger.IronwoodJoinSplit.derivedKeys +choice
assert_computable PQZcash.Ledger.IronwoodJoinSplit.nullifierEqOrBreak +choice
assert_axioms PQZcash.Ledger.IronwoodJoinSplit.commitIvk_rivk
assert_axioms PQZcash.Ledger.IronwoodJoinSplit.nullifierEqOrBreak
assert_computable PQZcash.Ledger.IronwoodJoinSplit.actionNullifierEqOrBreak +choice
assert_axioms PQZcash.Ledger.IronwoodJoinSplit.actionNullifierEqOrBreak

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
assert_computable PQZcash.Ledger.IronwoodPool.repeatBreak +choice
assert_computable PQZcash.Ledger.IronwoodPool.balanceSubsetOrBreak +choice
assert_axioms PQZcash.Ledger.IronwoodPool.createdBefore_eq_append
assert_axioms PQZcash.Ledger.IronwoodPool.exists_anchor
assert_axioms PQZcash.Ledger.IronwoodPool.nf_ne
assert_axioms PQZcash.Ledger.IronwoodPool.action_positioned_ne
assert_axioms PQZcash.Ledger.IronwoodPool.balanceSubsetOrBreak

/-! ## The Ironwood pool in the model's ledger (`Ledger/IronwoodBalance.lean`) -/

assert_computable PQZcash.Ledger.IronwoodBalance.balanceSubsetOrBreak +choice
assert_computable PQZcash.Ledger.IronwoodBalance.ironwoodJoinSplitBundle +choice
assert_axioms PQZcash.Ledger.IronwoodBalance.Agrees.nonZeroSpends
assert_axioms PQZcash.Ledger.IronwoodBalance.Agrees.positionedOutputs
assert_axioms PQZcash.Ledger.IronwoodBalance.balanceSubsetOrBreak
assert_axioms PQZcash.Ledger.IronwoodBalance.ironwoodJoinSplitBundle_conserves
