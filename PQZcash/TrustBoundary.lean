import CompElliptic.Fields.Pasta
import PQZcash.Fields.Binary128
import PQZcash.Fields.Binary128.Generator
import PQZcash.Fields.Binary128.Product
import PQZcash.Fields.Fp64
import PQZcash.Fields.PowMod
import PQZcash.Hash.Blake3
import PQZcash.Hash.Blake3.Bytes
import PQZcash.Hinoki.Beep.Basis
import PQZcash.Hinoki.Beep.Claim
import PQZcash.Hinoki.Beep.Mask
import PQZcash.Hinoki.Beep.Opening
import PQZcash.Hinoki.BitSumcheck
import PQZcash.Hinoki.Bitz
import PQZcash.Hinoki.Bitz.Claim
import PQZcash.Hinoki.Bitz.Congruence
import PQZcash.Hinoki.Bitz.Primality
import PQZcash.Hinoki.Capture.Beep
import PQZcash.Hinoki.Capture.Blake3
import PQZcash.Hinoki.Capture.Fingerprint
import PQZcash.Hinoki.Capture.Key
import PQZcash.Hinoki.Capture.Proof
import PQZcash.Hinoki.Capture.Replay
import PQZcash.Hinoki.Capture.RingSwitch
import PQZcash.Hinoki.Capture.Verifier
import PQZcash.Hinoki.Key
import PQZcash.Hinoki.Merkle
import PQZcash.Hinoki.Pallas
import PQZcash.Hinoki.Proof
import PQZcash.Hinoki.Relation.Bytes
import PQZcash.Hinoki.RingSwitch
import PQZcash.Hinoki.RingSwitch.Circuit
import PQZcash.Hinoki.RingSwitch.Claim
import PQZcash.Hinoki.RingSwitch.Trace
import PQZcash.Hinoki.Step
import PQZcash.Hinoki.Verifier
import PQZcash.Hinoki.Transcript
import PQZcash.Meta.AxiomCheck
import PQZcash.Polynomial.MultilinearFold
import PQZcash.Polynomial.SchwartzZippel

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
-/

/-! ## Fields (`PQZcash/Fields/`) -/

assert_axioms PQZcash.Fields.Fp64.modulus_prime
assert_axioms PQZcash.Fields.Fp64.two_not_isSquare
assert_axioms PQZcash.Fields.Fp64.extensionParams_poly_irreducible
assert_axioms PQZcash.Fields.Fp64.card_Fq2
assert_axioms PQZcash.Fields.Fp64.ofCoordinates_mul

-- CompPoly's codecs of field elements decode only encodings: of the integers modulo a number, and
-- of an extension field over a field whose codec does.
assert_axioms PQZcash.Fields.Bytes.canonical_zmod
assert_axioms PQZcash.Fields.Bytes.canonical_ext
assert_axioms PQZcash.Fields.Bytes.eq_encode_append_of_decode?

assert_axioms PQZcash.Fields.F128.reduction
assert_axioms PQZcash.Fields.F128.card
-- CompPoly's field laws for `F128`, which rest on its certificate that the polynomial is
-- irreducible. Pinned here so that a change of the CompPoly revision cannot weaken them.
assert_axioms BF128Ghash.instFieldConcreteBF128Ghash
assert_axioms BF128Ghash.toQuot_injective
assert_axioms BF128Ghash.toQuot_add
assert_axioms BF128Ghash.toQuot_mul
-- A product of `F128` by nibbles (`PQZcash/Fields/Binary128/Product.lean`), which is faster under
-- Lean's interpreter than CompPoly's and is the product of the field.
assert_axioms PQZcash.Fields.F128.mulFast_eq
assert_axioms PQZcash.Fields.F128.mulFast_eq_mul
-- A power modulo a number by squaring, which the kernel can evaluate, is the power
-- (`PQZcash/Fields/PowMod.lean`).
assert_axioms PQZcash.Fields.powMod64_eq
assert_axioms PQZcash.Fields.natCast_pow_eq_one_iff
-- `X` generates the multiplicative group of `F128`: its order is `2 ^ 128 - 1`
-- (`PQZcash/Fields/Binary128/Generator.lean`). The kernel evaluates nine powers of it, by a power
-- that is proved to be the field's, and the largest prime factor of the order has a certificate.
assert_axioms PQZcash.Fields.prime_67280421310721
assert_axioms PQZcash.Fields.F128.powFast_eq
assert_axioms PQZcash.Fields.F128.generator_pow_card_sub_one
assert_axioms PQZcash.Fields.F128.orderOf_generator
assert_axioms PQZcash.Fields.F128.generator_pow_eq_pow_iff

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
assert_axioms PQZcash.Hinoki.Transcript.absorbAll_eq_foldl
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

/-! ## The layout of a proof (`PQZcash/Hinoki/Proof.lean`) -/

-- At a shape, the bytes that decode to a proof are its encoding, and only they. The bytes of a
-- coefficient of the bit sumcheck are those of the specification: two coordinates of 8 bytes,
-- each below the modulus. The lengths of an opening stream that a shape takes are its fixed
-- bytes with a number of hashes within its bounds.
assert_axioms PQZcash.Hinoki.OpeningLengths.takes_iff
assert_axioms PQZcash.Hinoki.Proof.decode?_encode
assert_axioms PQZcash.Hinoki.Proof.eq_encode_of_decode?
assert_axioms PQZcash.Hinoki.Proof.decode?_eq_some_iff
assert_axioms PQZcash.Hinoki.Proof.encode_inj
assert_axioms PQZcash.Hinoki.encode_ofCoordinates
assert_axioms PQZcash.Hinoki.lt_modulus_of_decode?_fq2

-- The decoder, which the fixtures run on each captured proof.
assert_computable PQZcash.Hinoki.Proof.decode? +choice

/-! ## The compiled circuit (`PQZcash/Hinoki/Relation.lean`) -/

-- What the verifier takes from a key's compiled circuit: its check of the public inputs, which
-- is its first stage. The two bounds of a public input are the ones of the specification.
assert_computable PQZcash.Hinoki.Relation.acceptsInstance +choice
assert_axioms PQZcash.Hinoki.le_two_pow_arity
assert_axioms PQZcash.Hinoki.Relation.InstanceValue.accepts_unsigned
assert_axioms PQZcash.Hinoki.Relation.InstanceValue.accepts_signed

-- The reader and the writer of a compiled circuit, which the key check runs on a key file. The
-- reader is checked against the writer: what it returns encodes to the bytes that it read. The
-- circuit digest is BLAKE3's hash of those bytes.
assert_computable PQZcash.Hinoki.Relation.parse +choice
assert_computable PQZcash.Hinoki.Relation.encode
assert_computable PQZcash.Hinoki.Relation.digest
assert_computable PQZcash.Hinoki.Relation.inRange
assert_axioms PQZcash.Hinoki.Relation.encode_of_parse
assert_axioms PQZcash.Hinoki.Relation.digest_eq

/-! ## The key (`PQZcash/Hinoki/Key.lean`) -/

-- What a key fixes: the layouts that key generation derives from its compiled circuit, its grid
-- and its frame (`PQZcash/Hinoki/Layout.lean`, `PQZcash/Hinoki/Beep/Policy.lean`), and with them
-- the shape of a proof. Decoding for a key is decoding at that shape.
assert_computable PQZcash.Hinoki.Key.dataWords?
assert_computable PQZcash.Hinoki.Key.policy?
assert_computable PQZcash.Hinoki.Key.proofShape?
assert_computable PQZcash.Hinoki.Key.decodeProof? +choice
assert_axioms PQZcash.Hinoki.Key.decodeProof?_eq_some_iff

-- The verifier for a key, to its first proof of work: the check of the public inputs, the start,
-- and before them the decoding. An accepted run is an accepted decoding, check and start, and
-- its transcript determines the statement, the commitment and, for keys whose circuit digest is
-- their compiled circuit's, the digest of the compiled circuit.
assert_computable PQZcash.Hinoki.Key.bindsCircuit +choice
assert_computable PQZcash.Hinoki.Key.start +choice
assert_computable PQZcash.Hinoki.Key.startOfBytes +choice
assert_axioms PQZcash.Hinoki.Key.of_start
assert_axioms PQZcash.Hinoki.Key.runTables_startOfBytes
assert_axioms PQZcash.Hinoki.Key.of_startOfBytes
assert_axioms PQZcash.Hinoki.Key.statement_eq_of_start_eq
assert_axioms PQZcash.Hinoki.Key.digest_eq_of_start_eq

/-! ## The steps of a stage (`PQZcash/Hinoki/Step.lean`) -/

-- A sequence of steps is taken apart, so that what a stage leaves can be stated of the stage
-- itself. One step extends another if it accepts whatever the other accepts.
assert_axioms PQZcash.Hinoki.Step.result_bind
assert_axioms PQZcash.Hinoki.Step.of_result_bind
assert_axioms PQZcash.Hinoki.Step.Extends.bind

/-! ## The masked Pallas reduction (`PQZcash/Hinoki/Pallas.lean`) -/

-- The third stage of the verifier, for a key: the equations batched, the masked gate sumcheck,
-- and the claim about the pads. The key check runs it on the Recovery key.
assert_computable PQZcash.Hinoki.Relation.batch +choice
assert_computable PQZcash.Hinoki.Key.pallasReduction +choice
assert_computable PQZcash.Hinoki.Key.pallasOfBytes +choice
assert_axioms PQZcash.Hinoki.Key.runTables_pallasOfBytes

-- What its masking means, at the pads: the value of a form, the product that a triple gives, the
-- error that a sacrifice leaves and the one challenge that a wrong triple passes for, and the
-- batch of the forms that have to be zero.
assert_axioms PQZcash.Hinoki.Pallas.Affine.eval_public
assert_axioms PQZcash.Hinoki.Pallas.Affine.eval_masked
assert_axioms PQZcash.Hinoki.Pallas.Affine.eval_scale
assert_axioms PQZcash.Hinoki.Pallas.Affine.eval_addScaled
assert_axioms PQZcash.Hinoki.Pallas.eval_productForm
assert_axioms PQZcash.Hinoki.Pallas.triple_error_of_sacrifice
assert_axioms PQZcash.Hinoki.Pallas.challenge_of_wrong_triple
assert_axioms PQZcash.Hinoki.Pallas.eval_productForm_of_sacrifice
assert_axioms PQZcash.Hinoki.Pallas.eval_batchFrom

-- The claim that the exchange ends with: it has the value of the form that it collects, and an
-- accepted end leaves the value of the form that the reduction ended with, if the forms that
-- the exchange collected are zero. The last two are about the step that the stage runs.
assert_axioms PQZcash.Hinoki.Pallas.Affine.eval_claim?
assert_axioms PQZcash.Hinoki.Pallas.eval_claim_of_batch
assert_axioms PQZcash.Hinoki.Pallas.claim?_of_finish
assert_axioms PQZcash.Hinoki.Pallas.eval_of_finish

/-! ## The fp64 bit sumcheck (`PQZcash/Hinoki/BitSumcheck.lean`) -/

-- The fourth stage of the verifier, for a key: the columns and the mixes, the rounds, and the
-- claim. The key check runs it on the Recovery key, after the masked Pallas reduction.
assert_computable PQZcash.Hinoki.Key.bitSumcheckWithin +choice
assert_computable PQZcash.Hinoki.Key.bitSumcheck +choice
assert_computable PQZcash.Hinoki.Key.bitSumcheckOfBytes +choice
assert_axioms PQZcash.Hinoki.Key.runTables_bitSumcheckWithin
assert_axioms PQZcash.Hinoki.Key.runTables_bitSumcheckOfBytes

-- What a round does to the claim, and what the weights of a terminal are: the value that the
-- rounds end with is linear in what the prover announced. The last is about the stage itself.
assert_axioms PQZcash.Hinoki.BitSumcheck.evalRound_eq
assert_axioms PQZcash.Hinoki.BitSumcheck.evalRound_zero_add_one
assert_axioms PQZcash.Hinoki.BitSumcheck.claimAfter_eq
assert_axioms PQZcash.Hinoki.BitSumcheck.dot_bridgeWeights
assert_axioms PQZcash.Hinoki.BitSumcheck.claimAfter_add_bridge
assert_axioms PQZcash.Hinoki.BitSumcheck.lengths_of_exchange
assert_axioms PQZcash.Hinoki.Key.terminal_of_bitSumcheckWithin
assert_axioms PQZcash.Hinoki.Key.terminal_of_bitSumcheck

-- The weight of a terminal is computed in coordinates, and it is the field's own sum.
assert_axioms PQZcash.Hinoki.BitSumcheck.weight_terminal

-- The bound on the samples of a challenge, which the Rust does not have. It only refuses: a
-- larger bound changes nothing that is accepted. And few strings of 16 bytes are not an element
-- of the extension.
assert_axioms PQZcash.Hinoki.BitSumcheck.exchange_mono
assert_axioms PQZcash.Hinoki.Key.bitSumcheckWithin_mono
assert_axioms PQZcash.Hinoki.Key.bitSumcheckWithin_of_bitSumcheck
assert_axioms PQZcash.Hinoki.BitSumcheck.card_not_element_lt

/-! ## The BitZ reduction (`PQZcash/Hinoki/Bitz.lean`, `PQZcash/Hinoki/Bitz/`) -/

-- The fifth stage of the verifier, for a key: what goes through the reduction's transcript, and
-- the claim that is computed from it. The key check runs it on the Recovery key, after the bit
-- sumcheck.
assert_computable PQZcash.Hinoki.Bitz.runExchange +choice
assert_computable PQZcash.Hinoki.Bitz.claimOf +choice
assert_computable PQZcash.Hinoki.Key.bitzReductionUsing +choice
assert_computable PQZcash.Hinoki.Key.bitzReductionWithin +choice
assert_computable PQZcash.Hinoki.Key.bitzReduction +choice
assert_computable PQZcash.Hinoki.Key.bitzOfBytesUsing +choice
assert_computable PQZcash.Hinoki.Key.bitzOfBytes +choice
assert_axioms PQZcash.Hinoki.Key.runTables_bitzReductionWithin
assert_axioms PQZcash.Hinoki.Key.runTables_bitzOfBytes

-- A program that runs the stage on proofs that read the same reduction may take a claim that
-- was computed before: it is the verifier's claim.
assert_computable PQZcash.Hinoki.Bitz.claimOfWith +choice
assert_axioms PQZcash.Hinoki.Bitz.claimOfWith_eq

-- The bound on the candidates of a prime, which the Rust does not have, only refuses: a larger
-- bound changes nothing that is accepted, in the exchange and in the stage.
assert_axioms PQZcash.Hinoki.Bitz.exchange_mono
assert_axioms PQZcash.Hinoki.Bitz.runExchange_mono
assert_axioms PQZcash.Hinoki.Key.bitzReductionWithin_mono

-- What an accepted stage read: masked folds and quotients in their ranges, three primes, no two
-- of them the same, each of which passes the test of primality and is of 64 bits with its top
-- bit set, and congruences none of which has more leaves than the product tree holds. The count
-- that the exchange refuses by is the number of leaves of the congruences that the claim is
-- computed from.
assert_axioms PQZcash.Hinoki.Bitz.of_exchange
assert_axioms PQZcash.Hinoki.Bitz.of_runExchange
assert_axioms PQZcash.Hinoki.Bitz.size_congruences
assert_axioms PQZcash.Hinoki.Key.of_bitzReductionWithin
-- A congruence with no more leaves than that is laid out whole, in trees that have a row for
-- each leaf.
assert_axioms PQZcash.Hinoki.Bitz.mem_layOut
assert_axioms PQZcash.Hinoki.Bitz.size_le_of_mem_layOut

-- The test of primality takes every prime below `2 ^ 64`
-- (`PQZcash/Hinoki/Bitz/Primality.lean`). That it takes only primes is the hypothesis
-- `Bitz.TakesOnlyPrimes`, with which the three primes of an accepted exchange are primes.
assert_axioms PQZcash.Hinoki.Bitz.isPrime_of_prime
assert_axioms PQZcash.Hinoki.Bitz.isPrime_iff
assert_axioms PQZcash.Hinoki.Bitz.prime_of_exchange

-- The rounds that the exchange reads are what the layout of the masks counts, for every layout.
-- So the test that the Rust makes of the two counts never refuses, and is not made here.
assert_axioms PQZcash.Hinoki.Bitz.layerRounds_gkr

-- The claim is computed with `F128.mulFast`, which is the product of the field. So the claim is
-- the one that the field's own product gives.
assert_axioms PQZcash.Hinoki.Bitz.claimOf_eq

-- A round of the product tree: the claim after it is the value of the round's polynomial at
-- the challenge. The inverse that the round takes is computed as a power, and it is the inverse
-- of the field.
assert_axioms PQZcash.Hinoki.Bitz.inverse_eq_inv
assert_axioms PQZcash.Hinoki.Bitz.eval_roundClaim_of_ne_zero
assert_axioms PQZcash.Hinoki.Bitz.eval_roundClaim_zero

-- The end of a layer: the forms that have to be zero say that the claim is the product of the
-- two children, if the sacrificed triple is a product, and the claim after is the children
-- joined at the challenge.
assert_axioms PQZcash.Hinoki.Bitz.eval_product_layerChecks
assert_axioms PQZcash.Hinoki.Bitz.eval_third_layerChecks
assert_axioms PQZcash.Hinoki.Bitz.eval_claim_of_layerChecks
assert_axioms PQZcash.Hinoki.Bitz.eval_claim_endLayer

-- What the leaves mean (`PQZcash/Hinoki/Bitz/Congruence.lean`). The images are powers of the
-- generator. The leaves of a mask turn the image of what the prover sent into the image of what
-- the mask hides. The leaves of a congruence multiply to 1 exactly if its integer equation
-- holds, and the lane of a fold multiplies to the image of the masked fold exactly if the
-- witness's fold is what the mask hides.
assert_axioms PQZcash.Hinoki.Bitz.getD_powerTables
assert_axioms PQZcash.Hinoki.Bitz.Powers.word_eq
assert_axioms PQZcash.Hinoki.Bitz.Powers.power_eq
assert_axioms PQZcash.Hinoki.Bitz.Powers.negative_mul
assert_axioms PQZcash.Hinoki.Bitz.prod_maskLeaves
assert_axioms PQZcash.Hinoki.Bitz.prod_foldLeaves
assert_axioms PQZcash.Hinoki.Bitz.fold_mul_prod_eq_iff
assert_axioms PQZcash.Hinoki.Bitz.prod_congruence_eq_one_iff
assert_axioms PQZcash.Hinoki.Key.fold_of_bitzReductionWithin
assert_axioms PQZcash.Hinoki.Key.congruence_of_bitzReductionWithin
-- For the three fingerprints of an accepted stage, every hypothesis of the statement of a
-- congruence is discharged.
assert_axioms PQZcash.Hinoki.Bitz.coefficient_lt_of_mem_fingerprintTerms
assert_axioms PQZcash.Hinoki.Key.fingerprint_of_bitzReductionWithin

/-! ## The ring switch (`PQZcash/Hinoki/RingSwitch.lean`, `PQZcash/Hinoki/RingSwitch/`) -/

-- The sixth stage of the verifier, for a key: what goes through the ring switch's transcript,
-- the two passes over the binary circuit, and the claims that are computed. The key check runs
-- it on the Recovery key, after the BitZ reduction.
assert_computable PQZcash.Hinoki.RingSwitch.Circuit.read?
assert_computable PQZcash.Hinoki.RingSwitch.Circuit.answer
assert_computable PQZcash.Hinoki.RingSwitch.dualBasis
assert_computable PQZcash.Hinoki.RingSwitch.run +choice
assert_computable PQZcash.Hinoki.Key.ringSwitchSetup?
assert_computable PQZcash.Hinoki.Key.ringSwitchUsing +choice
assert_computable PQZcash.Hinoki.Key.ringSwitch +choice
assert_computable PQZcash.Hinoki.Key.ringSwitchOfBytesUsing +choice
assert_computable PQZcash.Hinoki.Key.ringSwitchOfBytes +choice
assert_axioms PQZcash.Hinoki.RingSwitch.runTables_run
assert_axioms PQZcash.Hinoki.Key.runTables_ringSwitchUsing
assert_axioms PQZcash.Hinoki.Key.runTables_ringSwitchOfBytes

-- The stage and the passes over the circuit are computed with `F128.mulFast`, which is the
-- product of the field. So what they give is what the field's own product gives.
assert_axioms PQZcash.Hinoki.RingSwitch.Circuit.answer_eq
assert_axioms PQZcash.Hinoki.RingSwitch.run_mulFast

-- A program that runs the stage on proofs that ask the same of the binary circuit may take a
-- value that was taken before: it is the circuit's answer, and the stage is the verifier's.
-- What the stage asked, it keeps with the answers.
assert_computable PQZcash.Hinoki.RingSwitch.Circuit.answerWith
assert_axioms PQZcash.Hinoki.RingSwitch.answerOr_eq
assert_axioms PQZcash.Hinoki.RingSwitch.Circuit.answerWith_eq
assert_axioms PQZcash.Hinoki.Key.ringSwitchUsing_answerWith
assert_axioms PQZcash.Hinoki.RingSwitch.asked_of_refused

-- What an accepted exchange read: blocks and rounds of the lengths that they have to have, a
-- sacrifice challenge that is not zero, a weight for each bound bit, and 128 values of trace
-- zero.
assert_axioms PQZcash.Hinoki.RingSwitch.of_binaryExchange
assert_axioms PQZcash.Hinoki.RingSwitch.of_bindingExchange
assert_axioms PQZcash.Hinoki.RingSwitch.of_traceExchange
-- The masks that the sumcheck over the products reads are those that the layout counts. So
-- the test that the Rust makes of the two counts never refuses, and is not made here.
assert_axioms PQZcash.Hinoki.RingSwitch.masks_of_binaryExchange

-- What an accepted stage leaves: a batched claim with a weight for each mask before the
-- opening's sumcheck, a round for each bit of an address, and a packed claim with a weight for
-- each word of the witness and its masks, which is the number that the key's layouts give.
assert_axioms PQZcash.Hinoki.RingSwitch.size_weights_pack
assert_axioms PQZcash.Hinoki.RingSwitch.of_run
assert_axioms PQZcash.Hinoki.Key.endWord_le_of_bitz?
assert_axioms PQZcash.Hinoki.Key.of_ringSwitchUsing
assert_axioms PQZcash.Hinoki.Key.dataWords?_of_ringSwitchUsing

-- A round of either sumcheck: the claim after it is the value of the round's polynomial at the
-- challenge. The claim after the rounds of the opening's sumcheck is linear in what the prover
-- sent, with the weights that the packed claim gives the masks.
assert_axioms PQZcash.Hinoki.RingSwitch.claimAfter_round
assert_axioms PQZcash.Hinoki.RingSwitch.eval_binaryRound
assert_axioms PQZcash.Hinoki.RingSwitch.claimAfter_eq

-- The trace of the 128-bit field (`PQZcash/Hinoki/RingSwitch/Trace.lean`). It is additive,
-- and the trace of a square is the trace. The verifier tests a trace by a mask, which holds
-- the traces of the basis: the kernel takes 128 squares and one trace for that. So the
-- verifier's test is that the trace is zero.
assert_axioms PQZcash.Hinoki.RingSwitch.trace_add
assert_axioms PQZcash.Hinoki.RingSwitch.trace_mul_self
assert_axioms PQZcash.Hinoki.RingSwitch.traceWitnesses_spec
assert_axioms PQZcash.Hinoki.RingSwitch.trace_rho
assert_axioms PQZcash.Hinoki.RingSwitch.trace_basis
assert_axioms PQZcash.Hinoki.RingSwitch.traceZero_iff

/-! ## The BEEP opening (`PQZcash/Hinoki/Beep/`) -/

-- The seventh and last stage of the verifier, for a key: what goes through the opening's two
-- transcripts, and whether the verifier accepts. The stage before it is not joined to it, so
-- the key check runs it on the packed claim that a run records.
assert_computable PQZcash.Hinoki.Beep.runExchange +choice
assert_computable PQZcash.Hinoki.Key.beepOpeningWithin +choice
assert_computable PQZcash.Hinoki.Key.beepOpening +choice
assert_computable PQZcash.Hinoki.Key.beepAccepts +choice
assert_axioms PQZcash.Hinoki.Beep.runTables_runExchange
assert_axioms PQZcash.Hinoki.Key.runTables_beepOpeningWithin
assert_axioms PQZcash.Hinoki.Key.runTables_beepAccepts

-- The two bounds, which the Rust does not have, only refuse: larger ones change nothing that
-- is accepted, in the mask's weights, in the exchange and in the stage.
assert_axioms PQZcash.Hinoki.Beep.Mask.extend_mono
assert_axioms PQZcash.Hinoki.Beep.exchange_mono
assert_axioms PQZcash.Hinoki.Beep.runExchange_mono
assert_axioms PQZcash.Hinoki.Key.beepOpeningWithin_mono

-- What an accepted stage read: the folds of its two levels with a first challenge that is not
-- zero, as many rows as each level has queries with their Merkle checks accepted, and a final
-- message that opens the claim. The rows of the second level fold to the final message's
-- values, since each has a lane that is reconstructed.
assert_axioms PQZcash.Hinoki.Beep.of_exchange
assert_axioms PQZcash.Hinoki.Beep.of_runExchange
assert_axioms PQZcash.Hinoki.Key.of_beepOpeningWithin
assert_axioms PQZcash.Hinoki.Beep.Read.dot_row
assert_axioms PQZcash.Hinoki.Beep.dot_reconstruct

-- Two tests of the Rust that do not refuse. The opening reads exactly the siblings that a
-- Merkle check takes, so the Rust's test of their number decides nothing. And a row of the
-- final level always has a lane to leave out: the weights of a Boolean cube sum to 1.
assert_axioms PQZcash.Hinoki.Beep.climb_siblingCount
assert_axioms PQZcash.Hinoki.Beep.sum_eqTable
assert_axioms PQZcash.Hinoki.Beep.omittedLane_eqTable_isSome

-- The compact mask (`PQZcash/Hinoki/Beep/Mask.lean`): the weights of a claim, extended to the
-- committed message, with BLAKE3's stream for the verifier's mixer. They are one for each
-- word, and they open the data words that the mask hides, for every message and every stream.
assert_computable PQZcash.Hinoki.Beep.Mask.extend
assert_computable PQZcash.Hinoki.Beep.blake3Mixer
assert_axioms PQZcash.Hinoki.Beep.Mask.size_extend
assert_axioms PQZcash.Hinoki.Beep.Mask.dot_extend
-- A policy that key generation builds, and so the policy of a key, has room for the pads of its
-- mask: the Rust takes for granted that it has no more data words than words.
assert_axioms PQZcash.Hinoki.Beep.Policy.dataWords_add_le_of_new?
assert_axioms PQZcash.Hinoki.Beep.Policy.dataWords_add_le_of_ofFrame?

-- The final test is computed with `F128.mulFast`, which is the product of the field. So it is
-- the test that the field's own product gives.
assert_computable PQZcash.Hinoki.Beep.Folded.opensOf
assert_axioms PQZcash.Hinoki.Beep.Folded.opensOf_eq

-- What the steps keep (`PQZcash/Hinoki/Beep/Claim.lean`), with an honest prover's messages: a
-- batch, a fold, and the batch between the levels each leave the sum of the message that they
-- leave with the weights that they leave.
assert_axioms PQZcash.Hinoki.Beep.dot_batchWeights
assert_axioms PQZcash.Hinoki.Beep.dot_bindLow
assert_axioms PQZcash.Hinoki.Beep.dot_bindLow_left
assert_axioms PQZcash.Hinoki.Beep.Fold.claim_eq_dot
assert_axioms PQZcash.Hinoki.Beep.joinClaim_eq_dot

-- The weights of a point of the code (`PQZcash/Hinoki/Beep/Basis.lean`): the scaled weights
-- are the weights times the scale, and there are as many as a lane has words.
assert_axioms PQZcash.Hinoki.Beep.NovelBasis.scaledWeights_eq_map
assert_axioms PQZcash.Hinoki.Beep.NovelBasis.length_weights

/-! ## The verifier (`PQZcash/Hinoki/Verifier.lean`) -/

-- The start of the verifier, and what an accepted start leaves in the circuit transcript: the
-- header, the sample of the proof of work, and the nonce.
assert_computable PQZcash.Hinoki.Verifier.start +choice
assert_axioms PQZcash.Hinoki.Verifier.history_of_start
assert_axioms PQZcash.Hinoki.Verifier.length_cellBytes

-- Binding. The header determines the statement and the commitment, and the transcript of an
-- accepted start determines the header and the nonce. That transcript is valid, so the query of
-- a challenge that is sampled from it determines it.
assert_axioms PQZcash.Hinoki.Verifier.header_inj
assert_axioms PQZcash.Hinoki.Verifier.statement_eq_of_start_eq
assert_axioms PQZcash.Hinoki.Verifier.valid_of_start

/-! ## BLAKE3 (`PQZcash/Hash/Blake3.lean`) -/

-- BLAKE3 itself, computed: what the checks of the captures against BLAKE3 evaluate.
assert_computable PQZcash.Hash.Blake3.Mode.root

-- BLAKE3 of a byte array, chunk by chunk and in tasks, which the key check hashes a compiled
-- circuit with (`PQZcash/Hash/Blake3/Bytes.lean`). It is the root that `Mode.root` gives.
assert_computable PQZcash.Hash.Blake3.Mode.rootOfBytes
assert_axioms PQZcash.Hash.Blake3.Mode.rootOfBytes_eq

-- The root of BLAKE3's tree is `finish` on the stack of the chunks before the last, which is the
-- form that the statements of the tree's shape are about. The prefixes of a stream share that
-- stack, and hashing a prefix from what is shared gives the same root.
assert_axioms PQZcash.Hash.Blake3.rootFrom_eq
assert_axioms PQZcash.Hash.Blake3.Prefixes.root_eq

/-! ## Captures of the Rust verifier (`PQZcash/Hinoki/Capture/`) -/

-- The checks that the fixtures under `PQZcash/Hinoki/Fixtures/` run by `native_decide`. Each
-- fixture's own `TrustBoundary.lean` accounts for that compiler trust. These entries bound what
-- the compiled code is: definitions of this library, with none of them replaced.
assert_computable PQZcash.Hinoki.Capture.replays +choice
assert_computable PQZcash.Hinoki.Capture.replaysBlake3 +choice
assert_computable PQZcash.Hinoki.Capture.hashesAreBlake3 +choice
assert_computable PQZcash.Hinoki.Capture.proofDecodes +choice
assert_computable PQZcash.Hinoki.Capture.bindsStatement +choice
assert_computable PQZcash.Hinoki.Capture.openedWeights
assert_computable PQZcash.Hinoki.Capture.stagesAgree
assert_computable PQZcash.Hinoki.Capture.tablesAgree +choice
assert_computable PQZcash.Hinoki.Capture.batchAgrees +choice

-- What those checks read from a proof at fixed offsets are the parts of the decoded proof.
assert_axioms PQZcash.Hinoki.Capture.readers_of_decodedProof?

-- The start of the verifier, compared with a run. No fixture runs the comparison: it follows
-- from the replay of the run, from the binding of its circuit transcript and from the decoding
-- of its proof. The header that the start absorbs is the one that `bindsCircuit` compares with
-- the stream of the run.
assert_computable PQZcash.Hinoki.Capture.instanceAgrees +choice
assert_computable PQZcash.Hinoki.Capture.startAgrees +choice
assert_computable PQZcash.Hinoki.Capture.startReady +choice
assert_axioms PQZcash.Hinoki.Capture.header_eq_circuitHeader
assert_axioms PQZcash.Hinoki.Capture.startAgreesWith_of_replaysWith

-- What a replay establishes at one of its events (`PQZcash/Hinoki/Capture/Replay/Lemmas.lean`).
-- The loop of the replay is a recursion on the events. Every event only adds to the model's
-- transcript, so at each event the bytes of that transcript are the first bytes of the stream.
assert_axioms PQZcash.Hinoki.Capture.TranscriptCapture.replay_eq
assert_axioms PQZcash.Hinoki.Capture.Cursor.history_of_step
assert_axioms PQZcash.Hinoki.Capture.TranscriptCapture.step_of_replays
assert_axioms PQZcash.Hinoki.Capture.Cursor.of_step_circuitWork

-- A key file, read into a key, and the comparisons of a key with a capture that the key check
-- runs (`PQZcash/Hinoki/Capture/Key.lean`).
assert_computable PQZcash.Hinoki.Capture.KeyFile.key +choice
assert_computable PQZcash.Hinoki.Capture.wordsAgree
assert_computable PQZcash.Hinoki.Capture.openingsAgree
assert_computable PQZcash.Hinoki.Capture.openingLengthAgrees +choice

-- The verifier for a key, to its first proof of work, compared with a run. The key check runs
-- the comparison for the Recovery key, and it follows from what a fixture has for any key with
-- the fixture's header, declaration and shape.
assert_computable PQZcash.Hinoki.Capture.keyStartAgreesWith +choice
assert_axioms PQZcash.Hinoki.Capture.keyStartAgreesWith_of_agrees

-- The masked Pallas reduction for a key, compared with a run: its transcript and its claim, and
-- the weights that it leaves the slots, against the claim of the run's bit sumcheck. The
-- coordinates that the latter is computed in add and multiply as the fp64 extension does.
assert_computable PQZcash.Hinoki.Capture.pallasRun +choice
assert_computable PQZcash.Hinoki.Capture.pallasMatches +choice
assert_computable PQZcash.Hinoki.Capture.pallasAgreesWith +choice
assert_computable PQZcash.Hinoki.Capture.slotWeightsAgree +choice
assert_computable PQZcash.Hinoki.BitWeights.weightColumns +choice
assert_computable PQZcash.Hinoki.BitWeights.weightAt +choice
assert_axioms PQZcash.Hinoki.BitWeights.Coordinates.toField_ofField
assert_axioms PQZcash.Hinoki.BitWeights.Coordinates.toField_mul
assert_axioms PQZcash.Hinoki.BitWeights.Coordinates.toField_add
assert_axioms PQZcash.Hinoki.BitWeights.toField_weightAt

-- The fp64 bit sumcheck for a key, compared with a run: its transcript, and the five parts of
-- its claim. The run through the fourth stage has the run through the third.
assert_computable PQZcash.Hinoki.Capture.bitSumcheckRun +choice
assert_computable PQZcash.Hinoki.Capture.bitSumcheckMatches +choice
assert_computable PQZcash.Hinoki.Capture.bitSumcheckAgreesWith +choice
assert_axioms PQZcash.Hinoki.Capture.pallasRun_eq_map_bitSumcheckRun

-- The BitZ reduction for a key, compared with a run: its two transcripts and its claim. The run
-- through the fifth stage has the run through the fourth.
assert_computable PQZcash.Hinoki.Capture.bitzRunUsing +choice
assert_computable PQZcash.Hinoki.Capture.bitzRun +choice
assert_computable PQZcash.Hinoki.Capture.knownOf +choice
assert_computable PQZcash.Hinoki.Capture.sumClaimMatches +choice
assert_computable PQZcash.Hinoki.Capture.bitzMatches +choice
assert_computable PQZcash.Hinoki.Capture.bitzAgreesWith +choice
assert_axioms PQZcash.Hinoki.Capture.bitSumcheckRun_eq_map_bitzRun
-- The key check takes the claim of an earlier run that read the same reduction. That run is
-- still the verifier's, and the claim that is kept is the verifier's claim.
assert_axioms PQZcash.Hinoki.Capture.bitzRunUsing_claimOfWith
assert_axioms PQZcash.Hinoki.Capture.knownOf_bitzRun

-- The binary circuit and the ring switch for a key, compared with a run
-- (`PQZcash/Hinoki/Capture/RingSwitch.lean`): the stage's transcript, its two claims with
-- their values at the capture's point, the weights of the bound bits, and the packed claim
-- with each of its weights. The run through the sixth stage has the run through the fifth.
assert_computable PQZcash.Hinoki.Key.openingPrefix?
assert_computable PQZcash.Hinoki.Capture.ringSwitchRunUsing +choice
assert_computable PQZcash.Hinoki.Capture.ringSwitchRun +choice
assert_computable PQZcash.Hinoki.Capture.askedOf
assert_computable PQZcash.Hinoki.Capture.evaluated
assert_computable PQZcash.Hinoki.Capture.claimMatches +choice
assert_computable PQZcash.Hinoki.Capture.bindingsMatch +choice
assert_computable PQZcash.Hinoki.Capture.packedMatches +choice
assert_computable PQZcash.Hinoki.Capture.ringSwitchMatches +choice
assert_computable PQZcash.Hinoki.Capture.ringSwitchAgreesWith +choice
assert_axioms PQZcash.Hinoki.Capture.bitzRun_eq_map_ringSwitchRun
-- The key check takes the answers of the binary circuit from an earlier run, and from the
-- values of an earlier run's claims. The run is still the verifier's, and what is kept is
-- what the circuit answers.
assert_axioms PQZcash.Hinoki.Capture.ringSwitchRunUsing_answerWith
assert_axioms PQZcash.Hinoki.Capture.askedOf_ringSwitchRun
assert_axioms PQZcash.Hinoki.Capture.asked_evaluated

-- What the fixtures read a refused value with.
assert_computable PQZcash.Hinoki.Capture.firstPallasElement?
assert_computable PQZcash.Hinoki.Capture.firstColumn?
assert_computable PQZcash.Hinoki.Capture.traceOf?
assert_computable PQZcash.Hinoki.Capture.reductionStream?
assert_computable PQZcash.Hinoki.Capture.TranscriptCapture.absorbedLast?
assert_computable PQZcash.Hinoki.Capture.TranscriptCapture.run?

-- The fingerprint of a table is the evaluation of its multilinear extension
-- (`PQZcash/Hinoki/Capture/Fingerprint.lean`), so the Schwartz–Zippel bound above is a bound on
-- fingerprints: over any finite field of characteristic two, and with the size of Hinoki's field
-- written out.
assert_axioms PQZcash.Polynomial.multilinear_eq_eval
assert_axioms PQZcash.Polynomial.multilinear_agreement_prob_le
assert_axioms PQZcash.Hinoki.Capture.fingerprint_agreement_prob_le

-- The evaluation of a sum claim's weights over the grid is taken term by term
-- (`PQZcash/Polynomial/MultilinearFold.lean`): a term's is the product of its two tables'
-- evaluations, and the evaluation is additive over terms.
assert_axioms PQZcash.Polynomial.multilinear_grid
assert_axioms PQZcash.Polynomial.multilinear_zipWith_add

-- The oracles answered by BLAKE3 (`PQZcash/Hinoki/Blake3.lean`), which the checks against BLAKE3
-- compute. The functions that hash under another context string are for the fixtures' tests of
-- those checks.
assert_computable PQZcash.Hinoki.blake3Tables
assert_computable PQZcash.Hinoki.Capture.tablesWithContext
assert_computable PQZcash.Hinoki.Capture.tablesWithNodeString

-- The replay against BLAKE3 hashes every prefix of a stream. The fixtures evaluate it with the
-- work of each stream shared between its prefixes (`Hash.Blake3.Prefixes.root_eq` above), and
-- these say that the sharing changes nothing: the answers of the oracles, and the replay.
assert_axioms PQZcash.Hinoki.Capture.sharingTables_eq
assert_axioms PQZcash.Hinoki.Capture.replaysBlake3_eq

-- A capture that is not well formed does not replay. A fixture's test of a malformed capture
-- gets the second fact from the first by this, in place of a second computation.
assert_axioms PQZcash.Hinoki.Capture.replays_eq_false_of_not_wellFormed

-- The BEEP opening for a key, compared with a run (`PQZcash/Hinoki/Capture/Beep.lean`): the two
-- transcripts, the claim of each level, each Merkle check, and where a refused run stopped. The
-- packed claim is read from the run. The key check runs it with the work of each recorded
-- stream shared between its prefixes, which is the run with BLAKE3 for the oracles.
assert_computable PQZcash.Hinoki.Capture.packedClaim? +choice
assert_computable PQZcash.Hinoki.Capture.beepRunWithin +choice
assert_computable PQZcash.Hinoki.Capture.beepRun +choice
assert_computable PQZcash.Hinoki.Capture.beepRunShared +choice
assert_computable PQZcash.Hinoki.Capture.beepMatches +choice
assert_computable PQZcash.Hinoki.Capture.beepAgrees +choice
assert_axioms PQZcash.Hinoki.Capture.beepRunShared_eq
